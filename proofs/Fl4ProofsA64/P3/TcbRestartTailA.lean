/-
P3 (AArch64): the SC tail of `sched.restart` from the relaxed relation after the `Restart` write.

After `set_thread_state t TS_RESTART` only `released_ipc_queues` except at `t` holds
(`SchedSRB … (specPtr t)`). **`restartTailA`** runs Rust's `notification::unblock_sporadic t`,
`schedcontext::resume`, `is_schedulable` and `possible_switch_to` and restores `SchedSRA`:

* the sporadic unblock is `unblock_sporadic_SRB` (`t` is in no release queue, so its release
  hypothesis is vacuous);
* the resume is `restartScResume_fromTargetA`: either the heap is unchanged and a schedulable
  bound thread has a ready, FL4-sufficient head (`ScInvA.suff` gives `releasedSc`, so `SchedSRA`
  holds), or `postponeTime_refinesA` puts `t` in the release queue;
* the final test and switch is `switch_if_refinesA`.

`RTPostA` collects what the caller's frames need: the frame bundle `MFrA`, the user memory, the
SC replies and yield links, and the state of `t`'s TCB.

[S] premises, at the start state: `hon` (`t` on the current core), `hidle` (`t` is no core's idle
thread), `active` and `hcpu` (a bound SC of `t` is active and on the current core). No [J].
-/
import Fl4ProofsA64.P3.TcbRestartResumeA
import Fl4ProofsA64.P3.ScRestartUnbA
import Fl4ProofsA64.P3.ScDonA
import Fl4ProofsA64.P3.ScWakeDonA
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.IpcScEndpointRefillA
import Fl4ProofsA64.P3.ScYieldFrameA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

variable (st ar) in
/-- The Rust tail of `sched.restart` after the `Restart` write (the sporadic unblock is
`notification::unblock_sporadic`). -/
def restartTailProgA (s2 : S) (a1 : A) (t : U64) : Result (S × A) := do
  let s3 ← notification.unblock_sporadic st s2 t
  let (s4, a2) ← schedcontext.resume st ar s3 a1 (L.mem s2 (scA t))
  let b ← sched.is_schedulable st s4 t
  if b then
    let s5 ← sched.possible_switch_to st s4 t
    ok (s5, a2)
  else ok (s4, a2)

/-- The spec tail of `fl4TcbRestart` after the `Restart` write and the SC read. -/
def restartTailSpecA (t : ObjRef) (sc : Option ObjRef) : SMonad Unit Unit := do
  ifSporadicCurScTestRefillUnblockCheck sc
  NonDet.maybeM fl4SchedContextResume sc
  testPossibleSwitchTo t

/-- What the caller's frames need after the tail (module docstring). -/
structure RTPostA (Z : XSetsA) (m : McState) (t : U64) (s2 s : S) (σ2 σ : State Unit) : Prop where
  fr : MFrA (st := st) Z m s2 s σ2 σ
  mem : σ.machineState.underlyingMemory = σ2.machineState.underlyingMemory
  sc : ∀ q y n, σ2.kheap q = some (.schedContext y n) →
    ∃ y', σ.kheap q = some (.schedContext y' n) ∧ y'.scReplies = y.scReplies ∧ y'.scYieldFrom = y.scYieldFrom
  tcb : ∀ x', σ2.kheap (specPtr t) = some (.tcb x') →
    ∃ x3, σ.kheap (specPtr t) = some (.tcb x3) ∧ x3.tcbState = x'.tcbState

theorem RTPostA.refl (Z : XSetsA) (m : McState) (t : U64) (s : S) (σ : State Unit) :
    RTPostA (st := st) Z m t s s σ σ :=
  ⟨MFrA.refl Z m s σ, rfl, fun _ y _ h => ⟨y, h, rfl, rfl⟩, fun x' h => ⟨x', h, rfl⟩⟩

theorem RTPostA.trans {Z Z' : XSetsA} {m : McState} {t : U64} {s1 s2 s3 : S} {σ1 σ2 σ3 : State Unit}
    (F1 : RTPostA (st := st) Z m t s1 s2 σ1 σ2) (F2 : RTPostA (st := st) Z' m t s2 s3 σ2 σ3)
    (hC : Z'.C = Z.C) (hT : Z'.T = Z.T) : RTPostA (st := st) Z m t s1 s3 σ1 σ3 :=
  ⟨F1.fr.trans F2.fr hC hT, F2.mem.trans F1.mem, fun q y n h => by
    obtain ⟨y1, h1, e1, e2⟩ := F1.sc q y n h
    obtain ⟨y2, h2, e3, e4⟩ := F2.sc q y1 n h1
    exact ⟨y2, h2, e3.trans e1, e4.trans e2⟩, fun x' h => by
    obtain ⟨x1, h1, e1⟩ := F1.tcb x' h
    obtain ⟨x2, h2, e2⟩ := F2.tcb x1 h1
    exact ⟨x2, h2, e2.trans e1⟩⟩

theorem RTPostA.of_sw {Z : XSetsA} {m : McState} {t : U64} {s s' : S} {σ σ' : State Unit}
    (hk : σ'.kheap = σ.kheap) (hw : WritesIn st s s' (SWrA (st := st) Z s))
    (hm : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) :
    RTPostA (st := st) Z m t s s' σ σ' :=
  ⟨MFrA.of_sw hk hw, hm, fun _ y _ h => ⟨y, by rw [hk]; exact h, rfl, rfl⟩,
    fun x' h => ⟨x', by rw [hk]; exact h, rfl⟩⟩

/-- Two `SchedSRN` states over the same `m` agree on a thread's affinity. -/
theorem SchedSRN.aff_eqN {Z Z' : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ σ' : State Unit}
    (H : SchedSRN st Z m κ s σ) (H' : SchedSRN st Z' m κ s' σ') {t : U64} (ht : t ∈ Z.T) (ht' : t ∈ Z'.T) :
    L.mem s' (affA t) = L.mem s (affA t) := by
  have h1 := H.sch.aff t ht
  have h2 := H'.sch.aff t ht'
  rw [h1] at h2
  injection h2 with h2
  exact UScalar.eq_of_val_eq h2.symm

theorem SchedSRN.cpu_eqN {Z Z' : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ σ' : State Unit}
    (H : SchedSRN st Z m κ s σ) (H' : SchedSRN st Z' m κ s' σ') : L.cpu s' = L.cpu s :=
  UScalar.eq_of_val_eq (H'.sch.core.symm.trans H.sch.core)

/-- The sporadic unblock keeps the thread's affinity and SC words and its state word's relation. -/
theorem UnbFrA.restartPre {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ σ' : State Unit}
    (H : SchedSRN st Z m κ s σ) (F : UnbFrA (st := st) Z m s s' σ σ') {t : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (hst : StEqA Z.T (L.mem s) σ) :
    L.mem s' (affA t) = L.cpu s' ∧ StEqA Z.T (L.mem s') σ' ∧ L.mem s' (scA t) = L.mem s (scA t) ∧
      (∀ x, σ.kheap (specPtr t) = some (.tcb x) → σ'.kheap (specPtr t) = some (.tcb x)) := by
  have hr56 : layout.node.REPROGRAM.val = 56 := by unfold layout.node.REPROGRAM; rfl
  obtain ⟨-, -, tK⟩ := H.keepW F.wr (o0 := layout.node.REPROGRAM) (by rw [hr56]; omega) (fun b hb => hb)
  have back : ∀ u ∈ Z.T, ∀ y, σ'.kheap (specPtr u) = some (.tcb y) → σ.kheap (specPtr u) = some (.tcb y) := by
    intro u hu y hy
    obtain ⟨x0, hx0, -⟩ := H.sch.tcb u hu
    rw [F.obj _ _ hx0 (fun _ _ h => by cases h)] at hy
    rw [hx0, hy]
  refine ⟨?_, fun u hu y hy => ?_, tK t ht 3464#u64 (by simp) (by simp),
    fun x hx => F.obj _ _ hx (fun _ _ h => by cases h)⟩
  · rw [F.wr.2.1, show affA t = wa t 3520#u64 from rfl, tK t ht 3520#u64 (by simp) (by simp)]; exact hon
  · rw [stA_eq, tK u hu 3328#u64 (by simp) (by simp), ← stA_eq]; exact hst u hu y (back u hu y hy)

/-- **The SC tail of `sched.restart`** (module docstring). -/
theorem restartTailA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s2 : S} {a1 : A} {σ2 : State Unit} {t : U64}
    (H : SchedSRB st Z m κ s2 σ2 (specPtr t)) (hst : StEqA Z.T (L.mem s2) σ2) (ht : t ∈ Z.T)
    {x : Tcb} (hkx : σ2.kheap (specPtr t) = some (.tcb x)) (hrs : x.tcbState = .restart)
    (hon : L.mem s2 (affA t) = L.cpu s2) (hmb : Fl4MinBudgetAgreeA ar a1)
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    (hnqs : ∀ d p, specPtr t ∉ σ2.readyQueues d p) (hnrel : specPtr t ∉ σ2.releaseQueue)
    (active : ∀ sc y n, L.mem s2 (scA t) = sc → sc ≠ 0#u64 →
      σ2.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true)
    (hcpu : L.mem s2 (scA t) ≠ 0#u64 → L.mem s2 (scCoreA (L.mem s2 (scA t))) = L.cpu s2) :
    restartTailProgA st ar s2 a1 t ⦃ out => out.2 = a1 ∧ ∃ σ3 Q' R',
      restartTailSpecA (specPtr t) x.tcbSchedContext σ2 = ({((), σ3)}, False) ∧
      SchedSRA st { Z with Q := Q', R := R' } m κ out.1 σ3 ∧ StEqA Z.T (L.mem out.1) σ3 ∧
      RTPostA (st := st) Z m t s2 out.1 σ2 σ3 ⦄ := by
  obtain ⟨x0, hx0, hxs⟩ := H.sch.tcb t ht
  have e0 : x0 = x := by
    rw [hkx] at hx0
    exact (KernelObject.tcb.inj (Option.some.inj hx0)).symm
  rw [e0] at hxs
  unfold restartTailProgA
  -- the sporadic unblock
  refine WP.spec_bind (unblock_sporadic_SRB H ht false (fun h => absurd h hnrel)) ?_
  rintro s3 ⟨σ3, h3, H3, F, G⟩
  obtain ⟨hon3, hst3, hqw, hk3f⟩ := UnbFrA.restartPre H.toSchedSRN F ht hon hst
  have hkx3 := hk3f x hkx
  have hnqs3 : ∀ d p, specPtr t ∉ σ3.readyQueues d p := by rw [F.rq]; exact hnqs
  have hnrel3 : specPtr t ∉ σ3.releaseQueue := by rw [F.rel]; exact hnrel
  have hpU : ∀ p, optScA m (L.mem s2 (scA t)) = some p → ∃ y n, σ2.kheap p = some (.schedContext y n) := by
    intro p hp
    by_cases h0 : L.mem s2 (scA t) = 0#u64
    · rw [optScA, if_pos h0] at hp
      cases hp
    · rw [optScA, if_neg h0] at hp
      obtain ⟨y, n, hk, -⟩ := H.scr.sc _ (H.rest.scMem t ht h0)
      exact ⟨y, n, by rw [← Option.some.inj hp]; exact hk⟩
  have hmem3 : σ3.machineState.underlyingMemory = σ2.machineState.underlyingMemory :=
    (Endp.condUnblockReplyListsA false hpU (by rw [h3]; exact Set.mem_singleton _)).mem
  have RT1 : RTPostA (st := st) Z m t s2 s3 σ2 σ3 :=
    ⟨F.mfr H.toSchedSRN, hmem3, fun q y n h => by
      obtain ⟨y', h', e⟩ := G q y n h
      exact ⟨y', h', by rw [e], by rw [e]⟩,
      fun x' h => ⟨x', F.obj _ _ h (fun _ _ e => by cases e), rfl⟩⟩
  have hq0 : (L.mem s3 (inqA t) &&& sched.Q_QUEUED) = 0#u64 := H3.toSchedSRN.qBit0 ht hon3 hnqs3
  have hr0 : (L.mem s3 (inqA t) &&& sched.Q_RELEASE) = 0#u64 := (H3.toSchedSRN.relOn ht hon3).2 hnrel3
  have hxs3 : x.tcbSchedContext = optScA m (L.mem s3 (scA t)) := by rw [hqw]; exact hxs
  have hact3 : ∀ y n, σ3.kheap (scNameA m (L.mem s3 (scA t))) = some (.schedContext y n) →
      L.mem s3 (scA t) ≠ 0#u64 → scActive y = true := by
    intro y n hy h0
    rw [hqw] at hy h0
    obtain ⟨y2, n2, hy2, -⟩ := H.scr.sc _ (H.rest.scMem t ht h0)
    obtain ⟨y3, hy3, ey⟩ := G _ y2 n2 hy2
    have hyy : KernelObject.schedContext y3 n2 = .schedContext y n := Option.some.inj (hy3.symm.trans hy)
    injection hyy with e1 _
    have e3 : scActive y3 = scActive y2 := by rw [ey]
    rw [← e1, e3]
    exact active _ y2 n2 rfl h0 hy2
  have hpost : L.mem s3 (scA t) ≠ 0#u64 → sched.postpone st s3 (L.mem s3 (scA t)) ⦃ s' => ∃ σ',
      postpone (scNameA m (L.mem s3 (scA t))) σ3 = ({((), σ')}, False) ∧
        (∃ R', SchedSRA st { Z with R := R' } m κ s' σ' ∧ StEqA Z.T (L.mem s') σ' ∧
          RTPostA (st := st) Z m t s3 s' σ3 σ' ∧ specPtr t ∈ σ'.releaseQueue) ⦄ := by
    intro h0
    have hc : L.mem s3 (scA t) ∈ Z.C := H3.rest.scMem t ht h0
    obtain ⟨y, n, hky, hym⟩ := H3.scr.sc _ hc
    have hxs3' : x.tcbSchedContext = some (scNameA m (L.mem s3 (scA t))) := by
      rw [hxs3, optScA, if_neg h0]
      rfl
    have htw : L.mem s3 (scTcbA (L.mem s3 (scA t))) = t := by
      obtain ⟨y', n', hy', hb'⟩ := H3.inv.back _ x _ hkx3 hxs3'
      rw [hky] at hy'
      cases hy'
      have e := hym.tcb
      rw [hb', ← scTcbA_eqSc] at e
      by_cases hw0 : L.mem s3 (scTcbA (L.mem s3 (scA t))) = 0#u64
      · rw [hw0, optRefS_zero] at e
        cases e
      · rw [optRefS_ne hw0] at e
        exact specPtr_inj (Option.some.inj e).symm
    have hta : (L.rmax s3 (L.mem s3 (scA t))).val ≠ 0 := by
      have hya := hact3 y n hky h0
      rw [hym.max]
      simp [scActive, activeSc] at hya
      omega
    have hcpu3 : L.mem s3 (scCoreA (L.mem s3 (scA t))) = L.cpu s3 := by
      have h02 : L.mem s2 (scA t) ≠ 0#u64 := by rw [← hqw]; exact h0
      have c3 := H3.scCore _ hc
      have c2 := H.scCore _ (H.rest.scMem t ht h02)
      exact c3.trans ((congrArg κ hqw).trans (c2.symm.trans ((hcpu h02).trans F.wr.2.1.symm)))
    have hrun3 : ∀ x', σ3.kheap (specPtr t) = some (.tcb x') → runnable x'.tcbState = true := by
      intro x' h
      rw [hkx3] at h
      cases h
      rw [hrs]
      rfl
    refine WP.spec_mono (postponeTime_refinesA (st := st) H3 hc ht hon3 htw rfl h0 hcpu3 hq0 hr0 hta hnqs3 hrun3) ?_
    rintro s' ⟨σ', R', e, hk, ha, hct, hq, hr, hsub, hs, w, HS, hms, hcons, hidl⟩
    refine ⟨σ', e, R', HS, ?_, ?_, hr⟩
    · intro u hu y hy
      rw [hs u hu]
      exact hst3 u hu y (by rw [← hk]; exact hy)
    · refine RTPostA.of_sw hk (w.mono fun b hb => hb.elim (fun hz => ?_) (fun e => ?_)) (by rw [hms])
      · exact H3.toSchedSRN.qfoot_swr (fun v hv => (List.mem_cons.1 hv).elim (· ▸ ht)
          (fun e => (H3.relAct v e).1)) H3.sch.cpuCs ht hz
      · rw [e]
        exact H3.toSchedSRN.repr_swr
  have hresume := restartScResume_fromTargetA (ar := ar) (a := a1) H3.toSchedSRN hst3 ht hon3 hq0 hmb
    (fun s' σ' => ∃ R', SchedSRA st { Z with R := R' } m κ s' σ' ∧ StEqA Z.T (L.mem s') σ' ∧
      RTPostA (st := st) Z m t s3 s' σ3 σ' ∧ specPtr t ∈ σ'.releaseQueue) hpost
  rw [← hqw]
  refine WP.spec_bind hresume ?_
  rintro ⟨s4, a2⟩ ⟨ha2, σ4, hres4, hcase⟩
  have ha2' : a2 = a1 := ha2
  obtain ⟨R4, H4, hst4, RT2⟩ : ∃ R4, SchedSRA st { Z with R := R4 } m κ s4 σ4 ∧ StEqA Z.T (L.mem s4) σ4 ∧
      RTPostA (st := st) Z m t s3 s4 σ3 σ4 := by
    rcases hcase with ⟨e1, e2, hcond⟩ | ⟨R', HS, hstS, RT, -⟩
    · have e1' : s4 = s3 := e1
      rw [e1', e2]
      have hrel : RelIfBoundSc σ3 (specPtr t) := by
        intro x' scp y' n' h1 h2 h3' h4 h5
        rw [hkx3] at h1
        obtain rfl := KernelObject.tcb.inj (Option.some.inj h1)
        have h0 : L.mem s3 (scA t) ≠ 0#u64 := by
          intro h0
          rw [hxs3, h0, optScA, if_pos rfl] at h2
          cases h2
        have h2' : x.tcbSchedContext = some (scNameA m (L.mem s3 (scA t))) := by
          rw [hxs3, optScA, if_neg h0]
          rfl
        have hscp : scp = scNameA m (L.mem s3 (scA t)) := Option.some.inj (h2.symm.trans h2')
        subst hscp
        have hc : L.mem s3 (scA t) ∈ Z.C := H3.rest.scMem t ht h0
        obtain ⟨y, n, hky, hym⟩ := H3.scr.sc _ hc
        have hyy : y = y' := (KernelObject.schedContext.inj (Option.some.inj (hky.symm.trans h3'))).1
        subst hyy
        have hSE := schedulable_eqA H3.toSchedSRN ht (H3.toSchedSRN.relOn ht hon3) hst3
        have hsch : Fl4SpecA64.schedulable (specPtr t) σ3 = true := by
          rw [← hSE]
          apply decide_eq_true
          refine ⟨(runnable_iffA (hst3 t ht x hkx3)).2 (by rw [hrs]; rfl), h0, ?_,
            (H3.toSchedSRN.relOn ht hon3).2 hnrel3⟩
          rw [gt_iff_valSc, hym.max]
          change 0 < y.scRefillMax
          simpa only [scActive, activeSc, decide_eq_true_eq] using h4
        have hb := hcond h0 y n hky hsch
        exact ⟨hb.1, ScInvA.suff H3.inv hky h4 (H3.inv.tcbScNotIdle _ x _ hkx3 h2' hidle)⟩
      exact ⟨Z.R, H3.toA hrel, hst3, RTPostA.refl Z m t s3 σ3⟩
    · exact ⟨R', HS, hstS, RT⟩
  have hon4 : L.mem s4 (affA t) = L.cpu s4 := by
    rw [SchedSRN.aff_eqN H3.toSchedSRN H4.toSchedSRN ht ht, hon3]
    exact (SchedSRN.cpu_eqN H3.toSchedSRN H4.toSchedSRN).symm
  have hSE4 := schedulable_eqA H4.toSchedSRN ht (H4.toSchedSRN.relOn ht hon4) hst4
  have fin : ∀ (s5 : S) (σ5 : State Unit) (Q' : U64 → U64 → List U64),
      testPossibleSwitchTo (Z := Unit) (specPtr t) σ4 = ({((), σ5)}, False) → σ5.kheap = σ4.kheap →
      WritesIn st s4 s5 (SWrA (st := st) Z s4) →
      σ5.machineState.underlyingMemory = σ4.machineState.underlyingMemory →
      SchedSRA st { Z with Q := Q', R := R4 } m κ s5 σ5 →
      ((s5, a2).2 = a1 ∧ ∃ σ3 Q' R',
        restartTailSpecA (specPtr t) x.tcbSchedContext σ2 = ({((), σ3)}, False) ∧
        SchedSRA st { Z with Q := Q', R := R' } m κ (s5, a2).1 σ3 ∧ StEqA Z.T (L.mem (s5, a2).1) σ3 ∧
        RTPostA (st := st) Z m t s2 (s5, a2).1 σ2 σ3) := by
    intro s5 σ5 Q' hSw hk5 hw5 hmem5 H5
    have RT3 : RTPostA (st := st) Z m t s4 s5 σ4 σ5 := RTPostA.of_sw hk5 hw5 hmem5
    have hst5 : StEqA Z.T (L.mem s5) σ5 := fun u hu y hy => by
      have e : L.mem s5 (wa u 3328#u64) = L.mem s4 (wa u 3328#u64) :=
        hw5.mem_eq (field_aligned (H4.core.tcbs u hu) (by simp) (by simp))
          (fun hb => yieldTcbNotMWrA H4.toSchedSRN hu (Or.inl rfl) (Or.inr hb))
      rw [stA_eq, e, ← stA_eq]
      exact hst4 u hu y (by rw [← hk5]; exact hy)
    refine ⟨ha2', σ5, Q', R4, ?_, H5, hst5, (RT1.trans RT2 rfl rfl).trans RT3 rfl rfl⟩
    have hU : ifSporadicCurScTestRefillUnblockCheck (Z := Unit) x.tcbSchedContext σ2 = ({((), σ3)}, False) := by
      rw [hxs]
      exact h3
    have hres4' := hres4
    rw [nd_bind_oneSc (show getTcbObjRef Tcb.tcbSchedContext (specPtr t) σ3 = ({(x.tcbSchedContext, σ3)}, False)
      from threadGet_eqSc _ hkx3)] at hres4'
    unfold restartTailSpecA
    rw [nd_bind_oneSc hU, nd_bind_oneSc hres4']
    exact hSw
  refine let_pairSc s4 a2 (fun s4 a2 => do
      let b ← sched.is_schedulable st s4 t
      if b then
        let s5 ← sched.possible_switch_to st s4 t
        ok (s5, a2)
      else ok (s4, a2)) _ ?_
  beta_reduce
  rw [is_schedulable_eqA, bind_ok, hSE4]
  by_cases hs : Fl4SpecA64.schedulable (specPtr t) σ4 = true
  · rw [if_pos hs]
    refine WP.spec_bind (possible_switch_to_refinesA H4 t ht hon4 (schedulable_partsA hs).1 hst4) ?_
    rintro s5 ⟨σ5, Q', hspec, hk5, hw5, H5⟩
    rw [WP.spec_ok]
    refine fin s5 σ5 Q' ?_ hk5 hw5 ?_ H5
    · unfold testPossibleSwitchTo
      rw [nd_gets_bindSc]
      unfold Fl4Spec.NonDet.when
      rw [if_pos hs]
      exact hspec
    · exact Endp.switchKeepsUserMemory (specPtr t) σ4 σ5 () (by rw [hspec]; exact Set.mem_singleton _)
  · rw [if_neg hs, WP.spec_ok]
    refine fin s4 σ4 Z.Q ?_ rfl (WritesIn.refl _ _) rfl H4
    unfold testPossibleSwitchTo
    rw [nd_gets_bindSc]
    unfold Fl4Spec.NonDet.when
    rw [if_neg hs]
    rfl

end
end
end Fl4ProofsA64.P3.Sched
