/-
P3 (AArch64): the SC tail of `sched.restart` when the target's bound SC is **inactive**.

`SchedContextBind` may attach an inactive SC to a stopped thread (`schedcontext.rs` bind of a `TS_INACTIVE`
thread), so `restartTailA`'s `active` premise is not an invariant. With an inactive bound SC the thread is not
schedulable after the `Restart` write: the sporadic unblock runs as usual, `schedcontext::resume` tests
`is_schedulable` and does nothing, and `possible_switch_to` is skipped; the spec's `fl4SchedContextResume` and
`testPossibleSwitchTo` test `schedulable` and do nothing either.

* `restartScResume_notSchedA`: `schedcontext.resume` of a non-schedulable target is a no-op on both sides.
* `restartTailInactA`: the tail with an inactive bound SC.
* **`restartTailAnyA`**: `restartTailA` without `active` (case split).

[S] premises as `restartTailA`'s, without `active`. No [J].
-/
import Fl4ProofsA64.P3.TcbRestartTailA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

/-- `schedcontext.resume` of a target that is not schedulable is a no-op on both sides. -/
theorem restartScResume_notSchedA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) {t : U64}
    (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hQ : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (hns : schedulable (specPtr t) σ = false) :
    schedcontext.resume st ar s a (L.mem s (scA t)) = ok (s, a) ∧
      (do
        let p ← getTcbObjRef Tcb.tcbSchedContext (specPtr t)
        NonDet.maybeM fl4SchedContextResume p) σ = ({((), σ)}, False) := by
  obtain ⟨x, hkt, hx⟩ := H.sch.tcb t ht
  have hx' : x.tcbSchedContext = optScA m (L.mem s (scA t)) := hx
  have hRead : getTcbObjRef Tcb.tcbSchedContext (specPtr t) σ = ({(x.tcbSchedContext, σ)}, False) :=
    threadGet_eqSc _ hkt
  by_cases h0 : L.mem s (scA t) = 0#u64
  · have hn : x.tcbSchedContext = none := by rw [hx', h0, optScA, if_pos rfl]
    refine ⟨by rw [h0, tcbScResume_nullA], ?_⟩
    rw [nd_bind_oneSc hRead, hn]
    rfl
  have ht0 : t ≠ 0#u64 := (tcb_ne01Sc (H.core.tcbs t ht)).1
  have hc : L.mem s (scA t) ∈ Z.C := H.rest.scMem t ht h0
  have hxp : x.tcbSchedContext = some (scNameA m (L.mem s (scA t))) := by
    rw [hx', optScA, if_neg h0, scNameA_eq]
  obtain ⟨y, ny, hky, hym⟩ := H.scr.sc _ hc
  obtain ⟨z, nz, hkz, hz⟩ := H.inv.back _ _ _ hkt hxp
  rw [hky] at hkz
  cases hkz
  have hTcbWord : L.mem s (scTcbA (L.mem s (scA t))) = t := by
    have he := hym.tcb
    rw [← scTcbA_eqSc, hz] at he
    by_cases h : L.mem s (scTcbA (L.mem s (scA t))) = 0#u64
    · rw [h, optRefS_zero] at he
      cases he
    · rw [optRefS_ne h] at he
      exact specPtr_inj (Option.some.inj he).symm
  have hScRead : obj.Sc.tcb st (L.mem s (scA t)) s = ok t :=
    (eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s _)).trans (congrArg ok hTcbWord)
  have hnq : specPtr t ∉ σ.readyQueues x.tcbDomain x.tcbPriority := by
    obtain ⟨w, hkw, hd, _, hPriority⟩ := H.rest.prio t ht
    rw [hkt] at hkw
    cases hkw
    have hRp : BitVec.ofNat 8 (L.mem s (prioA t)).val = x.tcbPriority := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, hPriority]
      exact Nat.mod_eq_of_lt x.tcbPriority.isLt
    rw [hd, ← hRp, H.rest.rq _ (H.core.prio t ht), mem_map_specPtrSc, ← hon]
    exact fun h => (H.core.queued t ht).2 h hQ
  have hSched : sched.is_schedulable st s t = ok false := by
    rw [is_schedulable_eqA, schedulable_eqA H ht (H.relOn ht hon) hst, hns]
  refine ⟨?_, ?_⟩
  · unfold schedcontext.resume
    simp only [eq_of_spec_fd (obj.Sc.is_null.spec _), h0, decide_false, Bool.false_eq_true, ite_false,
      bind_ok, hScRead, eq_of_spec_fd (obj.Tcb.is_null.spec _), ht0, hSched]
  · rw [nd_bind_oneSc hRead, hxp]
    show fl4SchedContextResume (scNameA m (L.mem s (scA t))) σ = _
    rw [tcbResumeSc_boundA hky hz hkt (H.inv.ne hky) (fun h => by rw [hns] at h; cases h) hnq,
      if_neg (fun h => by rw [hns] at h; cases h.1)]

/-- **The SC tail of `sched.restart` with an inactive bound SC** (module docstring). -/
theorem restartTailInactA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s2 : S} {a1 : A} {σ2 : State Unit} {t : U64}
    (H : SchedSRB st Z m κ s2 σ2 (specPtr t)) (hst : StEqA Z.T (L.mem s2) σ2) (ht : t ∈ Z.T)
    {x : Tcb} (hkx : σ2.kheap (specPtr t) = some (.tcb x))
    (hon : L.mem s2 (affA t) = L.cpu s2)
    (hnqs : ∀ d p, specPtr t ∉ σ2.readyQueues d p) (hnrel : specPtr t ∉ σ2.releaseQueue)
    (h0 : L.mem s2 (scA t) ≠ 0#u64) {y : SchedContext} {n : Nat}
    (hky : σ2.kheap (scNameA m (L.mem s2 (scA t))) = some (.schedContext y n)) (hia : scActive y = false) :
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
  -- the bound SC is still inactive, so `t` is not schedulable
  have hxp : x.tcbSchedContext = some (scNameA m (L.mem s2 (scA t))) := by
    rw [hxs, optScA, if_neg h0]
    rfl
  have hia3 : ∀ y' n', σ3.kheap (scNameA m (L.mem s2 (scA t))) = some (.schedContext y' n') →
      scActive y' = false := by
    intro y' n' hy'
    obtain ⟨y3, hy3, ey⟩ := G _ y n hky
    have hyy : KernelObject.schedContext y3 n = .schedContext y' n' := Option.some.inj (hy3.symm.trans hy')
    injection hyy with e1 _
    have e3 : scActive y3 = scActive y := by rw [ey]
    rw [← e1, e3]
    exact hia
  have hns : schedulable (specPtr t) σ3 = false := by
    obtain ⟨y3, hy3, -⟩ := G _ y n hky
    have ia3 := hia3 y3 n hy3
    unfold schedulable
    simp [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, tcbOf, scsOf, scsOfKh, scOf, hkx3, hxp, hy3, ia3]
  obtain ⟨hres, hspecR⟩ := restartScResume_notSchedA (ar := ar) (a := a1) H3.toSchedSRN hst3 ht hon3 hq0 hns
  rw [← hqw, hres, bind_ok]
  refine let_pairSc s3 a1 (fun s4 a2 => do
      let b ← sched.is_schedulable st s4 t
      if b then
        let s5 ← sched.possible_switch_to st s4 t
        ok (s5, a2)
      else ok (s4, a2)) _ ?_
  beta_reduce
  rw [is_schedulable_eqA, bind_ok, schedulable_eqA H3.toSchedSRN ht (H3.toSchedSRN.relOn ht hon3) hst3, hns,
    if_neg Bool.false_ne_true, WP.spec_ok]
  have hrel : RelIfBoundSc σ3 (specPtr t) := by
    intro x' scp y' n' h1 h2 h3' h4 _
    rw [hkx3] at h1
    cases h1
    rw [hxp] at h2
    cases h2
    rw [hia3 y' n' h3'] at h4
    cases h4
  refine ⟨rfl, σ3, Z.Q, Z.R, ?_, H3.toA hrel, hst3, RT1⟩
  have hU : ifSporadicCurScTestRefillUnblockCheck (Z := Unit) x.tcbSchedContext σ2 = ({((), σ3)}, False) := by
    rw [hxs]
    exact h3
  rw [nd_bind_oneSc (show getTcbObjRef Tcb.tcbSchedContext (specPtr t) σ3 = ({(x.tcbSchedContext, σ3)}, False)
    from threadGet_eqSc _ hkx3)] at hspecR
  unfold restartTailSpecA
  rw [nd_bind_oneSc hU, nd_bind_oneSc hspecR]
  unfold testPossibleSwitchTo
  rw [nd_gets_bindSc]
  unfold Fl4Spec.NonDet.when
  rw [if_neg (by rw [hns]; exact Bool.false_ne_true)]
  rfl

/-- **`restartTailA` without the `active` premise** (module docstring): an inactive bound SC takes
`restartTailInactA`. -/
theorem restartTailAnyA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s2 : S} {a1 : A} {σ2 : State Unit} {t : U64}
    (H : SchedSRB st Z m κ s2 σ2 (specPtr t)) (hst : StEqA Z.T (L.mem s2) σ2) (ht : t ∈ Z.T)
    {x : Tcb} (hkx : σ2.kheap (specPtr t) = some (.tcb x)) (hrs : x.tcbState = .restart)
    (hon : L.mem s2 (affA t) = L.cpu s2) (hmb : Fl4MinBudgetAgreeA ar a1)
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    (hnqs : ∀ d p, specPtr t ∉ σ2.readyQueues d p) (hnrel : specPtr t ∉ σ2.releaseQueue)
    (hcpu : L.mem s2 (scA t) ≠ 0#u64 → L.mem s2 (scCoreA (L.mem s2 (scA t))) = L.cpu s2) :
    restartTailProgA st ar s2 a1 t ⦃ out => out.2 = a1 ∧ ∃ σ3 Q' R',
      restartTailSpecA (specPtr t) x.tcbSchedContext σ2 = ({((), σ3)}, False) ∧
      SchedSRA st { Z with Q := Q', R := R' } m κ out.1 σ3 ∧ StEqA Z.T (L.mem out.1) σ3 ∧
      RTPostA (st := st) Z m t s2 out.1 σ2 σ3 ⦄ := by
  by_cases hA : ∀ sc y n, L.mem s2 (scA t) = sc → sc ≠ 0#u64 →
      σ2.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true
  · exact restartTailA H hst ht hkx hrs hon hmb hidle hnqs hnrel hA hcpu
  · push Not at hA
    obtain ⟨sc, y, n, e, h0, hky, hia⟩ := hA
    subst e
    exact restartTailInactA H hst ht hkx hon hnqs hnrel h0 hky (by simpa using hia)

end
end
end Fl4ProofsA64.P3.Sched
