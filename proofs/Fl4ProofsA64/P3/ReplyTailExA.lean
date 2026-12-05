/-
P3 (AArch64): the live Reply's SC tail from the woken receiver's relation.

After `doReplyTransfer` sets the receiver `t` Running, l4v's `released_ipc_queues` holds at
every TCB but `t` (`SchedSRB … (specPtr t)`, `ReplyRunExA`). **`replyTailExA`** runs FL4's
SC tail (`replyTailProgramA`) from there and restores `SchedSRA` in each branch:

* unbound SC: the tail skips; `t` has no SC, so `RelIfBoundSc` at `t` is vacuous;
* eligible refill: `releasedSc` from the ready test and `ScInvA.suff` (an active non-idle
  SC's head is sufficient), then `possible_switch_to_refinesA`;
* late refill, postpone: `postpone_refinesA` puts `t` in the release queue (`SchedSRA` after);
* late refill, timeout: the caller's `timeout` continuation starts from `SchedSRB … t` (the
  FL4 timeout send blocks `t` with a timeout fault, outside `inClassR`).

No named premise. Hypotheses: `hidle` (`t` is no core's idle thread), `active` (a bound SC is
active), `hv` / `hf` (the actual timeout-handler test and original fault tag), `hcls` (`t`
runnable, or outside `inClassR` when the tail skips), `hnqs` / `hnrel` (`t` in no spec
queue), `hon` / `hcpu` (`t` and its SC on the current core, the [S] scope of
`postpone_refinesA`).
-/
import Fl4ProofsA64.P3.IpcScReplyTransferA
import Fl4ProofsA64.P3.ScResumeA
import Fl4ProofsA64.P3.ReplyRunExA
import Fl4ProofsA64.P3.ScWakeDonA
import Fl4ProofsA64.P3.ReplyRemoveBorA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Sched Notif Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem replyRunnableExA {s : S} {σ : State Unit} {T : Set U64} {t : U64} {x : Tcb}
    (H : StEqA T (L.mem s) σ) (ht : t ∈ T) (hk : σ.kheap (specPtr t) = some (.tcb x)) :
    sched.is_runnable st s t = ok (runnable x.tcbState) := by
  have hc := H t ht x hk
  have hr := runnable_iffA hc
  have hread := eq_of_spec_fd (P1.obj.Tcb.state.spec (st := st) s t)
  unfold sched.is_runnable
  rw [hread, bind_ok]
  by_cases h : runnable x.tcbState = true
  · obtain h0 | h1 | h2 := hr.2 h
    · simp [h, h0]
    · simp [h, h1]
    · simp [h, h2]
  · have h0 : L.mem s (stA t) ≠ sched.TS_RUNNING := fun e => h (hr.1 (Or.inl e))
    have h1 : L.mem s (stA t) ≠ sched.TS_RESTART := fun e => h (hr.1 (Or.inr (Or.inl e)))
    have h2 : L.mem s (stA t) ≠ sched.TS_RUNNING_VM := fun e => h (hr.1 (Or.inr (Or.inr e)))
    rw [if_neg h0, if_neg h1, decide_eq_false h2, Bool.eq_false_of_not_eq_true h]

/-- `fl4ReplyBudgetTestA` from `SchedSRN` (it reads no `rd`). -/
private theorem fl4ReplyBudgetTestExA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} (H : SchedSRN st Z m κ s σ)
    {sc : U64} (hc : sc ∈ Z.C) {x : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (ha : scActive x = true)
    (hm : Fl4MinBudgetAgreeA ar a) :
    (do
      let ready ← sporadic.ready st s sc
      if ready then sporadic.sufficient st ar s a sc 0#u64 else ok false) ⦃ b =>
        b = (refillReady σ.curTime (refillHd x) && fl4RefillSufficient 0 (refillHd x)) ⦄ := by
  refine WP.spec_bind (ready_refinesA H.scr H.sch.time hc hk ha) ?_
  intro b hb
  rw [getScRefillReady_eqA hk (H.inv.ne hk ha)] at hb
  have he := (nd_one_injA hb).1
  cases b
  · have hready : refillReady σ.curTime (refillHd x) = false := he
    simp only [Bool.false_eq_true, ↓reduceIte, hready, Bool.false_and, WP.spec_ok]
  · have hready : refillReady σ.curTime (refillHd x) = true := he
    simp only [↓reduceIte, hready, Bool.true_and]
    exact WP.spec_mono (fl4_sufficient_refinesA a H.scr hc hk ha 0#u64 hm) fun _ h => h.symm

/-- **`replyTailExA` telling the non-timeout continuations that the timeout branch is not taken**
(`¬ ReplyTmoCondA`). -/
theorem replyTailExTA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} {t ft : U64} (H : SchedSRB st Z m κ s σ (specPtr t))
    (hst : StEqA Z.T (L.mem s) σ) (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (hmb : Fl4MinBudgetAgreeA ar a)
    (fault : Option Fault) {x : Tcb} (hkx : σ.kheap (specPtr t) = some (.tcb x))
    (hcls : runnable x.tcbState = true ∨ ¬ inClassRSc x.tcbState x.tcbFault)
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    (active : ∀ sc y n, L.mem s (scA t) = sc → sc ≠ 0#u64 →
      σ.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true)
    (hv : faults.valid_timeout_handler st s t = ok (isEpCap x.tcbTimeoutHandler))
    (hf : (ft != fl4_abi.consts.fault.Timeout) = !fault.elim false isTimeoutFault)
    (hcpu : L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.cpu s)
    (hnqs : ∀ d p, specPtr t ∉ σ.readyQueues d p) (hnrel : specPtr t ∉ σ.releaseQueue)
    {R : S → A → State Unit → Prop}
    (same : ¬ ReplyTmoCondA σ (specPtr t) fault → SchedSRA st Z m κ s σ → R s a σ)
    (afterSwitch : ¬ ReplyTmoCondA σ (specPtr t) fault → ∀ s' σ' Q', SchedSRA st { Z with Q := Q' } m κ s' σ' →
      σ'.kheap = σ.kheap → WritesIn st s s' (SWrA (st := st) Z s) → R s' a σ')
    (afterPostpone : ¬ ReplyTmoCondA σ (specPtr t) fault → ∀ s' σ' R', SchedSRA st { Z with R := R' } m κ s' σ' →
      σ'.kheap = σ.kheap → specPtr t ∈ σ'.releaseQueue →
      WritesIn st s s' (fun b => L.QFootN s (t :: Z.R (L.cpu s)) (L.cpu s) RelOffs t b ∨
        b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) → R s' a σ')
    (timeout : ∀ sc y n (badge : U64), L.mem s (scA t) = sc → sc ≠ 0#u64 →
      σ.kheap (scNameA m sc) = some (.schedContext y n) → badge.bv = y.scBadge →
      isEpCap x.tcbTimeoutHandler = true → fault.elim false isTimeoutFault = false →
      runnable x.tcbState = true → faults.handle_timeout st ar s a t (.Timeout badge) ⦃ r =>
        ∃ σ', ((), σ') ∈ (fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout badge.bv) σ).1 ∧
          R r.1 r.2 σ' ⦄) :
    replyTailProgramA st ar s a t ft ⦃ out =>
      ∃ σ', ((), σ') ∈ (replyTailSpecA (specPtr t) fault σ).1 ∧ R out.1 out.2 σ' ⦄ := by
  obtain ⟨x0, hx, hxs⟩ := H.sch.tcb t ht
  have e0 : x0 = x := by
    rw [hkx] at hx
    exact (KernelObject.tcb.inj (Option.some.inj hx)).symm
  rw [e0] at hxs
  let sc := L.mem s (scA t)
  have hread : obj.Tcb.sc st t s = ok sc := eq_of_spec_fd (obj.Tcb.sc.spec (st := st) s t)
  unfold replyTailProgramA
  rw [hread, bind_ok]
  refine WP.spec_bind (P1.obj.Sc.is_null.spec sc) ?_
  rintro _ rfl
  by_cases h0 : sc = 0#u64
  · simp only [h0, decide_true, ↓reduceIte, WP.spec_ok]
    have hs : x.tcbSchedContext = none := by rw [hxs, ← show sc = L.mem s (scA t) from rfl, h0]; rfl
    refine ⟨σ, by rw [replyTailSpec_skipA hkx (Or.inl hs)]; rfl, same (fun ⟨x', p, y', k', hx', hp, _⟩ => by
      rw [hkx] at hx'; cases hx'; rw [hs] at hp; cases hp) (H.toA ?_)⟩
    intro x' scp y n h1 h2
    rw [hkx] at h1
    cases h1
    rw [hs] at h2
    cases h2
  simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
  rw [replyRunnableExA hst ht hkx, bind_ok]
  cases hrun' : runnable x.tcbState
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have hnc : ¬ inClassRSc x.tcbState x.tcbFault := hcls.resolve_left (by rw [hrun']; decide)
    exact ⟨σ, by rw [replyTailSpec_skipA hkx (Or.inr hrun')]; rfl, same (fun ⟨x', p, y', k', hx', _, hr, _⟩ => by
      rw [hkx] at hx'; cases hx'; rw [hrun'] at hr; cases hr) (H.toA_ncA hkx hnc)⟩
  have hrun : runnable x.tcbState = true := hrun'
  simp only [↓reduceIte]
  have hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 := H.toSchedSRN.qBit0 ht hon hnqs
  have hr0 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 := (H.relOn ht hon).2 hnrel
  have hc : sc ∈ Z.C := H.rest.scMem t ht h0
  obtain ⟨y, n, hy, hyR⟩ := H.scr.sc sc hc
  have hxs' : x.tcbSchedContext = some (scNameA m sc) := by
    change x.tcbSchedContext = some (scNameA m (L.mem s (scA t)))
    rw [hxs, optScA, if_neg h0]
    rfl
  have hya := active sc y n rfl h0 hy
  have htw : L.mem s (scTcbA sc) = t := by
    obtain ⟨y', n', hy', hb'⟩ := H.inv.back _ x _ hkx hxs'
    rw [hy] at hy'
    cases hy'
    have e := hyR.tcb
    rw [hb', ← scTcbA_eqSc] at e
    by_cases hw0 : L.mem s (scTcbA sc) = 0#u64
    · rw [hw0, optRefS_zero] at e
      cases e
    · rw [optRefS_ne hw0] at e
      exact specPtr_inj (Option.some.inj e).symm
  have hspec := replyTailSpec_runA hkx hxs' hrun hy fault
  refine WP.spec_bind (fl4ReplyBudgetTestExA H.toSchedSRN hc hy hya hmb) ?_
  intro eligible he
  cases eligible
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have nh : ¬(refillReady σ.curTime (refillHd y) = true ∧ fl4RefillSufficient 0 (refillHd y) = true) := by
      intro h
      apply Bool.false_ne_true
      rw [h.1, h.2] at he
      exact he
    have hb : obj.Sc.badge st sc s = ok (L.mem s (scWA sc 48#u64)) := by
      unfold obj.Sc.badge scWA layout.sc.BADGE
      simp only [lift, bind_ok, L.read_eq]
    have hta : (L.rmax s sc).val ≠ 0 := by
      rw [hyR.max]; simp [scActive, activeSc] at hya; omega
    have late := replyLate_refinesA (st := st) (ar := ar) (s := s) (a := a) (t := t) (sc := sc) (ft := ft)
      (q := scNameA m sc) (y := y) (fault := fault) (R := R) hkx hv hf hb (by rw [hyR.badge])
      (fun h1 h2 => timeout sc y n _ rfl h0 hy (by rw [hyR.badge]) h1 h2 hrun)
      (fun hnc => by
        refine WP.spec_mono (postpone_refinesA (st := st) H hc ht hon htw rfl h0 (hcpu h0) hq0 hr0 hta hnqs
          (fun x' hx' => by rw [hkx] at hx'; cases hx'; exact hrun)) ?_
        rintro s' ⟨σ', R', e, hk, -, -, -, hrel, -, -, w, HS⟩
        exact ⟨σ', by rw [e]; rfl, afterPostpone (fun ⟨x', p, y', k', hx', _, _, _, _, he, hf⟩ => by
          rw [hkx] at hx'; cases hx'; exact hnc ⟨he, hf⟩) s' σ' R' HS hk hrel w⟩)
    refine WP.spec_mono late ?_
    rintro out ⟨σ', hm, hR⟩
    exact ⟨σ', by rw [hspec, if_neg nh]; exact hm, hR⟩
  · simp only [↓reduceIte]
    have hh : refillReady σ.curTime (refillHd y) = true ∧ fl4RefillSufficient 0 (refillHd y) = true :=
      by simpa only [Bool.and_eq_true] using he.symm
    have HA : SchedSRA st Z m κ s σ := H.toA (by
      intro x' scp y' n' h1 h2 h3 _ _
      rw [hkx] at h1
      cases h1
      rw [hxs'] at h2
      cases h2
      rw [hy] at h3
      cases h3
      exact ⟨hh.1, ScInvA.suff H.inv hy hya (H.inv.tcbScNotIdle _ x _ hkx hxs' hidle)⟩)
    refine WP.spec_bind (possible_switch_to_refinesA HA t ht hon (fun x' hx' => by
      rw [hkx] at hx'; cases hx'; exact hrun) hst) ?_
    rintro s' ⟨σ', Q', hs, hk, hw, H'⟩
    refine (WP.spec_ok _).2 ⟨σ', ?_, afterSwitch (fun ⟨x', p, y', k', hx', hp, _, hy', hn, _⟩ => by
      rw [hkx] at hx'; cases hx'; rw [hxs'] at hp; cases hp; rw [hy] at hy'; cases hy'; exact hn hh)
      s' σ' Q' H' hk hw⟩
    rw [hspec, if_pos hh, hs]
    rfl


/-- **The SC tail from the woken receiver's relation** (module docstring). -/
theorem replyTailExA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} {t ft : U64} (H : SchedSRB st Z m κ s σ (specPtr t))
    (hst : StEqA Z.T (L.mem s) σ) (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (hmb : Fl4MinBudgetAgreeA ar a)
    (fault : Option Fault) {x : Tcb} (hkx : σ.kheap (specPtr t) = some (.tcb x))
    (hcls : runnable x.tcbState = true ∨ ¬ inClassRSc x.tcbState x.tcbFault)
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    (active : ∀ sc y n, L.mem s (scA t) = sc → sc ≠ 0#u64 →
      σ.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true)
    (hv : faults.valid_timeout_handler st s t = ok (isEpCap x.tcbTimeoutHandler))
    (hf : (ft != fl4_abi.consts.fault.Timeout) = !fault.elim false isTimeoutFault)
    (hcpu : L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.cpu s)
    (hnqs : ∀ d p, specPtr t ∉ σ.readyQueues d p) (hnrel : specPtr t ∉ σ.releaseQueue)
    {R : S → A → State Unit → Prop}
    (same : SchedSRA st Z m κ s σ → R s a σ)
    (afterSwitch : ∀ s' σ' Q', SchedSRA st { Z with Q := Q' } m κ s' σ' →
      σ'.kheap = σ.kheap → WritesIn st s s' (SWrA (st := st) Z s) → R s' a σ')
    (afterPostpone : ∀ s' σ' R', SchedSRA st { Z with R := R' } m κ s' σ' →
      σ'.kheap = σ.kheap → specPtr t ∈ σ'.releaseQueue →
      WritesIn st s s' (fun b => L.QFootN s (t :: Z.R (L.cpu s)) (L.cpu s) RelOffs t b ∨
        b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) → R s' a σ')
    (timeout : ∀ sc y n (badge : U64), L.mem s (scA t) = sc → sc ≠ 0#u64 →
      σ.kheap (scNameA m sc) = some (.schedContext y n) → badge.bv = y.scBadge →
      isEpCap x.tcbTimeoutHandler = true → fault.elim false isTimeoutFault = false →
      faults.handle_timeout st ar s a t (.Timeout badge) ⦃ r =>
        ∃ σ', ((), σ') ∈ (fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout badge.bv) σ).1 ∧
          R r.1 r.2 σ' ⦄) :
    replyTailProgramA st ar s a t ft ⦃ out =>
      ∃ σ', ((), σ') ∈ (replyTailSpecA (specPtr t) fault σ).1 ∧ R out.1 out.2 σ' ⦄ :=
  replyTailExTA H hst ht hon hmb fault hkx hcls hidle active hv hf hcpu hnqs hnrel (fun _ => same)
    (fun _ => afterSwitch) (fun _ => afterPostpone)
    (fun sc y n b e1 e2 e3 e4 e5 e6 _ => timeout sc y n b e1 e2 e3 e4 e5 e6)

end
end
end Fl4ProofsA64.P3.Endp
