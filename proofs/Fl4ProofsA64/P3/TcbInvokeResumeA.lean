/-
P3 (AArch64): the shared FL4 SC resume tail of Resume and SetSchedParams.
[P] Fl4MinBudgetAgreeA is the shared row-12 timer observation.
[J] The selected thread's schedulable flag and the result of postponing
are related in the post-cancellation state, using the scheduler relation.
-/
import Fl4ProofsA64.P3.TcbInvokeDispatchA
import Fl4ProofsA64.P3.IpcScReplyTransferA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64 Sched

noncomputable section

/-- The matching MCS operation asserts a bound thread. The null-SC
branch is handled by the caller's optional SC read. -/
theorem tcbResumeSc_unboundA {σ : State Unit} {p : ObjRef}
    {sc : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext sc n)) (h0 : sc.scTcb = none) :
    fl4SchedContextResume (Z := Unit) p σ = (∅, True) := by
  unfold fl4SchedContextResume fl4GetScRefillSufficient
  rw [nd_bind_oneSc (getSchedContext_eqA hk), h0]
  simp [NonDet.assertOpt, NonDet.fail, nd_bind_applySc]

private theorem tcbResumeSufficientReadA {σ : State Unit} {p : ObjRef} {sc : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext sc n)) (hne : sc.scRefills ≠ []) :
    (NonDet.getsThe fun s : State Unit => (do
      let head ← readRefillHead p
      Lookup.oreturn (fl4RefillSufficient 0 head)) s) σ =
      ({(fl4RefillSufficient 0 (refillHd sc), σ)}, False) := by
  have hRead : (readRefillHead p >>= fun head => Lookup.oreturn (fl4RefillSufficient 0 head)) σ =
      some (fl4RefillSufficient 0 (refillHd sc)) := by
    show Option.bind (readRefillHead p σ) (fun head => some (fl4RefillSufficient 0 head)) = _
    rw [readRefillHead_eqA hk hne]
    rfl
  change NonDet.assertOpt ((readRefillHead p >>= fun head => Lookup.oreturn (fl4RefillSufficient 0 head)) σ) σ = _
  rw [hRead]
  rfl

/-- Bound SC resume uses the MCS active and ready-queue checks before postpone. -/
theorem tcbResumeSc_boundA {σ : State Unit} {p t : ObjRef}
    {sc : SchedContext} {n : Nat} {x : Tcb}
    (hk : σ.kheap p = some (.schedContext sc n)) (hbound : sc.scTcb = some t)
    (hkt : σ.kheap t = some (.tcb x)) (hne : scActive sc = true → sc.scRefills ≠ [])
    (hact : schedulable t σ = true → scActive sc = true)
    (hnq : t ∉ σ.readyQueues x.tcbDomain x.tcbPriority) :
    fl4SchedContextResume (Z := Unit) p σ =
      if schedulable t σ = true ∧ (refillReady σ.curTime (refillHd sc) &&
        fl4RefillSufficient 0 (refillHd sc)) = false
      then postpone p σ else ({((), σ)}, False) := by
  unfold fl4SchedContextResume fl4GetScRefillSufficient
  rw [nd_bind_oneSc (getSchedContext_eqA hk), hbound,
    nd_bind_oneSc (show NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False) from rfl), nd_gets_bindSc]
  by_cases hs : schedulable t σ = true
  · have hr := (schedulable_partsA hs).1 x hkt
    have ha := hact hs
    simp only [NonDet.when, hs, ↓reduceIte, true_and]
    rw [nd_bind_oneSc (threadGet_eqSc _ hkt), nd_bind_oneSc (getScRefillReady_eqA hk (hne ha)),
      nd_bind_oneSc (tcbResumeSufficientReadA hk (hne ha))]
    by_cases hb : (refillReady σ.curTime (refillHd sc) && fl4RefillSufficient 0 (refillHd sc)) = false
    · have hn : ¬(refillReady σ.curTime (refillHd sc) = true ∧ fl4RefillSufficient 0 (refillHd sc) = true) := by
        simp only [← Bool.and_eq_true]; rw [hb]; decide
      rw [if_pos ⟨hr, ha, hn⟩, if_pos hb]
      unfold getTcbQueue
      rw [nd_bind_oneSc (threadGet_eqSc _ hkt), nd_bind_oneSc (threadGet_eqSc _ hkt),
        nd_bind_oneSc (nd_gets_bindSc _ _ σ),
        nd_bind_oneSc (assert_trueSc hnq σ)]
    · have hBoth : refillReady σ.curTime (refillHd sc) = true ∧ fl4RefillSufficient 0 (refillHd sc) = true := by
        rw [← Bool.and_eq_true]; exact Bool.eq_true_of_not_eq_false hb
      rw [if_neg (fun h => h.2.2 hBoth), if_neg hb]
      rfl
  · simp only [NonDet.when, hs, ↓reduceIte, false_and]
    rfl

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

theorem tcbScResume_nullA (s : S) (a : A) : schedcontext.resume st ar s a 0#u64 = ok (s, a) := by
  unfold schedcontext.resume
  rw [eq_of_spec_fd (obj.Sc.is_null.spec _), bind_ok]
  rfl

theorem tcbScResume_unboundA (s : S) (a : A) (q : U64) (hq : q ≠ 0#u64)
    (ht : obj.Sc.tcb st q s = ok 0#u64) :
    schedcontext.resume st ar s a q = ok (s, a) := by
  unfold schedcontext.resume
  simp only [eq_of_spec_fd (obj.Sc.is_null.spec _), hq, decide_false, Bool.false_eq_true,
    ite_false, bind_ok, ht, eq_of_spec_fd (obj.Tcb.is_null.spec _)]
  rfl

/-- The live SC tail reads readiness first and consults the FL4 minimum
only when the head is ready. Both late and insufficient heads postpone. -/
theorem tcbScResume_fl4A {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {q t : U64} (hq : q ≠ 0#u64) (ht : t ≠ 0#u64)
    (hc : q ∈ Z.C) {sc : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m q) = some (.schedContext sc n))
    (hbt : sc.scTcb = some (specPtr t)) (htcb : obj.Sc.tcb st q s = ok t)
    (hsched : sched.is_schedulable st s t = ok (schedulable (specPtr t) σ))
    {x : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb x))
    (hact : schedulable (specPtr t) σ = true → scActive sc = true)
    (hnq : specPtr t ∉ σ.readyQueues x.tcbDomain x.tcbPriority)
    (hm : Fl4MinBudgetAgreeA ar a)
    (R : S → State Unit → Prop) (hR : R s σ)
    (hp : sched.postpone st s q ⦃ s' => ∃ σ', postpone (scNameA m q) σ = ({((), σ')}, False) ∧ R s' σ' ⦄) :
    schedcontext.resume st ar s a q ⦃ r => r.2 = a ∧ ∃ σ',
      fl4SchedContextResume (scNameA m q) σ = ({((), σ')}, False) ∧ R r.1 σ' ⦄ := by
  have hspec := tcbResumeSc_boundA hk hbt hkt (H.inv.ne hk) hact hnq
  unfold schedcontext.resume
  simp only [eq_of_spec_fd (obj.Sc.is_null.spec _), hq, decide_false, Bool.false_eq_true, ite_false,
    bind_ok, htcb, eq_of_spec_fd (obj.Tcb.is_null.spec _), ht, hsched]
  by_cases hs : schedulable (specPtr t) σ = true
  swap
  · rw [if_neg hs, WP.spec_ok]
    exact ⟨rfl, σ, hspec.trans (if_neg (fun h => hs h.1)), hR⟩
  rw [if_pos hs]
  have ha := hact hs
  have hne := H.inv.ne hk ha
  have late (hb : (refillReady σ.curTime (refillHd sc) &&
      fl4RefillSufficient 0 (refillHd sc)) = false) :
      (do let s' ← sched.postpone st s q; ok (s', a)) ⦃ r => r.2 = a ∧ ∃ σ',
        fl4SchedContextResume (scNameA m q) σ = ({((), σ')}, False) ∧ R r.1 σ' ⦄ := by
    refine WP.spec_bind hp fun s' ⟨σ', hσ, hR'⟩ => ?_
    rw [WP.spec_ok]
    exact ⟨rfl, σ', hspec.trans ((if_pos ⟨hs, hb⟩).trans hσ), hR'⟩
  refine WP.spec_bind (ready_refinesA H.scr H.sch.time hc hk ha) ?_
  intro b hb
  rw [getScRefillReady_eqA hk hne] at hb
  have he : refillReady σ.curTime (refillHd sc) = b :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hb))).1
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact late (by rw [he, Bool.false_and])
  · simp only [ite_true]
    refine WP.spec_bind (fl4_sufficient_refinesA a H.scr hc hk ha 0#u64 hm) ?_
    intro enough henough
    cases enough
    · simp only [Bool.false_eq_true, ite_false]
      exact late (by rw [he, Bool.true_and]; exact henough)
    · change fl4RefillSufficient (0 : Data) (refillHd sc) = true at henough
      simp only [ite_true, WP.spec_ok]
      exact ⟨trivial, σ, hspec.trans (if_neg (by rw [he, Bool.true_and, henough]; simp)), hR⟩

/-- A stopped thread can return a donated SC during cancellation. The
raw SC read follows cancellation and the Restart write, then the same
word is carried through the sporadic check and into the FL4 resume tail. -/
theorem tcbRestart_readAfterCancelA {s s1 s2 : S} {a a1 : A} {t : U64}
    (hstop : sched.is_stopped st s t = ok true)
    (hcancel : ipc.cancel_ipc st ar s a t = ok (s1, a1))
    (hstate : sched.set_thread_state st s1 t sched.TS_RESTART = ok s2) :
    sched.restart st ar s a t = (do
      let q := L.mem s2 (scA t)
      let sp ← sporadic.sc_sporadic st s2 q
      let s3 ← if sp then do
          let curr ← sched.cur_sc st s2
          let different ← core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc q curr
          if different then sporadic.unblock_check st s2 q else ok s2
        else ok s2
      let (s4, a2) ← schedcontext.resume st ar s3 a1 q
      let canSwitch ← sched.is_schedulable st s4 t
      if canSwitch then
        let s5 ← sched.possible_switch_to st s4 t
        ok (s5, a2)
      else ok (s4, a2)) := by
  unfold sched.restart
  simp only [hstop, bind_ok, ite_true, hcancel, uncurry_apply_pair, hstate,
    eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s2 t)]

end
end
end Fl4ProofsA64.P3
