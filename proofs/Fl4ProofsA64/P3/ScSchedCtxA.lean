import Fl4ProofsA64.P3.ScBudgetTopA
import Fl4ProofsA64.P3.ScConsA
import Fl4SpecA64.Ext.SchedTail

/-! The no-reprogram context-switch branch. The selected TCB remains
bound to the current SC. The concrete same-value CUR_SC write is
explicit in the postcondition. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

theorem check_domain_time_singleA (s : S) : sched.check_domain_time st s = ok s := by
  have expired : sched.is_cur_domain_expired st s = ok false := by
    unfold sched.is_cur_domain_expired layout.NUM_DOMAINS fl4_abi.config.NUM_DOMAINS
    rfl
  unfold sched.check_domain_time
  rw [expired, bind_ok]
  rfl

private theorem clearSchedulerConsumedA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) :
    sched.set_consumed st s 0#u64 ⦃ s' =>
      SchedSRA st Z m κ s' {σ with consumedTime := 0} ∧
      WritesIn st s s' (MWrA (st := st) Z m σ s) ⦄ := by
  refine WP.spec_mono (sched.set_consumed.spec s 0#u64) ?_
  rintro s' rfl
  obtain ⟨h, w⟩ := (H.toB σ.curThread).clearConsumedA
  have hin := H.node_sks (o := layout.node.CONSUMED) H.sch.cpuCs (by simp [layout.node.CONSUMED])
  refine ⟨⟨h.toSchedSRN, H.rd⟩, w.mono ?_⟩
  rintro b rfl
  exact Or.inr (Or.inl hin)

private theorem commitActiveReadA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ)
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scNameA m (L.cscW s)) = some (.schedContext x n)) :
    sporadic.sc_active st s (L.cscW s) = ok (scActive x) := by
  refine eq_of_spec_fd (WP.spec_mono (sc_active_refinesA H.scr H.cscC hk) ?_)
  intro v e
  rw [getScActive_eqA hk] at e
  exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst e))).1.symm

private theorem commitIdleReadA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) :
    decide (L.cscW s ≠ L.mem s (L.nodeA s layout.node.IDLE_SC)) =
      decide (scNameA m (L.cscW s) ≠ idleScPtr) := by
  have hid : m.idleScOf m.curCore = specPtr (L.mem s (L.nodeA s layout.node.IDLE_SC)) := by
    rw [H.sch.core]
    exact H.sch.idleScOf _ H.sch.cpuCs
  exact idle_testA (sc := L.cscW s) hid (H.sch.scOff _ H.cscC)

private theorem commitConsumedSelfA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ)
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scNameA m (L.cscW s)) = some (.schedContext x n)) :
    obj.Sc.set_consumed st (L.cscW s) s (L.mem s (scWA (L.cscW s) 8#u64)) ⦃
      s' => SchedSRA st Z m κ s' σ ∧ WritesIn st s s' (MWrA (st := st) Z m σ s) ⦄ := by
  let sc := L.cscW s
  obtain ⟨x', n', hk', R⟩ := H.scr.sc sc H.cscC
  rw [hk] at hk'; cases hk'
  refine WP.spec_mono (obj.Sc.set_consumed.specSc s sc _) ?_
  rintro s' rfl
  obtain ⟨R', W⟩ := R.set_consumed (L.mem s (scWA sc 8#u64))
  have e : {x with scConsumed := (L.mem s (scWA sc 8#u64)).bv} = x := by
    rw [← R.consumed]
  rw [e] at R'
  have core : L.mem (L.wr s (scWA sc 8#u64) (L.mem s (scWA sc 8#u64))) (scCoreA sc) = L.mem s (scCoreA sc) := by
    have off : scCoreA sc = scWA sc 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
    rw [off]
    apply L.mem_wr_ne (R.hdr (by decide : (8#u64).val < 96) (by decide)).1
      (R.hdr (by decide : (16#u64).val < 96) (by decide)).1
    have hf := R.bounds.2.2
    rw [scWA_val (sc := sc) (K := 8#u64) (by simp; omega),
      scWA_val (sc := sc) (K := 16#u64) (by simp; omega)]
    simp
  have R0 := H.scObjA (sc := sc) H.cscC hk W R' rfl rfl rfl rfl core
  have self : updKSc σ (scNameA m sc) (.schedContext x n) = σ := updKSc_selfA hk
  rw [self] at R0
  exact ⟨R0, W.mono fun b hb => Or.inl ⟨sc, H.cscC, x, n, hk, hb⟩⟩

/-- The commit clears the local accumulator even on idle or inactive
SCs. With zero usage the active branch can write the same SC value
while its owner is still released. -/
theorem commit_time_no_chargeA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) (a : A)
    {x : SchedContext} {n : Nat} (hk : σ.kheap σ.curSc = some (.schedContext x n))
    (quiet : scActive x = false ∨ σ.curSc = idleScPtr ∨ σ.consumedTime = 0) :
    sched.commit_time st ar s a ⦃ s' => SchedSRA st Z m κ s' {σ with consumedTime := 0} ∧
        WritesIn st s s' (MWrA (st := st) Z m σ s) ⦄ ∧
      fl4CommitTime (Z := Unit) σ = ({((), {σ with consumedTime := 0})}, False) := by
  have cur := H.toSchedSRN.currentScA
  have hk' : σ.kheap (scNameA m (L.cscW s)) = some (.schedContext x n) := by rw [← cur]; exact hk
  have b := commitActiveReadA H hk'
  have clear := clearSchedulerConsumedA H
  have unit : NonDet.pure () σ = ({((), σ)}, False) := rfl
  constructor
  · unfold sched.commit_time
    have readCurrent : sched.cur_sc st s = ok (L.cscW s) := eq_of_spec_fd (sched.cur_sc.spec s)
    rw [readCurrent, bind_ok, b, bind_ok]
    cases active : scActive x with
    | false => simpa only [Bool.false_eq_true, ↓reduceIte, bind_ok] using clear
    | true =>
      simp only [↓reduceIte]
      rw [eq_of_spec_fd (sched.idle_sc.specA (st := st) s), bind_ok, sc_ne_eqA, bind_ok,
        commitIdleReadA H, ← cur]
      by_cases idle : σ.curSc = idleScPtr
      · rw [decide_eq_false (not_not.2 idle)]
        simpa only [Bool.false_eq_true, ↓reduceIte, bind_ok] using clear
      · have hz := (quiet.resolve_left (by rw [active]; decide)).resolve_left idle
        have c0 : L.mem s (L.nodeA s layout.node.CONSUMED) = 0#u64 := eq_of_bv (H.rest.consumed.symm.trans hz)
        rw [decide_eq_true idle]
        simp only [↓reduceIte]
        rw [eq_of_spec_fd (sched.consumed.specA (st := st) s), bind_ok, c0]
        simp only [show ¬ (0#u64 : U64) > 0#u64 from by decide, ↓reduceIte, bind_ok]
        rw [cfgResultAssocA, eq_of_spec_fd (obj.Sc.consumed.specSc s _), bind_ok]
        simp only [lift, bind_ok]
        have add0 : core.num.U64.wrapping_add (L.mem s (scWA (L.cscW s) 8#u64)) 0#u64 =
            L.mem s (scWA (L.cscW s) 8#u64) := by
          apply eq_of_bv
          rw [core.num.U64.wrapping_add_bv_eq]
          exact BitVec.add_zero _
        rw [add0]
        refine WP.spec_bind (commitConsumedSelfA H hk') ?_
        rintro s1 ⟨H1, w1⟩
        refine WP.spec_mono (clearSchedulerConsumedA H1) ?_
        rintro s2 ⟨H2, w2⟩
        exact ⟨H2, (w1.trans w2).mono fun _ h => h.elim id (mwr_back rfl rfl (SSzA.refl _) w1.1)⟩
  · unfold fl4CommitTime
    rw [nd_gets_bindSc, nd_bind_oneSc (getScActive_eqA hk), NonDet.when]
    by_cases charge : scActive x = true ∧ σ.curSc ≠ idleScPtr
    · have hz := (quiet.resolve_left (by rw [charge.1]; decide)).resolve_left charge.2
      rw [if_pos charge, nd_bind_assocSc, nd_gets_bindSc, hz, NonDet.when,
        if_neg (by decide), nd_bind_assocSc, nd_bind_oneSc unit]
      have zero : x.scConsumed + (0 : Ticks) = x.scConsumed := by bv_omega
      have eq : { x with scConsumed := x.scConsumed + 0 } = x := by rw [zero]
      rw [nd_bind_oneSc (updateSchedContext_eqA hk _), eq, updKSc_selfA hk]
      rfl
    · rw [if_neg charge, nd_bind_oneSc unit]
      rfl

/-- With the same selected SC and no outstanding timer request, the
only concrete operation is the same-value CUR_SC write. -/
theorem switch_sched_context_sameA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) (a : A)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x))
    (live : x.tcbSchedContext = some σ.curSc)
    (same : L.mem s (scA (L.curW s)) = L.cscW s)
    (quiet : L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) = 0#u64) :
    sched.switch_sched_context st ar s a =
        ok (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_SC) (L.cscW s), a) ∧
      fl4SwitchSchedContext (Z := Unit) σ = ({((), σ)}, False) := by
  constructor
  · have readCurrent : sched.cur_thread st s = ok (L.curW s) :=
      eq_of_spec_fd (sched.cur_thread.spec s)
    have readTarget : obj.Tcb.sc st (L.curW s) s = ok (L.cscW s) :=
      (eq_of_spec_fd (obj.Tcb.sc.spec s (L.curW s))).trans (congrArg ok same)
    have readOld : sched.cur_sc st s = ok (L.cscW s) := eq_of_spec_fd (sched.cur_sc.spec s)
    unfold sched.switch_sched_context
    rw [readCurrent, bind_ok, readTarget, bind_ok, readOld, bind_ok]
    rw [sc_ne_eqA, bind_ok, decide_eq_false (not_not.2 rfl)]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_get.spec s _ _), bind_ok, quiet]
    simp only [show (0#u64 != 0#u64) = false from by decide, Bool.false_eq_true, ↓reduceIte, bind_ok]
    rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_set.spec s _ _ _), bind_ok]
  · have noReprogram : σ.reprogramTimer = false := by
      rw [H.rest.repr, quiet]
      rfl
    unfold fl4SwitchSchedContext
    rw [nd_bind_oneSc (show NonDet.get σ = ({(σ, σ)}, False) from rfl)]
    unfold getTcbObjRef
    rw [nd_bind_assocSc, nd_bind_oneSc (threadGet_eqSc _ hk), live]
    change (NonDet.assertOpt (some σ.curSc) >>= _) σ = _
    rw [nd_bind_oneSc (show NonDet.assertOpt (some σ.curSc) σ = ({(σ.curSc, σ)}, False) from rfl)]
    have unit : NonDet.pure () σ = ({((), σ)}, False) := rfl
    rw [NonDet.when, if_neg (not_not.2 rfl), nd_bind_oneSc unit, nd_gets_bindSc, noReprogram]
    rw [NonDet.when, if_neg (by decide), nd_bind_oneSc unit]
    rfl

end

end Fl4ProofsA64.P3.Sched
