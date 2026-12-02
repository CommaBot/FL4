import Fl4ProofsA64.P3.ScBudgetTopA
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
