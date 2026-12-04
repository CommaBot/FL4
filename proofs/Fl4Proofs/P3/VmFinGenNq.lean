/-
P3 (line mmuAD, Wave 3 finish-fact families): P3/SpecInvNtfnQG's deletion-loop lemmas (`nq_*`) over a finaliser `Fn`
(`recDelFG` / `capDeleteG` / `capRevokeG`). The proofs are the native ones with `finaliseCap`'s facts as hypotheses.
Written by `handoff/tools/gen_fingen.py`. No named premise.
-/
import Fl4Proofs.P3.SpecInvNtfnQG
import Fl4Proofs.P3.CnodeRevoke
import Fl4Proofs.P3.DelSpec
open Classical

namespace Fl4Proofs.P3.SInv
open Fl4Spec
noncomputable section
set_option maxHeartbeats 1000000
set_option maxErrors 2000
variable {Kq : List ObjRef}

theorem nq_recDelFG {Fn : FinFn} (hFn : ∀ c b, NQK Kq (Fn c b))
    {f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))}
    (hrec : ∀ k, NQK Kq (f k)) (k : RecDelCall) : NQKE Kq (recDelFG Fn f k) := by
  have hrec' : ∀ k, NQKE Kq (ε := Unit) (f k : NonDetE (State Unit) Unit (Bool × Cap)) := hrec
  cases k with
  | cTEDeleteCall sl e => unfold recDelFG withoutPreemption; nq_auto; all_goals first | exact hrec' _ | apply hFn
  | finaliseSlotCall sl e => unfold recDelFG withoutPreemption; nq_auto; all_goals first | exact hrec' _ | apply hFn
  | reduceZombieCall c sl e =>
    unfold recDelFG withoutPreemption
    split <;> nq_auto
    all_goals first | exact hrec' _ | apply hFn

theorem nq_recDelG {Fn : FinFn} (hFn : ∀ c b, NQK Kq (Fn c b))
    (c : RecDelCall) : NQKE Kq (recDelG Fn c) := by
  unfold recDelG
  exact ik_lfp (fun f hf k => nq_recDelFG hFn hf k) c

theorem nq_capDeleteG {Fn : FinFn} (hFn : ∀ c b, NQK Kq (Fn c b))
    (slot : CslotPtr) : NQKE Kq (capDeleteG Fn slot) := by
  unfold capDeleteG; nq2_auto
  all_goals first | exact nq_recDelG hFn _ | apply nq_recDelG hFn

theorem nq_capRevokeFG {Fn : FinFn} (hFn : ∀ c b, NQK Kq (Fn c b))
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)}
    (hrec : ∀ k, NQK Kq (f k)) (sl : CslotPtr) : NQKE Kq (capRevokeFG (capDeleteG Fn) f sl) := by
  have hrec' : ∀ k, NQKE Kq (ε := Unit) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  nq_auto
  all_goals first | exact hrec' _ | exact nq_capDeleteG hFn _ | apply nq_capDeleteG hFn

theorem nq_capRevokeG {Fn : FinFn} (hFn : ∀ c b, NQK Kq (Fn c b))
    (sl : CslotPtr) : NQKE Kq (capRevokeG (capDeleteG Fn) sl) := by
  unfold capRevokeG
  exact ik_lfp (fun f hf k => nq_capRevokeFG hFn hf k) sl

end

end Fl4Proofs.P3.SInv
