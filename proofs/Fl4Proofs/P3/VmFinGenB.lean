/-
P3 (line mmuAD, Wave 3 finish-fact families): P3/SpecInvFaultTcbsH7's deletion-loop lemmas (`b_*`) over a finaliser `Fn`
(`recDelFG` / `capDeleteG` / `capRevokeG`). The proofs are the native ones with `finaliseCap`'s facts as hypotheses.
Written by `handoff/tools/gen_fingen.py`. No named premise.
-/
import Fl4Proofs.P3.SpecInvFaultTcbsH7
import Fl4Proofs.P3.CnodeRevoke
import Fl4Proofs.P3.DelSpec
open Classical

namespace Fl4Proofs.P3.SInv
open Fl4Spec
noncomputable section
set_option maxHeartbeats 1000000
variable {L E K : List ObjRef} {C : ObjRef → Prop}

theorem b_recDelFG {Fn : FinFn} (hFn : ∀ c b, BK L E K C (Fn c b))
    {f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))}
    (hrec : ∀ k, BK L E K C (f k)) (k : RecDelCall) : BKE L E K C (recDelFG Fn f k) := by
  have hrec' : ∀ k, BKE L E K C (ε := Unit) (f k : NonDetE (State Unit) Unit (Bool × Cap)) := hrec
  cases k with
  | cTEDeleteCall sl e => unfold recDelFG withoutPreemption; b_autoE; all_goals first | exact hrec' _ | apply hFn
  | finaliseSlotCall sl e => unfold recDelFG withoutPreemption; b_autoE; all_goals first | exact hrec' _ | apply hFn
  | reduceZombieCall c sl e =>
    unfold recDelFG withoutPreemption
    split <;> b_autoE
    all_goals first | exact hrec' _ | apply hFn

theorem b_recDelG {Fn : FinFn} (hFn : ∀ c b, BK L E K C (Fn c b))
    (c : RecDelCall) : BKE L E K C (recDelG Fn c) := by
  unfold recDelG
  exact ik_lfp (fun f hf k => b_recDelFG hFn hf k) c

theorem b_capDeleteG {Fn : FinFn} (hFn : ∀ c b, BK L E K C (Fn c b))
    (slot : CslotPtr) : BKE L E K C (capDeleteG Fn slot) := by
  unfold capDeleteG; b_autoE
  all_goals first | exact b_recDelG hFn _ | apply b_recDelG hFn

theorem b_capRevokeFG {Fn : FinFn} (hFn : ∀ c b, BK L E K C (Fn c b))
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)}
    (hrec : ∀ k, BK L E K C (f k)) (sl : CslotPtr) : BKE L E K C (capRevokeFG (capDeleteG Fn) f sl) := by
  have hrec' : ∀ k, BKE L E K C (ε := Unit) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  b_autoE
  all_goals first | exact hrec' _ | exact b_capDeleteG hFn _ | apply b_capDeleteG hFn

theorem b_capRevokeG {Fn : FinFn} (hFn : ∀ c b, BK L E K C (Fn c b))
    (sl : CslotPtr) : BKE L E K C (capRevokeG (capDeleteG Fn) sl) := by
  unfold capRevokeG
  exact ik_lfp (fun f hf k => b_capRevokeFG hFn hf k) sl

end

end Fl4Proofs.P3.SInv
