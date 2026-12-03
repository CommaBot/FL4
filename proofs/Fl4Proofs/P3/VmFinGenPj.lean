/-
P3 (line mmuAD, Wave 3 finish-fact families): P3/SpecInvNtfnQP2's deletion-loop lemmas (`pj_*`) over a finaliser `Fn`
(`recDelFG` / `capDeleteG` / `capRevokeG`). The proofs are the native ones with `finaliseCap`'s facts as hypotheses.
Written by `handoff/tools/gen_fingen.py`. No named premise.
-/
import Fl4Proofs.P3.SpecInvNtfnQP2
import Fl4Proofs.P3.CnodeRevoke
import Fl4Proofs.P3.DelSpec
open Classical

namespace Fl4Proofs.P3.SInv
open Fl4Spec
noncomputable section
set_option maxHeartbeats 1000000
set_option maxErrors 2000
variable {Lp : List ObjRef}

theorem pj_recDelFG {Fn : FinFn} (hFn : ∀ c b, PJK Lp (Fn c b))
    {f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))}
    (hrec : ∀ k, PJK Lp (f k)) (k : RecDelCall) : PJKE Lp (recDelFG Fn f k) := by
  have hrec' : ∀ k, PJKE Lp (ε := Unit) (f k : NonDetE (State Unit) Unit (Bool × Cap)) := hrec
  cases k with
  | cTEDeleteCall sl e => unfold recDelFG withoutPreemption; pj_auto; all_goals first | exact hrec' _ | apply hFn
  | finaliseSlotCall sl e => unfold recDelFG withoutPreemption; pj_auto; all_goals first | exact hrec' _ | apply hFn
  | reduceZombieCall c sl e =>
    unfold recDelFG withoutPreemption
    split <;> pj_auto
    all_goals first | exact hrec' _ | apply hFn

theorem pj_recDelG {Fn : FinFn} (hFn : ∀ c b, PJK Lp (Fn c b))
    (c : RecDelCall) : PJKE Lp (recDelG Fn c) := by
  unfold recDelG
  exact ik_lfp (fun f hf k => pj_recDelFG hFn hf k) c

theorem pj_capDeleteG {Fn : FinFn} (hFn : ∀ c b, PJK Lp (Fn c b))
    (slot : CslotPtr) : PJKE Lp (capDeleteG Fn slot) := by
  unfold capDeleteG; pj_auto
  all_goals first | exact pj_recDelG hFn _ | apply pj_recDelG hFn

end

end Fl4Proofs.P3.SInv
