/-
P3 (line mmuAD, Wave 3 finish-fact families): P3/SpecInvNtfnQC2's deletion-loop lemmas (`ct_*`) over a finaliser `Fn`
(`recDelFG` / `capDeleteG` / `capRevokeG`). The proofs are the native ones with `finaliseCap`'s facts as hypotheses.
Written by `handoff/tools/gen_fingen.py`. No named premise.
-/
import Fl4Proofs.P3.SpecInvNtfnQC2
import Fl4Proofs.P3.CnodeRevoke
import Fl4Proofs.P3.DelSpec
open Classical

namespace Fl4Proofs.P3.SInv
open Fl4Spec
noncomputable section
set_option maxHeartbeats 1000000
set_option maxErrors 2000
variable {cq : ObjRef}

theorem ct_recDelFG {Fn : FinFn} (hFn : ∀ c b, CTK cq (Fn c b))
    {f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))}
    (hrec : ∀ k, CTK cq (f k)) (k : RecDelCall) : CTKE cq (recDelFG Fn f k) := by
  have hrec' : ∀ k, CTKE cq (ε := Unit) (f k : NonDetE (State Unit) Unit (Bool × Cap)) := hrec
  cases k with
  | cTEDeleteCall sl e => unfold recDelFG withoutPreemption; ct_auto; all_goals first | exact hrec' _ | apply hFn
  | finaliseSlotCall sl e => unfold recDelFG withoutPreemption; ct_auto; all_goals first | exact hrec' _ | apply hFn
  | reduceZombieCall c sl e =>
    unfold recDelFG withoutPreemption
    split <;> ct_auto
    all_goals first | exact hrec' _ | apply hFn

theorem ct_recDelG {Fn : FinFn} (hFn : ∀ c b, CTK cq (Fn c b))
    (c : RecDelCall) : CTKE cq (recDelG Fn c) := by
  unfold recDelG
  exact ik_lfp (fun f hf k => ct_recDelFG hFn hf k) c

theorem ct_capDeleteG {Fn : FinFn} (hFn : ∀ c b, CTK cq (Fn c b))
    (slot : CslotPtr) : CTKE cq (capDeleteG Fn slot) := by
  unfold capDeleteG; ct_auto
  all_goals first | exact ct_recDelG hFn _ | apply ct_recDelG hFn

theorem ct_capRevokeFG {Fn : FinFn} (hFn : ∀ c b, CTK cq (Fn c b))
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)}
    (hrec : ∀ k, CTK cq (f k)) (sl : CslotPtr) : CTKE cq (capRevokeFG (capDeleteG Fn) f sl) := by
  have hrec' : ∀ k, CTKE cq (ε := Unit) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  ct_auto
  all_goals first | exact hrec' _ | exact ct_capDeleteG hFn _ | apply ct_capDeleteG hFn

theorem ct_capRevokeG {Fn : FinFn} (hFn : ∀ c b, CTK cq (Fn c b))
    (sl : CslotPtr) : CTKE cq (capRevokeG (capDeleteG Fn) sl) := by
  unfold capRevokeG
  exact ik_lfp (fun f hf k => ct_capRevokeFG hFn hf k) sl

end

end Fl4Proofs.P3.SInv
