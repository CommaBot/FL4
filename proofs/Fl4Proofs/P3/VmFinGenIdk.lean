/-
P3 (line mmuAD, Wave 3 finish-fact families): P3/SpecInvSgI3's deletion-loop lemmas (`idk_*`) over a finaliser `Fn`
(`recDelFG` / `capDeleteG` / `capRevokeG`). The proofs are the native ones with `finaliseCap`'s facts as hypotheses.
Written by `handoff/tools/gen_fingen.py`. No named premise.
-/
import Fl4Proofs.P3.SpecInvSgI3
import Fl4Proofs.P3.CnodeRevoke
import Fl4Proofs.P3.DelSpec
open Classical

namespace Fl4Proofs.P3.SInvG
open Fl4Spec Fl4Proofs.P3.SInv
noncomputable section
set_option maxHeartbeats 1000000
set_option maxErrors 2000
variable {N : ObjRef}

theorem idk_recDelFG {Fn : FinFn} (hFn : ∀ c b, IdK N (Fn c b))
    {f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))}
    (hrec : ∀ k, IdK N (f k)) (k : RecDelCall) : IdKE N (recDelFG Fn f k) := by
  have hrec' : ∀ k, IdKE N (ε := Unit) (f k : NonDetE (State Unit) Unit (Bool × Cap)) := hrec
  cases k with
  | cTEDeleteCall sl e => unfold recDelFG withoutPreemption; idk_auto; all_goals first | exact hrec' _ | apply hFn
  | finaliseSlotCall sl e => unfold recDelFG withoutPreemption; idk_auto; all_goals first | exact hrec' _ | apply hFn
  | reduceZombieCall c sl e =>
    unfold recDelFG withoutPreemption
    split <;> idk_auto
    all_goals first | exact hrec' _ | apply hFn

theorem idk_recDelG {Fn : FinFn} (hFn : ∀ c b, IdK N (Fn c b))
    (c : RecDelCall) : IdKE N (recDelG Fn c) := by
  unfold recDelG
  exact ik_lfp (fun f hf k => idk_recDelFG hFn hf k) c

theorem idk_capDeleteG {Fn : FinFn} (hFn : ∀ c b, IdK N (Fn c b))
    (slot : CslotPtr) : IdKE N (capDeleteG Fn slot) := by
  unfold capDeleteG; idk_auto
  all_goals first | exact idk_recDelG hFn _ | apply idk_recDelG hFn

theorem idk_capRevokeFG {Fn : FinFn} (hFn : ∀ c b, IdK N (Fn c b))
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)}
    (hrec : ∀ k, IdK N (f k)) (sl : CslotPtr) : IdKE N (capRevokeFG (capDeleteG Fn) f sl) := by
  have hrec' : ∀ k, IdKE N (ε := Unit) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  idk_auto
  all_goals first | exact hrec' _ | exact idk_capDeleteG hFn _ | apply idk_capDeleteG hFn

theorem idk_capRevokeG {Fn : FinFn} (hFn : ∀ c b, IdK N (Fn c b))
    (sl : CslotPtr) : IdKE N (capRevokeG (capDeleteG Fn) sl) := by
  unfold capRevokeG
  exact ik_lfp (fun f hf k => idk_capRevokeFG hFn hf k) sl

end

end Fl4Proofs.P3.SInvG
