/-
P3 (line mmuAD, Wave 3 finish-fact families): P3/SpecInvUtNK3's deletion-loop lemmas (`nk_*`) over a finaliser `Fn`
(`recDelFG` / `capDeleteG` / `capRevokeG`). The proofs are the native ones with `finaliseCap`'s facts as hypotheses.
Written by `handoff/tools/gen_fingen.py`. No named premise.
-/
import Fl4Proofs.P3.SpecInvUtNK3
import Fl4Proofs.P3.CnodeRevoke
import Fl4Proofs.P3.DelSpec
open Classical

namespace Fl4Proofs.P3.SInvU
open Fl4Spec Fl4Proofs.P3.SInv
noncomputable section
set_option maxHeartbeats 1000000
set_option maxErrors 2000
variable {N : Irq → ObjRef}

theorem nk_recDelFG {Fn : FinFn} (hFn : ∀ c b, NK N (Fn c b))
    {f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))}
    (hrec : ∀ k, NK N (f k)) (k : RecDelCall) : NKE N (recDelFG Fn f k) := by
  have hrec' : ∀ k, NKE N (ε := Unit) (f k : NonDetE (State Unit) Unit (Bool × Cap)) := hrec
  cases k with
  | cTEDeleteCall sl e => unfold recDelFG withoutPreemption; nk_auto; all_goals first | exact hrec' _ | apply hFn
  | finaliseSlotCall sl e => unfold recDelFG withoutPreemption; nk_auto; all_goals first | exact hrec' _ | apply hFn
  | reduceZombieCall c sl e =>
    unfold recDelFG withoutPreemption
    split <;> nk_auto
    all_goals first | exact hrec' _ | apply hFn

theorem nk_recDelG {Fn : FinFn} (hFn : ∀ c b, NK N (Fn c b))
    (c : RecDelCall) : NKE N (recDelG Fn c) := by
  unfold recDelG
  exact ik_lfp (fun f hf k => nk_recDelFG hFn hf k) c

theorem nk_capDeleteG {Fn : FinFn} (hFn : ∀ c b, NK N (Fn c b))
    (slot : CslotPtr) : NKE N (capDeleteG Fn slot) := by
  unfold capDeleteG; nk_auto
  all_goals first | exact nk_recDelG hFn _ | apply nk_recDelG hFn

theorem nk_capRevokeFG {Fn : FinFn} (hFn : ∀ c b, NK N (Fn c b))
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)}
    (hrec : ∀ k, NK N (f k)) (sl : CslotPtr) : NKE N (capRevokeFG (capDeleteG Fn) f sl) := by
  have hrec' : ∀ k, NKE N (ε := Unit) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  nk_auto
  all_goals first | exact hrec' _ | exact nk_capDeleteG hFn _ | apply nk_capDeleteG hFn

theorem nk_capRevokeG {Fn : FinFn} (hFn : ∀ c b, NK N (Fn c b))
    (sl : CslotPtr) : NKE N (capRevokeG (capDeleteG Fn) sl) := by
  unfold capRevokeG
  exact ik_lfp (fun f hf k => nk_capRevokeFG hFn hf k) sl

end

end Fl4Proofs.P3.SInvU
