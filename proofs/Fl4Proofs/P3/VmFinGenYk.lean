/-
P3 (line mmuAD, Wave 3 finish-fact families): P3/SpecInvUtZK3's deletion-loop lemmas (`yk_*`) over a finaliser `Fn`
(`recDelFG` / `capDeleteG` / `capRevokeG`). The proofs are the native ones with `finaliseCap`'s facts as hypotheses.
Written by `handoff/tools/gen_fingen.py`. No named premise.
-/
import Fl4Proofs.P3.SpecInvUtZK3
import Fl4Proofs.P3.CnodeRevoke
import Fl4Proofs.P3.DelSpec
open Classical

namespace Fl4Proofs.P3.SInvUZ
open Fl4Spec Fl4Proofs.P3.SInv
noncomputable section
set_option maxHeartbeats 1000000
set_option maxErrors 2000
variable {PD : PgSet} {FS : Set Nat}

theorem yk_recDelFG {Fn : FinFn} (hFn : ∀ c b, YK PD FS (Fn c b))
    {f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))}
    (hrec : ∀ k, YK PD FS (f k)) (k : RecDelCall) : YKE PD FS (recDelFG Fn f k) := by
  have hrec' : ∀ k, YKE PD FS (ε := Unit) (f k : NonDetE (State Unit) Unit (Bool × Cap)) := hrec
  cases k with
  | cTEDeleteCall sl e => unfold recDelFG withoutPreemption; yk_auto; all_goals first | exact hrec' _ | apply hFn
  | finaliseSlotCall sl e => unfold recDelFG withoutPreemption; yk_auto; all_goals first | exact hrec' _ | apply hFn
  | reduceZombieCall c sl e =>
    unfold recDelFG withoutPreemption
    split <;> yk_auto
    all_goals first | exact hrec' _ | apply hFn

theorem yk_recDelG {Fn : FinFn} (hFn : ∀ c b, YK PD FS (Fn c b))
    (c : RecDelCall) : YKE PD FS (recDelG Fn c) := by
  unfold recDelG
  exact ik_lfp (fun f hf k => yk_recDelFG hFn hf k) c

theorem yk_capDeleteG {Fn : FinFn} (hFn : ∀ c b, YK PD FS (Fn c b))
    (slot : CslotPtr) : YKE PD FS (capDeleteG Fn slot) := by
  unfold capDeleteG; yk_auto
  all_goals first | exact yk_recDelG hFn _ | apply yk_recDelG hFn

theorem yk_capRevokeFG {Fn : FinFn} (hFn : ∀ c b, YK PD FS (Fn c b))
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)}
    (hrec : ∀ k, YK PD FS (f k)) (sl : CslotPtr) : YKE PD FS (capRevokeFG (capDeleteG Fn) f sl) := by
  have hrec' : ∀ k, YKE PD FS (ε := Unit) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  yk_auto
  all_goals first | exact hrec' _ | exact yk_capDeleteG hFn _ | apply yk_capDeleteG hFn

theorem yk_capRevokeG {Fn : FinFn} (hFn : ∀ c b, YK PD FS (Fn c b))
    (sl : CslotPtr) : YKE PD FS (capRevokeG (capDeleteG Fn) sl) := by
  unfold capRevokeG
  exact ik_lfp (fun f hf k => yk_capRevokeFG hFn hf k) sl

end

end Fl4Proofs.P3.SInvUZ
