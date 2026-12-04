/-
P3 (line mmuAD, Wave 3 finish-fact families): P3/SpecInvUtZX's deletion-loop lemmas (`hu_*`) over a finaliser `Fn`
(`recDelFG` / `capDeleteG` / `capRevokeG`). The proofs are the native ones with `finaliseCap`'s facts as hypotheses.
Written by `handoff/tools/gen_fingen.py`. No named premise.
-/
import Fl4Proofs.P3.SpecInvUtZX
import Fl4Proofs.P3.CnodeRevoke
import Fl4Proofs.P3.DelSpec
open Classical

namespace Fl4Proofs.P3.SInvUZ
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvV
noncomputable section
set_option maxHeartbeats 1000000
variable {U : UtSet}

set_option maxHeartbeats 4000000 in
theorem hu_recDelFG {Fn : FinFn} (hFn : ∀ c b, IKH (HU U) (Fn c b)) (hRv : ∀ c b, RV (fun r : Cap × Cap => ∀ x n f, r.1 ≠ .untypedCap false x n f) (Fn c b))
    {f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))}
    (hrec : ∀ k, IKH (HU U) (f k)) (k : RecDelCall) : IKHE (ε := Unit) (HU U) (recDelFG Fn f k) := by
  have hrec' : ∀ k, IKHE (ε := Unit) (HU U) (f k : NonDetE (State Unit) Unit (Bool × Cap)) := hrec
  cases k with
  | cTEDeleteCall sl e => unfold recDelFG withoutPreemption; hv_auto; all_goals first | exact hrec' _ | apply hFn
  | finaliseSlotCall sl e =>
    unfold recDelFG withoutPreemption
    refine ike_bind (ike_liftE (hv_getCap _)) fun cap => ?_
    split
    · exact ike_returnOk _
    refine ike_bind (ike_liftE (by hv_auto)) fun fin => ?_
    refine ike_liftE_bind_rv (hFn cap fin) (hRv cap fin) fun rc hrc => ?_
    obtain ⟨rem, cl⟩ := rc
    have hrem : UtIn U rem := utIn_noUt hrc U
    dsimp only
    hv_auto
    all_goals first | exact hrec' _ | apply hFn
  | reduceZombieCall c sl e =>
    unfold recDelFG withoutPreemption
    split <;> hv_auto
    all_goals first | exact hrec' _ | apply hFn

theorem hu_recDelG {Fn : FinFn} (hFn : ∀ c b, IKH (HU U) (Fn c b)) (hRv : ∀ c b, RV (fun r : Cap × Cap => ∀ x n f, r.1 ≠ .untypedCap false x n f) (Fn c b))
    (c : RecDelCall) : IKHE (ε := Unit) (HU U) (recDelG Fn c) := by
  unfold recDelG
  exact ik_lfp (fun f hf k => hu_recDelFG hFn hRv hf k) c

theorem hu_capDeleteG {Fn : FinFn} (hFn : ∀ c b, IKH (HU U) (Fn c b)) (hRv : ∀ c b, RV (fun r : Cap × Cap => ∀ x n f, r.1 ≠ .untypedCap false x n f) (Fn c b))
    (sl : CslotPtr) : IKHE (ε := Unit) (HU U) (capDeleteG Fn sl) := by
  unfold capDeleteG; hv_auto
  all_goals first | exact hu_recDelG hFn hRv _ | apply hu_recDelG hFn hRv

theorem hu_capRevokeFG {Fn : FinFn} (hFn : ∀ c b, IKH (HU U) (Fn c b)) (hRv : ∀ c b, RV (fun r : Cap × Cap => ∀ x n f, r.1 ≠ .untypedCap false x n f) (Fn c b))
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)}
    (hrec : ∀ k, IKH (HU U) (f k)) (sl : CslotPtr) : IKHE (ε := Unit) (HU U) (capRevokeFG (capDeleteG Fn) f sl) := by
  have hrec' : ∀ k, IKHE (ε := Unit) (HU U) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  hv_auto
  all_goals first | exact hrec' _ | exact hu_capDeleteG hFn hRv _ | apply hu_capDeleteG hFn hRv

theorem hu_capRevokeG {Fn : FinFn} (hFn : ∀ c b, IKH (HU U) (Fn c b)) (hRv : ∀ c b, RV (fun r : Cap × Cap => ∀ x n f, r.1 ≠ .untypedCap false x n f) (Fn c b))
    (sl : CslotPtr) : IKHE (ε := Unit) (HU U) (capRevokeG (capDeleteG Fn) sl) := by
  unfold capRevokeG
  exact ik_lfp (fun f hf k => hu_capRevokeFG hFn hRv hf k) sl

end

end Fl4Proofs.P3.SInvUZ
