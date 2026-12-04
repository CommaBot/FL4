/-
P3 (line mmuAD, Wave 3 finish-fact families): P3/SpecInvUtG's deletion-loop lemmas (`ui_*`) over a finaliser `Fn`
(`recDelFG` / `capDeleteG` / `capRevokeG`). The proofs are the native ones with `finaliseCap`'s facts as hypotheses.
Written by `handoff/tools/gen_fingen.py`. No named premise.
-/
import Fl4Proofs.P3.SpecInvUtG
import Fl4Proofs.P3.CnodeRevoke
import Fl4Proofs.P3.DelSpec
open Classical

namespace Fl4Proofs.P3.SInvU
open Fl4Spec Fl4Proofs.P3.SInv
noncomputable section
set_option maxHeartbeats 1000000
set_option maxErrors 2000

theorem ui_recDelFG {Fn : FinFn} (hFn : ∀ c b, IK UtInv' (Fn c b)) (hNu : ∀ c b, OV RemNU (Fn c b))
    {f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))}
    (hrec : ∀ k, IK UtInv' (f k)) (k : RecDelCall) : IKE UtInv' (recDelFG Fn f k) := by
  have hrec' : ∀ k, IKE UtInv' (ε := Unit) (f k : NonDetE (State Unit) Unit (Bool × Cap)) := hrec
  cases k with
  | cTEDeleteCall sl e => unfold recDelFG withoutPreemption; ui_auto; all_goals first | exact hrec' _ | apply hFn
  | finaliseSlotCall sl e =>
    unfold recDelFG withoutPreemption
    refine ike_bind (ike_liftE (by ui_auto)) fun cap => ?_
    refine ike_ite _ (ike_returnOk _) ?_
    refine ike_bind (ike_liftE (by ui_auto)) fun isFinal => ?_
    refine ike_bind_v (Q := RemNU) (ike_liftE (hFn _ _)) (fun σ x hx a ha => ?_) fun r hr => ?_
    · obtain ⟨y, hy, rfl⟩ := mem_liftE' hx
      simp only at ha
      injection ha with e
      subst e
      exact hNu _ _ σ y hy
    obtain ⟨rem, cl⟩ := r
    dsimp only
    by_cases h1 : capRemoveable rem sl
    · rw [if_pos h1]; exact ike_returnOk _
    · rw [if_neg h1]
      have hnn : NNU rem := And.intro (fun e => h1 (by subst e; trivial)) hr
      ui_auto
      all_goals first | exact hrec' _ | apply hFn
  | reduceZombieCall c sl e =>
    unfold recDelFG withoutPreemption
    split <;> ui_auto
    all_goals first | exact hrec' _ | apply hFn

theorem ui_recDelG {Fn : FinFn} (hFn : ∀ c b, IK UtInv' (Fn c b)) (hNu : ∀ c b, OV RemNU (Fn c b))
    (c : RecDelCall) : IKE UtInv' (recDelG Fn c) := by
  unfold recDelG
  exact ik_lfp (fun f hf k => ui_recDelFG hFn hNu hf k) c

theorem ui_capDeleteG {Fn : FinFn} (hFn : ∀ c b, IK UtInv' (Fn c b)) (hNu : ∀ c b, OV RemNU (Fn c b))
    (slot : CslotPtr) : IKE UtInv' (capDeleteG Fn slot) := by
  unfold capDeleteG; ui_auto
  all_goals first | exact ui_recDelG hFn hNu _ | apply ui_recDelG hFn hNu

theorem ui_capRevokeFG {Fn : FinFn} (hFn : ∀ c b, IK UtInv' (Fn c b)) (hNu : ∀ c b, OV RemNU (Fn c b))
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)}
    (hrec : ∀ k, IK UtInv' (f k)) (sl : CslotPtr) : IKE UtInv' (capRevokeFG (capDeleteG Fn) f sl) := by
  have hrec' : ∀ k, IKE UtInv' (ε := Unit) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  ui_auto
  all_goals first | exact hrec' _ | exact ui_capDeleteG hFn hNu _ | apply ui_capDeleteG hFn hNu

theorem ui_capRevokeG {Fn : FinFn} (hFn : ∀ c b, IK UtInv' (Fn c b)) (hNu : ∀ c b, OV RemNU (Fn c b))
    (sl : CslotPtr) : IKE UtInv' (capRevokeG (capDeleteG Fn) sl) := by
  unfold capRevokeG
  exact ik_lfp (fun f hf k => ui_capRevokeFG hFn hNu hf k) sl

end

end Fl4Proofs.P3.SInvU
