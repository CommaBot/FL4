/-
P3 (line mmuAD, Wave 3 finish-fact families): P3/SpecInvDomG's deletion-loop lemmas (`dl_recDelF`, `dle_recDel`,
`dl_capRevokeF`, `dle_capRevoke`, `dl_capDelete`) over a finaliser `Fn` (`recDelFG` / `capDeleteG` / `capRevokeG`):
the domain list is kept. The proofs are the native ones with the finaliser's frame as a hypothesis. No named premise.
-/
import Fl4Proofs.P3.SpecInvDomG
import Fl4Proofs.P3.CnodeRevoke
import Fl4Proofs.P3.DelSpec
open Classical

namespace Fl4Proofs.P3.SInvDom
open Fl4Spec

noncomputable section

set_option maxHeartbeats 4000000

theorem dl_recDelFG {Fn : FinFn} (hFn : ∀ c b, DL (Fn c b))
    {f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))}
    (hrec : ∀ k, DL (f k)) (k : RecDelCall) : DLE (recDelFG Fn f k) := by
  have hrec' : ∀ k, DLE (ε := Unit) (f k : NonDetE (State Unit) Unit (Bool × Cap)) := hrec
  cases k with
  | cTEDeleteCall sl e => unfold recDelFG withoutPreemption; dl_auto; all_goals first | exact hrec' _ | apply hFn
  | finaliseSlotCall sl e => unfold recDelFG withoutPreemption; dl_auto; all_goals first | exact hrec' _ | apply hFn
  | reduceZombieCall c sl e =>
    unfold recDelFG withoutPreemption
    split <;> dl_auto
    all_goals first | exact hrec' _ | apply hFn

theorem dle_recDelG {Fn : FinFn} (hFn : ∀ c b, DL (Fn c b)) (c : RecDelCall) : DLE (recDelG Fn c) := by
  intro σ x hx
  let f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)) := fun _ t =>
    ({y | dlV y.2 = dlV t}, True)
  have hf : ∀ k t, (fun r c => recDelFG Fn r c) f k t ≤ f k t := fun k t =>
    ⟨fun y hy => dl_recDelFG hFn (f := f) (fun _ _ _ hz => hz) k t y hy, fun _ => trivial⟩
  exact (Fl4Proofs.P3.SInvDomL.lfp_le_prefixed' _ f hf c σ).1 hx

theorem dl_capDeleteG {Fn : FinFn} (hFn : ∀ c b, DL (Fn c b)) (sl : CslotPtr) : DLE (capDeleteG Fn sl) := by
  unfold capDeleteG; dl_auto0
  all_goals first | exact dle_recDelG hFn _ | apply dle_recDelG hFn

theorem dl_capRevokeFG {Dl : CslotPtr → PMonad Unit Unit} (hDl : ∀ sl, DLE (Dl sl))
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)}
    (hrec : ∀ k, DL (f k)) (sl : CslotPtr) : DLE (capRevokeFG Dl f sl) := by
  have hrec' : ∀ k, DLE (ε := Unit) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  dl_auto
  all_goals first | exact hrec' _ | exact hDl _ | apply hDl

theorem dle_capRevokeG {Dl : CslotPtr → PMonad Unit Unit} (hDl : ∀ sl, DLE (Dl sl)) (sl : CslotPtr) :
    DLE (capRevokeG Dl sl) := by
  intro σ x hx
  let f : CslotPtr → NonDet (State Unit) (Except Unit Unit) := fun _ t =>
    ({y | dlV y.2 = dlV t}, True)
  have hf : ∀ k t, (fun r c => capRevokeFG Dl r c) f k t ≤ f k t := fun k t =>
    ⟨fun y hy => dl_capRevokeFG hDl (f := f) (fun _ _ _ hz => hz) k t y hy, fun _ => trivial⟩
  exact (Fl4Proofs.P3.SInvDomL.lfp_le_prefixed' _ f hf sl σ).1 hx

end

end Fl4Proofs.P3.SInvDom
