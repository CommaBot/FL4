/-
P3 (aarch64, A64-P3 Lift 1b): **the deletion and revocation loops fail only by preemption**.

* `PreOnlyA r`: an `Err` of `r` is `Preempted`.
* `sched.preemption_point.preA`, `cdt.finalise_slot_deferred.preA`, `cdt.delete_deferred.preA`,
  `cdt.finalise_slot_immediate.preA`, `cdt.delete.preA`, `cdt.revoke.preA`.

Used by `P3/Stage3ErrKeepA` (an `Err` other than `Preempted` of a decoder keeps the state). No named premise beyond
P0's totality (`ArchTotal`). New module.
-/
import Fl4ProofsA64.P0.Auto
import Fl4ProofsA64.P1.Store
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0

noncomputable section

/-- An `Err` of `r` is a preemption. -/
def PreOnlyA {α : Type} (r : core.result.Result α error.Exc) : Prop := ∀ e, r = .Err e → e = .Preempted

theorem PreOnlyA.ok {α : Type} (v : α) : PreOnlyA (.Ok v : core.result.Result α error.Exc) :=
  fun _ h => by cases h

theorem PreOnlyA.pre {α : Type} : PreOnlyA (.Err .Preempted : core.result.Result α error.Exc) :=
  fun _ h => by cases h; rfl

/-- Close a leaf of a loop body or of a function with a `PreOnlyA` post. -/
macro "pre_close" : tactic => `(tactic| first
  | exact PreOnlyA.ok _
  | exact PreOnlyA.pre
  | exact (WP.spec_ok _).2 (PreOnlyA.ok _)
  | exact (WP.spec_ok _).2 PreOnlyA.pre
  | (intro e he; simp_all [PreOnlyA]; done)
  | (simp_all [PreOnlyA]; done)
  | (refine ⟨trivial, ?_⟩; dsimp only; scalar_tac)
  | (simp only [WP.spec_ok]
     first
     | exact PreOnlyA.ok _
     | exact PreOnlyA.pre
     | (refine ⟨trivial, ?_⟩; dsimp only; scalar_tac)
     | (intro e he; simp_all [PreOnlyA]; done)
     | (simp_all [PreOnlyA]; done)))

open Lean Elab Tactic Meta in
/-- Case-split every `Result` local (so the `match`es of `branch`'s step spec reduce). -/
elab "pre_cases_res" : tactic => do
  let g ← getMainGoal
  let fvs ← g.withContext do
    let mut acc : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOf ``core.result.Result then acc := acc.push d.fvarId
    return acc
  let mut goals : List MVarId := [g]
  for fv in fvs do
    let mut ng : List MVarId := []
    for g' in goals do
      try
        let subs ← g'.cases fv
        ng := ng ++ (subs.toList.map (·.mvarId))
      catch _ => ng := ng ++ [g']
    goals := ng
  replaceMainGoal goals

/-- The residual leaves: case on the results and simplify. -/
macro "pre_res" : tactic => `(tactic| ((try subst_vars); pre_cases_res; all_goals (simp_all [PreOnlyA]; done)))

/-- Step through a body as P0's `p0_split` does. -/
macro "pre_steps" : tactic =>
  `(tactic| (repeat' (first | step | (simp only [bind_tc_ok, bind_ok]) | split | p0_cases_prod)))

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : Fl4ProofsA64.P1.LawfulStore st]

theorem sched.preemption_point.preA (hA : ArchTotal ar) (s : S) (a : A) :
    sched.preemption_point st ar s a ⦃ x => PreOnlyA x.1 ⦄ := by
  have hS : StoreTotal st := L.total
  unfold sched.preemption_point
  pre_steps
  all_goals (try pre_close)
  all_goals pre_res

attribute [local step] sched.preemption_point.preA

set_option maxHeartbeats 4000000 in
theorem cdt.finalise_slot_deferred.preA (hA : ArchTotal ar) (s : S) (a : A) (slot : obj.Slot) :
    cdt.finalise_slot_deferred st ar s a slot ⦃ x => PreOnlyA x.1 ⦄ := by
  have hS : StoreTotal st := L.total
  unfold cdt.finalise_slot_deferred cdt.finalise_slot_deferred_loop
  apply loop.spec_decr_nat (measure := fun x => match x with | (x0, x1, x2) => x2.val) (inv := fun _ => True)
  · rintro ⟨x0, x1, x2⟩ -
    unfold cdt.finalise_slot_deferred_loop.body
    pre_steps
    all_goals (try pre_close)
    all_goals pre_res
  · trivial

set_option maxHeartbeats 4000000 in
theorem cdt.revoke_loop.preA (hA : ArchTotal ar) (s : S) (a : A) (slot : obj.Slot) (fuel : U64)
    (hdel : ∀ s a slot, cdt.delete st ar s a slot true ⦃ x => PreOnlyA x.1 ⦄) :
    cdt.revoke_loop st ar s a slot fuel ⦃ x => PreOnlyA x.1 ⦄ := by
  have hS : StoreTotal st := L.total
  unfold cdt.revoke_loop
  apply loop.spec_decr_nat (measure := fun x => match x with | (x0, x1, x2) => x2.val) (inv := fun _ => True)
  · rintro ⟨x0, x1, x2⟩ -
    unfold cdt.revoke_loop.body
    pre_steps
    all_goals (try pre_close)
    all_goals pre_res
  · trivial

set_option maxHeartbeats 4000000 in
theorem cdt.delete_deferred.preA (hA : ArchTotal ar) (s : S) (a : A) (slot : obj.Slot) :
    cdt.delete_deferred st ar s a slot ⦃ x => PreOnlyA x.1 ⦄ := by
  have hS : StoreTotal st := L.total
  have hf := fun s a slot => cdt.finalise_slot_deferred.preA (st := st) hA s a slot
  unfold cdt.delete_deferred
  pre_steps
  all_goals (try pre_close)
  all_goals pre_res

set_option maxHeartbeats 16000000 in
theorem cdt.finalise_slot_immediate.preA (hA : ArchTotal ar) (s : S) (a : A) (slot : obj.Slot) :
    cdt.finalise_slot_immediate st ar s a slot ⦃ x => PreOnlyA x.1 ⦄ := by
  have hS : StoreTotal st := L.total
  have hdd := fun s a slot => cdt.delete_deferred.preA (st := st) hA s a slot
  unfold cdt.finalise_slot_immediate cdt.finalise_slot_immediate_loop
  apply loop.spec_decr_nat (measure := fun x => match x with | (x0, x1, x2) => x2.val) (inv := fun _ => True)
  · rintro ⟨x0, x1, x2⟩ -
    unfold cdt.finalise_slot_immediate_loop.body
    pre_steps
    all_goals (try pre_close)
    all_goals pre_res
  · trivial

set_option maxHeartbeats 4000000 in
theorem cdt.delete.preA (hA : ArchTotal ar) (s : S) (a : A) (slot : obj.Slot) (exposed : Bool) :
    cdt.delete st ar s a slot exposed ⦃ x => PreOnlyA x.1 ⦄ := by
  have hS : StoreTotal st := L.total
  have hfi := fun s a slot => cdt.finalise_slot_immediate.preA (st := st) hA s a slot
  have hdd := fun s a slot => cdt.delete_deferred.preA (st := st) hA s a slot
  unfold cdt.delete
  pre_steps
  all_goals (try pre_close)
  all_goals pre_res

theorem cdt.revoke.preA (hA : ArchTotal ar) (s : S) (a : A) (slot : obj.Slot) :
    cdt.revoke st ar s a slot ⦃ x => PreOnlyA x.1 ⦄ := by
  unfold cdt.revoke
  exact cdt.revoke_loop.preA hA s a slot _ fun s a slot => cdt.delete.preA hA s a slot true

end

end

end Fl4ProofsA64.P3
