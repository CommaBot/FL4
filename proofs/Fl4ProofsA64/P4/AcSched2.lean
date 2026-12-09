/-
P4 (DESIGN.md §9), S1, AArch64: **the refill library and the queue-driven scheduler functions are charge frames**
(`IsFC` instances, continuing `P4/AcSched`). The scheduling-context writes are `updateSchedContext` with a function
that keeps every field except refills, consumed time and refill maximum (`ChargeEq`), recognised by `Fact` instances.
No premises.
-/
import Fl4ProofsA64.P4.AcSched

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-! ### Scheduling-context writes -/

instance (ptr : ObjRef) (f : SchedContext → SchedContext) [h : Fact (∀ sc, ChargeEq sc (f sc))] :
    IsFC (updateSchedContext ptr f : SMonad Z Unit) := ⟨FCOp.updateSchedContext ptr f h.out⟩

instance (g : List Refill → List Refill) : Fact (∀ sc, ChargeEq sc (scRefillsUpdate g sc)) :=
  ⟨fun sc => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
instance (g : Ticks → Ticks) : Fact (∀ sc, ChargeEq sc (scConsumedUpdate g sc)) :=
  ⟨fun sc => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
instance (g : Nat → Nat) : Fact (∀ sc, ChargeEq sc (scRefillMaxUpdate g sc)) :=
  ⟨fun sc => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
instance (h : SchedContext → Ticks) : Fact (∀ sc, ChargeEq sc { sc with scConsumed := h sc }) :=
  ⟨fun sc => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ### Refills -/

instance (p : ObjRef) : IsFC (refillPopHead p : SMonad Z Refill) := by unfold refillPopHead; infer_instance
instance (p : ObjRef) (f : Refill → Refill) : IsFC (updateRefillHd p f : SMonad Z Unit) := by
  unfold updateRefillHd; infer_instance
instance (p : ObjRef) (f : Refill → Refill) : IsFC (updateRefillTl p f : SMonad Z Unit) := by
  unfold updateRefillTl; infer_instance
instance (p : ObjRef) (r : Refill) : IsFC (refillAddTail p r : SMonad Z Unit) := by
  unfold refillAddTail; infer_instance
instance (p : ObjRef) : IsFC (refillSize p : SMonad Z Nat) := by unfold refillSize; infer_instance
instance (p : ObjRef) : IsFC (refillSingle p : SMonad Z Bool) := by unfold refillSingle; infer_instance
instance (p : ObjRef) : IsFC (refillFull p : SMonad Z Bool) := by unfold refillFull; infer_instance
instance (p : ObjRef) : IsFC (mergeOverlappingRefills p : SMonad Z Unit) := by
  unfold mergeOverlappingRefills; infer_instance
instance (p : ObjRef) : IsFC (refillHeadOverlappingLoop p : SMonad Z Unit) := by
  unfold refillHeadOverlappingLoop; infer_instance
instance (p : ObjRef) : IsFC (mergeNonoverlappingHeadRefill p : SMonad Z Unit) := by
  unfold mergeNonoverlappingHeadRefill; infer_instance
instance (p : ObjRef) : IsFC (headInsufficientLoop p : SMonad Z Unit) := by
  unfold headInsufficientLoop; infer_instance
instance (m : Ticks) (p : ObjRef) : IsFC (headInsufficientLoopWith m p : SMonad Z Unit) := by
  unfold headInsufficientLoopWith; infer_instance
instance (p : ObjRef) (r : Refill) : IsFC (scheduleUsed p r : SMonad Z Unit) := by
  unfold scheduleUsed; infer_instance
instance (p : ObjRef) (u : Ticks) : IsFC (chargeEntireHeadRefill p u : SMonad Z Ticks) := by
  unfold chargeEntireHeadRefill; simp only [letFun]; infer_instance
instance (p : ObjRef) (u : Ticks) : IsFC (handleOverrun p u : SMonad Z Ticks) := by
  unfold handleOverrun; infer_instance
instance (l : Ticks) (p : ObjRef) (u : Ticks) : IsFC (handleOverrunWith l p u : SMonad Z Ticks) := by
  unfold handleOverrunWith; infer_instance
instance (u : Ticks) : IsFC (refillBudgetCheckRoundRobin u : SMonad Z Unit) := by
  unfold refillBudgetCheckRoundRobin; infer_instance
instance (p : ObjRef) : IsFC (refillUnblockCheck p : SMonad Z Unit) := by
  have : IsFC (NonDet.modify (fun s : State Z => { s with reprogramTimer := true }) : SMonad Z Unit) :=
    IsFC.modifyFields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => MachineKeep.refl _) (fun _ => rfl)
  unfold refillUnblockCheck; infer_instance

/-! ### Release queue and wake-ups -/

instance {α β : Type} [Nonempty β] (t : α) (ts : List α) (f : α → RMonad Z β) (R : β → β → Prop) :
    IsFC (orderedInsert t ts f R : SMonad Z (List α)) := by unfold orderedInsert; infer_instance
instance (t : ObjRef) (qs : List ObjRef) : IsFC (readyTimesAppend t qs : SMonad Z (List ObjRef)) := by
  unfold readyTimesAppend; infer_instance

end

end Fl4ProofsA64.P4
