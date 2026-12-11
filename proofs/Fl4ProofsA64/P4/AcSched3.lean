/-
P4 (DESIGN.md §9), S1, AArch64: **the schedule is a charge frame** (`IsFC` instances, continuing `P4/AcSched2`):
scheduler-field updates, the release queue, `possibleSwitchTo`, `rescheduleRequired`, `awaken`, the domain switch, the
thread selection, the scheduling-context switch and the timer reprogramming. `fl4Awaken` (TCB timers) is not here: it
is the one step that can signal a notification (`P4/AcTimer`). No premises.
-/
import Fl4ProofsA64.P4.AcSched2

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-! ### Scheduler-field updates -/

instance {α : Type} (a : α) : IsFC (NonDet.pure a : SMonad Z α) := ⟨FCOp.pure a⟩

instance (v : State Z → Bool) : IsFC (NonDet.modify (fun s : State Z => { s with reprogramTimer := v s }) : SMonad Z Unit) :=
  IsFC.modifyFields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => MachineKeep.refl _) (fun _ => rfl)
instance (v : State Z → Ticks) : IsFC (NonDet.modify (fun s : State Z => { s with consumedTime := v s }) : SMonad Z Unit) :=
  IsFC.modifyFields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => MachineKeep.refl _) (fun _ => rfl)
instance (v : State Z → ObjRef) : IsFC (NonDet.modify (fun s : State Z => { s with curThread := v s }) : SMonad Z Unit) :=
  IsFC.modifyFields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => MachineKeep.refl _) (fun _ => rfl)
instance (v : State Z → ObjRef) : IsFC (NonDet.modify (fun s : State Z => { s with curSc := v s }) : SMonad Z Unit) :=
  IsFC.modifyFields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => MachineKeep.refl _) (fun _ => rfl)

instance {α : Type} (f : α → SMonad Z Unit) (o : Option α) [h : ∀ a, IsFC (f a)] : IsFC (NonDet.maybeM f o) := by
  cases o <;> simp only [NonDet.maybeM] <;> infer_instance

/-! ### Machine operations that keep the visible state -/

theorem KeepOp.pure' {α : Type} (a : α) : KeepOp (Pure.pure a : NonDet MachineState α) := by
  intro ms b ms' h
  have : (b, ms') = (a, ms) := h
  simp only [Prod.mk.injEq] at this
  obtain ⟨-, rfl⟩ := this
  exact MachineKeep.refl _

theorem KeepOp.gets' {α : Type} (f : MachineState → α) : KeepOp (NonDet.gets f : NonDet MachineState α) := by
  intro ms b ms' h
  have : (b, ms') = (f ms, ms) := h
  simp only [Prod.mk.injEq] at this
  obtain ⟨-, rfl⟩ := this
  exact MachineKeep.refl _

theorem KeepOp.selectF' {α : Type} (S : Set α × Prop) : KeepOp (NonDet.selectF S : NonDet MachineState α) := by
  intro ms b ms' h
  obtain ⟨_, e⟩ := h
  have : ms' = ms := e
  subst this
  exact MachineKeep.refl _

theorem KeepOp.modifyRest (f : MachineStateRest → MachineStateRest) :
    KeepOp (NonDet.modify (fun s : MachineState => { s with machineStateRest := f s.machineStateRest }) :
      NonDet MachineState Unit) := by
  intro ms b ms' h
  have : (b, ms') = ((), { ms with machineStateRest := f ms.machineStateRest }) := h
  simp only [Prod.mk.injEq] at this
  obtain ⟨-, rfl⟩ := this
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem KeepOp.machineRestLift {α : Type} (f : MachineRestMonad α) : KeepOp (machineRestLift f) := by
  unfold Fl4SpecA64.machineRestLift
  refine KeepOp.bind (KeepOp.gets' _) fun mr => KeepOp.bind (KeepOp.selectF' _) fun p => ?_
  exact KeepOp.bind (KeepOp.modifyRest (fun _ => p.2)) fun _ => KeepOp.pure' _

instance (d : Word64) : Fact (KeepOp (setDeadline d)) := ⟨KeepOp.machineRestLift _⟩

/-! ### `selectF`, the extended state -/

theorem FCOp.selectF {α : Type} (S : Set α × Prop) : FCOp (NonDet.selectF S : SMonad Z α) := by
  intro s x hx
  obtain ⟨_, e⟩ := hx
  have : x.2 = s := e
  rw [this]
  exact FrameC.refl _

instance {α : Type} (S : Set α × Prop) : IsFC (NonDet.selectF S : SMonad Z α) := ⟨FCOp.selectF S⟩

instance (v : State Z → Z) : IsFC (NonDet.modify (fun s : State Z => { s with exst := v s }) : SMonad Z Unit) :=
  IsFC.modifyFields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => MachineKeep.refl _) (fun _ => rfl)

macro "fcInst" f:ident : tactic =>
  `(tactic| (unfold $f; (try simp only [letFun]); (try split) <;> infer_instance))

/-! ### Release queue, wake-ups, domain and thread selection -/

instance (u : Ticks) : IsFC (refillBudgetCheck u : SMonad Z Unit) := by unfold refillBudgetCheck; infer_instance
instance (l m u : Ticks) : IsFC (refillBudgetCheckWith l m u : SMonad Z Unit) := by
  unfold refillBudgetCheckWith; infer_instance
instance (u : Ticks) : IsFC (fl4RefillBudgetCheck u : SMonad Z Unit) := by unfold fl4RefillBudgetCheck; infer_instance
instance (o : Option ObjRef) (a b : Option Bool) : IsFC (ifCondRefillUnblockCheck o a b : SMonad Z Unit) := by
  unfold ifCondRefillUnblockCheck; infer_instance
instance : IsFC (commitTime : SMonad Z Unit) := by fcInst commitTime
instance : IsFC (fl4CommitTime : SMonad Z Unit) := by fcInst fl4CommitTime
instance (t : ObjRef) : IsFC (tcbReleaseEnqueue t : SMonad Z Unit) := by fcInst tcbReleaseEnqueue
instance (p : ObjRef) : IsFC (postpone p : SMonad Z Unit) := by fcInst postpone
instance : IsFC (rescheduleRequired : SMonad Z Unit) := by
  unfold rescheduleRequired
  try simp only [letFun]
  refine ⟨FCOp.bind (FCOp.gets _) fun action => ?_⟩
  split <;> exact (inferInstance : IsFC _).fc
instance (t : ObjRef) : IsFC (possibleSwitchTo t : SMonad Z Unit) := by fcInst possibleSwitchTo
instance : IsFC (tcbReleaseDequeue : SMonad Z Unit) := by fcInst tcbReleaseDequeue
instance : IsFC (awaken : SMonad Z Unit) := by fcInst awaken
instance : IsFC (checkDomainTime : SMonad Z Unit) := by fcInst checkDomainTime
instance (t : ObjRef) : IsFC (fl4SwitchToThread t : SMonad Z Unit) := by fcInst fl4SwitchToThread
instance : IsFC (fl4ChooseThread : SMonad Z Unit) := by fcInst fl4ChooseThread

end

end Fl4ProofsA64.P4
