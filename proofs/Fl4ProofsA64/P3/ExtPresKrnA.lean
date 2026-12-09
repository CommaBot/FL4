/-
P3x (aarch64, W10-S5 V2, stage S4): **`NE` across the kernel entry** (the closing step of V2).

* `CapInsertOk` (S1's one instance hypothesis) is discharged from S2's `epc_capInsert`.
* The event arms that need no invocation: `handleRecv`, the user-fault, unknown-syscall, VM-fault, hypervisor and
  interrupt events, the budget-fault and preemption paths, `fl4Finish`.

Named premises: none beyond `NE σ`. No [J] / [P] / [W]. New module.
-/
import Fl4ProofsA64.P3.ExtPresVmA
import Fl4ProofsA64.P3.ExtPresCapA
import Fl4ProofsA64.P3.ExtPresTcbA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

instance epk_capInsertOk : CapInsertOk :=
  ⟨fun c s d h => haveI : NotExtC c := ⟨h⟩; epc_capInsert c s d⟩

/-! ## Receive, faults, preemption, finish -/

instance epk_receiveSignalBlocked (t n : ObjRef) (b : Bool) : PI NeR (receiveSignalBlocked (Z := Unit) t n b) :=
  ⟨by unfold receiveSignalBlocked; pi⟩
instance epk_receiveSignal (t : ObjRef) (c : Cap) (b : Bool) : PI NeR (receiveSignal (Z := Unit) t c b) :=
  ⟨by unfold receiveSignal; pi⟩

instance epk_handleRecv (b c : Bool) : PI NeR (handleRecv (Z := Unit) b c) :=
  ⟨by unfold handleRecv; epie⟩

instance epk_fl4SyscallFaultIP (t : ObjRef) : PI NeR (fl4SyscallFaultIP (Z := Unit) t) :=
  ⟨by unfold fl4SyscallFaultIP; pi⟩
instance epk_fl4BudgetFault (f : Fault) : PI NeR (fl4BudgetFault (Z := Unit) f) :=
  ⟨by unfold fl4BudgetFault; pi⟩
instance epk_fl4AcceptedIrqBody (s : SMonad Unit Unit) [PI NeR s] : PI NeR (fl4AcceptedIrqBody (Z := Unit) s) :=
  ⟨by unfold fl4AcceptedIrqBody; pi⟩
instance epk_fl4PreemptionPathIrq : PI NeR (fl4PreemptionPathIrq (Z := Unit)) :=
  ⟨by unfold fl4PreemptionPathIrq; pi⟩
instance epk_fl4PreemptionPath (s : SMonad Unit Unit) [PI NeR s] : PI NeR (fl4PreemptionPath (Z := Unit) s) :=
  ⟨by unfold fl4PreemptionPath; pi⟩
instance epk_fl4Finish (limit : Nat) (timer : State Unit → Fl4TimerView) : PI NeR (fl4Finish (Z := Unit) limit timer) :=
  ⟨by unfold fl4Finish; pi⟩

/-! ## The events that carry no invocation -/

set_option maxHeartbeats 4000000 in
instance epk_handleVmFault (t : ObjRef) (f : VMFaultType) : PIE NeR (handleVmFault (Z := Unit) t f) :=
  ⟨by cases f <;> unfold handleVmFault <;> epie⟩
instance epk_handleHypervisorFault (t : Word) (f : HypFaultType) : PI NeR (handleHypervisorFault (Z := Unit) t f) :=
  ⟨by cases f <;> unfold handleHypervisorFault <;> pi⟩

/-- The events other than a syscall (user fault, unknown syscall, interrupt, VM fault, hypervisor event). -/
theorem epk_event_other (rep : Bool) (ev : Event) (h : ∀ c, ev ≠ .syscallEvent c) :
    PresE NeR (fl4HandleEvent (Z := Unit) rep ev) := by
  cases ev with
  | syscallEvent c => exact absurd rfl (h c)
  | unknownSyscall n => unfold fl4HandleEvent; epie
  | userLevelFault a b => unfold fl4HandleEvent; epie
  | interrupt => unfold fl4HandleEvent; epie
  | vmFaultEvent f => unfold fl4HandleEvent; epie
  | hypervisorEvent f => unfold fl4HandleEvent; epie

end

end Fl4ProofsA64.P3.Sched
