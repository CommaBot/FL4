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
import Fl4ProofsA64.P3.ExtPresWit2A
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

/-- `fl4CallKernel` on an event that is not a syscall: the handler (with its preemption tail), the scheduler and the
activation each keep `NE`. -/
theorem epk_callKernel_other (limit : Nat) (timer : State Unit → Fl4TimerView) (rep : Bool) (ev : Event)
    (h : ∀ c, ev ≠ .syscallEvent c) : PresR NeR (fl4CallKernel (Z := Unit) limit timer rep ev) := by
  unfold fl4CallKernel
  refine PresR.bind (epv_PresE_handleE (epk_event_other rep ev h) (fun _ => PresE.lift PI.pres)) (fun _ => ?_)
  pi

/-- **No thread of an `NE` state runs a guest**: a guest exit (`fl4CallKernelRunExit`) cannot occur. -/
theorem epk_runExit_vac {σ : State Unit} (hN : NE σ)
    (hrun : ∃ tcb, σ.kheap σ.curThread = some (.tcb tcb) ∧ tcb.tcbState = .ext .runningVM) : False := by
  obtain ⟨tcb, h1, h2⟩ := hrun
  exact ((hN.1 _ _ h1).2.2.2 tcb rfl).2.2 h2

/-- The kernel-entry bodies other than a syscall and a guest exit. -/
theorem epk_kOp_other (ev : KEventA) (h1 : ∀ n r c, ev ≠ .syscall n r c) (h2 : ∀ e op, ev ≠ .guest e op)
    (hs : ∀ irq s, ev = .interrupt irq s → PresR NeR s) : PresR NeR (kOpA ev) := by
  cases ev with
  | syscall n r c => exact absurd rfl (h1 n r c)
  | userException n c => unfold kOpA; pi
  | vmFault a e => unfold kOpA; pi
  | interrupt irq s =>
    haveI : PI NeR s := ⟨hs irq s rfl⟩
    unfold kOpA; pi
  | guest e op => exact absurd rfl (h2 e op)
  | unknownSyscall n f => unfold kOpA; pi

/-! ## FL4's own invocations -/

instance epk_notExt_frame (r : ObjRef) (R : CapRights) (sz : VMPageSize) (d : Bool) (m : Option (Asid × VSpaceRef)) :
    NotExtC (.archObjectCap (.frameCap r R sz d m)) := ⟨fun h => h⟩

theorem epk_invokeFl4Tcb (i : Fl4TcbInvocation) : PresE NeR (invokeFl4Tcb (Z := Unit) i) := by
  cases i <;> unfold invokeFl4Tcb <;> epie

theorem epk_invokeFl4IrqControl (i : Fl4IrqControlInvocation) : PresE NeR (invokeFl4IrqControl (Z := Unit) i) := by
  cases i with
  | spec i => exact epc_invokeIrqControl i
  | triggerCore irq d s tr cpu => unfold invokeFl4IrqControl; epie
  | msi irq d s dev ev cpu => unfold invokeFl4IrqControl; epie

theorem epk_performDeriveSubframe (iv : Fl4SubframeInvocation) : PresR NeR (performDeriveSubframe (Z := Unit) iv) := by
  unfold performDeriveSubframe; pi

end

end Fl4ProofsA64.P3.Sched
