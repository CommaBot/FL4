import Fl4SpecA64.Ext.SchedTail
/-
FL4 difference (Fl4SpecA64/PORTING.md, "Ext boundary"): **the kernel entry with
FL4's AArch64 dispatcher**, the x86 port's `Fl4Spec/Ext/Entry.lean` over the
AArch64 dispatcher, with AArch64's 4-byte `svc` in the `FaultIP` write.

* `fl4HandleEvent rep` is l4v's `handle_event` (Syscall_A, `handleEvent`)
  with `handle_invocation` replaced by FL4's `fl4HandleInvocationR rep`
  (Ext/ReplyError over Ext/Invocation): the same substitution one level up.
  Other events use the FL4 timer guards and agree with l4v when the
  timestamp, budget bounds and timeout conversion agree
  (`fl4HandleEvent_other`).
* `fl4CallKernel rep` is l4v's `call_kernel` (`callKernel`) with
  `fl4HandleEvent rep` for `handleEvent` and FL4's TCB timer step
  `fl4Awaken` (Ext/Timer, l4h 0003) before `schedule`: FL4's
  `sched::schedule` first runs `sched::awaken`, which fires the expired TCB
  timers (`timer::fire`) before l4v's release-queue `awaken`.
* `fl4ActivateThread` completes a live YieldTo before inspecting the
  thread state, including `TS_RUNNING_VM`. Both finish paths then call
  `fl4VcpuCheck` on the current thread.
* `fl4CallKernelRunExit e`: a guest exit of an `ARMVCPURun` (the guest's
  VM fault, VCPU fault, VGIC maintenance or VPPI while the current thread is
  in `TS_RUNNING_VM`; FL4 `syscall::handle_vcpu_run_exit` /
  `handle_vcpu_run_vppi`, then `finish`), `Ext/ARMVCPURun`'s
  `fl4HandleVcpuRunExit`.
* `fl4KernelEntrySyscall rep c`: the syscall entry. FL4's `handle_syscall`
  first writes the current thread's `FaultIP` register := `NextIP - 4` (the
  `svc` instruction is four bytes long, `syscall_insn_len!` on AArch64), so that a restarted thread
  re-executes the syscall. l4v has no such write in `call_kernel`: ADT_A's
  `kernel_entry` installs the user context in which this is already done
  (`thread_set (tcb_arch := arch_tcb_context_set tc)` before `call_kernel`,
  the C kernel's AArch64 `c_handle_syscall` / the trap entry's saved
  `FaultIP`). The definition is that register write on
  the current thread followed by `fl4CallKernel rep (.syscallEvent c)`.

The ported modules are not changed.
-/
import Fl4SpecA64.Ext.ReplyError
import Fl4SpecA64.Ext.Timer

namespace Fl4SpecA64

open Fl4Spec
open Classical

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-- The `match call` of l4v's `handle_event` with FL4's dispatcher
`fl4HandleInvocationR rep` for `handleInvocation`. -/
def fl4HandleSyscall (rep : Bool) : Syscall → PMonad Z Unit
  | .sysSend => do
    let cptr ← NonDetE.liftE <| getCapReg cap_register
    fl4HandleInvocationR rep false true false false cptr
  | .sysNBSend => do
    let cptr ← NonDetE.liftE <| getCapReg cap_register
    fl4HandleInvocationR rep false false false false cptr
  | .sysCall => do
    let cptr ← NonDetE.liftE <| getCapReg cap_register
    fl4HandleInvocationR rep true true true false cptr
  | .sysRecv => withoutPreemption <| handleRecv true true
  | .sysYield => withoutPreemption handleYield
  | .sysReplyRecv => do
    let replyCptr ← withoutPreemption <| getCapReg replyRegister
    fl4HandleInvocationR rep false false true true replyCptr
    withoutPreemption <| handleRecv true true
  | .sysNBSendRecv => do
    let dest ← withoutPreemption <| getCapReg nbsendRecvDest
    fl4HandleInvocationR rep false false true true dest
    withoutPreemption <| handleRecv true true
  | .sysNBSendWait => do
    let replyCptr ← withoutPreemption <| getCapReg replyRegister
    fl4HandleInvocationR rep false false true true replyCptr
    withoutPreemption <| handleRecv true false
  | .sysWait => withoutPreemption <| handleRecv true false
  | .sysNBWait => withoutPreemption <| handleRecv false false
  | .sysNBRecv => withoutPreemption <| handleRecv false true

/-- The kernel event uses FL4's budget check and syscall dispatcher. -/
def fl4HandleEvent (rep : Bool) : Event → PMonad Z Unit
  | .syscallEvent call => do
    let restart ← NonDetE.liftE fl4BudgetOk
    NonDetE.whenE restart (fl4HandleSyscall rep call)
  | .unknownSyscall n => withoutPreemption <| do
    fl4UpdateTimestamp
    let restart ← fl4CheckBudgetRestart
    NonDet.when restart <| do
      let thread ← NonDet.gets fun s : State Z => s.curThread
      handleFault thread <| .unknownSyscallException <| BitVec.ofNat 64 n
  | .userLevelFault w1 w2 => withoutPreemption <| do
    fl4UpdateTimestamp
    let restart ← fl4CheckBudgetRestart
    NonDet.when restart <| do
      let thread ← NonDet.gets fun s : State Z => s.curThread
      handleFault thread <| .userException (w1 &&& mask 32) (w2 &&& mask 28)
  | .interrupt => withoutPreemption <| do
    fl4UpdateTimestamp
    let _ ← fl4CheckBudget
    maybeHandleInterrupt false
  | .vmFaultEvent faultType => withoutPreemption <| do
    fl4UpdateTimestamp
    let restart ← fl4CheckBudgetRestart
    NonDet.when restart <| do
      let thread ← NonDet.gets fun s : State Z => s.curThread
      NonDetE.catch (handleVmFault thread faultType) (handleFault thread)
  | .hypervisorEvent hypfaultType => withoutPreemption <| do
    fl4UpdateTimestamp
    let restart ← fl4CheckBudgetRestart
    NonDet.when restart <| do
      let thread ← NonDet.gets fun s : State Z => s.curThread
      handleHypervisorFault thread hypfaultType

/-- The non-syscall events agree with l4v under timer-limit agreement. -/
theorem fl4HandleEvent_other (rep : Bool) (ev : Event) (h : ∀ c, ev ≠ .syscallEvent c)
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME) (hmin : fl4MinBudget = MIN_BUDGET)
    (htime : fl4UpdateTimestamp (Z := Z) = updateTimeStamp)
    (hcap : fl4MaxConsumedTicks = maxTicksToUs) (hconv : Fl4TicksToUsLegacyAgree) :
    fl4HandleEvent (Z := Z) rep ev = handleEvent ev := by
  cases ev with
  | syscallEvent c => exact absurd rfl (h c)
  | _ => simp only [fl4HandleEvent, handleEvent, htime, fl4CheckBudgetRestart_eq_l4v hlimit hmin hcap hconv,
      fl4CheckBudget_eq_l4v hlimit hmin hcap hconv]

def fl4ActivateState (ct : ObjRef) : SMonad Z Unit := do
  let st ← getThreadState ct
  match st with
  | .running | .ext .runningVM => return ()
  | .restart => do
    let pc ← asUser ct getRestartPC
    asUser ct <| setNextPC pc
    setThreadState ct .running
  | .idleThreadState => archActivateIdleThread ct
  | _ => NonDet.fail

/-- Complete YieldTo before dispatching every thread state, including
RunningVM. -/
def fl4ActivateThread : SMonad Z Unit := do
  let ct ← NonDet.gets fun s : State Z => s.curThread
  let yt ← getTcbObjRef Tcb.tcbYieldTo ct
  NonDet.when (yt ≠ none) (fl4CompleteYieldTo ct)
  fl4ActivateState ct

/-- The selected thread first completes YieldTo and activates. Then the
guest check uses the state left by that activation. -/
def fl4FinishAfterSchedule : SMonad Z Unit := do
  fl4ActivateThread
  let ct ← NonDet.gets fun s : State Z => s.curThread
  fl4VcpuCheck ct

/-- FL4's local syscall and interrupt finish with the domain-table bound
and the current core's timer observations. -/
def fl4Finish (limit : Nat) (timer : State Z → Fl4TimerView) : SMonad Z Unit := do
  fl4Schedule limit timer
  fl4FinishAfterSchedule

/-- l4v's `call_kernel` with `fl4HandleEvent rep`, and FL4's TCB timers
(`fl4Awaken`, Ext/Timer) before `schedule`. -/
def fl4CallKernel (rep : Bool) (ev : Event) : SMonad Z Unit := do
  let _ ← ExceptT.run <| NonDetE.handleE (fl4HandleEvent rep ev) (fun _ => withoutPreemption preemptionPath)
  fl4Awaken
  schedule
  fl4FinishAfterSchedule

/-- The `FaultIP := NextIP - 4` write of FL4's `handle_syscall` on a thread
(the context that l4v's `kernel_entry` installs). -/
def fl4SyscallFaultIP (thread : ObjRef) : SMonad Z Unit :=
  asUser thread (NonDet.bind (getRegister nextInstructionRegister)
    (fun n => setRegister faultRegister (n - 4)))

/-- **A guest exit of an `ARMVCPURun`** (FL4's AArch64 entry, the current
thread in `TS_RUNNING_VM`): `fl4HandleVcpuRunExit` (Ext/ARMVCPURun), then
FL4's `finish` (`fl4Awaken`, `schedule`, the activation). -/
def fl4CallKernelRunExit (e : RunExit) : SMonad Z Unit := do
  fl4HandleVcpuRunExit e
  fl4Awaken
  schedule
  fl4FinishAfterSchedule

/-- **The syscall entry** (the module docstring): the `FaultIP` write on the
current thread, then `fl4CallKernel rep (.syscallEvent c)`. -/
def fl4KernelEntrySyscall (rep : Bool) (c : Syscall) : SMonad Z Unit := do
  let ct ← NonDet.gets fun s : State Z => s.curThread
  fl4SyscallFaultIP ct
  fl4CallKernel rep (.syscallEvent c)

end

end

end Fl4SpecA64
