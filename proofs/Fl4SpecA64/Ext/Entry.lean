import Fl4SpecA64.Ext.SchedTail
import Fl4SpecA64.Ext.IrqSignal
/-
FL4 difference (Fl4SpecA64/PORTING.md, "Ext boundary"): **the kernel entry with
FL4's AArch64 dispatcher**, the x86 port's `Fl4Spec/Ext/Entry.lean` over the
AArch64 dispatcher, with AArch64's 4-byte `svc` in the `FaultIP` write.

* `fl4HandleSyscallWith` factors the syscall cases over an invocation
  dispatcher. `fl4CallSerial` composes the exact local scheduler and
  post-activation guest check with the chosen entry body. Its fault bodies
  retain the full words delivered by FL4.
* `fl4HandleEvent rep` is l4v's `handle_event` (Syscall_A, `handleEvent`)
  with `handle_invocation` replaced by FL4's `fl4HandleInvocationR rep`
  (Ext/ReplyError over Ext/Invocation): the same substitution one level up.
  Other events use the FL4 timer guards and agree with l4v when the
  timestamp, budget bounds and timeout conversion agree
  (`fl4HandleEvent_other`).
* `fl4CallKernel limit timer rep` is l4v's `call_kernel` (`callKernel`) with
  `fl4HandleEvent rep` for `handleEvent`, `fl4PreemptionPathIrq` for
  `preemption_path` (the interrupt handling of `Ext/IrqSignal`, as
  `fl4HandleEvent`'s interrupt event) and FL4's local scheduler
  `fl4Schedule limit timer` (Ext/SchedTail, as `fl4Finish`) for `schedule`:
  FL4's `sched::schedule` fires the expired TCB timers (`fl4Awaken`) before
  the release-queue `awaken`, and never switches the VCPU on a thread switch.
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

/-- The syscall cases of l4v's `handle_event`. Combined calls receive
from the successor of a successful first phase. -/
def fl4HandleSyscallWith
    (invoke : Bool → Bool → Bool → Bool → CapRef → PMonad Z Unit)
    (yield : SMonad Z Unit) : Syscall → PMonad Z Unit
  | .sysSend => do
    let cptr ← NonDetE.liftE <| getCapReg cap_register
    invoke false true false false cptr
  | .sysNBSend => do
    let cptr ← NonDetE.liftE <| getCapReg cap_register
    invoke false false false false cptr
  | .sysCall => do
    let cptr ← NonDetE.liftE <| getCapReg cap_register
    invoke true true true false cptr
  | .sysRecv => withoutPreemption <| handleRecv true true
  | .sysYield => withoutPreemption yield
  | .sysReplyRecv => do
    let replyCptr ← withoutPreemption <| getCapReg replyRegister
    invoke false false true true replyCptr
    withoutPreemption <| handleRecv true true
  | .sysNBSendRecv => do
    let dest ← withoutPreemption <| getCapReg nbsendRecvDest
    invoke false false true true dest
    withoutPreemption <| handleRecv true true
  | .sysNBSendWait => do
    let replyCptr ← withoutPreemption <| getCapReg replyRegister
    invoke false false true true replyCptr
    withoutPreemption <| handleRecv true false
  | .sysWait => withoutPreemption <| handleRecv true false
  | .sysNBWait => withoutPreemption <| handleRecv false false
  | .sysNBRecv => withoutPreemption <| handleRecv false true

/-- The compatibility dispatcher uses the port's charge in Yield. -/
def fl4HandleSyscall (rep : Bool) : Syscall → PMonad Z Unit :=
  fl4HandleSyscallWith (fl4HandleInvocationR rep) handleYield

/-- `syscall::handle_yield` charges the current head and restores the
consumed total saved on entry. Both sums use the word type. -/
def fl4HandleYield : SMonad Z Unit := do
  let scPtr ← NonDet.gets fun s : State Z => s.curSc
  let sc ← getSchedContext scPtr
  let consumed ← NonDet.gets fun s : State Z => s.consumedTime
  let head ← getRefillHead scPtr
  fl4ChargeBudget head.rAmount false
  setScObjRef scConsumedUpdate scPtr (sc.scConsumed + consumed)

private theorem fl4ChargeWithoutTimeout_eq_l4v (used : Ticks)
    (limit : fl4MaxReleaseTime = MAX_RELEASE_TIME) (minimum : fl4MinBudget = MIN_BUDGET)
    (cap : fl4MaxConsumedTicks = maxTicksToUs) (conversion : Fl4TicksToUsLegacyAgree) :
    fl4ChargeBudget (Z := Z) used false = chargeBudget used false := by
  have refill : (fl4RefillBudgetCheck : Ticks → SMonad Z Unit) = refillBudgetCheck :=
    funext fun ticks => fl4RefillBudgetCheck_eq_l4v limit minimum ticks
  have sufficient : (fl4GetScRefillSufficient : ObjRef → Ticks → SMonad Z Bool) = getScRefillSufficient :=
    funext fun sc => funext fun ticks => fl4GetScRefillSufficient_eq_l4v minimum sc ticks
  have timeout : (@fl4HandleTimeout Z _) = handleTimeout :=
    funext fun t => funext fun f => fl4HandleTimeout_eq_l4v cap conversion t f
  have tail : fl4EndTimeslice (Z := Z) false = endTimeslice false := by
    unfold fl4EndTimeslice endTimeslice
    rw [sufficient, timeout] <;> rfl
  unfold fl4ChargeBudget fl4ChargeHead chargeBudget
  rw [refill, tail]

/-- Yield agrees with the port under the legacy charge agreements. -/
theorem fl4HandleYield_eq_l4v
    (limit : fl4MaxReleaseTime = MAX_RELEASE_TIME) (minimum : fl4MinBudget = MIN_BUDGET)
    (cap : fl4MaxConsumedTicks = maxTicksToUs) (conversion : Fl4TicksToUsLegacyAgree) :
    fl4HandleYield (Z := Z) = handleYield := by
  simp only [fl4HandleYield, handleYield, fl4ChargeWithoutTimeout_eq_l4v _ limit minimum cap conversion]

/-- The serial ABI cases after the budget check, with FL4's Yield charge. -/
def fl4DispatchSyscall
    (invoke : Bool → Bool → Bool → Bool → CapRef → PMonad Z Unit) : Syscall → PMonad Z Unit :=
  fl4HandleSyscallWith invoke fl4HandleYield

theorem fl4DispatchSyscall_eq_compat (rep : Bool)
    (limit : fl4MaxReleaseTime = MAX_RELEASE_TIME) (minimum : fl4MinBudget = MIN_BUDGET)
    (cap : fl4MaxConsumedTicks = maxTicksToUs) (conversion : Fl4TicksToUsLegacyAgree) :
    fl4DispatchSyscall (Z := Z) (fl4HandleInvocationR rep) = fl4HandleSyscall rep := by
  rw [fl4DispatchSyscall, fl4HandleSyscall, fl4HandleYield_eq_l4v limit minimum cap conversion]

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
    fl4MaybeHandleInterrupt false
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

/-- The non-syscall events agree with l4v under timer-limit agreement (and, for
the interrupt event, without GICv3: `Ext/IrqSignal`). -/
theorem fl4HandleEvent_other (rep : Bool) (ev : Event) (h : ∀ c, ev ≠ .syscallEvent c)
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME) (hmin : fl4MinBudget = MIN_BUDGET)
    (htime : fl4UpdateTimestamp (Z := Z) = updateTimeStamp)
    (hcap : fl4MaxConsumedTicks = maxTicksToUs) (hconv : Fl4TicksToUsLegacyAgree)
    (hgic : ev = .interrupt → config_ARM_GIC_V3 = false) :
    fl4HandleEvent (Z := Z) rep ev = handleEvent ev := by
  cases ev with
  | syscallEvent c => exact absurd rfl (h c)
  | interrupt => simp only [fl4HandleEvent, handleEvent, htime, fl4CheckBudget_eq_l4v hlimit hmin hcap hconv,
      fl4MaybeHandleInterrupt_eq_l4v (hgic rfl)]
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

/-- Settle consumption after a preempted invocation, then take and handle
the pending IRQ through the platform adapter. -/
def fl4PreemptionPath (pending : SMonad Z Unit) : SMonad Z Unit := do
  let ct ← NonDet.gets fun s : State Z => s.curThread
  let eligible ← NonDet.gets (schedulable ct)
  if eligible then do
    let _ ← fl4CheckBudget
    pure ()
  else do
    let csc ← NonDet.gets fun s : State Z => s.curSc
    let active ← getScActive csc
    if active then do
      let consumed ← NonDet.gets fun s : State Z => s.consumedTime
      fl4ChargeBudget consumed false
    else NonDet.modify fun s : State Z => { s with consumedTime := 0 }
  pending

theorem fl4PreemptionPath_eq_l4v
    (limit : fl4MaxReleaseTime = MAX_RELEASE_TIME) (minimum : fl4MinBudget = MIN_BUDGET)
    (cap : fl4MaxConsumedTicks = maxTicksToUs) (conversion : Fl4TicksToUsLegacyAgree) :
    fl4PreemptionPath (Z := Z) (maybeHandleInterrupt true) = preemptionPath := by
  simp only [fl4PreemptionPath, preemptionPath, fl4CheckBudget_eq_l4v limit minimum cap conversion,
    fl4ChargeWithoutTimeout_eq_l4v _ limit minimum cap conversion]

/-- The single preemption handler used by the serial dispatcher. -/
def fl4SettleDispatch (pending : SMonad Z Unit) (body : PMonad Z Unit) : SMonad Z Unit :=
  NonDetE.catch body fun _ => fl4PreemptionPath pending

/-- The serial core entry runs the preemption tail on an exceptional
invocation result and finishes once. -/
def fl4CallSerial (limit : Nat) (timer : State Z → Fl4TimerView)
    (pending : SMonad Z Unit) (body : PMonad Z Unit) : SMonad Z Unit := do
  fl4SettleDispatch pending body
  fl4Finish limit timer

/-- The API body has one entry budget check. -/
def fl4SerialSyscallBody
    (invoke : Bool → Bool → Bool → Bool → CapRef → PMonad Z Unit) (call : Syscall) :
    PMonad Z Unit := do
  let proceed ← NonDetE.liftE fl4BudgetOk
  NonDetE.whenE proceed (fl4DispatchSyscall invoke call)

/-- Common budget gate for user exceptions, VM faults and unknown syscalls. -/
def fl4BudgetFault (fault : Fault) : SMonad Z Unit := do
  let proceed ← fl4BudgetOk
  NonDet.when proceed <| do
    let ct ← NonDet.gets fun s : State Z => s.curThread
    handleFault ct fault

/-- The actual AArch64 VM fault words. The ESR is retained in full. -/
def fl4VmFault (addr esr : Word) : Fault :=
  .archFault (.vmFault addr [if (esr >>> 26) &&& 63 = 32 then 1 else 0, esr])

theorem fl4VmFault_eq_masked (addr esr : Word) (width : esr &&& mask 32 = esr) :
    fl4VmFault addr esr =
      .archFault (.vmFault addr [if (esr >>> 26) &&& 63 = 32 then 1 else 0, esr &&& mask 32]) := by
  rw [width]
  rfl

/-- The native synchronous slow vector uses the full shifted ESR to
choose FAR, the saved ELR, or the full-word UserException payload. -/
def fl4NativeSyncFault (esr far elr : Word) : Fault :=
  if esr >>> 26 = 0x24 then fl4VmFault far esr
  else if esr >>> 26 = 0x20 then fl4VmFault elr esr
  else .userException esr 0

theorem fl4UserException_eq_masked (number code : Word)
    (numberWidth : number &&& mask 32 = number) (codeWidth : code &&& mask 28 = code) :
    Fault.userException number code = .userException (number &&& mask 32) (code &&& mask 28) := by
  rw [numberWidth, codeWidth]

/-- An accepted IRQ uses the already observed interrupt and the plain
budget check. IRQ service continues even when the budget check fails. -/
def fl4AcceptedIrqBody (service : SMonad Z Unit) : SMonad Z Unit := do
  fl4UpdateTimestamp
  let _ ← fl4CheckBudget
  service

/-- l4v's `preemption_path` with `fl4MaybeHandleInterrupt` (`Ext/IrqSignal`). -/
def fl4PreemptionPathIrq : SMonad Z Unit := do
  let ct ← NonDet.gets fun s : State Z => s.curThread
  let sched ← NonDet.gets (schedulable ct)
  if sched then do
    let _ ← checkBudget
    pure ()
  else do
    let csc ← NonDet.gets fun s : State Z => s.curSc
    let active ← getScActive csc
    if active
    then do
      let consumed ← NonDet.gets fun s : State Z => s.consumedTime
      chargeBudget consumed false
    else NonDet.modify fun s : State Z => { s with consumedTime := 0 }
  fl4MaybeHandleInterrupt true

theorem fl4PreemptionPathIrq_eq_l4v (v2 : config_ARM_GIC_V3 = false) :
    fl4PreemptionPathIrq (Z := Z) = preemptionPath := by
  unfold fl4PreemptionPathIrq preemptionPath
  simp only [fl4MaybeHandleInterrupt_eq_l4v v2]

/-- l4v's `call_kernel` with `fl4HandleEvent rep`, `fl4PreemptionPathIrq` for
`preemption_path`, and FL4's local scheduler (`fl4Schedule`, Ext/SchedTail) for
`schedule`. -/
def fl4CallKernel (limit : Nat) (timer : State Z → Fl4TimerView) (rep : Bool) (ev : Event) : SMonad Z Unit := do
  let _ ← ExceptT.run <| NonDetE.handleE (fl4HandleEvent rep ev) (fun _ => withoutPreemption fl4PreemptionPathIrq)
  fl4Schedule limit timer
  fl4FinishAfterSchedule

/-- The `FaultIP := NextIP - 4` write of FL4's `handle_syscall` on a thread
(the context that l4v's `kernel_entry` installs). -/
def fl4SyscallFaultIP (thread : ObjRef) : SMonad Z Unit :=
  asUser thread (NonDet.bind (getRegister nextInstructionRegister)
    (fun n => setRegister faultRegister (n - 4)))

/-- The known, untrapped syscall entry on the serial general path. -/
def fl4SerialSyscallEntry (limit : Nat) (timer : State Z → Fl4TimerView)
    (pending : SMonad Z Unit)
    (invoke : Bool → Bool → Bool → Bool → CapRef → PMonad Z Unit) (call : Syscall) :
    SMonad Z Unit := do
  let ct ← NonDet.gets fun s : State Z => s.curThread
  fl4SyscallFaultIP ct
  fl4CallSerial limit timer pending (fl4SerialSyscallBody invoke call)

/-- **A guest exit of an `ARMVCPURun`** (FL4's AArch64 entry, the current
thread in `TS_RUNNING_VM`): `fl4HandleVcpuRunExit` (Ext/ARMVCPURun), then
FL4's `finish` (`fl4Schedule`, the activation). -/
def fl4CallKernelRunExit (limit : Nat) (timer : State Z → Fl4TimerView) (e : RunExit) : SMonad Z Unit := do
  fl4HandleVcpuRunExit e
  fl4Schedule limit timer
  fl4FinishAfterSchedule

/-- **The syscall entry** (the module docstring): the `FaultIP` write on the
current thread, then `fl4CallKernel rep (.syscallEvent c)`. -/
def fl4KernelEntrySyscall (limit : Nat) (timer : State Z → Fl4TimerView) (rep : Bool) (c : Syscall) :
    SMonad Z Unit := do
  let ct ← NonDet.gets fun s : State Z => s.curThread
  fl4SyscallFaultIP ct
  fl4CallKernel limit timer rep (.syscallEvent c)

end

end

end Fl4SpecA64
