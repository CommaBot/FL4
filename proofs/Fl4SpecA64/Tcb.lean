/-
Thread control: TCB invocations, message register copying, domains, and the
AArch64 arch fault messages (MCS).

Ports, in theory order:
- `spec/abstract/Tcb_A`;
- `spec/abstract/AARCH64/ArchFault_A`.

The Tcb_A part is a near-copy of the x86 port's `Fl4Spec/Tcb.lean` (generic;
Fl4SpecA64/PORTING.md). AARCH64/ArchTcb_A is in `AARCH64/VCPU` (l4v: FPU_A →
ArchTcb_A → VCPUAcc_A). The ArchFault_A part is written from AARCH64/ArchFault_A.
-/
import Fl4SpecA64.Schedule

namespace Fl4SpecA64

open Fl4Spec
open Classical

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-! ## Tcb_A: activating threads -/

/-- l4v: Tcb_A.restart: reactivate a thread that is not running. -/
def restart (thread : ObjRef) : SMonad Z Unit := do
  let state ← getThreadState thread
  let scOpt ← getTcbObjRef Tcb.tcbSchedContext thread
  NonDet.when (¬runnable state ∧ ¬idle state) <| do
    cancelIpc thread
    setThreadState thread .restart
    ifSporadicCurScTestRefillUnblockCheck scOpt
    NonDet.maybeM schedContextResume scOpt
    testPossibleSwitchTo thread

/-- l4v: Tcb_A.activate_thread: before returning to user mode, a restarted
thread's program counter is set back to the operation it was performing. -/
def activateThread : SMonad Z Unit := do
  let thread ← NonDet.gets fun s : State Z => s.curThread
  let ytOpt ← getTcbObjRef Tcb.tcbYieldTo thread
  NonDet.when (ytOpt ≠ none) <| completeYieldTo thread
  let state ← getThreadState thread
  match state with
  | .running => return ()
  | .restart => do
      let pc ← asUser thread getRestartPC
      asUser thread <| setNextPC pc
      setThreadState thread .running
  | .idleThreadState => archActivateIdleThread thread
  | _ => NonDet.fail

/-! ## Tcb_A: thread message formats -/

/-- l4v: Tcb_A.load_word_offs. -/
def loadWordOffs (ptr : ObjRef) (offs : Nat) : SMonad Z Word :=
  doMachineOp <| loadWord (ptr + BitVec.ofNat 64 (offs * wordSize))

/-- l4v: Tcb_A.load_word_offs_word. -/
def loadWordOffsWord (ptr : ObjRef) (offs : Data) : SMonad Z Word :=
  doMachineOp <| loadWord (ptr + offs * BitVec.ofNat 64 wordSize)

/-- l4v: Tcb_A.copy_mrs: copy message registers from one thread to another. -/
def copyMrs (sender : ObjRef) (sbuf : Option ObjRef) (receiver : ObjRef) (rbuf : Option ObjRef)
    (n : LengthType) : SMonad Z LengthType := do
  let hardwareMrs ← pure (msg_registers.take (unat n))
  let _ ← NonDet.mapM (fun r => do
      let v ← asUser sender <| getRegister r
      asUser receiver <| setRegister r v) hardwareMrs
  let bufMrs ← match sbuf, rbuf with
    | some sbPtr, some rbPtr =>
        NonDet.mapM (fun x => do
            let v ← loadWordOffs sbPtr x
            storeWordOffs rbPtr x v)
          (List.range' (msg_registers.length + 1) (unat n + 1 - (msg_registers.length + 1)))
    | _, _ => pure []
  return min n (natToLen (hardwareMrs.length + bufMrs.length))

end

/-- l4v: Tcb_A.get_tcb_ctable_ptr. -/
def getTcbCtablePtr (tcbRef : ObjRef) : CslotPtr := (tcbRef, tcbCnodeIndex 0)

/-- l4v: Tcb_A.get_tcb_vtable_ptr. -/
def getTcbVtablePtr (tcbRef : ObjRef) : CslotPtr := (tcbRef, tcbCnodeIndex 1)

/-- l4v: Tcb_A.get_tcb_fault_handler_ptr. -/
def getTcbFaultHandlerPtr (tcbRef : ObjRef) : CslotPtr := (tcbRef, tcbCnodeIndex 3)

/-- l4v: Tcb_A.get_tcb_timeout_handler_ptr. -/
def getTcbTimeoutHandlerPtr (tcbRef : ObjRef) : CslotPtr := (tcbRef, tcbCnodeIndex 4)

section
variable {Z : Type} [StateExt Z]

/-- l4v: Tcb_A.option_update_thread. -/
def optionUpdateThread {α : Type} (thread : ObjRef) (fn : α → Tcb → Tcb) : Option α → SMonad Z Unit
  | none => return ()
  | some v => threadSet (fn v) thread

/-- l4v: Tcb_A.check_cap_at: run `m` only if a related cap is still at the
slot (before `cap_insert`, in case the would-be parent was moved or
deleted). -/
def checkCapAt (cap : Cap) (slot : CslotPtr) (m : SMonad Z Unit) : SMonad Z Unit := do
  let cap' ← getCap slot
  NonDet.when (sameObjectAs cap cap') m

/-- l4v: Tcb_A.bind_notification. -/
def bindNotification (tcbptr ntfnptr : ObjRef) : SMonad Z Unit := do
  setNtfnObjRef ntfnBoundTcbUpdate ntfnptr (some tcbptr)
  setTcbObjRef tcbBoundNotificationUpdate tcbptr (some ntfnptr)

/-- l4v: Tcb_A.install_tcb_cap. -/
def installTcbCap (target : ObjRef) (slot : CslotPtr) (n : Nat) (slotOpt : Option (Cap × CslotPtr)) :
    PMonad Z Unit :=
  match slotOpt with
  | none => NonDetE.returnOk ()
  | some (newCap, srcSlot) => do
    capDelete (target, tcbCnodeIndex n)
    NonDetE.unlessE (newCap = .nullCap) <|
      NonDetE.liftE <| checkCapAt newCap srcSlot
        <| checkCapAt (.threadCap target) slot
        <| capInsert newCap srcSlot (target, tcbCnodeIndex n)

/-- l4v: Tcb_A.install_tcb_frame_cap. -/
def installTcbFrameCap (target : ObjRef) (slot : CslotPtr)
    (buffer : Option (VSpaceRef × Option (Cap × CslotPtr))) : PMonad Z Unit :=
  match buffer with
  | none => NonDetE.returnOk ()
  | some (ptr, frame) => do
    capDelete (target, tcbCnodeIndex 2)
    NonDetE.liftE <| threadSet (fun t => { t with tcbIpcBuffer := ptr }) target
    NonDetE.liftE <| match frame with
      | none => return ()
      | some (newCap, srcSlot) =>
          checkCapAt newCap srcSlot
            <| checkCapAt (.threadCap target) slot
            <| capInsert newCap srcSlot (target, tcbCnodeIndex 2)
    let cur ← NonDetE.liftE <| NonDet.gets fun s : State Z => s.curThread
    NonDetE.liftE <| NonDet.when (target = cur) rescheduleRequired

/-- l4v: Tcb_A.invoke_tcb: suspend, resume or reconfigure a thread, or copy
registers into, out of or between threads. -/
def invokeTcb : TcbInvocation → PMonad Z (List Data)
  | .suspend thread => NonDetE.liftE (do suspend thread; return [])
  | .resume thread => NonDetE.liftE (do restart thread; return [])
  | .threadControlCaps target slot faultHandler timeoutHandler croot vroot buffer => do
      installTcbCap target slot 3 faultHandler
      installTcbCap target slot 4 timeoutHandler
      installTcbCap target slot 0 croot
      installTcbCap target slot 1 vroot
      installTcbFrameCap target slot buffer
      NonDetE.returnOk []
  | .threadControlSched target slot faultHandler mcp priority sc => do
      installTcbCap target slot 3 faultHandler
      NonDetE.liftE <| NonDet.maybeM (fun (newmcp, _) => setMcpriority target newmcp) mcp
      NonDetE.liftE <| NonDet.maybeM (fun (prio, _) => setPriority target prio) priority
      NonDetE.liftE <| NonDet.maybeM (fun scopt =>
          match scopt with
          | none => do
              let scPtrOpt ← getTcbObjRef Tcb.tcbSchedContext target
              let scPtr ← NonDet.assertOpt scPtrOpt
              schedContextUnbindTcb scPtr
          | some scPtr => schedContextBindTcb scPtr target) sc
      NonDetE.returnOk []
  | .copyRegisters dest src suspendSource resumeTarget transferFrame transferInteger _transferArch =>
      NonDetE.liftE <| do
        NonDet.when suspendSource <| suspend src
        NonDet.when resumeTarget <| restart dest
        let sanitiseInfo ← archGetSanitiseRegisterInfo dest
        NonDet.when transferFrame <| do
          NonDet.mapMx (fun r => do
              let v ← asUser src <| getRegister r
              asUser dest <| setRegister r (sanitiseRegister sanitiseInfo r v)) frame_registers
          let pc ← asUser dest getRestartPC
          asUser dest <| setNextPC pc
        NonDet.when transferInteger <|
          NonDet.mapMx (fun r => do
              let v ← asUser src <| getRegister r
              asUser dest <| setRegister r (sanitiseRegister sanitiseInfo r v)) gpRegisters
        let cur ← NonDet.gets fun s : State Z => s.curThread
        archPostModifyRegisters cur dest
        NonDet.when (dest = cur) rescheduleRequired
        return []
  | .readRegisters src suspendSource n _arch =>
      NonDetE.liftE <| do
        NonDet.when suspendSource <| suspend src
        let _self ← NonDet.gets fun s : State Z => s.curThread
        let regs ← pure ((frame_registers ++ gp_registers).take (unat n))
        asUser src <| NonDet.mapM getRegister regs
  | .writeRegisters dest resumeTarget values _arch =>
      NonDetE.liftE <| do
        let self ← NonDet.gets fun s : State Z => s.curThread
        let b ← archGetSanitiseRegisterInfo dest
        asUser dest <| do
          let _ ← NonDet.zipWithM (fun r v => setRegister r (sanitiseRegister b r v))
            (frameRegisters ++ gpRegisters) values
          let pc ← getRestartPC
          setNextPC pc
        archPostModifyRegisters self dest
        NonDet.when resumeTarget <| restart dest
        NonDet.when (dest = self) rescheduleRequired
        return []
  | .notificationControl tcb (some ntfnptr) =>
      NonDetE.liftE <| do
        bindNotification tcb ntfnptr
        return []
  | .notificationControl tcb none =>
      NonDetE.liftE <| do
        unbindNotification tcb
        return []
  | .setTLSBase tcb tlsBase =>
      NonDetE.liftE <| do
        let sanitiseInfo ← archGetSanitiseRegisterInfo tcb
        asUser tcb <|
          setRegister tlsBaseRegister (sanitiseRegister sanitiseInfo tlsBaseRegister tlsBase)
        let cur ← NonDet.gets fun s : State Z => s.curThread
        NonDet.when (tcb = cur) rescheduleRequired
        return []
  | .setFlags tcb clearFlags setFlags =>
      NonDetE.liftE <| do
        let flags ← threadGet Tcb.tcbFlags tcb
        let newFlags ← pure (flags \ clearFlags ∪ setFlags)
        Fl4SpecA64.setFlags tcb newFlags
        archPostSetFlags tcb newFlags
        return [tcbFlagsToWord newFlags]

/-! ## Tcb_A: domains -/

/-- l4v: Tcb_A.set_domain. -/
def setDomain (tptr : ObjRef) (newDom : Domain) : SMonad Z Unit := do
  let cur ← NonDet.gets fun s : State Z => s.curThread
  tcbSchedAction tcbSchedDequeue tptr
  threadSetDomain tptr newDom
  let sched ← NonDet.gets (schedulable tptr)
  NonDet.when sched <| tcbSchedAction tcbSchedEnqueue tptr -- schedulable and dequeued
  NonDet.when (tptr = cur) rescheduleRequired

/-- l4v: Tcb_A.invoke_set_domain. -/
def invokeSetDomain (thread : ObjRef) (domain : Domain) : SMonad Z Unit := do
  archPrepareSetDomain thread domain
  setDomain thread domain

/-- l4v: Tcb_A.invoke_domain. -/
def invokeDomain (domInv : DomainInvocation) : SMonad Z Unit :=
  match domInv with
  | .invokeDomainSet thread domain => invokeSetDomain thread domain
  | .invokeDomainScheduleSetStart index => domainSetStart index
  | .invokeDomainScheduleConfigure index domain duration =>
      domainScheduleConfigure index domain duration

/-- l4v: Tcb_A.get_mrs: all the message registers, from the register file
and the IPC buffer. -/
def getMrs (thread : ObjRef) (buf : Option ObjRef) (info : MessageInfo) : SMonad Z (List Message) := do
  let context ← threadGet (archTcbGetRegisters ∘ Tcb.tcbArch) thread
  let cpuMrs ← pure (msg_registers.map context)
  let bufMrs ← match buf with
    | none => pure []
    | some pptr =>
        NonDet.mapM (fun x => loadWordOffs pptr x)
          (List.range' (msg_registers.length + 1) (msgMaxLength + 1 - (msg_registers.length + 1)))
  return (cpuMrs ++ bufMrs).take (unat info.miLength)

/-! ## ArchFault_A -/

/-- l4v: ArchFault_A.AARCH64_A.make_arch_fault_msg. rt AARCH64 gap (PORTING.md):
the AARCH64 theory on `rt` has the non-MCS labels (VMFault 5, VGICMaintenance 6,
VCPUFault 7, VPPIEvent 8); with `CONFIG_KERNEL_MCS` C's ARM tags are one higher
(VMFault 6, VGICMaintenance 7, VCPUFault 8, VPPIEvent 9, after `Timeout` 5:
libsel4 `arch_include/arm/sel4/arch/shared_types.bf`; FL4's `fl4-abi`), as the
x86 port and RISCV64 `rt` (VMFault 6) have. -/
def makeArchFaultMsg : ArchFault → ObjRef → SMonad Z (Data × List Data)
  | .vmFault vptr archData, thread => do
    let pc ← asUser thread getRestartPC
    return (6, pc :: vptr :: archData)
  | .vcpuFault hsr, _ => return (8, [hsr])
  | .vppiEvent irq, _ => return (9, [ucast 64 irq])
  | .vgicMaintenance archData, _ => do
    let msg ← pure (match archData with | none => [-1] | some idx => [idx])
    return (7, msg)

/-- l4v: ArchFault_A.AARCH64_A.handle_arch_fault_reply. -/
def handleArchFaultReply (_vmf : ArchFault) (_thread : ObjRef) (_x : Data) (_y : List Data) :
    SMonad Z Bool :=
  return true

end

end

end Fl4SpecA64
