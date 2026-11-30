/-
Interrupt handling: VGIC maintenance and virtual PPI events, IRQ control and
handler invocations, and the delivery of interrupts (MCS, AArch64).

Ports, in theory order:
- `spec/abstract/AARCH64/ArchInterrupt_A` (imports Ipc_A);
- `spec/abstract/Interrupt_A`.

The Interrupt_A part is a near-copy of the x86 port's `Fl4Spec/Interrupt.lean`
(generic; Fl4SpecA64/PORTING.md); the ArchInterrupt_A part is written from
AARCH64/ArchInterrupt_A. Word_Lib's `word_ctz` is `wordCtz` here.
-/
import Fl4SpecA64.Ipc

namespace Fl4SpecA64

open Fl4Spec
open Classical

noncomputable section

/-- l4v: Word_Lib.Word_Lemmas.word_ctz (`length (takeWhile Not (rev (to_bl
w)))`): the number of trailing zero bits (the word length for `0`). -/
def wordCtz {w : Nat} (x : BitVec w) : Nat := ((toBl x).reverse.takeWhile (· = false)).length

/-! ## ArchInterrupt_A -/

/-- l4v: ArchInterrupt_A.AARCH64_A.virqSetEOIIRQEN. -/
def virqSetEOIIRQEN (virq : Virq) (v : Word) : Virq :=
  if virqType virq = 3 then virq
  else (virq &&& ~~~((1 : Word) <<< eoiirqenShift)) |||
    ((v <<< eoiirqenShift) &&& ((1 : Word) <<< eoiirqenShift))

section
variable {Z : Type} [StateExt Z]

/-- l4v: ArchInterrupt_A.AARCH64_A.vgic_maintenance: report a VGIC maintenance
interrupt to the current thread as a fault. -/
def vgicMaintenance : SMonad Z Unit := do
  let ct ← NonDet.gets fun s : State Z => s.curThread
  let dom ← threadGet Tcb.tcbDomain ct
  let prio ← threadGet Tcb.tcbPriority ct
  let queue ← getTcbQueue dom prio
  let ctSchedulable ← NonDet.gets (schedulable ct)
  NonDet.when (ct ∉ queue ∧ ctSchedulable = true) do
    let curVcpu ← NonDet.gets fun s : State Z => s.archState.armCurrentVcpu
    match curVcpu with
    | some (vcpuPtr, true) => do
        let eisr0 ← doMachineOp getGicVcpuCtrlEisr0
        let eisr1 ← doMachineOp getGicVcpuCtrlEisr1
        let flags ← doMachineOp getGicVcpuCtrlMisr
        let vgicMisrEoi ← pure vgicHCREN
        let irqIdx ← pure (if eisr0 ≠ 0 then wordCtz eisr0 else wordCtz eisr1 + 32)
        let gicVcpuNumListRegs ← NonDet.gets fun s : State Z => s.archState.armGicvcpuNumlistregs
        let fault ← if flags &&& vgicMisrEoi ≠ 0 then
            if eisr0 = 0 ∧ eisr1 = 0 ∨ irqIdx ≥ gicVcpuNumListRegs then
              pure (ArchFault.vgicMaintenance none)
            else do
              let virq ← doMachineOp (getGicVcpuCtrlLr (BitVec.ofNat 64 irqIdx))
              let virqen ← pure (virqSetEOIIRQEN virq 0)
              doMachineOp (setGicVcpuCtrlLr (BitVec.ofNat 64 irqIdx) virqen)
              vgicUpdateLr vcpuPtr irqIdx virqen
              pure (ArchFault.vgicMaintenance (some (BitVec.ofNat 64 irqIdx)))
          else pure (ArchFault.vgicMaintenance none)
        let st ← getThreadState ct
        -- handle_fault needs a runnable current thread
        NonDet.when (runnable st = true) (handleFault ct (.archFault fault))
    | _ => return ()

/-- l4v: ArchInterrupt_A.AARCH64_A.vppi_event: mask a virtual PPI and report it to
the current thread as a fault. -/
def vppiEvent (irq : Irq) : SMonad Z Unit := do
  let ct ← NonDet.gets fun s : State Z => s.curThread
  let dom ← threadGet Tcb.tcbDomain ct
  let prio ← threadGet Tcb.tcbPriority ct
  let queue ← getTcbQueue dom prio
  let ctSchedulable ← NonDet.gets (schedulable ct)
  NonDet.when (ct ∉ queue ∧ ctSchedulable = true) do
    let curVcpu ← NonDet.gets fun s : State Z => s.archState.armCurrentVcpu
    match curVcpu with
    | some (vcpuPtr, true) => do
        doMachineOp (maskInterrupt true irq)
        let vppi ← pure (the (irqVppiEventIndex irq))
        vcpuUpdate vcpuPtr fun vcpu =>
          { vcpu with vcpuVppiMasked := Function.update vcpu.vcpuVppiMasked vppi true }
        let st ← getThreadState ct
        -- handle_fault needs a runnable current thread
        NonDet.when (runnable st = true) (handleFault ct (.archFault (.vppiEvent irq)))
    | _ => return ()

/-- l4v: ArchInterrupt_A.AARCH64_A.handle_reserved_irq. -/
def handleReservedIrq (irq : Irq) : SMonad Z Unit := do
  NonDet.when (irq = irqVGICMaintenance) vgicMaintenance
  NonDet.when (irqVppiEventIndex irq ≠ none) (vppiEvent irq)

/-- l4v: ArchInterrupt_A.AARCH64_A.arch_invoke_irq_handler. -/
def archInvokeIrqHandler : IrqHandlerInvocation → SMonad Z Unit
  | .aCKIrq irq =>
      doMachineOp (if config_ARM_GIC_V3 then deactivateInterrupt irq else maskInterrupt false irq)
  | _ => return ()

/-- l4v: ArchInterrupt_A.AARCH64_A.arch_mask_irq_signal. -/
def archMaskIrqSignal (irq : Irq) : SMonad Z Unit :=
  NonDet.when (¬config_ARM_GIC_V3 = true) (doMachineOp (maskInterrupt true irq))

/-- l4v: ArchInterrupt_A.AARCH64_A.handle_spurious_irq. -/
def handleSpuriousIrq : SMonad Z Unit := return ()

/-! ## Interrupt_A -/

/-- l4v: Interrupt_A.invoke_irq_control: create an IRQ handler cap, or an
arch-specific IRQ control action. -/
def invokeIrqControl : IrqControlInvocation → PMonad Z Unit
  | .irqControl irq handlerSlot controlSlot =>
    NonDetE.liftE (do
      setIrqState .irqSignal irq
      capInsert (.irqHandlerCap irq) controlSlot handlerSlot)
  | .archIRQControl invok => archInvokeIrqControl invok

/-- l4v: Interrupt_A.invoke_irq_handler: acknowledge an IRQ, or set or clear
the notification cap in its slot. -/
def invokeIrqHandler : IrqHandlerInvocation → SMonad Z Unit
  | .aCKIrq irq => archInvokeIrqHandler (.aCKIrq irq)
  | .setIRQHandler irq cap slot => do
    let irqSlot ← getIrqSlot irq
    capDeleteOne irqSlot
    capInsert cap slot irqSlot
  | .clearIRQHandler irq => do
    let irqSlot ← getIrqSlot irq
    capDeleteOne irqSlot

/-- l4v: Interrupt_A.handle_interrupt: signal the notification of an IRQ, or
note a timer interrupt. -/
def handleInterrupt (irq : Irq) : SMonad Z Unit :=
  if irq > maxIRQ then doMachineOp (do
    maskInterrupt true irq
    ackInterrupt irq)
  else do
    let st ← getIrqState irq
    match st with
    | .irqSignal => do
      let slot ← getIrqSlot irq
      let cap ← getCap slot
      NonDet.when (isNtfnCap cap ∧ AllowSend ∈ capRights cap) <|
        sendSignal (objRefOf cap) (capEpBadge cap)
      archMaskIrqSignal irq
    | .irqTimer => do
      doMachineOp ackDeadlineIRQ
      NonDet.modify fun s : State Z => { s with reprogramTimer := true }
    | .irqInactive => NonDet.fail -- not meant to be able to get IRQs from inactive lines
    | .irqReserved => handleReservedIrq irq
    doMachineOp <| ackInterrupt irq

/-- l4v: Interrupt_A.maybe_handle_interrupt. -/
def maybeHandleInterrupt (inKernel : Bool) : SMonad Z Unit := do
  let irqOpt ← doMachineOp <| getActiveIRQ inKernel
  match irqOpt with
  | none => handleSpuriousIrq
  | some irq => handleInterrupt irq

end

end

end Fl4SpecA64
