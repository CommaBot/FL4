/-
FL4 difference (Fl4SpecA64/PORTING.md, "Ext boundary"): **a signalled IRQ is
masked, and ack unmasks it, whatever the GIC version**, modelled on FL4's
`crates/fl4-core/src/interrupt.rs` (`handle_interrupt`: `a.mask_irq(irq, true)`
after the signal; `decode_irq_handler`, `IRQAckIRQ`: `a.mask_irq(irq, false)`).

l4v's `arch_mask_irq_signal` masks only without `config_ARM_GIC_V3` (with GICv3
it relies on the priority drop and `deactivateInterrupt`).

* `fl4ArchMaskIrqSignal`: mask.
* `fl4HandleInterrupt` / `fl4MaybeHandleInterrupt`: l4v's `handle_interrupt` /
  `maybe_handle_interrupt` with `fl4ArchMaskIrqSignal` for
  `arch_mask_irq_signal`; every other arm as ported. Used by the FL4 kernel
  entry (`Ext/Entry`).
* `fl4InvokeIrqHandler`: l4v's `invoke_irq_handler` with Ack as an unmask. Used
  by the FL4 dispatcher (`Ext/Invocation`).

Without GICv3 the first two are l4v's (`fl4HandleInterrupt_eq_l4v`,
`fl4MaybeHandleInterrupt_eq_l4v`). l4v's GICv3 `deactivateInterrupt` asserts the
configuration and unmasks, so `fl4InvokeIrqHandler` has l4v's outcomes on both.

The ported modules are not changed.
-/
import Fl4SpecA64.Interrupt

namespace Fl4SpecA64

open Fl4Spec
open Classical

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-- FL4: mask a signalled IRQ (`handle_interrupt`'s `mask_irq(irq, true)`). -/
def fl4ArchMaskIrqSignal (irq : Irq) : SMonad Z Unit :=
  doMachineOp (maskInterrupt true irq)

/-- FL4: `invoke_irq_handler`, Ack unmasking the IRQ (`mask_irq(irq, false)`);
Set and Clear are l4v's. -/
def fl4InvokeIrqHandler : IrqHandlerInvocation → SMonad Z Unit
  | .aCKIrq irq => doMachineOp (maskInterrupt false irq)
  | .setIRQHandler irq cap slot => invokeIrqHandler (.setIRQHandler irq cap slot)
  | .clearIRQHandler irq => invokeIrqHandler (.clearIRQHandler irq)

/-- l4v: Interrupt_A.handle_interrupt, with `fl4ArchMaskIrqSignal`. -/
def fl4HandleInterrupt (irq : Irq) : SMonad Z Unit :=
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
      fl4ArchMaskIrqSignal irq
    | .irqTimer => do
      doMachineOp ackDeadlineIRQ
      NonDet.modify fun s : State Z => { s with reprogramTimer := true }
    | .irqInactive => NonDet.fail -- not meant to be able to get IRQs from inactive lines
    | .irqReserved => handleReservedIrq irq
    doMachineOp <| ackInterrupt irq

/-- l4v: Interrupt_A.maybe_handle_interrupt, with `fl4HandleInterrupt`. -/
def fl4MaybeHandleInterrupt (inKernel : Bool) : SMonad Z Unit := do
  let irqOpt ← doMachineOp <| getActiveIRQ inKernel
  match irqOpt with
  | none => handleSpuriousIrq
  | some irq => fl4HandleInterrupt irq

theorem fl4ArchMaskIrqSignal_eq_l4v (v2 : config_ARM_GIC_V3 = false) (irq : Irq) :
    fl4ArchMaskIrqSignal (Z := Z) irq = archMaskIrqSignal irq := by
  unfold fl4ArchMaskIrqSignal archMaskIrqSignal
  simp [v2, NonDet.when]

theorem fl4HandleInterrupt_eq_l4v (v2 : config_ARM_GIC_V3 = false) (irq : Irq) :
    fl4HandleInterrupt (Z := Z) irq = handleInterrupt irq := by
  unfold fl4HandleInterrupt handleInterrupt
  simp only [fl4ArchMaskIrqSignal_eq_l4v v2]
  rfl

theorem fl4MaybeHandleInterrupt_eq_l4v (v2 : config_ARM_GIC_V3 = false) (inKernel : Bool) :
    fl4MaybeHandleInterrupt (Z := Z) inKernel = maybeHandleInterrupt inKernel := by
  unfold fl4MaybeHandleInterrupt maybeHandleInterrupt
  simp only [fl4HandleInterrupt_eq_l4v v2]
  rfl

end

end

end Fl4SpecA64
