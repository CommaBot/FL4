/-
FL4 difference (Fl4SpecA64/PORTING.md, "Ext boundary"): **IRQControl on
AArch64**, modelled on FL4's `crates/fl4-core/src/arch/aarch64/interrupt.rs`
(`decode_irq_control`, `decode_irq_control_msi`).

1. `IRQIssueIRQHandler` (l4v's label, FL4's checks): the INTID is checked
   against the GIC's highest SPI (`RangeError 0 maxSpi`; l4v's
   `arch_check_irq` checks `minIRQ .. maxIRQ`), and FL4's IRQ is the INTID as
   core 0 takes it (`fl4IrqOf id 0`: an SGI/PPI is core 0's banked copy). The
   trigger is left as it is, as in l4v.
2. `ARMIRQIssueIRQHandlerTrigger` (l4v's label): as the plain label with the
   trigger argument, and with SMP (always, in FL4) only for SPIs
   (`IllegalOperation` for an INTID below 32; seL4's SMP
   `Arch_decodeIRQControlInvocation`). FL4 also routes the SPI to core 0,
   so this shares `setIRQTriggerCore` with `GetTriggerCore`.
3. `ARMIRQIssueIRQHandlerTriggerCore` (seL4's SMP `GetTriggerCore`, not in
   l4v): five arguments (INTID, trigger, index, depth with its low 8 bits,
   core); the core must be online (`InvalidArgument 4`); the IRQ is
   `fl4IrqOf id core` (an SGI/PPI of that core, or the SPI routed to it). The
   invocation sets the trigger and the target core (`setIRQTriggerCore`, a
   machine operation like l4v's `setIRQTrigger`), then as l4v's.
4. `ARMIRQIssueIRQHandlerMSI` (FL4 `GetMSI`, no seL4 counterpart): an LPI
   handler for event `event` of ITS device `device` on core `cpu`. Six
   arguments; `n < 256` (`RangeError 0 255`), the core online
   (`InvalidArgument 5`); the IRQ is `5120 + n`. FL4 asks the ITS backend to map
   the event last in its decode, once nothing else can fail, and the backend
   refuses (changing nothing) without an ITS, for a device or an event it
   cannot map or one already mapped: `fl4MsiMapAnswer` is that answer, any of
   FL4's codes (`machine::msi`: OK, BAD_DEVICE → `InvalidArgument 1`,
   BAD_EVENT → `InvalidArgument 2`, else `IllegalOperation`); the mapping
   itself (`msiMap`, a machine operation) is in the invocation, which nothing
   can fail before.
5. l4v's `ARMIRQIssueSGISignal` has no FL4 number (`Ext/Label`), so l4v's SGI
   decode is not reachable.

The ported modules are not changed.
-/
import Fl4SpecA64.Decode
import Fl4SpecA64.Ext.Platform
import Fl4SpecA64.Ext.Label

namespace Fl4SpecA64

open Fl4Spec

noncomputable section
open Classical

/-- FL4: set the trigger and the target core of an interrupt
(`Arch::configure_irq`). -/
opaque setIRQTriggerCoreImpl : Irq → Bool → Word → MachineRestMonad Unit

/-- FL4: `Arch::configure_irq` as a machine operation. -/
def setIRQTriggerCore (irq : Irq) (trigger : Bool) (cpu : Word) : MachineMonad Unit :=
  machineOpLift (setIRQTriggerCoreImpl irq trigger cpu)

/-- FL4: map an ITS event to an LPI on a core (`Arch::msi_map`). -/
opaque msiMapImpl : Irq → Word → Word → Word → MachineRestMonad Unit

/-- FL4: `Arch::msi_map` as a machine operation. -/
def msiMap (irq : Irq) (device event cpu : Word) : MachineMonad Unit :=
  machineOpLift (msiMapImpl irq device event cpu)

/-- FL4's `machine::msi` answers of `msi_map`. -/
inductive Fl4MsiAnswer where
  | ok | badDevice | badEvent | refused
deriving DecidableEq, Repr, Inhabited

/-- FL4's IRQControl invocations: l4v's, the SMP `GetTriggerCore` and
`GetMSI`. -/
inductive Fl4IrqControlInvocation where
  | spec (i : IrqControlInvocation)
  | triggerCore (irq : Irq) (dest src : CslotPtr) (trigger : Bool) (cpu : Word)
  | msi (irq : Irq) (dest src : CslotPtr) (device event cpu : Word)
deriving Inhabited

section
variable {Z : Type} [StateExt Z]

/-- The IRQ handler slot checks shared by every IRQControl decode: the IRQ
not active, the destination slot empty. -/
def fl4IrqTarget (irq : Irq) (cnode : Cap) (index depth : Data) : SEMonad Z CslotPtr := do
  let irqActive ← NonDetE.liftE <| isIrqActive irq
  NonDetE.whenE irqActive <| NonDetE.throwError .revokeFirst
  let destSlot ← lookupTargetSlot cnode (dataToCptr index) (unat depth)
  ensureEmpty destSlot
  NonDetE.returnOk destSlot

/-- FL4's plain `IRQIssueIRQHandler`, `GetTrigger` and `GetTriggerCore`
(`decode_irq_control`; `kind` 0, 1, 2). -/
def decodeFl4IrqIssue (kind : Nat) (args : List Data) (srcSlot : CslotPtr) (cps : List Cap) :
    SEMonad Z Fl4IrqControlInvocation :=
  let minLen := if kind = 0 then 3 else if kind = 2 then 5 else 4
  if args.length ≥ minLen ∧ cps.length ≥ 1 then do
    let cnode := the cps[0]?
    let irqW := the args[0]?
    let trigger := decide (kind ≠ 0 ∧ the args[1]? ≠ 0)
    let index := if kind = 0 then the args[1]? else the args[2]?
    let depth := if kind = 0 then the args[2]? else if kind = 2 then the args[3]? &&& 0xff else the args[3]?
    let cpu : Word := if kind = 2 then the args[4]? else 0
    let maxSpi := fl4A64Platform.maxSpi
    NonDetE.whenE (irqW > maxSpi) <| NonDetE.throwError (.rangeError 0 maxSpi)
    NonDetE.whenE (kind = 2 ∧ cpu.toNat ≥ fl4A64Platform.numNodes) <|
      NonDetE.throwError (.invalidArgument 4)
    NonDetE.whenE (kind = 1 ∧ irqW < 32) <| NonDetE.throwError .illegalOperation
    let irq : Irq := ucast irqLen (fl4IrqOf irqW cpu)
    let dest ← fl4IrqTarget irq cnode index depth
    if kind = 0 then NonDetE.returnOk (.spec (.irqControl irq dest srcSlot))
    else NonDetE.returnOk (.triggerCore irq dest srcSlot trigger cpu)
  else NonDetE.throwError .truncatedMessage

/-- FL4's `GetMSI` (`decode_irq_control_msi`). -/
def decodeFl4IrqMsi (args : List Data) (srcSlot : CslotPtr) (cps : List Cap) :
    SEMonad Z Fl4IrqControlInvocation :=
  if args.length ≥ 6 ∧ cps.length ≥ 1 then do
    let cnode := the cps[0]?
    let n := the args[0]?
    let device := the args[1]?
    let event := the args[2]?
    let index := the args[3]?
    let depth := the args[4]? &&& 0xff
    let cpu := the args[5]?
    NonDetE.whenE (n ≥ fl4NumLpis) <| NonDetE.throwError (.rangeError 0 (fl4NumLpis - 1))
    NonDetE.whenE (cpu.toNat ≥ fl4A64Platform.numNodes) <| NonDetE.throwError (.invalidArgument 5)
    let irq : Irq := ucast irqLen (fl4LpiBase + n)
    let dest ← fl4IrqTarget irq cnode index depth
    let answer ← NonDetE.liftE <| NonDet.select (Set.univ : Set Fl4MsiAnswer)
    match answer with
    | .ok => NonDetE.returnOk (.msi irq dest srcSlot device event cpu)
    | .badDevice => NonDetE.throwError (.invalidArgument 1)
    | .badEvent => NonDetE.throwError (.invalidArgument 2)
    | .refused => NonDetE.throwError .illegalOperation
  else NonDetE.throwError .truncatedMessage

/-- FL4's IRQControl decode, by FL4 label (`decode_irq_control`): any other
label is `IllegalOperation`. -/
def decodeFl4IrqControl (l : Fl4Label) (args : List Data) (srcSlot : CslotPtr) (cps : List Cap) :
    SEMonad Z Fl4IrqControlInvocation :=
  match l with
  | .spec (.genInvocationLabel .irqIssueIRQHandler) => decodeFl4IrqIssue 0 args srcSlot cps
  | .spec (.archInvocationLabel .armIRQIssueIRQHandlerTrigger) => decodeFl4IrqIssue 1 args srcSlot cps
  | .ext .armIRQIssueIRQHandlerTriggerCore => decodeFl4IrqIssue 2 args srcSlot cps
  | .ext .armIRQIssueIRQHandlerMSI => decodeFl4IrqMsi args srcSlot cps
  | _ => NonDetE.throwError .illegalOperation

/-- FL4's `invoke_irq_control`. -/
def invokeFl4IrqControl : Fl4IrqControlInvocation → PMonad Z Unit
  | .spec i => invokeIrqControl i
  | .triggerCore irq dest src trigger cpu => withoutPreemption (do
      doMachineOp (setIRQTriggerCore irq trigger cpu)
      setIrqState .irqSignal irq
      capInsert (.irqHandlerCap irq) src dest)
  | .msi irq dest src device event cpu => withoutPreemption (do
      doMachineOp (msiMap irq device event cpu)
      setIrqState .irqSignal irq
      capInsert (.irqHandlerCap irq) src dest)

/-- Core-zero issue agrees with the legacy trigger invocation on a platform
where the two machine operations agree. -/
theorem invokeFl4IrqControl_coreZero_conservative (irq : Irq) (dest src : CslotPtr) (trigger : Bool)
    (h : setIRQTriggerCore irq trigger 0 = setIRQTrigger irq trigger) :
    invokeFl4IrqControl (Z := Z) (.triggerCore irq dest src trigger 0) =
      invokeIrqControl (.archIRQControl (.armIRQControlInvocation irq dest src trigger)) := by
  simp only [invokeFl4IrqControl, invokeIrqControl, archInvokeIrqControl, h]

end

end

end Fl4SpecA64
