/-
P4 (DESIGN.md §9), confidentiality **C7-A2 Stage 3a: the architecture IRQ control invocations** (l4v `arch_invoke_irq_control_reads_respects`).

`armIRQControlInvocation` is `setIRQTrigger` (writes only `machineStateRest`, which no equivalence compares), then `setIrqState` and `capInsert` as `irqControl_rr`; `issueSGISignal` is one `capInsert`.
`perf_archIrqControl` is the `performInvocation` arm under `ArchIrqPre` (as `perf_irqControl`: the control and destination slots observed, in one label, `PasRefined`); `archIrqPre_of_auth` gets it from the
decode's `IrqCtlAuth`. Premises: `PolicyWfNI` only. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvIrqInv
import Fl4ProofsA64.P4.ConfInvTop
import Fl4ProofsA64.P4.ConfSchedArch
import Fl4ProofsA64.P4.AcIrqCtl

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The unary precondition of an architecture IRQ control invocation: the control slot and the destination slot observed, in one label. -/
def ArchIrqPre (aag : PASA L) : ArchIrqControlInvocation → State DetExt → Prop
  | .armIRQControlInvocation _ h c _ => fun s => aag.canRead c.1 ∧ aag.canRead h.1 ∧ aag.objAbs c.1 = aag.objAbs h.1 ∧ PasRefined aag s
  | .issueSGISignal _ _ c sgi => fun s => aag.canRead c.1 ∧ aag.canRead sgi.1 ∧ aag.objAbs c.1 = aag.objAbs sgi.1 ∧ PasRefined aag s

/-- **`archInvokeIrqControl` respects the equivalence.** -/
theorem archIrqControl_rr (aag : PASA L) (l : L) (hwf : PolicyWfNI aag) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (i : ArchIrqControlInvocation) (hs : ArchIrqPre aag i s) (ht : ArchIrqPre aag i t) :
    ∀ x ∈ ((archInvokeIrqControl i : PMonad DetExt Unit) s).1, ∀ y ∈ ((archInvokeIrqControl i : PMonad DetExt Unit) t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  cases i with
  | armIRQControlInvocation irq h c trigger =>
    obtain ⟨hc, hh, hlab, ps⟩ := hs
    obtain ⟨-, -, -, pt⟩ := ht
    unfold archInvokeIrqControl withoutPreemption at hx hy
    obtain ⟨a, s', ha, rfl⟩ := liftE_mem hx
    obtain ⟨b, t', hb, rfl⟩ := liftE_mem hy
    obtain ⟨y1, hy1, h1⟩ := bind_mem ha
    obtain ⟨z1, hz1, g1⟩ := bind_mem hb
    obtain ⟨mr, e1⟩ := doMachineOp_lift_rest _ (show y1 ∈ ((doMachineOp (machineOpLift (setIRQTriggerImpl irq trigger)) : SMonad DetExt Unit) s).1 from hy1)
    obtain ⟨mr', e2⟩ := doMachineOp_lift_rest _ (show z1 ∈ ((doMachineOp (machineOpLift (setIRQTriggerImpl irq trigger)) : SMonad DetExt Unit) t).1 from hz1)
    have hI1 : ReadsEquiv aag y1.2 z1.2 := by rw [e1, e2]; exact hI.restSet mr mr'
    have hA1 : AffectsEquiv aag l y1.2 z1.2 := by rw [e1, e2]; exact hA.restSet mr mr'
    have p1 : PasRefined aag y1.2 := by rw [e1]; exact PasRefined.of_frame ps rfl rfl rfl rfl
    have q1 : PasRefined aag z1.2 := by rw [e2]; exact PasRefined.of_frame pt rfl rfl rfl rfl
    exact ⟨rfl, irqControl_rr aag l hI1 hA1 p1 q1 hwf hc hh hlab h1 g1⟩
  | issueSGISignal irq target c sgi =>
    obtain ⟨hc, hh, hlab, ps⟩ := hs
    obtain ⟨-, -, -, pt⟩ := ht
    unfold archInvokeIrqControl withoutPreemption at hx hy
    obtain ⟨a, s', ha, rfl⟩ := liftE_mem hx
    obtain ⟨b, t', hb, rfl⟩ := liftE_mem hy
    have c1 := CdtLab.ofPas ps hwf
    have c2 := CdtLab.ofPas pt hwf
    exact ⟨rfl, capInsert_rrD aag l hI hA hc hh hlab (c1.parent _) (c1.parent _) (c2.parent _) (c2.parent _) ha hb⟩

/-- **The architecture IRQ control arm of `performInvocation`.** -/
theorem perf_archIrqControl (aag : PASA L) (l : L) (hwf : PolicyWfNI aag) (block call canDonate : Bool) (i : ArchIrqControlInvocation) :
    PerfArm aag l (ArchIrqPre aag i) (performInvocation block call canDonate (.invokeIRQControl (.archIRQControl i))) := by
  intro s t hI hA hs ht
  exact perfSeq_rr aag l (m := invokeIrqControl (.archIRQControl i)) fun x hx y hy => archIrqControl_rr aag l hwf hI hA i hs ht x hx y hy

/-- **`ArchIrqPre` from the decode's authority** (`decodeIrqControl_auth`). -/
theorem archIrqPre_of_auth {aag : PASA L} {s : State DetExt} (hp : PasRefined aag s) {i : ArchIrqControlInvocation} (h : IrqCtlAuth aag s (.archIRQControl i)) :
    ArchIrqPre aag i s := by
  cases i with
  | armIRQControlInvocation irq hs c trigger =>
    obtain ⟨-, hc, hh⟩ := h
    exact ⟨canRead_subject hc, canRead_subject hh, hc.trans hh.symm, hp⟩
  | issueSGISignal irq target c sgi =>
    obtain ⟨-, hc, hh⟩ := h
    exact ⟨canRead_subject hc, canRead_subject hh, hc.trans hh.symm, hp⟩

end

end Fl4ProofsA64.P4
