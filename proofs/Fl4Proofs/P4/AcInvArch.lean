/-
P4 (DESIGN.md §9), S2f, x86 X2 Batch 2: **the arch arms of `archPerformInvocation` that do not map** (l4v `arch_invoke_*_pas_refined`): the I/O port
invocation (`in` / `out` through the machine) and `pageGetAddr` (a pure read). `[P] X86HwP` (`AcX86Hw`) supplies the machine laws.
-/
import Fl4Proofs.P4.AcVsFin
import Fl4Proofs.P4.AcX86Hw

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem in8_mkp [X86HwP] (p : Word16) : MKp (in8 p) := by
  unfold in8; exact MKp.bind (MKp.machineOpLift _ (X86HwP.laws.in8 p)) fun _ => MKp.gets _

theorem in16_mkp [X86HwP] (p : Word16) : MKp (in16 p) := by
  unfold in16; exact MKp.bind (MKp.machineOpLift _ (X86HwP.laws.in16 p)) fun _ => MKp.gets _

theorem in32_mkp [X86HwP] (p : Word16) : MKp (in32 p) := by
  unfold in32; exact MKp.bind (MKp.machineOpLift _ (X86HwP.laws.in32 p)) fun _ => MKp.gets _

theorem portIn_piv {f : MachineMonad Data} (hf : MKp f) : PIV aag (portIn f : SMonad Z (List Data)) := by
  unfold portIn; exact PIV.bind (PIV.doMachineOp hf) fun _ => PIV.pure _

theorem portOut_piv {n : Nat} {f : BitVec n → MachineMonad Unit} {w : BitVec n} (hf : MKp (f w)) :
    PIV aag (portOut f w : SMonad Z (List Data)) := by
  unfold portOut; exact PIV.bind (PIV.doMachineOp hf) fun _ => PIV.pure _

/-- **`performIoPortInvocation`** keeps `Integrity` and `PasRefined`: it only talks to the machine. -/
theorem performIoPortInvocation_piv [X86HwP] (i : IoPortInvocation) :
    PIV aag (performIoPortInvocation i : SMonad Z (List Data)) := by
  cases i with
  | ioPortInvocation port pd =>
    unfold performIoPortInvocation
    cases pd with
    | ioPortIn8 => exact portIn_piv (in8_mkp port)
    | ioPortIn16 => exact portIn_piv (in16_mkp port)
    | ioPortIn32 => exact portIn_piv (in32_mkp port)
    | ioPortOut8 w => exact portOut_piv (MKp.machineOpLift _ (X86HwP.laws.out8 _ _))
    | ioPortOut16 w => exact portOut_piv (MKp.machineOpLift _ (X86HwP.laws.out16 _ _))
    | ioPortOut32 w => exact portOut_piv (MKp.machineOpLift _ (X86HwP.laws.out32 _ _))

end

end Fl4Proofs.P4
