/-
P4 (DESIGN.md §9), W10, x86: **the single hardware-model class `X86HwP` [P]**.

Every x86 P4 theorem that runs an `opaque` machine operation needs a fact about it. They are all of one kind: the operation keeps the
hardware FPU image (`readFpuStateVal`), which is the only machine component `Integrity` reads that the operation could touch (memory and
device state are kept by `machineOpLift`'s shape). `FpuBankP` (`AcHoare`) and `VsMachP` (`AcVsDel`) stated these per module; this class
states all of them once, and the two older classes are its projections (instances below), so no existing statement changes.

* `fpuWrite`: after `writeFpuStateImpl v` the hardware image is `v` (and the operation is total); the one field that is more than "kept":
  `AcSwitch` needs it to make the new owner's saved image the hardware image.
* `fpuEnable`, `fpuDisable`, `deadline`: the FPU enable / disable and the timer deadline operations keep the image.
* `asid`, `asidSingle`, `pageStructCache`: the three TLB / paging-structure invalidations keep the image.
* `ioapic`, `ioapicRemapped`: the IOAPIC pin programming (plain and through the remapping table) keeps the image.
* `in8/16/32`, `out8/16/32`: port I/O keeps the image.

No Lean term proves or refutes a fact about an `opaque` constant (any value of its type is a model), so there is no instance of `X86HwP` itself;
`X86HwP_consistent` instead proves the whole signature `HwOps.Laws` on a concrete mock carrier, so the class is not `False`, and the witnesses
carry `X86HwP` inside their named premise structure, as A64's `OpaqueWA` does. Named premise: [P] `X86HwP`.
-/
import Fl4Proofs.P4.AcHoare
import Fl4Proofs.P4.AcVsDel
import Fl4Spec.Ext.IrqControl

namespace Fl4Proofs.P4

open Fl4Spec

/-- Preserving the hardware FPU image `rd` (the one thing `Integrity` reads that these operations could touch). -/
def KeepsRd {MR : Type} (rd : MR → FpuState) (f : NonDet MR Unit) : Prop :=
  ∀ mr a mr', (a, mr') ∈ (f mr).1 → rd mr' = rd mr

/-- The hardware operations over an abstract carrier `MR` of the machine state outside memory and device state. -/
structure HwOps (MR : Type) where
  rd : MR → FpuState
  wr : FpuState → NonDet MR Unit
  enable : NonDet MR Unit
  disable : NonDet MR Unit
  deadline : Word64 → NonDet MR Unit
  asid : Word → Word → NonDet MR Unit
  asidSingle : Word → Word → NonDet MR Unit
  pageStructCache : Word → Word → NonDet MR Unit
  ioapic : Word → Word → Word → Word → Word → NonDet MR Unit
  ioapicRemapped : Word → Word → Word → Word → Word → Word → NonDet MR Unit
  in8 : Word16 → NonDet MR Unit
  in16 : Word16 → NonDet MR Unit
  in32 : Word16 → NonDet MR Unit
  out8 : Word16 → Word8 → NonDet MR Unit
  out16 : Word16 → Word16 → NonDet MR Unit
  out32 : Word16 → Word32 → NonDet MR Unit

/-- **The laws**: only `write` says more than "keeps the FPU image" (it fixes the image written, and is total). -/
structure HwOps.Laws {MR : Type} (O : HwOps MR) : Prop where
  write : ∀ v mr, (O.wr v mr).1.Nonempty ∧ ∀ y ∈ (O.wr v mr).1, O.rd y.2 = v
  enable : KeepsRd O.rd O.enable
  disable : KeepsRd O.rd O.disable
  deadline : ∀ d, KeepsRd O.rd (O.deadline d)
  asid : ∀ v a, KeepsRd O.rd (O.asid v a)
  asidSingle : ∀ v a, KeepsRd O.rd (O.asidSingle v a)
  pageStructCache : ∀ v a, KeepsRd O.rd (O.pageStructCache v a)
  ioapic : ∀ a b c d e, KeepsRd O.rd (O.ioapic a b c d e)
  ioapicRemapped : ∀ a b c d e h, KeepsRd O.rd (O.ioapicRemapped a b c d e h)
  in8 : ∀ p, KeepsRd O.rd (O.in8 p)
  in16 : ∀ p, KeepsRd O.rd (O.in16 p)
  in32 : ∀ p, KeepsRd O.rd (O.in32 p)
  out8 : ∀ p v, KeepsRd O.rd (O.out8 p v)
  out16 : ∀ p v, KeepsRd O.rd (O.out16 p v)
  out32 : ∀ p v, KeepsRd O.rd (O.out32 p v)

/-- The real operations: the spec's `opaque` constants. -/
@[reducible] def realHw : HwOps MachineStateRest where
  rd := readFpuStateVal
  wr := writeFpuStateImpl
  enable := enableFpuImpl
  disable := disableFpuImpl
  deadline := setDeadlineImpl
  asid := invalidateASIDImpl
  asidSingle := invalidateTranslationSingleASIDImpl
  pageStructCache := invalidateLocalPageStructureCacheASIDImpl
  ioapic := ioapicMapPinToVectorImpl
  ioapicRemapped := ioapicMapPinToVectorRemappedImpl
  in8 := in8Impl
  in16 := in16Impl
  in32 := in32Impl
  out8 := out8Impl
  out16 := out16Impl
  out32 := out32Impl

/-- **[P] x86 hardware model**: the `opaque` machine operations satisfy `HwOps.Laws` (module docstring). -/
class X86HwP : Prop where
  laws : realHw.Laws

/-- **The laws are satisfiable** (not `False`): on the carrier `FpuState` with the identity read, a write that stores the image
and no-op everything else, every law holds. The kernel checks the whole signature of `HwOps.Laws`. -/
def mockHw : HwOps FpuState where
  rd := id
  wr v := NonDet.modify fun _ => v
  enable := NonDet.pure ()
  disable := NonDet.pure ()
  deadline _ := NonDet.pure ()
  asid _ _ := NonDet.pure ()
  asidSingle _ _ := NonDet.pure ()
  pageStructCache _ _ := NonDet.pure ()
  ioapic _ _ _ _ _ := NonDet.pure ()
  ioapicRemapped _ _ _ _ _ _ := NonDet.pure ()
  in8 _ := NonDet.pure ()
  in16 _ := NonDet.pure ()
  in32 _ := NonDet.pure ()
  out8 _ _ := NonDet.pure ()
  out16 _ _ := NonDet.pure ()
  out32 _ _ := NonDet.pure ()

theorem keepsRd_pure {MR : Type} (rd : MR → FpuState) : KeepsRd rd (NonDet.pure () : NonDet MR Unit) := by
  intro mr a mr' h
  have : (a, mr') = ((), mr) := h
  simp only [Prod.mk.injEq] at this
  rw [this.2]

theorem X86HwP_consistent : mockHw.Laws where
  write v mr := by
    refine ⟨⟨((), v), rfl⟩, fun y hy => ?_⟩
    have : y = ((), v) := hy
    rw [this]; rfl
  enable := keepsRd_pure _
  disable := keepsRd_pure _
  deadline _ := keepsRd_pure _
  asid _ _ := keepsRd_pure _
  asidSingle _ _ := keepsRd_pure _
  pageStructCache _ _ := keepsRd_pure _
  ioapic _ _ _ _ _ := keepsRd_pure _
  ioapicRemapped _ _ _ _ _ _ := keepsRd_pure _
  in8 _ := keepsRd_pure _
  in16 _ := keepsRd_pure _
  in32 _ := keepsRd_pure _
  out8 _ _ := keepsRd_pure _
  out16 _ _ := keepsRd_pure _
  out32 _ _ := keepsRd_pure _

instance [X86HwP] : FpuBankP :=
  ⟨X86HwP.laws.write, X86HwP.laws.enable, X86HwP.laws.disable, X86HwP.laws.deadline⟩

instance [X86HwP] : VsMachP := ⟨X86HwP.laws.asid, X86HwP.laws.asidSingle, X86HwP.laws.pageStructCache⟩

end Fl4Proofs.P4
