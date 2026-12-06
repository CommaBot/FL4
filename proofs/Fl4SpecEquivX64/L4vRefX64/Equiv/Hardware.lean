import L4vRefX64.Equiv.Machine
import L4vRefX64.Rel.Lift

namespace L4vRefX64.Equiv.Hardware

open L4vRefX64.Prim
open L4vRefX64.Rel
open L4vRefX64.Spec
open Fl4Spec

noncomputable section

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}

theorem setDeadline_equiv (hop : OpaqueRel RestRel) (time : Ticks) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.setDeadline time) (Fl4Spec.setDeadline time) :=
  mrel_machineOpLift (hop.setDeadline_rel time)

theorem invalidateASID_equiv (hop : OpaqueRel RestRel) (root asid : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.invalidateASID root asid) (Fl4Spec.invalidateASID root asid) :=
  mrel_machineOpLift (hop.invalidateAsid_rel root asid)

theorem invalidateLocalPageStructureCacheASID_equiv (hop : OpaqueRel RestRel) (root asid : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.invalidateLocalPageStructureCacheASID root asid) (Fl4Spec.invalidateLocalPageStructureCacheASID root asid) :=
  mrel_machineOpLift (hop.invalidateLocalCacheAsid_rel root asid)

theorem invalidateTranslationSingleASID_equiv (hop : OpaqueRel RestRel) (vaddr asid : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.invalidateTranslationSingleASID vaddr asid) (Fl4Spec.invalidateTranslationSingleASID vaddr asid) :=
  mrel_machineOpLift (hop.invalidateSingleAsid_rel vaddr asid)

theorem ioapicMapPinToVector_equiv (hop : OpaqueRel RestRel) (apic pin level polarity vector : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.ioapicMapPinToVector apic pin level polarity vector) (Fl4Spec.ioapicMapPinToVector apic pin level polarity vector) :=
  mrel_machineOpLift (hop.ioapicMapPin_rel apic pin level polarity vector)

theorem out8_equiv (hop : OpaqueRel RestRel) (port : Word16) (value : BitVec 8) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.out8 port value) (Fl4Spec.out8 port value) :=
  mrel_machineOpLift (hop.out8_rel port value)

theorem out16_equiv (hop : OpaqueRel RestRel) (port : Word16) (value : BitVec 16) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.out16 port value) (Fl4Spec.out16 port value) :=
  mrel_machineOpLift (hop.out16_rel port value)

theorem out32_equiv (hop : OpaqueRel RestRel) (port : Word16) (value : BitVec 32) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.out32 port value) (Fl4Spec.out32 port value) :=
  mrel_machineOpLift (hop.out32_rel port value)

theorem in8_equiv (hop : OpaqueRel RestRel) (port : Word16) :
    MRel (MachineStateRel RestRel) Eq (MachineOps.in8 port) (Fl4Spec.in8 port) := by
  unfold MachineOps.in8 Fl4Spec.in8
  exact mrel_kbind (mrel_machineOpLift (hop.in8_rel port))
    (mrel_gets fun sH sL h => (hop.in8Val_eq sH sL h).symm)

theorem in16_equiv (hop : OpaqueRel RestRel) (port : Word16) :
    MRel (MachineStateRel RestRel) Eq (MachineOps.in16 port) (Fl4Spec.in16 port) := by
  unfold MachineOps.in16 Fl4Spec.in16
  exact mrel_kbind (mrel_machineOpLift (hop.in16_rel port))
    (mrel_gets fun sH sL h => (hop.in16Val_eq sH sL h).symm)

theorem in32_equiv (hop : OpaqueRel RestRel) (port : Word16) :
    MRel (MachineStateRel RestRel) Eq (MachineOps.in32 port) (Fl4Spec.in32 port) := by
  unfold MachineOps.in32 Fl4Spec.in32
  exact mrel_kbind (mrel_machineOpLift (hop.in32_rel port))
    (mrel_gets fun sH sL h => (hop.in32Val_eq sH sL h).symm)

theorem getFaultAddress_equiv (hop : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.getFaultAddress Fl4Spec.getFaultAddress :=
  mrel_gets fun sH sL h => (hop.faultAddress_eq sH sL h).symm

theorem enableFpu_equiv (hop : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.enableFpu Fl4Spec.enableFpu := by
  unfold MachineOps.enableFpu Fl4Spec.enableFpu
  exact mrel_kbind (mrel_machineOpLift hop.enableFpu_rel)
    (mrel_modify fun _ _ h => { h with fpuEnabled_eq := rfl })

theorem disableFpu_equiv (hop : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.disableFpu Fl4Spec.disableFpu := by
  unfold MachineOps.disableFpu Fl4Spec.disableFpu
  exact mrel_kbind (mrel_machineOpLift hop.disableFpu_rel)
    (mrel_modify fun _ _ h => { h with fpuEnabled_eq := rfl })

theorem readFpuState_equiv (hop : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.readFpuState Fl4Spec.readFpuState := by
  unfold MachineOps.readFpuState Fl4Spec.readFpuState
  refine mrel_kbind (mrel_stateAssert fun _ _ h => by rw [h.fpuEnabled_eq]) ?_
  exact mrel_machineRestLift (mrel_gets fun rH rL hr => (hop.readFpuState_eq rH rL hr).symm)

theorem writeFpuState_equiv (hop : OpaqueRel RestRel) (fpu : FpuState) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.writeFpuState fpu) (Fl4Spec.writeFpuState fpu) := by
  unfold MachineOps.writeFpuState Fl4Spec.writeFpuState
  exact mrel_kbind (mrel_stateAssert fun _ _ h => by rw [h.fpuEnabled_eq])
    (mrel_machineOpLift (hop.writeFpuState_rel fpu))

end

end L4vRefX64.Equiv.Hardware
