/-
Canonical injective (and where exact, bijective) value embeddings from
unmodified `L4vRefA64.Spec.*` types into `Fl4SpecA64.*` types.

Key properties:
- Every `emb*` map is injective (`emb*_injective`).
- All `ext`-hooked target constructors (`ArchCap.ext`, `ArchKernelObj.ext`,
  `AObjectType.ext`, `AAType.ext`, `ThreadState.ext`) are outside the image
  of `emb*`, and `Tcb.tcbExt := ExtTcb.default .nullCap`,
  `Vcpu.vcpuExt := ExtVcpu.blank`.
- `embIrq : BitVec 9 → BitVec 13` and `embSgiTarget : BitVec 3 → BitVec 32`
  are zero-extending `BitVec.setWidth` injections.
-/
import L4vRefA64.Spec
import Fl4SpecA64

namespace L4vRefA64.Rel

open L4vRefA64.Prim
open L4vRefA64.Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## Width-widening injections (`Irq 9→13`, `SgiTarget 3→32`) -/

def embIrq (i : BitVec 9) : Fl4SpecA64.Irq := i.setWidth 13

theorem embIrq_toNat (i : BitVec 9) : (embIrq i).toNat = i.toNat := by
  change (BitVec.setWidth 13 i).toNat = i.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

theorem embIrq_injective : Function.Injective embIrq := by
  intro a b h
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simpa [embIrq_toNat] using this

@[simp] theorem embIrq_eq_iff (a b : BitVec 9) : embIrq a = embIrq b ↔ a = b :=
  embIrq_injective.eq_iff

theorem embIrq_le_iff (a b : BitVec 9) : embIrq a ≤ embIrq b ↔ a ≤ b := by
  simp [BitVec.le_def, embIrq_toNat]

theorem embIrq_lt_iff (a b : BitVec 9) : embIrq a < embIrq b ↔ a < b := by
  simp [BitVec.lt_def, embIrq_toNat]

theorem embIrq_ofNat (n : Nat) (hn : n < 512) :
    embIrq (BitVec.ofNat 9 n) = BitVec.ofNat 13 n := by
  apply BitVec.eq_of_toNat_eq
  change (embIrq (BitVec.ofNat 9 n)).toNat = (BitVec.ofNat 13 n).toNat
  rw [embIrq_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem ucast_embIrq (w : Nat) (i : BitVec 9) :
    (embIrq i).setWidth w = i.setWidth w := by
  apply BitVec.eq_of_toNat_eq
  simp [embIrq_toNat, BitVec.toNat_setWidth]

def embSgiTarget (t : BitVec 3) : Fl4SpecA64.SgiTarget := t.setWidth 32

theorem embSgiTarget_toNat (t : BitVec 3) : (embSgiTarget t).toNat = t.toNat := by
  change (BitVec.setWidth 32 t).toNat = t.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := t.isLt; omega)

theorem embSgiTarget_injective : Function.Injective embSgiTarget := by
  intro a b h
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simpa [embSgiTarget_toNat] using this

@[simp] theorem embSgiTarget_eq_iff (a b : BitVec 3) :
    embSgiTarget a = embSgiTarget b ↔ a = b :=
  embSgiTarget_injective.eq_iff

theorem ucast_embSgiTarget (w : Nat) (t : BitVec 3) :
    (embSgiTarget t).setWidth w = t.setWidth w := by
  apply BitVec.eq_of_toNat_eq
  simp [embSgiTarget_toNat, BitVec.toNat_setWidth]

/-! ## Generic bijection helpers for function/set transport -/

theorem set_image_inter {α β : Type} {f : α → β} (hf : Function.Injective f) (S T : Set α) :
    f '' (S ∩ T) = (f '' S) ∩ (f '' T) := Set.image_inter hf

theorem set_image_diff {α β : Type} {f : α → β} (hf : Function.Injective f) (S T : Set α) :
    f '' (S \ T) = (f '' S) \ (f '' T) := Set.image_sdiff hf S T

theorem set_image_union {α β : Type} (f : α → β) (S T : Set α) :
    f '' (S ∪ T) = (f '' S) ∪ (f '' T) := Set.image_union f S T

theorem set_image_univ {α β : Type} {f : α → β} (hf : Function.Surjective f) :
    f '' Set.univ = Set.univ := Set.image_univ_of_surjective hf

theorem fun_update_comp {α β γ : Type} {inst1 : DecidableEq α} {inst2 : DecidableEq β}
    {e : α → β} {u : β → α}
    (heu : ∀ x, u (e x) = x) (hue : ∀ y, e (u y) = y)
    (f : α → γ) (a : α) (v : γ) :
    (fun b => @Function.update α (fun _ => γ) inst1 f a v (u b)) =
      @Function.update β (fun _ => γ) inst2 (fun b => f (u b)) (e a) v := by
  funext b
  by_cases h : b = e a
  · subst h; simp [Function.update, heu]
  · have h' : u b ≠ a := fun h1 => h (by rw [← h1, hue])
    simp [Function.update, h, h']

/-! ## Basic finite enum bijections -/

def embRights : CapRights_A.rights → Rights
  | .AllowRead => .allowRead
  | .AllowWrite => .allowWrite
  | .AllowGrant => .allowGrant
  | .AllowGrantReply => .allowGrantReply

def unembRights : Rights → CapRights_A.rights
  | .allowRead => .AllowRead
  | .allowWrite => .AllowWrite
  | .allowGrant => .AllowGrant
  | .allowGrantReply => .AllowGrantReply

@[simp] theorem unembRights_emb (x) : unembRights (embRights x) = x := by cases x <;> rfl
@[simp] theorem embRights_unemb (x) : embRights (unembRights x) = x := by cases x <;> rfl
theorem embRights_injective : Function.Injective embRights := Function.LeftInverse.injective unembRights_emb
theorem embRights_surjective : Function.Surjective embRights := Function.RightInverse.surjective embRights_unemb

def embRightsSet (S : Set CapRights_A.rights) : CapRights := embRights '' S

@[simp] theorem embRightsSet_mem (r : CapRights_A.rights) (S : Set CapRights_A.rights) :
    embRights r ∈ embRightsSet S ↔ r ∈ S :=
  embRights_injective.mem_set_image

theorem embRightsSet_injective : Function.Injective embRightsSet :=
  Set.image_injective.mpr embRights_injective

@[simp] theorem embRightsSet_eq_iff (S T : Set CapRights_A.rights) :
    embRightsSet S = embRightsSet T ↔ S = T := embRightsSet_injective.eq_iff

@[simp] theorem embRightsSet_empty : embRightsSet ∅ = ∅ := Set.image_empty _
@[simp] theorem embRightsSet_univ : embRightsSet Set.univ = Set.univ := set_image_univ embRights_surjective
@[simp] theorem embRightsSet_insert (r S) : embRightsSet (insert r S) = insert (embRights r) (embRightsSet S) := Set.image_insert_eq
@[simp] theorem embRightsSet_inter (S T) : embRightsSet (S ∩ T) = embRightsSet S ∩ embRightsSet T := set_image_inter embRights_injective S T
@[simp] theorem embRightsSet_union (S T) : embRightsSet (S ∪ T) = embRightsSet S ∪ embRightsSet T := set_image_union _ S T
@[simp] theorem embRightsSet_diff (S T) : embRightsSet (S \ T) = embRightsSet S \ embRightsSet T := set_image_diff embRights_injective S T

def embVMAttribute : ArchVMAttributes_A.vm_attribute → VMAttribute
  | .Global => .global
  | .Execute => .execute
  | .Device => .device

def unembVMAttribute : VMAttribute → ArchVMAttributes_A.vm_attribute
  | .global => .Global
  | .execute => .Execute
  | .device => .Device

@[simp] theorem unembVMAttribute_emb (x) : unembVMAttribute (embVMAttribute x) = x := by cases x <;> rfl
@[simp] theorem embVMAttribute_unemb (x) : embVMAttribute (unembVMAttribute x) = x := by cases x <;> rfl
theorem embVMAttribute_injective : Function.Injective embVMAttribute := Function.LeftInverse.injective unembVMAttribute_emb
theorem embVMAttribute_surjective : Function.Surjective embVMAttribute := Function.RightInverse.surjective embVMAttribute_unemb

def embVMAttrs (S : Set ArchVMAttributes_A.vm_attribute) : VMAttributes := embVMAttribute '' S

@[simp] theorem embVMAttrs_mem (a S) : embVMAttribute a ∈ embVMAttrs S ↔ a ∈ S :=
  embVMAttribute_injective.mem_set_image

theorem embVMAttrs_injective : Function.Injective embVMAttrs :=
  Set.image_injective.mpr embVMAttribute_injective

@[simp] theorem embVMAttrs_eq_iff (S T) : embVMAttrs S = embVMAttrs T ↔ S = T := embVMAttrs_injective.eq_iff
@[simp] theorem embVMAttrs_empty : embVMAttrs ∅ = ∅ := Set.image_empty _
@[simp] theorem embVMAttrs_insert (a S) : embVMAttrs (insert a S) = insert (embVMAttribute a) (embVMAttrs S) := Set.image_insert_eq
@[simp] theorem embVMAttrs_inter (S T) : embVMAttrs (S ∩ T) = embVMAttrs S ∩ embVMAttrs T := set_image_inter embVMAttribute_injective S T
@[simp] theorem embVMAttrs_union (S T) : embVMAttrs (S ∪ T) = embVMAttrs S ∪ embVMAttrs T := set_image_union _ S T
@[simp] theorem embVMAttrs_diff (S T) : embVMAttrs (S \ T) = embVMAttrs S \ embVMAttrs T := set_image_diff embVMAttribute_injective S T

def embTcbFlag : Structs_B.tcb_flag → TcbFlag
  | .FpuDisabled => .fpuDisabled

def unembTcbFlag : TcbFlag → Structs_B.tcb_flag
  | .fpuDisabled => .FpuDisabled

@[simp] theorem unembTcbFlag_emb (x) : unembTcbFlag (embTcbFlag x) = x := by cases x; rfl
@[simp] theorem embTcbFlag_unemb (x) : embTcbFlag (unembTcbFlag x) = x := by cases x; rfl
theorem embTcbFlag_injective : Function.Injective embTcbFlag := Function.LeftInverse.injective unembTcbFlag_emb
theorem embTcbFlag_surjective : Function.Surjective embTcbFlag := Function.RightInverse.surjective embTcbFlag_unemb

def embTcbFlags (S : Set Structs_B.tcb_flag) : TcbFlags := embTcbFlag '' S

@[simp] theorem embTcbFlags_mem (f S) : embTcbFlag f ∈ embTcbFlags S ↔ f ∈ S :=
  embTcbFlag_injective.mem_set_image

theorem embTcbFlags_injective : Function.Injective embTcbFlags :=
  Set.image_injective.mpr embTcbFlag_injective

@[simp] theorem embTcbFlags_eq_iff (S T) : embTcbFlags S = embTcbFlags T ↔ S = T := embTcbFlags_injective.eq_iff
@[simp] theorem embTcbFlags_empty : embTcbFlags ∅ = ∅ := Set.image_empty _
@[simp] theorem embTcbFlags_insert (a S) : embTcbFlags (insert a S) = insert (embTcbFlag a) (embTcbFlags S) := Set.image_insert_eq
@[simp] theorem embTcbFlags_inter (S T) : embTcbFlags (S ∩ T) = embTcbFlags S ∩ embTcbFlags T := set_image_inter embTcbFlag_injective S T
@[simp] theorem embTcbFlags_union (S T) : embTcbFlags (S ∪ T) = embTcbFlags S ∪ embTcbFlags T := set_image_union _ S T
@[simp] theorem embTcbFlags_diff (S T) : embTcbFlags (S \ T) = embTcbFlags S \ embTcbFlags T := set_image_diff embTcbFlag_injective S T

def embRegionUse : Arch_Structs_B.arm_vspace_region_use → ArmVSpaceRegionUse
  | .ArmVSpaceUserRegion => .armVSpaceUserRegion
  | .ArmVSpaceInvalidRegion => .armVSpaceInvalidRegion
  | .ArmVSpaceKernelWindow => .armVSpaceKernelWindow
  | .ArmVSpaceDeviceWindow => .armVSpaceDeviceWindow

def unembRegionUse : ArmVSpaceRegionUse → Arch_Structs_B.arm_vspace_region_use
  | .armVSpaceUserRegion => .ArmVSpaceUserRegion
  | .armVSpaceInvalidRegion => .ArmVSpaceInvalidRegion
  | .armVSpaceKernelWindow => .ArmVSpaceKernelWindow
  | .armVSpaceDeviceWindow => .ArmVSpaceDeviceWindow

@[simp] theorem unembRegionUse_emb (x) : unembRegionUse (embRegionUse x) = x := by cases x <;> rfl
@[simp] theorem embRegionUse_unemb (x) : embRegionUse (unembRegionUse x) = x := by cases x <;> rfl
theorem embRegionUse_injective : Function.Injective embRegionUse := Function.LeftInverse.injective unembRegionUse_emb
@[simp] theorem embRegionUse_eq_iff (a b) : embRegionUse a = embRegionUse b ↔ a = b := embRegionUse_injective.eq_iff

def embFlushType : Arch_Structs_B.flush_type → FlushType
  | .Clean => .clean
  | .Invalidate => .invalidate
  | .CleanInvalidate => .cleanInvalidate
  | .Unify => .unify

def unembFlushType : FlushType → Arch_Structs_B.flush_type
  | .clean => .Clean
  | .invalidate => .Invalidate
  | .cleanInvalidate => .CleanInvalidate
  | .unify => .Unify

@[simp] theorem unembFlushType_emb (x) : unembFlushType (embFlushType x) = x := by cases x <;> rfl
@[simp] theorem embFlushType_unemb (x) : embFlushType (unembFlushType x) = x := by cases x <;> rfl
theorem embFlushType_injective : Function.Injective embFlushType := Function.LeftInverse.injective unembFlushType_emb
@[simp] theorem embFlushType_eq_iff (a b) : embFlushType a = embFlushType b ↔ a = b := embFlushType_injective.eq_iff

def embPtType : MachineTypes.pt_type → PtType
  | .VSRootPT_T => .vsRootPtT
  | .NormalPT_T => .normalPtT

def unembPtType : PtType → MachineTypes.pt_type
  | .vsRootPtT => .VSRootPT_T
  | .normalPtT => .NormalPT_T

@[simp] theorem unembPtType_emb (x) : unembPtType (embPtType x) = x := by cases x <;> rfl
@[simp] theorem embPtType_unemb (x) : embPtType (unembPtType x) = x := by cases x <;> rfl
theorem embPtType_injective : Function.Injective embPtType := Function.LeftInverse.injective unembPtType_emb
@[simp] theorem embPtType_eq_iff (a b) : embPtType a = embPtType b ↔ a = b := embPtType_injective.eq_iff

def embVMFaultType : MachineTypes.vmfault_type → VMFaultType
  | .ARMDataAbort => .armDataAbort
  | .ARMPrefetchAbort => .armPrefetchAbort

def unembVMFaultType : VMFaultType → MachineTypes.vmfault_type
  | .armDataAbort => .ARMDataAbort
  | .armPrefetchAbort => .ARMPrefetchAbort

@[simp] theorem unembVMFaultType_emb (x) : unembVMFaultType (embVMFaultType x) = x := by cases x <;> rfl
@[simp] theorem embVMFaultType_unemb (x) : embVMFaultType (unembVMFaultType x) = x := by cases x <;> rfl

def embHypFaultType : MachineTypes.hyp_fault_type → HypFaultType
  | .ARMVCPUFault h => .armVCPUFault h

def unembHypFaultType : HypFaultType → MachineTypes.hyp_fault_type
  | .armVCPUFault h => .ARMVCPUFault h

@[simp] theorem unembHypFaultType_emb (x) : unembHypFaultType (embHypFaultType x) = x := by cases x; rfl
@[simp] theorem embHypFaultType_unemb (x) : embHypFaultType (unembHypFaultType x) = x := by cases x; rfl

def embVMPageSize : MachineTypes.vmpage_size → VMPageSize
  | .ARMSmallPage => .armSmallPage
  | .ARMLargePage => .armLargePage
  | .ARMHugePage => .armHugePage

def unembVMPageSize : VMPageSize → MachineTypes.vmpage_size
  | .armSmallPage => .ARMSmallPage
  | .armLargePage => .ARMLargePage
  | .armHugePage => .ARMHugePage

@[simp] theorem unembVMPageSize_emb (x) : unembVMPageSize (embVMPageSize x) = x := by cases x <;> rfl
@[simp] theorem embVMPageSize_unemb (x) : embVMPageSize (unembVMPageSize x) = x := by cases x <;> rfl
theorem embVMPageSize_injective : Function.Injective embVMPageSize := Function.LeftInverse.injective unembVMPageSize_emb
@[simp] theorem embVMPageSize_eq_iff (a b) : embVMPageSize a = embVMPageSize b ↔ a = b := embVMPageSize_injective.eq_iff

def embVPPIEventIRQ : MachineTypes.vppievent_irq → VPPIEventIRQ
  | .VPPIEventIRQ_VTimer => .vppiEventIRQ_VTimer

def unembVPPIEventIRQ : VPPIEventIRQ → MachineTypes.vppievent_irq
  | .vppiEventIRQ_VTimer => .VPPIEventIRQ_VTimer

@[simp] theorem unembVPPIEventIRQ_emb (x) : unembVPPIEventIRQ (embVPPIEventIRQ x) = x := by cases x; rfl
@[simp] theorem embVPPIEventIRQ_unemb (x) : embVPPIEventIRQ (unembVPPIEventIRQ x) = x := by cases x; rfl
theorem embVPPIEventIRQ_injective : Function.Injective embVPPIEventIRQ := Function.LeftInverse.injective unembVPPIEventIRQ_emb
@[simp] theorem embVPPIEventIRQ_eq_iff (a b) : embVPPIEventIRQ a = embVPPIEventIRQ b ↔ a = b := embVPPIEventIRQ_injective.eq_iff

def embRegister : MachineTypes.register → Register
  | .X0 => .x0 | .X1 => .x1 | .X2 => .x2 | .X3 => .x3 | .X4 => .x4
  | .X5 => .x5 | .X6 => .x6 | .X7 => .x7 | .X8 => .x8 | .X9 => .x9
  | .X10 => .x10 | .X11 => .x11 | .X12 => .x12 | .X13 => .x13 | .X14 => .x14
  | .X15 => .x15 | .X16 => .x16 | .X17 => .x17 | .X18 => .x18 | .X19 => .x19
  | .X20 => .x20 | .X21 => .x21 | .X22 => .x22 | .X23 => .x23 | .X24 => .x24
  | .X25 => .x25 | .X26 => .x26 | .X27 => .x27 | .X28 => .x28 | .X29 => .x29
  | .X30 => .x30 | .SP_EL0 => .spEl0 | .NextIP => .nextIP | .SPSR_EL1 => .spsrEl1
  | .FaultIP => .faultIP | .TPIDR_EL0 => .tpidrEl0 | .TPIDRRO_EL0 => .tpidrroEl0

def unembRegister : Register → MachineTypes.register
  | .x0 => .X0 | .x1 => .X1 | .x2 => .X2 | .x3 => .X3 | .x4 => .X4
  | .x5 => .X5 | .x6 => .X6 | .x7 => .X7 | .x8 => .X8 | .x9 => .X9
  | .x10 => .X10 | .x11 => .X11 | .x12 => .X12 | .x13 => .X13 | .x14 => .X14
  | .x15 => .X15 | .x16 => .X16 | .x17 => .X17 | .x18 => .X18 | .x19 => .X19
  | .x20 => .X20 | .x21 => .X21 | .x22 => .X22 | .x23 => .X23 | .x24 => .X24
  | .x25 => .X25 | .x26 => .X26 | .x27 => .X27 | .x28 => .X28 | .x29 => .X29
  | .x30 => .X30 | .spEl0 => .SP_EL0 | .nextIP => .NextIP | .spsrEl1 => .SPSR_EL1
  | .faultIP => .FaultIP | .tpidrEl0 => .TPIDR_EL0 | .tpidrroEl0 => .TPIDRRO_EL0

@[simp] theorem unembRegister_emb (x) : unembRegister (embRegister x) = x := by cases x <;> rfl
@[simp] theorem embRegister_unemb (x) : embRegister (unembRegister x) = x := by cases x <;> rfl
theorem embRegister_injective : Function.Injective embRegister := Function.LeftInverse.injective unembRegister_emb
@[simp] theorem embRegister_eq_iff (a b) : embRegister a = embRegister b ↔ a = b := embRegister_injective.eq_iff

def embVCPUReg : MachineTypes.vcpureg → VCPUReg
  | .VCPURegSCTLR => .vcpuRegSCTLR | .VCPURegCPACR => .vcpuRegCPACR | .VCPURegTCR => .vcpuRegTCR
  | .VCPURegTTBR0 => .vcpuRegTTBR0 | .VCPURegTTBR1 => .vcpuRegTTBR1 | .VCPURegMAIR => .vcpuRegMAIR
  | .VCPURegAMAIR => .vcpuRegAMAIR | .VCPURegCIDR => .vcpuRegCIDR | .VCPURegAFSR0 => .vcpuRegAFSR0
  | .VCPURegAFSR1 => .vcpuRegAFSR1 | .VCPURegESR => .vcpuRegESR | .VCPURegFAR => .vcpuRegFAR
  | .VCPURegPAR => .vcpuRegPAR | .VCPURegVBAR => .vcpuRegVBAR | .VCPURegTPIDR_EL1 => .vcpuRegTPIDR_EL1
  | .VCPURegVMPIDR_EL2 => .vcpuRegVMPIDR_EL2 | .VCPURegSP_EL1 => .vcpuRegSP_EL1
  | .VCPURegELR_EL1 => .vcpuRegELR_EL1 | .VCPURegSPSR_EL1 => .vcpuRegSPSR_EL1
  | .VCPURegCSSELR_EL1 => .vcpuRegCSSELR_EL1 | .VCPURegVDISR_EL2 => .vcpuRegVDISR_EL2
  | .VCPURegCNTV_CTL => .vcpuRegCNTV_CTL | .VCPURegCNTV_CVAL => .vcpuRegCNTV_CVAL
  | .VCPURegCNTVOFF => .vcpuRegCNTVOFF | .VCPURegCNTKCTL_EL1 => .vcpuRegCNTKCTL_EL1

def unembVCPUReg : VCPUReg → MachineTypes.vcpureg
  | .vcpuRegSCTLR => .VCPURegSCTLR | .vcpuRegCPACR => .VCPURegCPACR | .vcpuRegTCR => .VCPURegTCR
  | .vcpuRegTTBR0 => .VCPURegTTBR0 | .vcpuRegTTBR1 => .VCPURegTTBR1 | .vcpuRegMAIR => .VCPURegMAIR
  | .vcpuRegAMAIR => .VCPURegAMAIR | .vcpuRegCIDR => .VCPURegCIDR | .vcpuRegAFSR0 => .VCPURegAFSR0
  | .vcpuRegAFSR1 => .VCPURegAFSR1 | .vcpuRegESR => .VCPURegESR | .vcpuRegFAR => .VCPURegFAR
  | .vcpuRegPAR => .VCPURegPAR | .vcpuRegVBAR => .VCPURegVBAR | .vcpuRegTPIDR_EL1 => .VCPURegTPIDR_EL1
  | .vcpuRegVMPIDR_EL2 => .VCPURegVMPIDR_EL2 | .vcpuRegSP_EL1 => .VCPURegSP_EL1
  | .vcpuRegELR_EL1 => .VCPURegELR_EL1 | .vcpuRegSPSR_EL1 => .VCPURegSPSR_EL1
  | .vcpuRegCSSELR_EL1 => .VCPURegCSSELR_EL1 | .vcpuRegVDISR_EL2 => .VCPURegVDISR_EL2
  | .vcpuRegCNTV_CTL => .VCPURegCNTV_CTL | .vcpuRegCNTV_CVAL => .VCPURegCNTV_CVAL
  | .vcpuRegCNTVOFF => .VCPURegCNTVOFF | .vcpuRegCNTKCTL_EL1 => .VCPURegCNTKCTL_EL1

@[simp] theorem unembVCPUReg_emb (x) : unembVCPUReg (embVCPUReg x) = x := by cases x <;> rfl
@[simp] theorem embVCPUReg_unemb (x) : embVCPUReg (unembVCPUReg x) = x := by cases x <;> rfl
theorem embVCPUReg_injective : Function.Injective embVCPUReg := Function.LeftInverse.injective unembVCPUReg_emb
@[simp] theorem embVCPUReg_eq_iff (a b) : embVCPUReg a = embVCPUReg b ↔ a = b := embVCPUReg_injective.eq_iff

def embArchInvocationLabel : ArchInvocationLabels_H.arch_invocation_label → ArchInvocationLabel
  | .ARMVSpaceClean_Data => .armVSpaceCleanData
  | .ARMVSpaceInvalidate_Data => .armVSpaceInvalidateData
  | .ARMVSpaceCleanInvalidate_Data => .armVSpaceCleanInvalidateData
  | .ARMVSpaceUnify_Instruction => .armVSpaceUnifyInstruction
  | .ARMSMCCall => .armSMCCall
  | .ARMPageTableMap => .armPageTableMap
  | .ARMPageTableUnmap => .armPageTableUnmap
  | .ARMPageMap => .armPageMap
  | .ARMPageUnmap => .armPageUnmap
  | .ARMPageClean_Data => .armPageCleanData
  | .ARMPageInvalidate_Data => .armPageInvalidateData
  | .ARMPageCleanInvalidate_Data => .armPageCleanInvalidateData
  | .ARMPageUnify_Instruction => .armPageUnifyInstruction
  | .ARMPageGetAddress => .armPageGetAddress
  | .ARMASIDControlMakePool => .armASIDControlMakePool
  | .ARMASIDPoolAssign => .armASIDPoolAssign
  | .ARMVCPUSetTCB => .armVCPUSetTCB
  | .ARMVCPUInjectIRQ => .armVCPUInjectIRQ
  | .ARMVCPUReadReg => .armVCPUReadReg
  | .ARMVCPUWriteReg => .armVCPUWriteReg
  | .ARMVCPUAckVPPI => .armVCPUAckVPPI
  | .ARMIRQIssueIRQHandlerTrigger => .armIRQIssueIRQHandlerTrigger
  | .ARMIRQIssueSGISignal => .armIRQIssueSGISignal

def unembArchInvocationLabel : ArchInvocationLabel → ArchInvocationLabels_H.arch_invocation_label
  | .armVSpaceCleanData => .ARMVSpaceClean_Data
  | .armVSpaceInvalidateData => .ARMVSpaceInvalidate_Data
  | .armVSpaceCleanInvalidateData => .ARMVSpaceCleanInvalidate_Data
  | .armVSpaceUnifyInstruction => .ARMVSpaceUnify_Instruction
  | .armSMCCall => .ARMSMCCall
  | .armPageTableMap => .ARMPageTableMap
  | .armPageTableUnmap => .ARMPageTableUnmap
  | .armPageMap => .ARMPageMap
  | .armPageUnmap => .ARMPageUnmap
  | .armPageCleanData => .ARMPageClean_Data
  | .armPageInvalidateData => .ARMPageInvalidate_Data
  | .armPageCleanInvalidateData => .ARMPageCleanInvalidate_Data
  | .armPageUnifyInstruction => .ARMPageUnify_Instruction
  | .armPageGetAddress => .ARMPageGetAddress
  | .armASIDControlMakePool => .ARMASIDControlMakePool
  | .armASIDPoolAssign => .ARMASIDPoolAssign
  | .armVCPUSetTCB => .ARMVCPUSetTCB
  | .armVCPUInjectIRQ => .ARMVCPUInjectIRQ
  | .armVCPUReadReg => .ARMVCPUReadReg
  | .armVCPUWriteReg => .ARMVCPUWriteReg
  | .armVCPUAckVPPI => .ARMVCPUAckVPPI
  | .armIRQIssueIRQHandlerTrigger => .ARMIRQIssueIRQHandlerTrigger
  | .armIRQIssueSGISignal => .ARMIRQIssueSGISignal

@[simp] theorem unembArchInvocationLabel_emb (x) : unembArchInvocationLabel (embArchInvocationLabel x) = x := by cases x <;> rfl
@[simp] theorem embArchInvocationLabel_unemb (x) : embArchInvocationLabel (unembArchInvocationLabel x) = x := by cases x <;> rfl
theorem embArchInvocationLabel_injective : Function.Injective embArchInvocationLabel := Function.LeftInverse.injective unembArchInvocationLabel_emb
@[simp] theorem embArchInvocationLabel_eq_iff (a b) : embArchInvocationLabel a = embArchInvocationLabel b ↔ a = b := embArchInvocationLabel_injective.eq_iff

def embGenInvocationLabels : InvocationLabels_H.gen_invocation_labels → GenInvocationLabels
  | .InvalidInvocation => .invalidInvocation
  | .UntypedRetype => .untypedRetype
  | .TCBReadRegisters => .tcbReadRegisters
  | .TCBWriteRegisters => .tcbWriteRegisters
  | .TCBCopyRegisters => .tcbCopyRegisters
  | .TCBConfigure => .tcbConfigure
  | .TCBSetPriority => .tcbSetPriority
  | .TCBSetMCPriority => .tcbSetMCPriority
  | .TCBSetSchedParams => .tcbSetSchedParams
  | .TCBSetTimeoutEndpoint => .tcbSetTimeoutEndpoint
  | .TCBSetIPCBuffer => .tcbSetIPCBuffer
  | .TCBSetSpace => .tcbSetSpace
  | .TCBSuspend => .tcbSuspend
  | .TCBResume => .tcbResume
  | .TCBBindNotification => .tcbBindNotification
  | .TCBUnbindNotification => .tcbUnbindNotification
  | .TCBSetTLSBase => .tcbSetTLSBase
  | .TCBSetFlags => .tcbSetFlags
  | .CNodeRevoke => .cnodeRevoke
  | .CNodeDelete => .cnodeDelete
  | .CNodeCancelBadgedSends => .cnodeCancelBadgedSends
  | .CNodeCopy => .cnodeCopy
  | .CNodeMint => .cnodeMint
  | .CNodeMove => .cnodeMove
  | .CNodeMutate => .cnodeMutate
  | .CNodeRotate => .cnodeRotate
  | .IRQIssueIRQHandler => .irqIssueIRQHandler
  | .IRQAckIRQ => .irqAckIRQ
  | .IRQSetIRQHandler => .irqSetIRQHandler
  | .IRQClearIRQHandler => .irqClearIRQHandler
  | .DomainSetSet => .domainSetSet
  | .DomainScheduleConfigure => .domainScheduleConfigure
  | .DomainScheduleSetStart => .domainScheduleSetStart
  | .SchedControlConfigureFlags => .schedControlConfigureFlags
  | .SchedContextBind => .schedContextBind
  | .SchedContextUnbind => .schedContextUnbind
  | .SchedContextUnbindObject => .schedContextUnbindObject
  | .SchedContextConsumed => .schedContextConsumed
  | .SchedContextYieldTo => .schedContextYieldTo

def unembGenInvocationLabels : GenInvocationLabels → InvocationLabels_H.gen_invocation_labels
  | .invalidInvocation => .InvalidInvocation
  | .untypedRetype => .UntypedRetype
  | .tcbReadRegisters => .TCBReadRegisters
  | .tcbWriteRegisters => .TCBWriteRegisters
  | .tcbCopyRegisters => .TCBCopyRegisters
  | .tcbConfigure => .TCBConfigure
  | .tcbSetPriority => .TCBSetPriority
  | .tcbSetMCPriority => .TCBSetMCPriority
  | .tcbSetSchedParams => .TCBSetSchedParams
  | .tcbSetTimeoutEndpoint => .TCBSetTimeoutEndpoint
  | .tcbSetIPCBuffer => .TCBSetIPCBuffer
  | .tcbSetSpace => .TCBSetSpace
  | .tcbSuspend => .TCBSuspend
  | .tcbResume => .TCBResume
  | .tcbBindNotification => .TCBBindNotification
  | .tcbUnbindNotification => .TCBUnbindNotification
  | .tcbSetTLSBase => .TCBSetTLSBase
  | .tcbSetFlags => .TCBSetFlags
  | .cnodeRevoke => .CNodeRevoke
  | .cnodeDelete => .CNodeDelete
  | .cnodeCancelBadgedSends => .CNodeCancelBadgedSends
  | .cnodeCopy => .CNodeCopy
  | .cnodeMint => .CNodeMint
  | .cnodeMove => .CNodeMove
  | .cnodeMutate => .CNodeMutate
  | .cnodeRotate => .CNodeRotate
  | .irqIssueIRQHandler => .IRQIssueIRQHandler
  | .irqAckIRQ => .IRQAckIRQ
  | .irqSetIRQHandler => .IRQSetIRQHandler
  | .irqClearIRQHandler => .IRQClearIRQHandler
  | .domainSetSet => .DomainSetSet
  | .domainScheduleConfigure => .DomainScheduleConfigure
  | .domainScheduleSetStart => .DomainScheduleSetStart
  | .schedControlConfigureFlags => .SchedControlConfigureFlags
  | .schedContextBind => .SchedContextBind
  | .schedContextUnbind => .SchedContextUnbind
  | .schedContextUnbindObject => .SchedContextUnbindObject
  | .schedContextConsumed => .SchedContextConsumed
  | .schedContextYieldTo => .SchedContextYieldTo

@[simp] theorem unembGenInvocationLabels_emb (x) : unembGenInvocationLabels (embGenInvocationLabels x) = x := by cases x <;> rfl
@[simp] theorem embGenInvocationLabels_unemb (x) : embGenInvocationLabels (unembGenInvocationLabels x) = x := by cases x <;> rfl
theorem embGenInvocationLabels_injective : Function.Injective embGenInvocationLabels := Function.LeftInverse.injective unembGenInvocationLabels_emb
@[simp] theorem embGenInvocationLabels_eq_iff (a b) : embGenInvocationLabels a = embGenInvocationLabels b ↔ a = b := embGenInvocationLabels_injective.eq_iff

def embInvocationLabel : InvocationLabels_H.invocation_label → InvocationLabel
  | .GenInvocationLabel l => .genInvocationLabel (embGenInvocationLabels l)
  | .ArchInvocationLabel l => .archInvocationLabel (embArchInvocationLabel l)

def unembInvocationLabel : InvocationLabel → InvocationLabels_H.invocation_label
  | .genInvocationLabel l => .GenInvocationLabel (unembGenInvocationLabels l)
  | .archInvocationLabel l => .ArchInvocationLabel (unembArchInvocationLabel l)

@[simp] theorem unembInvocationLabel_emb (x) : unembInvocationLabel (embInvocationLabel x) = x := by cases x <;> simp [embInvocationLabel, unembInvocationLabel]
@[simp] theorem embInvocationLabel_unemb (x) : embInvocationLabel (unembInvocationLabel x) = x := by cases x <;> simp [embInvocationLabel, unembInvocationLabel]
theorem embInvocationLabel_injective : Function.Injective embInvocationLabel := Function.LeftInverse.injective unembInvocationLabel_emb
@[simp] theorem embInvocationLabel_eq_iff (a b) : embInvocationLabel a = embInvocationLabel b ↔ a = b := embInvocationLabel_injective.eq_iff

def embSyscall : Event_H.syscall → Syscall
  | .SysCall => .sysCall | .SysReplyRecv => .sysReplyRecv | .SysNBSendRecv => .sysNBSendRecv
  | .SysNBSendWait => .sysNBSendWait | .SysSend => .sysSend | .SysNBSend => .sysNBSend
  | .SysRecv => .sysRecv | .SysYield => .sysYield | .SysNBRecv => .sysNBRecv
  | .SysWait => .sysWait | .SysNBWait => .sysNBWait

def unembSyscall : Syscall → Event_H.syscall
  | .sysCall => .SysCall | .sysReplyRecv => .SysReplyRecv | .sysNBSendRecv => .SysNBSendRecv
  | .sysNBSendWait => .SysNBSendWait | .sysSend => .SysSend | .sysNBSend => .SysNBSend
  | .sysRecv => .SysRecv | .sysYield => .SysYield | .sysNBRecv => .SysNBRecv
  | .sysWait => .SysWait | .sysNBWait => .SysNBWait

@[simp] theorem unembSyscall_emb (x) : unembSyscall (embSyscall x) = x := by cases x <;> rfl
@[simp] theorem embSyscall_unemb (x) : embSyscall (unembSyscall x) = x := by cases x <;> rfl

def embEvent : Event_H.event → Event
  | .SyscallEvent s => .syscallEvent (embSyscall s)
  | .UnknownSyscall n => .unknownSyscall n
  | .UserLevelFault w1 w2 => .userLevelFault w1 w2
  | .Interrupt => .interrupt
  | .VMFaultEvent f => .vmFaultEvent (embVMFaultType f)
  | .HypervisorEvent h => .hypervisorEvent (embHypFaultType h)

def embIrqState : Structures_A.irq_state → IrqState
  | .IRQInactive => .irqInactive
  | .IRQSignal => .irqSignal
  | .IRQTimer => .irqTimer
  | .IRQReserved => .irqReserved

def unembIrqState : IrqState → Structures_A.irq_state
  | .irqInactive => .IRQInactive
  | .irqSignal => .IRQSignal
  | .irqTimer => .IRQTimer
  | .irqReserved => .IRQReserved

@[simp] theorem unembIrqState_emb (x) : unembIrqState (embIrqState x) = x := by cases x <;> rfl
@[simp] theorem embIrqState_unemb (x) : embIrqState (unembIrqState x) = x := by cases x <;> rfl
theorem embIrqState_injective : Function.Injective embIrqState := Function.LeftInverse.injective unembIrqState_emb
@[simp] theorem embIrqState_eq_iff (a b) : embIrqState a = embIrqState b ↔ a = b := embIrqState_injective.eq_iff

def embSchedulerAction : Structures_A.scheduler_action → SchedulerAction
  | .resume_cur_thread => .resumeCurThread
  | .switch_thread t => .switchThread t
  | .choose_new_thread => .chooseNewThread

theorem embSchedulerAction_injective : Function.Injective embSchedulerAction := by
  intro a b h; cases a <;> cases b <;> simp [embSchedulerAction] at h ⊢; exact h

@[simp] theorem embSchedulerAction_eq_iff (a b) :
    embSchedulerAction a = embSchedulerAction b ↔ a = b := embSchedulerAction_injective.eq_iff

/-! ## Faults, Errors, Machine / User Contexts -/

def embLookupFailure : ExceptionTypes_A.lookup_failure → LookupFailure
  | .InvalidRoot => .invalidRoot
  | .MissingCapability n => .missingCapability n
  | .DepthMismatch n m => .depthMismatch n m
  | .GuardMismatch n g => .guardMismatch n g

theorem embLookupFailure_injective : Function.Injective embLookupFailure := by
  intro a b h; cases a <;> cases b <;> simp [embLookupFailure] at h ⊢ <;> exact h

@[simp] theorem embLookupFailure_eq_iff (a b) :
    embLookupFailure a = embLookupFailure b ↔ a = b := embLookupFailure_injective.eq_iff

def embArchFault : Machine_A.arch_fault → ArchFault
  | .VMFault addr data => .vmFault addr data
  | .VCPUFault hsr => .vcpuFault hsr
  | .VPPIEvent irq => .vppiEvent (embIrq irq)
  | .VGICMaintenance d => .vgicMaintenance d

theorem embArchFault_injective : Function.Injective embArchFault := by
  intro a b h; cases a <;> cases b <;> simp [embArchFault] at h ⊢ <;> exact h

@[simp] theorem embArchFault_eq_iff (a b) :
    embArchFault a = embArchFault b ↔ a = b := embArchFault_injective.eq_iff

def embFault : ExceptionTypes_A.fault → Fault
  | .CapFault a b lf => .capFault a b (embLookupFailure lf)
  | .UnknownSyscallException n => .unknownSyscallException n
  | .UserException n c => .userException n c
  | .Timeout b => .timeout b
  | .ArchFault af => .archFault (embArchFault af)

theorem embFault_injective : Function.Injective embFault := by
  intro a b h; cases a <;> cases b <;> simp [embFault] at h ⊢ <;> exact h

@[simp] theorem embFault_eq_iff (a b) : embFault a = embFault b ↔ a = b := embFault_injective.eq_iff

def embSyscallError : ExceptionTypes_A.syscall_error → SyscallError
  | .InvalidArgument n => .invalidArgument n
  | .InvalidCapability n => .invalidCapability n
  | .IllegalOperation => .illegalOperation
  | .RangeError lo hi => .rangeError lo hi
  | .AlignmentError => .alignmentError
  | .FailedLookup b lf => .failedLookup b (embLookupFailure lf)
  | .TruncatedMessage => .truncatedMessage
  | .DeleteFirst => .deleteFirst
  | .RevokeFirst => .revokeFirst
  | .NotEnoughMemory n => .notEnoughMemory n

theorem embSyscallError_injective : Function.Injective embSyscallError := by
  intro a b h; cases a <;> cases b <;> simp [embSyscallError] at h ⊢ <;> exact h

@[simp] theorem embSyscallError_eq_iff (a b) :
    embSyscallError a = embSyscallError b ↔ a = b := embSyscallError_injective.eq_iff

def embFpuState : MachineTypes.fpu_state → FpuState
  | .FPUState regs sr cr => ⟨regs, sr, cr⟩

theorem embFpuState_injective : Function.Injective embFpuState := by
  intro a b h; cases a; cases b; simp [embFpuState] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl

@[simp] theorem embFpuState_eq_iff (a b) : embFpuState a = embFpuState b ↔ a = b := embFpuState_injective.eq_iff

def embGicVcpuInterface (g : MachineTypes.gic_vcpu_interface) : GicVcpuInterface :=
  ⟨g.vgic_hcr, g.vgic_vmcr, g.vgic_apr, g.vgic_lr⟩

theorem embGicVcpuInterface_injective : Function.Injective embGicVcpuInterface := by
  intro a b h; cases a; cases b; simp [embGicVcpuInterface] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

def embVcpuRegs (f : MachineTypes.vcpureg → BitVec 64) : VCPUReg → Word :=
  fun r => f (unembVCPUReg r)

@[simp] theorem embVcpuRegs_apply (f r) : embVcpuRegs f (embVCPUReg r) = f r := by
  simp [embVcpuRegs]

@[simp] theorem embVcpuRegs_update (f r v) :
    embVcpuRegs (Function.update f r v) = Function.update (embVcpuRegs f) (embVCPUReg r) v :=
  fun_update_comp unembVCPUReg_emb embVCPUReg_unemb f r v

theorem embVcpuRegs_injective : Function.Injective embVcpuRegs := by
  intro f g h; funext r
  have := congrFun h (embVCPUReg r)
  simpa using this

def embVcpuState (v : MachineTypes.vcpu_state) : VcpuState :=
  ⟨embGicVcpuInterface v.vcpu_vgic, embVcpuRegs v.vcpu_regs⟩

def embUserRegs (f : MachineTypes.register → BitVec 64) : UserRegs :=
  fun r => f (unembRegister r)

@[simp] theorem embUserRegs_apply (f r) : embUserRegs f (embRegister r) = f r := by
  simp [embUserRegs]

@[simp] theorem embUserRegs_update (f r v) :
    embUserRegs (Function.update f r v) = Function.update (embUserRegs f) (embRegister r) v :=
  fun_update_comp unembRegister_emb embRegister_unemb f r v

theorem embUserRegs_injective : Function.Injective embUserRegs := by
  intro f g h; funext r
  have := congrFun h (embRegister r)
  simpa using this

def embUserContext : MachineOps.user_context → UserContext
  | .UserContext fpu regs => ⟨embFpuState fpu, embUserRegs regs⟩

theorem embUserContext_injective : Function.Injective embUserContext := by
  intro a b h; cases a; cases b; simp [embUserContext] at h
  rcases h with ⟨rfl, h2⟩
  rw [embUserRegs_injective h2]

/-! ## Arch_Structs_A Embeddings -/

def embPTE : Arch_Structs_A.pte → PTE
  | .InvalidPTE => .invalidPTE
  | .PagePTE a sm atts r => .pagePTE a sm (embVMAttrs atts) (embRightsSet r)
  | .PageTablePTE ppn => .pageTablePTE ppn

theorem embPTE_injective : Function.Injective embPTE := by
  intro a b h; cases a <;> cases b <;> simp [embPTE] at h ⊢
  · exact h
  · cases h; rfl

@[simp] theorem embPTE_eq_iff (a b) : embPTE a = embPTE b ↔ a = b := embPTE_injective.eq_iff

def embAsidPoolEntry : Arch_Structs_A.asid_pool_entry → AsidPoolEntry
  | .ASIDPoolVSpace p => .asidPoolVSpace p

theorem embAsidPoolEntry_injective : Function.Injective embAsidPoolEntry := by
  intro a b h; cases a; cases b; simp [embAsidPoolEntry] at h; rw [h]

def embAsidPool (p : BitVec 9 → Option Arch_Structs_A.asid_pool_entry) : AsidPool :=
  fun i => (p i).map embAsidPoolEntry

theorem embAsidPool_injective : Function.Injective embAsidPool := by
  intro a b h; funext i
  have hi := congrFun h i
  simp only [embAsidPool] at hi
  cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hi ⊢
  exact embAsidPoolEntry_injective hi

def embPT : Arch_Structs_A.pt → PT
  | .VSRootPT f => .vsRootPT (fun i => embPTE (f i))
  | .NormalPT f => .normalPT (fun i => embPTE (f i))

theorem embPT_injective : Function.Injective embPT := by
  intro a b h; cases a <;> cases b <;> simp [embPT] at h ⊢
  · funext i; exact embPTE_injective (congrFun h i)
  · funext i; exact embPTE_injective (congrFun h i)

def embVppiMasked (f : MachineTypes.vppievent_irq → Bool) : VPPIEventIRQ → Bool :=
  fun i => f (unembVPPIEventIRQ i)

@[simp] theorem embVppiMasked_apply (f i) : embVppiMasked f (embVPPIEventIRQ i) = f i := by
  simp [embVppiMasked]

@[simp] theorem embVppiMasked_update (f i v) :
    embVppiMasked (Function.update f i v) = Function.update (embVppiMasked f) (embVPPIEventIRQ i) v :=
  fun_update_comp unembVPPIEventIRQ_emb embVPPIEventIRQ_unemb f i v

theorem embVppiMasked_injective : Function.Injective embVppiMasked := by
  intro a b h; funext i; have := congrFun h (embVPPIEventIRQ i); simpa using this

def embVcpu (v : Arch_Structs_A.vcpu) : Vcpu :=
  { vcpuVgic := embGicVcpuInterface v.vcpu_vgic,
    vcpuRegs := embVcpuRegs v.vcpu_regs,
    vcpuTcb := v.more.vcpu_tcb,
    vcpuVppiMasked := embVppiMasked v.more.vcpu_vppi_masked,
    vcpuExt := ExtVcpu.blank }

theorem embVcpu_injective : Function.Injective embVcpu := by
  intro a b h
  cases a with | mk vg1 r1 m1 =>
  cases m1 with | mk t1 vp1 u1 =>
  cases b with | mk vg2 r2 m2 =>
  cases m2 with | mk t2 vp2 u2 =>
  cases u1; cases u2
  simp [embVcpu] at h
  rcases h with ⟨⟨h1, h2⟩, h3, h4⟩
  rw [embGicVcpuInterface_injective h1, embVcpuRegs_injective h2, h3, embVppiMasked_injective h4]

def embArchCap : Arch_Structs_A.arch_cap → ArchCap
  | .ASIDPoolCap p b => .asidPoolCap p b
  | .ASIDControlCap => .asidControlCap
  | .FrameCap p r sz d m => .frameCap p (embRightsSet r) (embVMPageSize sz) d m
  | .PageTableCap p t m => .pageTableCap p (embPtType t) m
  | .VCPUCap p => .vcpuCap p
  | .SGISignalCap i t => .sgiSignalCap i (embSgiTarget t)
  | .SMCCap b => .smcCap b

theorem embArchCap_injective : Function.Injective embArchCap := by
  intro a b h; cases a <;> cases b <;> simp [embArchCap] at h ⊢
  · exact h
  · exact h
  · exact h
  · exact h
  · injection h with h1 h2; exact ⟨h1, embSgiTarget_injective h2⟩
  · exact h

@[simp] theorem embArchCap_eq_iff (a b) : embArchCap a = embArchCap b ↔ a = b := embArchCap_injective.eq_iff

def embArchKobj : Arch_Structs_A.arch_kernel_obj → ArchKernelObj
  | .ASIDPool p => .asidPool (embAsidPool p)
  | .PageTable pt => .pageTable (embPT pt)
  | .DataPage d sz => .dataPage d (embVMPageSize sz)
  | .VCPU v => .vcpu (embVcpu v)

theorem embArchKobj_injective : Function.Injective embArchKobj := by
  intro a b h; cases a <;> cases b <;> simp [embArchKobj] at h ⊢
  · exact embAsidPool_injective h
  · exact embPT_injective h
  · exact h
  · exact embVcpu_injective h

def embAObjectType : Arch_Structs_A.aobject_type → AObjectType
  | .SmallPageObj => .smallPageObj
  | .LargePageObj => .largePageObj
  | .HugePageObj => .hugePageObj
  | .PageTableObj => .pageTableObj
  | .VSpaceObj => .vspaceObj
  | .ASIDPoolObj => .asidPoolObj
  | .VCPUObj => .vcpuObj

theorem embAObjectType_injective : Function.Injective embAObjectType := by
  intro a b h; cases a <;> cases b <;> simp [embAObjectType] at h ⊢

@[simp] theorem embAObjectType_eq_iff (a b) :
    embAObjectType a = embAObjectType b ↔ a = b := embAObjectType_injective.eq_iff

def embAAType : Arch_Structs_A.aa_type_T → AAType
  | .AASIDPool => .aASIDPool
  | .APageTable t => .aPageTable (embPtType t)
  | .AVCPU => .aVCPU
  | .AUserData sz => .aUserData (embVMPageSize sz)
  | .ADeviceData sz => .aDeviceData (embVMPageSize sz)

theorem embAAType_injective : Function.Injective embAAType := by
  intro a b h; cases a <;> cases b <;> simp [embAAType] at h ⊢ <;> exact h

def embArchTcb (a : Arch_Structs_A.arch_tcb) : ArchTcb :=
  ⟨embUserContext a.tcb_context, a.tcb_vcpu, a.tcb_cur_fpu⟩

theorem embArchTcb_injective : Function.Injective embArchTcb := by
  intro a b h; cases a with | mk c1 v1 f1 u1 =>
  cases b with | mk c2 v2 f2 u2 =>
  cases u1; cases u2
  simp [embArchTcb] at h; rcases h with ⟨h1, rfl, rfl⟩
  rw [embUserContext_injective h1]

def embArchState (a : Arch_Structs_A.arch_state) : ArchState :=
  { armAsidTable := a.arm_asid_table,
    armKernelVspace := fun v => embRegionUse (a.arm_kernel_vspace v),
    armAsidMap := a.arm_asid_map,
    armVmidTable := a.arm_vmid_table,
    armNextVmid := a.arm_next_vmid,
    armUsGlobalVspace := a.arm_us_global_vspace,
    armCurrentVcpu := a.arm_current_vcpu,
    armGicvcpuNumlistregs := a.arm_gicvcpu_numlistregs,
    armCurrentFpuOwner := a.arm_current_fpu_owner }

/-! ## Structures_A Embeddings -/

def embApiObjectType : Structures_A.apiobject_type → ApiObjectType
  | .Untyped => .untyped
  | .TCBObject => .tcbObject
  | .EndpointObject => .endpointObject
  | .NotificationObject => .notificationObject
  | .CapTableObject => .capTableObject
  | .SchedContextObject => .schedContextObject
  | .ReplyObject => .replyObject
  | .ArchObject t => .archObject (embAObjectType t)

theorem embApiObjectType_injective : Function.Injective embApiObjectType := by
  intro a b h; cases a <;> cases b <;> simp [embApiObjectType] at h ⊢; exact h

@[simp] theorem embApiObjectType_eq_iff (a b) :
    embApiObjectType a = embApiObjectType b ↔ a = b := embApiObjectType_injective.eq_iff

def embCap : Structures_A.cap → Cap
  | .NullCap => .nullCap
  | .UntypedCap d r b fi => .untypedCap d r b fi
  | .EndpointCap r b rs => .endpointCap r b (embRightsSet rs)
  | .NotificationCap r b rs => .notificationCap r b (embRightsSet rs)
  | .ReplyCap r rs => .replyCap r (embRightsSet rs)
  | .CNodeCap r b g => .cnodeCap r b g
  | .ThreadCap r => .threadCap r
  | .DomainCap => .domainCap
  | .SchedContextCap r b => .schedContextCap r b
  | .SchedControlCap => .schedControlCap
  | .IRQControlCap => .irqControlCap
  | .IRQHandlerCap i => .irqHandlerCap (embIrq i)
  | .Zombie r b n => .zombie r b n
  | .ArchObjectCap a => .archObjectCap (embArchCap a)

theorem embCap_injective : Function.Injective embCap := by
  intro a b h; cases a <;> cases b <;> simp [embCap] at h ⊢ <;> exact h

@[simp] theorem embCap_eq_iff (a b) : embCap a = embCap b ↔ a = b := embCap_injective.eq_iff

def embCnodeContents (cs : List Bool → Option Structures_A.cap) : CnodeContents :=
  fun i => (cs i).map embCap

theorem embCnodeContents_injective : Function.Injective embCnodeContents := by
  intro a b h; funext i
  have hi := congrFun h i
  simp only [embCnodeContents] at hi
  cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hi ⊢
  exact hi

def embMessageInfo : Structures_A.message_info → MessageInfo
  | .MI l e u lb => ⟨l, e, u, lb⟩

theorem embMessageInfo_injective : Function.Injective embMessageInfo := by
  intro a b h; cases a; cases b; simp [embMessageInfo] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

def embEndpoint : Structures_A.endpoint → Endpoint
  | .IdleEP => .idleEP
  | .SendEP q => .sendEP q
  | .RecvEP q => .recvEP q

theorem embEndpoint_injective : Function.Injective embEndpoint := by
  intro a b h; cases a <;> cases b <;> simp [embEndpoint] at h ⊢ <;> exact h

def embNtfn : Structures_A.ntfn → Ntfn
  | .IdleNtfn => .idleNtfn
  | .WaitingNtfn q => .waitingNtfn q
  | .ActiveNtfn b => .activeNtfn b

theorem embNtfn_injective : Function.Injective embNtfn := by
  intro a b h; cases a <;> cases b <;> simp [embNtfn] at h ⊢ <;> exact h

def embNotification (n : Structures_A.notification) : Notification :=
  ⟨embNtfn n.ntfn_obj, n.ntfn_bound_tcb, n.ntfn_sc⟩

theorem embNotification_injective : Function.Injective embNotification := by
  intro a b h; cases a with | mk o1 b1 s1 u1 => cases b with | mk o2 b2 s2 u2 =>
  cases u1; cases u2; simp [embNotification] at h; rcases h with ⟨h1, rfl, rfl⟩
  rw [embNtfn_injective h1]

def embSenderPayload (p : Structures_A.sender_payload) : SenderPayload :=
  ⟨p.sender_badge, p.sender_can_grant, p.sender_can_grant_reply, p.sender_is_call⟩

theorem embSenderPayload_injective : Function.Injective embSenderPayload := by
  intro a b h; cases a with | mk x1 x2 x3 x4 u1 => cases b with | mk y1 y2 y3 y4 u2 =>
  cases u1; cases u2; simp [embSenderPayload] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

def embReceiverPayload (p : Structures_A.receiver_payload) : ReceiverPayload :=
  ⟨p.receiver_can_grant⟩

theorem embReceiverPayload_injective : Function.Injective embReceiverPayload := by
  intro a b h; cases a with | mk x1 u1 => cases b with | mk y1 u2 =>
  cases u1; cases u2; simp [embReceiverPayload] at h; subst h; rfl

def embThreadState : Structures_A.thread_state → ThreadState
  | .Running => .running
  | .Inactive => .inactive
  | .Restart => .restart
  | .BlockedOnReceive ep ro d => .blockedOnReceive ep ro (embReceiverPayload d)
  | .BlockedOnSend ep d => .blockedOnSend ep (embSenderPayload d)
  | .BlockedOnReply r => .blockedOnReply r
  | .BlockedOnNotification n => .blockedOnNotification n
  | .IdleThreadState => .idleThreadState

theorem embThreadState_injective : Function.Injective embThreadState := by
  intro a b h; cases a <;> cases b <;> simp [embThreadState] at h ⊢
  · rcases h with ⟨rfl, rfl, h3⟩; exact ⟨rfl, rfl, embReceiverPayload_injective h3⟩
  · rcases h with ⟨rfl, h2⟩; exact ⟨rfl, embSenderPayload_injective h2⟩
  · exact h
  · exact h

@[simp] theorem embThreadState_eq_iff (a b) :
    embThreadState a = embThreadState b ↔ a = b := embThreadState_injective.eq_iff

def embTcb (t : Structures_A.tcb) : Tcb :=
  { tcbCtable := embCap t.tcb_ctable,
    tcbVtable := embCap t.tcb_vtable,
    tcbIpcframe := embCap t.tcb_ipcframe,
    tcbFaultHandler := embCap t.tcb_fault_handler,
    tcbTimeoutHandler := embCap t.tcb_timeout_handler,
    tcbState := embThreadState t.tcb_state,
    tcbIpcBuffer := t.tcb_ipc_buffer,
    tcbFault := t.tcb_fault.map embFault,
    tcbBoundNotification := t.tcb_bound_notification,
    tcbMcpriority := t.tcb_mcpriority,
    tcbSchedContext := t.tcb_sched_context,
    tcbYieldTo := t.tcb_yield_to,
    tcbPriority := t.tcb_priority,
    tcbDomain := t.tcb_domain,
    tcbFlags := embTcbFlags t.tcb_flags,
    tcbArch := embArchTcb t.tcb_arch,
    tcbExt := ExtTcb.default .nullCap }

def embRefill (r : Structures_A.refill) : Refill := ⟨r.r_time, r.r_amount⟩

theorem embRefill_injective : Function.Injective embRefill := by
  intro a b h; cases a with | mk x1 x2 u1 => cases b with | mk y1 y2 u2 =>
  cases u1; cases u2; simp [embRefill] at h; rcases h with ⟨rfl, rfl⟩; rfl

def embSchedContext (sc : Structures_A.sched_context) : SchedContext :=
  { scPeriod := sc.sc_period,
    scBudget := sc.sc_budget,
    scConsumed := sc.sc_consumed,
    scTcb := sc.sc_tcb,
    scNtfn := sc.sc_ntfn,
    scRefills := sc.sc_refills.map embRefill,
    scRefillMax := sc.sc_refill_max,
    scBadge := sc.sc_badge,
    scYieldFrom := sc.sc_yield_from,
    scReplies := sc.sc_replies,
    scSporadic := sc.sc_sporadic }

def embReply (r : Structures_A.reply) : Reply := ⟨r.reply_tcb, r.reply_sc⟩

def embKernelObject : Structures_A.kernel_object → KernelObject
  | .CNode sz cs => .cnode sz (embCnodeContents cs)
  | .TCB t => .tcb (embTcb t)
  | .Endpoint ep => .endpoint (embEndpoint ep)
  | .Notification n => .notification (embNotification n)
  | .SchedContext sc n => .schedContext (embSchedContext sc) n
  | .Reply r => .reply (embReply r)
  | .ArchObj ao => .archObj (embArchKobj ao)

def embAType : Structures_A.a_type_T → AType
  | .ATCB => .aTCB
  | .AEndpoint => .aEndpoint
  | .ANTFN => .aNTFN
  | .ASchedContext n => .aSchedContext n
  | .AReply => .aReply
  | .ACapTable n => .aCapTable n
  | .AGarbage n => .aGarbage n
  | .AArch a => .aArch (embAAType a)

def embCapTransfer (ct : Structures_A.captransfer) : CapTransfer :=
  ⟨ct.ct_receive_root, ct.ct_receive_index, ct.ct_receive_depth⟩

def embDetExt (d : Deterministic_A.det_ext) : DetExt :=
  ⟨d.work_units_completed_internal, d.cdt_list_internal⟩

theorem embDetExt_injective : Function.Injective embDetExt := by
  intro a b h; cases a with | mk x1 x2 u1 => cases b with | mk y1 y2 u2 =>
  cases u1; cases u2; simp [embDetExt] at h; rcases h with ⟨rfl, rfl⟩; rfl

/-! ## Invocations Embeddings -/

def embVSpaceInv : ArchInvocation_A.vspace_invocation → VSpaceInvocation
  | .VSpaceNothing => .vspaceNothing
  | .VSpaceFlush ft s e p sp a => .vspaceFlush (embFlushType ft) s e p sp a

def embPageTableInv : ArchInvocation_A.page_table_invocation → PageTableInvocation
  | .PageTableMap c sl pte slot lvl => .pageTableMap (embArchCap c) sl (embPTE pte) slot lvl
  | .PageTableUnmap c sl => .pageTableUnmap (embArchCap c) sl

def embAsidControlInv : ArchInvocation_A.asid_control_invocation → AsidControlInvocation
  | .MakePool f sl p b => .makePool f sl p b

def embAsidPoolInv : ArchInvocation_A.asid_pool_invocation → AsidPoolInvocation
  | .Assign a p sl => .assign a p sl

def embPageInv : ArchInvocation_A.page_invocation → PageInvocation
  | .PageMap c sl (pte, slot, lvl) => .pageMap (embArchCap c) sl (embPTE pte, slot, lvl)
  | .PageUnmap c sl => .pageUnmap (embArchCap c) sl
  | .PageGetAddr p => .pageGetAddr p
  | .PageFlush ft s e p sp a => .pageFlush (embFlushType ft) s e p sp a

def embVcpuInv : ArchInvocation_A.vcpu_invocation → VcpuInvocation
  | .VCPUSetTCB v t => .vcpuSetTCB v t
  | .VCPUInjectIRQ v i irq => .vcpuInjectIRQ v i irq
  | .VCPUReadRegister v r => .vcpuReadRegister v (embVCPUReg r)
  | .VCPUWriteRegister v r val => .vcpuWriteRegister v (embVCPUReg r) val
  | .VCPUAckVPPI v e => .vcpuAckVPPI v (embVPPIEventIRQ e)

def embSgiSignalInv : ArchInvocation_A.sgi_signal_invocation → SgiSignalInvocation
  | .SGISignalGenerate i t => .sgiSignalGenerate i (embSgiTarget t)

def embSmcInv : ArchInvocation_A.smc_invocation → SmcInvocation
  | .SMCCall args => .smcCall args

def embArchInv : ArchInvocation_A.arch_invocation → ArchInvocation
  | .InvokeVSpace i => .invokeVSpace (embVSpaceInv i)
  | .InvokePageTable i => .invokePageTable (embPageTableInv i)
  | .InvokePage i => .invokePage (embPageInv i)
  | .InvokeASIDControl i => .invokeASIDControl (embAsidControlInv i)
  | .InvokeASIDPool i => .invokeASIDPool (embAsidPoolInv i)
  | .InvokeVCPU i => .invokeVCPU (embVcpuInv i)
  | .InvokeSGISignal i => .invokeSGISignal (embSgiSignalInv i)
  | .InvokeSMCCall i => .invokeSMCCall (embSmcInv i)

def embArchCopyRegSets : ArchInvocation_A.arch_copy_register_sets → ArchCopyRegisterSets
  | .ARMNoExtraRegisters => .armNoExtraRegisters

def embArchIrqControlInv : ArchInvocation_A.arch_irq_control_invocation → ArchIrqControlInvocation
  | .ARMIRQControlInvocation irq d s t => .armIRQControlInvocation (embIrq irq) d s t
  | .IssueSGISignal i t c s => .issueSGISignal i (embSgiTarget t) c s

def embCnodeInv : Invocations_A.cnode_invocation → CnodeInvocation
  | .InsertCall c s d => .insertCall (embCap c) s d
  | .MoveCall c s d => .moveCall (embCap c) s d
  | .RevokeCall s => .revokeCall s
  | .DeleteCall s => .deleteCall s
  | .RotateCall c1 c2 s1 s2 s3 => .rotateCall (embCap c1) (embCap c2) s1 s2 s3
  | .CancelBadgedSendsCall c => .cancelBadgedSendsCall (embCap c)

def embUntypedInv : Invocations_A.untyped_invocation → UntypedInvocation
  | .Retype sl r b rb nt sz sls d => .retype sl r b rb (embApiObjectType nt) sz sls d

def embTcbInv : Invocations_A.tcb_invocation → TcbInvocation
  | .WriteRegisters d r vs a => .writeRegisters d r vs (embArchCopyRegSets a)
  | .ReadRegisters s susp n a => .readRegisters s susp n (embArchCopyRegSets a)
  | .CopyRegisters d s ss rt tf ti a => .copyRegisters d s ss rt tf ti (embArchCopyRegSets a)
  | .ThreadControlCaps t sl fh th cr vr buf =>
      .threadControlCaps t sl
        (fh.map fun (c, p) => (embCap c, p))
        (th.map fun (c, p) => (embCap c, p))
        (cr.map fun (c, p) => (embCap c, p))
        (vr.map fun (c, p) => (embCap c, p))
        (buf.map fun (v, o) => (v, o.map fun (c, p) => (embCap c, p)))
  | .ThreadControlSched t sl fh mcp prio sc =>
      .threadControlSched t sl
        (fh.map fun (c, p) => (embCap c, p))
        mcp prio sc
  | .Suspend t => .suspend t
  | .Resume t => .resume t
  | .NotificationControl t n => .notificationControl t n
  | .SetTLSBase t b => .setTLSBase t b
  | .SetFlags t cl st => .setFlags t (embTcbFlags cl) (embTcbFlags st)

def embSchedContextInv : Invocations_A.sched_context_invocation → SchedContextInvocation
  | .InvokeSchedContextConsumed p => .invokeSchedContextConsumed p
  | .InvokeSchedContextBind p c => .invokeSchedContextBind p (embCap c)
  | .InvokeSchedContextUnbindObject p c => .invokeSchedContextUnbindObject p (embCap c)
  | .InvokeSchedContextUnbind p => .invokeSchedContextUnbind p
  | .InvokeSchedContextYieldTo p => .invokeSchedContextYieldTo p

def embSchedControlInv : Invocations_A.sched_control_invocation → SchedControlInvocation
  | .InvokeSchedControlConfigureFlags p b per ref bg fl =>
      .invokeSchedControlConfigureFlags p b per ref bg fl

def embIrqControlInv : Invocations_A.irq_control_invocation → IrqControlInvocation
  | .IRQControl i h c => .irqControl (embIrq i) h c
  | .ArchIRQControl a => .archIRQControl (embArchIrqControlInv a)

def embIrqHandlerInv : Invocations_A.irq_handler_invocation → IrqHandlerInvocation
  | .ACKIrq i => .aCKIrq (embIrq i)
  | .SetIRQHandler i c s => .setIRQHandler (embIrq i) (embCap c) s
  | .ClearIRQHandler i => .clearIRQHandler (embIrq i)

def embDomainInv : Invocations_A.domain_invocation → DomainInvocation
  | .InvokeDomainSet t d => .invokeDomainSet t d
  | .InvokeDomainScheduleSetStart i => .invokeDomainScheduleSetStart i
  | .InvokeDomainScheduleConfigure i d dur => .invokeDomainScheduleConfigure i d dur

def embInvocation : Invocations_A.invocation → Invocation
  | .InvokeUntyped i => .invokeUntyped (embUntypedInv i)
  | .InvokeEndpoint ep b cg cgr => .invokeEndpoint ep b cg cgr
  | .InvokeNotification n b => .invokeNotification n b
  | .InvokeReply r cg => .invokeReply r cg
  | .InvokeTCB i => .invokeTCB (embTcbInv i)
  | .InvokeDomain i => .invokeDomain (embDomainInv i)
  | .InvokeSchedContext i => .invokeSchedContext (embSchedContextInv i)
  | .InvokeSchedControl i => .invokeSchedControl (embSchedControlInv i)
  | .InvokeCNode i => .invokeCNode (embCnodeInv i)
  | .InvokeIRQControl i => .invokeIRQControl (embIrqControlInv i)
  | .InvokeIRQHandler i => .invokeIRQHandler (embIrqHandlerInv i)
  | .InvokeArchObject i => .invokeArchObject (embArchInv i)

end
end L4vRefA64.Rel
