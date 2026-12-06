/-
Equivalence proofs for `Fl4SpecA64/AARCH64/Structs.lean` directly against
unmodified `L4vRefA64.Spec.{ArchVMAttributes_A, Structs_B, Arch_Structs_B,
Arch_Structs_A}`, plus the exact machine-checked Delta 1 theorem for
`ntfnBits` (5 → 6).
-/
import L4vRefA64.Equiv.Types

namespace L4vRefA64.Equiv.ArchStructs

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open Fl4SpecA64
open Classical

noncomputable section

/-! ## ArchVMAttributes_A -/

theorem attribsFromWord_eq (w : Word) :
    Fl4SpecA64.attribsFromWord w = embVMAttrs (ArchVMAttributes_A.attribs_from_word w) := by
  ext a
  have ha : a = embVMAttribute (unembVMAttribute a) := (embVMAttribute_unemb a).symm
  rw [ha, embVMAttrs_mem]
  unfold Fl4SpecA64.attribsFromWord ArchVMAttributes_A.attribs_from_word
  simp only [holCollect_eq, Set.mem_ofPred_eq, holDisj_eq_true, holConj_eq_true,
    holNot_eq_true, holEq_eq_true, holWordBit, Fl4SpecA64.testBit, Bool.not_eq_true,
    HolNumeral.ofNatVal, HolZero.zeroVal]
  cases unembVMAttribute a <;> simp [embVMAttribute]

theorem attribsToWord_eq (atts : Set ArchVMAttributes_A.vm_attribute) :
    Fl4SpecA64.attribsToWord (embVMAttrs atts) = ArchVMAttributes_A.attribs_to_word atts := by
  unfold Fl4SpecA64.attribsToWord ArchVMAttributes_A.attribs_to_word
  simp only [holLet_eq, holIf_eq, holMember_eq_true]
  by_cases hd : ArchVMAttributes_A.vm_attribute.Device ∈ atts <;>
  by_cases he : ArchVMAttributes_A.vm_attribute.Execute ∈ atts
  · have hd' : VMAttribute.device ∈ embVMAttrs atts := (embVMAttrs_mem .Device atts).mpr hd
    have he' : VMAttribute.execute ∈ embVMAttrs atts := (embVMAttrs_mem .Execute atts).mpr he
    simp [hd, hd', he, he', HolZero.zeroVal]
  · have hd' : VMAttribute.device ∈ embVMAttrs atts := (embVMAttrs_mem .Device atts).mpr hd
    have he' : VMAttribute.execute ∉ embVMAttrs atts := fun h => he ((embVMAttrs_mem .Execute atts).mp h)
    simp [hd, hd', he, he', HolZero.zeroVal, HolAdd.addVal, HolNumeral.ofNatVal]
  · have hd' : VMAttribute.device ∉ embVMAttrs atts := fun h => hd ((embVMAttrs_mem .Device atts).mp h)
    have he' : VMAttribute.execute ∈ embVMAttrs atts := (embVMAttrs_mem .Execute atts).mpr he
    simp [hd, hd', he, he', HolOne.oneVal]
  · have hd' : VMAttribute.device ∉ embVMAttrs atts := fun h => hd ((embVMAttrs_mem .Device atts).mp h)
    have he' : VMAttribute.execute ∉ embVMAttrs atts := fun h => he ((embVMAttrs_mem .Execute atts).mp h)
    simp [hd, hd', he, he', HolOne.oneVal, HolAdd.addVal, HolNumeral.ofNatVal]

/-! ## Structs_B & Arch_Structs_B -/

theorem tcbFlagToWord_eq (f : Structs_B.tcb_flag) :
    Fl4SpecA64.tcbFlagToWord (embTcbFlag f) = Structs_B.tcbFlagToWord f := by
  cases f; rfl

theorem tcbFlagMask_eq : Fl4SpecA64.tcbFlagMask = Structs_B.tcbFlagMask := rfl
theorem timeArgLen_eq : Fl4SpecA64.timeArgLen = Structs_B.timeArgLen := rfl

theorem parseTimeArg_eq (i : Nat) (args : List Word) (hi : i < args.length) :
    Fl4SpecA64.parseTimeArg i args = Arch_Structs_B.parseTimeArg i args := by
  unfold Fl4SpecA64.parseTimeArg Arch_Structs_B.parseTimeArg
  simp [holUcast, holNth, holTheOpt, Fl4SpecA64.the, List.getElem?_eq_getElem hi]

theorem timerPrecision_eq {RestRel} (ho : OpaqueRel RestRel) :
    Fl4SpecA64.timerPrecision = Arch_Structs_B.timerPrecision := by
  unfold Fl4SpecA64.timerPrecision Arch_Structs_B.timerPrecision
  exact usToTicks_eq ho 1

/-! ## Arch_Structs_A -/

theorem acapObj_eq (c : Arch_Structs_A.arch_cap) (h : c ≠ .ASIDControlCap ∧ (∀ i t, c ≠ .SGISignalCap i t) ∧ (∀ b, c ≠ .SMCCap b)) :
    (embArchCap c).acapObj = Arch_Structs_A.arch_cap.acap_obj c := by
  cases c with
  | ASIDControlCap => exact (h.1 rfl).elim
  | SGISignalCap i t => exact (h.2.1 i t rfl).elim
  | SMCCap b => exact (h.2.2 b rfl).elim
  | _ => rfl

theorem acapAsidBase_eq (p : Word) (b : BitVec 16) :
    (embArchCap (.ASIDPoolCap p b)).acapAsidBase = Arch_Structs_A.arch_cap.acap_asid_base (.ASIDPoolCap p b) := rfl

theorem acapRights_eq (p r sz d m) :
    (embArchCap (.FrameCap p r sz d m)).acapRights = embRightsSet (Arch_Structs_A.arch_cap.acap_rights (.FrameCap p r sz d m)) := rfl

theorem acapFsize_eq (p r sz d m) :
    (embArchCap (.FrameCap p r sz d m)).acapFsize = embVMPageSize (Arch_Structs_A.arch_cap.acap_fsize (.FrameCap p r sz d m)) := rfl

theorem acapIsDevice_eq (p r sz d m) :
    (embArchCap (.FrameCap p r sz d m)).acapIsDevice = Arch_Structs_A.arch_cap.acap_is_device (.FrameCap p r sz d m) := rfl

theorem acapMapData_frame_eq (p r sz d m) :
    (embArchCap (.FrameCap p r sz d m)).acapMapData = Arch_Structs_A.arch_cap.acap_map_data (.FrameCap p r sz d m) := rfl

theorem acapMapData_pt_eq (p t m) :
    (embArchCap (.PageTableCap p t m)).acapMapData = Arch_Structs_A.arch_cap.acap_map_data (.PageTableCap p t m) := rfl

theorem acapPtType_eq (p t m) :
    (embArchCap (.PageTableCap p t m)).acapPtType = embPtType (Arch_Structs_A.arch_cap.acap_pt_type (.PageTableCap p t m)) := rfl

theorem acapSgiIrq_eq (i t) :
    (embArchCap (.SGISignalCap i t)).acapSgiIrq = Arch_Structs_A.arch_cap.acap_sgi_irq (.SGISignalCap i t) := rfl

theorem acapSgiTarget_eq (i t) :
    (embArchCap (.SGISignalCap i t)).acapSgiTarget = embSgiTarget (Arch_Structs_A.arch_cap.acap_sgi_target (.SGISignalCap i t)) := rfl

theorem acapSmcBadge_eq (b) :
    (embArchCap (.SMCCap b)).acapSmcBadge = Arch_Structs_A.arch_cap.acap_smc_badge (.SMCCap b) := rfl

theorem updateMapData_frame_eq (p r sz d m m') :
    Fl4SpecA64.updateMapData (embArchCap (.FrameCap p r sz d m)) m' =
      embArchCap (Arch_Structs_A.update_map_data (.FrameCap p r sz d m) m') := rfl

theorem updateMapData_pt_eq (p t m m') :
    Fl4SpecA64.updateMapData (embArchCap (.PageTableCap p t m)) m' =
      embArchCap (Arch_Structs_A.update_map_data (.PageTableCap p t m) m') := rfl

theorem pte_isPagePTE_eq (p : Arch_Structs_A.pte) :
    (embPTE p).isPagePTE = Arch_Structs_A.pte.is_PagePTE p := by
  cases p <;> simp [embPTE, PTE.isPagePTE, Arch_Structs_A.pte.is_PagePTE, holEx, holEq]

theorem pte_isPageTablePTE_eq (p : Arch_Structs_A.pte) :
    (embPTE p).isPageTablePTE = Arch_Structs_A.pte.is_PageTablePTE p := by
  cases p <;> simp [embPTE, PTE.isPageTablePTE, Arch_Structs_A.pte.is_PageTablePTE, holEx, holEq]

theorem paddrFromPpn_eq (a : BitVec 32) :
    Fl4SpecA64.paddrFromPpn a = Arch_Structs_A.paddr_from_ppn a := rfl

theorem pteBaseAddr_eq (p : Arch_Structs_A.pte) (hp : p ≠ .InvalidPTE) :
    Fl4SpecA64.pteBaseAddr (embPTE p) = Arch_Structs_A.pte_base_addr p := by
  cases p with
  | InvalidPTE => exact (hp rfl).elim
  | PagePTE a sm atts r =>
    simp [Fl4SpecA64.pteBaseAddr, Arch_Structs_A.pte_base_addr, embPTE,
      PTE.isPageTablePTE, Arch_Structs_A.pte.is_PageTablePTE,
      PTE.ptePageAddr, Arch_Structs_A.pte.pte_page_addr, Arch_Structs_A.case_pte,
      holIf_eq, holEx, holEq]
  | PageTablePTE ppn =>
    simp [Fl4SpecA64.pteBaseAddr, Arch_Structs_A.pte_base_addr, embPTE,
      PTE.isPageTablePTE, Arch_Structs_A.pte.is_PageTablePTE,
      PTE.ptePpn, Arch_Structs_A.pte.pte_ppn, Arch_Structs_A.case_pte, paddrFromPpn_eq,
      holIf_eq, holEx, holEq]

theorem ppnFromPptr_eq (p : ObjRef) :
    Fl4SpecA64.ppnFromPptr p = Arch_Structs_A.ppn_from_pptr p := rfl

theorem apVspace_eq (e : Arch_Structs_A.asid_pool_entry) :
    (embAsidPoolEntry e).apVspace = Arch_Structs_A.asid_pool_entry.ap_vspace e := by
  cases e; rfl

theorem ptType_eq (pt : Arch_Structs_A.pt) :
    Fl4SpecA64.ptType (embPT pt) = embPtType (Arch_Structs_A.pt_type pt) := by
  cases pt <;> rfl

theorem vcpuSctlr_eq (v : Arch_Structs_A.vcpu) :
    Fl4SpecA64.vcpuSctlr (embVcpu v) = Arch_Structs_A.vcpu_sctlr v := by
  unfold Fl4SpecA64.vcpuSctlr Arch_Structs_A.vcpu_sctlr embVcpu
  exact embVcpuRegs_apply v.vcpu_regs .VCPURegSCTLR

theorem defaultGicVcpuInterface_eq (hc : ConfigRel) :
    Fl4SpecA64.defaultGicVcpuInterface = embGicVcpuInterface Arch_Structs_A.default_gic_vcpu_interface := by
  unfold Fl4SpecA64.defaultGicVcpuInterface Arch_Structs_A.default_gic_vcpu_interface embGicVcpuInterface
  rw [vgicHCRTALL0_eq hc]; rfl

theorem defaultVcpu_eq (hc : ConfigRel) :
    Fl4SpecA64.defaultVcpu = embVcpu Arch_Structs_A.default_vcpu := by
  unfold Fl4SpecA64.defaultVcpu Arch_Structs_A.default_vcpu embVcpu
  simp only [defaultGicVcpuInterface_eq hc, holFunUpd_eq, embVcpuRegs_update]
  rfl

theorem isAsidPool_eq (ko : Arch_Structs_A.arch_kernel_obj) :
    (embArchKobj ko).isAsidPool = Arch_Structs_A.arch_kernel_obj.is_ASIDPool ko := by
  cases ko <;> simp [embArchKobj, ArchKernelObj.isAsidPool, Arch_Structs_A.arch_kernel_obj.is_ASIDPool, holEx, holEq]

theorem isPageTable_eq (ko : Arch_Structs_A.arch_kernel_obj) :
    (embArchKobj ko).isPageTable = Arch_Structs_A.arch_kernel_obj.is_PageTable ko := by
  cases ko <;> simp [embArchKobj, ArchKernelObj.isPageTable, Arch_Structs_A.arch_kernel_obj.is_PageTable, holEx, holEq]

theorem isDataPage_eq (ko : Arch_Structs_A.arch_kernel_obj) :
    (embArchKobj ko).isDataPage = Arch_Structs_A.arch_kernel_obj.is_DataPage ko := by
  cases ko <;> simp [embArchKobj, ArchKernelObj.isDataPage, Arch_Structs_A.arch_kernel_obj.is_DataPage, holEx, holEq]

theorem isVcpu_eq (ko : Arch_Structs_A.arch_kernel_obj) :
    (embArchKobj ko).isVcpu = Arch_Structs_A.arch_kernel_obj.is_VCPU ko := by
  cases ko <;> simp [embArchKobj, ArchKernelObj.isVcpu, Arch_Structs_A.arch_kernel_obj.is_VCPU, holEx, holEq]

theorem asidPoolOf_eq (ko : Arch_Structs_A.arch_kernel_obj) :
    Fl4SpecA64.asidPoolOf (embArchKobj ko) = (Arch_Structs_A.asid_pool_of ko).map embAsidPool := by
  cases ko <;> rfl

theorem ptOf_eq (ko : Arch_Structs_A.arch_kernel_obj) :
    Fl4SpecA64.ptOf (embArchKobj ko) = (Arch_Structs_A.pt_of ko).map embPT := by
  cases ko <;> rfl

theorem vcpuOf_eq (ko : Arch_Structs_A.arch_kernel_obj) :
    Fl4SpecA64.vcpuOf (embArchKobj ko) = (Arch_Structs_A.vcpu_of ko).map embVcpu := by
  cases ko <;> rfl

theorem pteBits_eq : Fl4SpecA64.pteBits = Arch_Structs_A.pte_bits := rfl
theorem tableSize_eq (t : MachineTypes.pt_type) :
    Fl4SpecA64.tableSize (embPtType t) = Arch_Structs_A.table_size t := by
  unfold Fl4SpecA64.tableSize Arch_Structs_A.table_size
  rw [ptTranslationBits_eq, pteBits_eq]; rfl
theorem ptBits_eq (t : MachineTypes.pt_type) :
    Fl4SpecA64.ptBits (embPtType t) = Arch_Structs_A.pt_bits t := tableSize_eq t
theorem archObjSize_eq (c : Arch_Structs_A.arch_cap) :
    Fl4SpecA64.archObjSize (embArchCap c) = Arch_Structs_A.arch_obj_size c := by
  cases c with
  | FrameCap _ _ sz _ _ => exact pageBitsForSize_eq sz
  | PageTableCap _ t _ => exact tableSize_eq t
  | _ => rfl
theorem archCapIsDevice_eq (c : Arch_Structs_A.arch_cap) :
    Fl4SpecA64.archCapIsDevice (embArchCap c) = Arch_Structs_A.arch_cap_is_device c := by
  cases c <;> rfl
theorem archCapBadge_eq (c : Arch_Structs_A.arch_cap) :
    Fl4SpecA64.archCapBadge (embArchCap c) = Arch_Structs_A.arch_cap_badge c := by
  cases c <;> rfl
theorem cteLevelBits_eq : Fl4SpecA64.cteLevelBits = Arch_Structs_A.cte_level_bits := rfl
theorem tcbBits_eq : Fl4SpecA64.tcbBits = Arch_Structs_A.tcb_bits := rfl
theorem endpointBits_eq : Fl4SpecA64.endpointBits = Arch_Structs_A.endpoint_bits := rfl
theorem replyBits_eq : Fl4SpecA64.replyBits = Arch_Structs_A.reply_bits := rfl
theorem untypedMinBits_eq : Fl4SpecA64.untypedMinBits = Arch_Structs_A.untyped_min_bits := rfl
theorem untypedMaxBits_eq : Fl4SpecA64.untypedMaxBits = Arch_Structs_A.untyped_max_bits := rfl

/-- **Exact Delta Theorem #1 (`PORTING.md` — `ntfn_bits`):**
Unmodified l4v `rt` AARCH64 `Arch_Structs_A.ntfn_bits = 5` (stale non-MCS value),
while `Fl4SpecA64.ntfnBits = 6` (MCS `seL4_NotificationBits`). -/
theorem ntfnBits_delta :
    Fl4SpecA64.ntfnBits = 6 ∧ Arch_Structs_A.ntfn_bits = 5 ∧
    Fl4SpecA64.ntfnBits = Arch_Structs_A.ntfn_bits + 1 :=
  ⟨rfl, rfl, rfl⟩

theorem archKobjSize_eq (ko : Arch_Structs_A.arch_kernel_obj) :
    Fl4SpecA64.archKobjSize (embArchKobj ko) = Arch_Structs_A.arch_kobj_size ko := by
  cases ko with
  | PageTable pt =>
    unfold Fl4SpecA64.archKobjSize Arch_Structs_A.arch_kobj_size
    simp only [embArchKobj, ptType_eq, tableSize_eq]
  | DataPage _ sz => exact pageBitsForSize_eq sz
  | _ => rfl

theorem aobjRef_eq (c : Arch_Structs_A.arch_cap) :
    Fl4SpecA64.aobjRef (embArchCap c) = Arch_Structs_A.aobj_ref c := by
  cases c <;> rfl

theorem acapRightsUpdate_eq (R : Set CapRights_A.rights) (c : Arch_Structs_A.arch_cap) :
    Fl4SpecA64.acapRightsUpdate (embRightsSet R) (embArchCap c) =
      embArchCap (Arch_Structs_A.acap_rights_update R c) := by
  cases c with
  | FrameCap ref _ sz dev as =>
    simp [Fl4SpecA64.acapRightsUpdate, Arch_Structs_A.acap_rights_update,
      Arch_Structs_A.case_arch_cap, embArchCap, validateVmRights_eq]
  | _ => rfl

theorem archIsFrameType_eq (t : Arch_Structs_A.aobject_type) :
    Fl4SpecA64.archIsFrameType (embAObjectType t) = Arch_Structs_A.arch_is_frame_type t := by
  cases t <;> rfl

theorem archDefaultCap_eq (tp : Arch_Structs_A.aobject_type) (r : ObjRef) (n : Nat) (dev : Bool) :
    Fl4SpecA64.archDefaultCap (embAObjectType tp) r n dev =
      embArchCap (Arch_Structs_A.arch_default_cap tp r n dev) := by
  cases tp <;> simp [Fl4SpecA64.archDefaultCap, Arch_Structs_A.arch_default_cap,
    Arch_Structs_A.case_aobject_type, embAObjectType, embArchCap, embVMPageSize, embPtType,
    vmReadWrite_eq, HolZero.zeroVal]

theorem defaultArchObject_eq (hc : ConfigRel) (tp : Arch_Structs_A.aobject_type) (dev : Bool) (n : Nat) :
    Fl4SpecA64.defaultArchObject (embAObjectType tp) dev n =
      embArchKobj (Arch_Structs_A.default_arch_object tp dev n) := by
  cases tp with
  | VCPUObj => simp [Fl4SpecA64.defaultArchObject, Arch_Structs_A.default_arch_object,
      Arch_Structs_A.case_aobject_type, embAObjectType, embArchKobj, defaultVcpu_eq hc]
  | PageTableObj => rfl
  | VSpaceObj => rfl
  | ASIDPoolObj => rfl
  | _ => rfl

theorem asidPoolLevel_eq : Fl4SpecA64.asidPoolLevel = Arch_Structs_A.asid_pool_level := by
  apply Fin.ext
  simp [Fl4SpecA64.asidPoolLevel, Fl4SpecA64.vmLevelCount, Fl4SpecA64.config_ARM_PA_SIZE_BITS_40,
    Arch_Structs_A.asid_pool_level, holMaxBound, holLast, holTheOpt, HolEnum.enumList]
  rfl

theorem maxPtLevel_eq : Fl4SpecA64.maxPtLevel = Arch_Structs_A.max_pt_level := by
  unfold Fl4SpecA64.maxPtLevel Arch_Structs_A.max_pt_level
  rw [asidPoolLevel_eq]
  simp [HolSub.subVal, HolOne.oneVal]; rfl

theorem levelType_eq (lvl : Fin 5) :
    Fl4SpecA64.levelType lvl = embPtType (Arch_Structs_A.level_type lvl) := by
  unfold Fl4SpecA64.levelType Arch_Structs_A.level_type
  rw [maxPtLevel_eq]
  simp only [holIf_eq, holEq_eq_true]
  split_ifs <;> first | rfl | contradiction

theorem aaType_eq (ao : Arch_Structs_A.arch_kernel_obj) :
    Fl4SpecA64.aaType (embArchKobj ao) = embAAType (Arch_Structs_A.aa_type ao) := by
  cases ao with
  | PageTable pt => cases pt <;> rfl
  | DataPage dev sz => cases dev <;> rfl
  | _ => rfl

theorem badgeBits_eq : Fl4SpecA64.badgeBits = Arch_Structs_A.badge_bits := rfl

theorem defaultArchTcb_eq :
    Fl4SpecA64.defaultArchTcb = embArchTcb Arch_Structs_A.default_arch_tcb := by
  unfold Fl4SpecA64.defaultArchTcb Arch_Structs_A.default_arch_tcb embArchTcb
  rw [newContext_eq]

theorem archTcbContextSet_eq (uc : MachineOps.user_context) (a : Arch_Structs_A.arch_tcb) :
    Fl4SpecA64.archTcbContextSet (embUserContext uc) (embArchTcb a) =
      embArchTcb (Arch_Structs_A.arch_tcb_context_set uc a) := rfl

theorem archTcbContextGet_eq (a : Arch_Structs_A.arch_tcb) :
    Fl4SpecA64.archTcbContextGet (embArchTcb a) = embUserContext (Arch_Structs_A.arch_tcb_context_get a) := rfl

theorem archTcbSetRegisters_eq (regs : MachineTypes.register → Word) (a : Arch_Structs_A.arch_tcb) :
    Fl4SpecA64.archTcbSetRegisters (embUserRegs regs) (embArchTcb a) =
      embArchTcb (Arch_Structs_A.arch_tcb_set_registers regs a) := by
  cases a with | mk uc v f u =>
  cases uc; rfl

theorem archTcbGetRegisters_eq (a : Arch_Structs_A.arch_tcb) :
    Fl4SpecA64.archTcbGetRegisters (embArchTcb a) = embUserRegs (Arch_Structs_A.arch_tcb_get_registers a) := by
  cases a with | mk uc v f u =>
  cases uc; rfl

theorem parseTimeArgA_eq (i : Nat) (args : List Word) (hi : i < args.length) :
    Fl4SpecA64.parseTimeArgA i args = Arch_Structs_A.parse_time_arg i args := by
  unfold Fl4SpecA64.parseTimeArgA Arch_Structs_A.parse_time_arg
  simp [holUcast, holNth, holTheOpt, Fl4SpecA64.the, List.getElem?_eq_getElem hi]

theorem wordsFromTime_eq (t : Time) :
    Fl4SpecA64.wordsFromTime t = Arch_Structs_A.words_from_time t := rfl

end
end L4vRefA64.Equiv.ArchStructs
