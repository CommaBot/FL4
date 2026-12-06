/-
Equivalence proofs for `Fl4SpecA64/AARCH64/VCPU.lean` directly against unmodified
`L4vRefA64.Spec.{FPU_A, ArchTcb_A, VCPUAcc_A}`.
-/
import L4vRefA64.Equiv.KHeap

namespace L4vRefA64.Equiv.ArchVCPU

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Deterministic
open L4vRefA64.Equiv.KHeap
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## Pure Helpers -/

theorem vcpuReg_fromEnum_eq (r : MachineTypes.vcpureg) :
    (embVCPUReg r).fromEnum = holFromEnum r := by
  cases r <;> (
    simp [holFromEnum, HolEnum.enumList, MachineTypes.enum_vcpureg, holTheIndex]
    decide)

theorem vcpuReg_enum_eq :
    Fl4SpecA64.VCPUReg.enum = (HolEnum.enumList (α := MachineTypes.vcpureg)).map embVCPUReg := rfl

private theorem map_holNth_range' {α β : Type} [Nonempty α] (f : α → β) :
    ∀ (xs : List α) (s len : Nat), s + len ≤ xs.length →
      (List.range' s len).map (fun i => f (holNth xs i)) = ((xs.map f).drop s).take len
  | xs, s, 0, _ => by simp
  | [], s, len + 1, h => by simp at h
  | x :: xs, 0, len + 1, h => by
    simp only [List.range'_succ, List.map_cons, List.drop_zero, List.take_succ_cons,
      holNth, holTheOpt, List.getElem?_cons_zero]
    congr 1
    have h' : 0 + len ≤ xs.length := by simp at h; omega
    have ih := map_holNth_range' f xs 0 len h'
    rw [List.drop_zero] at ih
    rw [← ih]
    simp only [List.range'_eq_map_range, List.map_map]
    congr 1; funext k
    simp [holNth, holTheOpt, Nat.add_comm]
  | x :: xs, s + 1, len + 1, h => by
    have h' : s + (len + 1) ≤ xs.length := by simp at h; omega
    have ih := map_holNth_range' f xs s (len + 1) h'
    simp only [List.map_cons, List.drop_succ_cons]
    rw [← ih]
    simp only [List.range'_eq_map_range, List.map_map]
    congr 1; funext k
    simp [holNth, holTheOpt, Nat.succ_add]

theorem vcpuReg_uptoEnum_eq (a b : MachineTypes.vcpureg) :
    Fl4SpecA64.VCPUReg.uptoEnum (embVCPUReg a) (embVCPUReg b) =
      (holUptoEnum a b).map embVCPUReg := by
  unfold Fl4SpecA64.VCPUReg.uptoEnum holUptoEnum holListUpt holToEnum
  rw [vcpuReg_fromEnum_eq, vcpuReg_fromEnum_eq, vcpuReg_enum_eq, List.map_map, List.drop_take]
  have hlen : (HolEnum.enumList (α := MachineTypes.vcpureg)).length = 25 := by
    simp [HolEnum.enumList, MachineTypes.enum_vcpureg]
  have hb : holFromEnum b < 25 := by
    cases b <;> simp [holFromEnum, HolEnum.enumList, MachineTypes.enum_vcpureg, holTheIndex]
  by_cases hle : holFromEnum a ≤ holFromEnum b + 1
  · have hbound : holFromEnum a + (holFromEnum b + 1 - holFromEnum a) ≤
        (HolEnum.enumList (α := MachineTypes.vcpureg)).length := by omega
    exact (map_holNth_range' embVCPUReg _ _ _ hbound).symm
  · have hsub : holFromEnum b + 1 - holFromEnum a = 0 := by omega
    simp [hsub]

theorem sanitiseRegister_eq (b : Bool) (r : MachineTypes.register) (v : Word) :
    Fl4SpecA64.sanitiseRegister b (embRegister r) v =
      ArchTcb_A.sanitise_register b r v := by
  cases r with
  | SPSR_EL1 =>
    unfold Fl4SpecA64.sanitiseRegister ArchTcb_A.sanitise_register
    simp only [embRegister, MachineTypes.case_register, holIf_eq, holConj_eq_true,
      holMember_eq_true, holInsert_eq, HolCompleteLattice.holBot, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
    rfl
  | _ => rfl

theorem irqVppiEventIndex_eq (irq : BitVec 9) :
    Fl4SpecA64.irqVppiEventIndex (embIrq irq) =
      (VCPUAcc_A.irq_vppi_event_index irq).map embVPPIEventIRQ := by
  unfold Fl4SpecA64.irqVppiEventIndex VCPUAcc_A.irq_vppi_event_index
  by_cases h : irq = Platform.irqVTimerEvent
  · subst h
    have hL : embIrq Platform.irqVTimerEvent = Fl4SpecA64.irqVTimerEvent := irqVTimerEvent_eq.symm
    have hH : holEq Platform.irqVTimerEvent Platform.irqVTimerEvent = true := by simp [holEq]
    simp [hL, hH, embVPPIEventIRQ]
  · have hL : embIrq irq ≠ Fl4SpecA64.irqVTimerEvent := by
      rw [irqVTimerEvent_eq]; intro he; exact h ((embIrq_eq_iff _ _).mp he)
    have hH : holEq irq Platform.irqVTimerEvent = false := by simp [holEq, h]
    simp [hL, hH]

/-! ## Monadic Operations (`FPU_A`, `ArchTcb_A`, `VCPUAcc_A`) -/

section VCPUMonad

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

/-! ### FPU_A -/

theorem saveFpuState_equiv (t : ObjRef) :
    MRel SR Eq
      (FPU_A.save_fpu_state t) (Fl4SpecA64.saveFpuState t) := by
  unfold FPU_A.save_fpu_state Fl4SpecA64.saveFpuState
  refine mrel_bind (mrel_doMachineOp readFpuState_equiv) fun fH fL hf => ?_
  subst hf
  exact asUser_equiv (setFPUState_equiv fH) t

theorem loadFpuState_equiv (hop : OpaqueRel RestRel) (t : ObjRef) :
    MRel SR Eq
      (FPU_A.load_fpu_state t) (Fl4SpecA64.loadFpuState t) := by
  unfold FPU_A.load_fpu_state Fl4SpecA64.loadFpuState
  refine mrel_bind (asUser_equiv getFPUState_equiv t) fun fH fL hf => ?_
  subst hf
  exact mrel_doMachineOp (writeFpuState_equiv hop fH)

theorem setArmCurrentFpuOwner_equiv (newOwner : Option ObjRef) :
    MRel SR Eq
      (FPU_A.set_arm_current_fpu_owner newOwner) (Fl4SpecA64.setArmCurrentFpuOwner newOwner) := by
  unfold FPU_A.set_arm_current_fpu_owner Fl4SpecA64.setArmCurrentFpuOwner
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
    fun oH oL ho => ?_
  subst ho
  refine mrel_kbind (mrel_maybeM (Ra := Eq) (fun tH tL ht => by
    subst ht; exact archThreadSet_equiv (fun _ => rfl) tH) (by cases oH <;> simp [OptRel])) ?_
  refine mrel_kbind (mrel_modify fun _ _ hs =>
    { hs with archState_eq := by rw [hs.archState_eq]; rfl }) ?_
  exact mrel_maybeM (Ra := Eq) (fun tH tL ht => by subst ht; exact archThreadSet_equiv (fun _ => rfl) tH)
    (by cases newOwner <;> simp [OptRel])

theorem switchLocalFpuOwner_equiv (hop : OpaqueRel RestRel) (newOwner : Option ObjRef) :
    MRel SR Eq
      (FPU_A.switch_local_fpu_owner newOwner) (Fl4SpecA64.switchLocalFpuOwner newOwner) := by
  unfold FPU_A.switch_local_fpu_owner Fl4SpecA64.switchLocalFpuOwner
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
    fun oH oL ho => ?_
  subst ho
  refine mrel_kbind (Ra := Eq) (mrel_doMachineOp (enableFpu_equiv hop)) ?_
  refine mrel_kbind (Ra := Eq) (mrel_maybeM (Ra := Eq) (fun tH tL ht => by subst ht; exact saveFpuState_equiv tH)
    (by cases oH <;> simp [OptRel])) ?_
  cases newOwner with
  | none =>
    simp only [holCaseOption_none]
    exact mrel_kbind (mrel_doMachineOp (disableFpu_equiv hop)) (setArmCurrentFpuOwner_equiv none)
  | some t =>
    simp only [holCaseOption_some]
    exact mrel_kbind (loadFpuState_equiv hop t) (setArmCurrentFpuOwner_equiv (some t))

theorem fpuRelease_equiv (hop : OpaqueRel RestRel) (threadPtr : ObjRef) :
    MRel SR Eq
      (FPU_A.fpu_release threadPtr) (Fl4SpecA64.fpuRelease threadPtr) := by
  unfold FPU_A.fpu_release Fl4SpecA64.fpuRelease
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
    fun oH oL ho => ?_
  subst ho
  exact mrel_when (by simp [holEq_eq_true]) fun _ => switchLocalFpuOwner_equiv hop none

theorem lazyFpuRestore_equiv (hop : OpaqueRel RestRel) (threadPtr : ObjRef) :
    MRel SR Eq
      (FPU_A.lazy_fpu_restore threadPtr) (Fl4SpecA64.lazyFpuRestore threadPtr) := by
  unfold FPU_A.lazy_fpu_restore Fl4SpecA64.lazyFpuRestore
  refine mrel_bind (threadGet_equiv (Ra := FunRel embTcbFlags) (fun _ => rfl) threadPtr)
    fun fH fL hf => ?_
  subst hf
  refine mrel_if (by rw [holMember_eq_true]; exact (embTcbFlags_mem .FpuDisabled fH).symm)
    (fun _ => mrel_doMachineOp (disableFpu_equiv hop)) fun _ => ?_
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
    fun oH oL ho => ?_
  subst ho
  exact mrel_if (by simp [holEq_eq_true])
    (fun _ => mrel_doMachineOp (enableFpu_equiv hop))
    (fun _ => switchLocalFpuOwner_equiv hop (some threadPtr))

/-! ### ArchTcb_A -/

theorem archGetSanitiseRegisterInfo_equiv (t : ObjRef) :
    MRel SR Eq
      (ArchTcb_A.arch_get_sanitise_register_info t)
      (Fl4SpecA64.archGetSanitiseRegisterInfo t) := by
  unfold ArchTcb_A.arch_get_sanitise_register_info Fl4SpecA64.archGetSanitiseRegisterInfo
  refine mrel_bind (archThreadGet_equiv (Ra := Eq) (fun _ => rfl) t) fun vH vL hv => ?_
  subst hv
  refine mrel_return ?_
  apply Bool.eq_iff_iff.mpr
  simp [holNot_eq_true, ne_eq, holEq_eq_true]

theorem archPostModifyRegisters_equiv (cur t : ObjRef) :
    MRel SR Eq
      (ArchTcb_A.arch_post_modify_registers cur t)
      (Fl4SpecA64.archPostModifyRegisters cur t) :=
  mrel_return rfl

theorem archPostSetFlags_equiv (hop : OpaqueRel RestRel)
    (t : ObjRef) (flags : Set Structs_B.tcb_flag) :
    MRel SR Eq
      (ArchTcb_A.arch_post_set_flags t flags)
      (Fl4SpecA64.archPostSetFlags t (embTcbFlags flags)) := by
  unfold ArchTcb_A.arch_post_set_flags Fl4SpecA64.archPostSetFlags
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun cH cL hc => ?_
  subst hc
  exact mrel_if (by rw [holMember_eq_true]; exact (embTcbFlags_mem .FpuDisabled flags).symm)
    (fun _ => fpuRelease_equiv hop t)
    (fun _ => mrel_when (by simp [holEq_eq_true]) fun _ => lazyFpuRestore_equiv hop t)

/-! ### VCPUAcc_A -/

theorem vcpusOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (p : ObjRef) :
    Fl4SpecA64.vcpusOf sL p = (VCPUAcc_A.vcpus_of sH p).map embVcpu := by
  unfold Fl4SpecA64.vcpusOf VCPUAcc_A.vcpus_of Fl4Spec.optMap
  rw [aobjsOf_eq hs p]
  unfold ArchVSpaceAcc_A.aobjs_of holOptMap
  cases sH.kheap p with
  | none => rfl
  | some ko =>
    cases ko with
    | ArchObj ao =>
      change Fl4SpecA64.vcpuOf (embArchKobj ao) = (Arch_Structs_A.vcpu_of ao).map embVcpu
      exact vcpuOf_eq ao
    | _ => rfl

theorem getVcpu_equiv (ptr : ObjRef) :
    MRel SR (FunRel embVcpu)
      (VCPUAcc_A.get_vcpu ptr) (Fl4SpecA64.getVcpu ptr) := by
  unfold VCPUAcc_A.get_vcpu Fl4SpecA64.getVcpu
  exact mrel_getsMap fun sH sL hs => (optRel_funRel embVcpu _ _).mpr (vcpusOf_eq hs ptr)

theorem setVcpu_equiv (ptr : ObjRef) (v : Arch_Structs_A.vcpu) :
    MRel SR Eq
      (VCPUAcc_A.set_vcpu ptr v) (Fl4SpecA64.setVcpu ptr (embVcpu v)) :=
  setObject_equiv ptr (.ArchObj (.VCPU v))

theorem vcpuUpdate_equiv
    {fH : Arch_Structs_A.vcpu → Arch_Structs_A.vcpu} {fL : Vcpu → Vcpu}
    (hf : ∀ v, fL (embVcpu v) = embVcpu (fH v)) (vr : ObjRef) :
    MRel SR Eq
      (VCPUAcc_A.vcpu_update vr fH) (Fl4SpecA64.vcpuUpdate vr fL) := by
  unfold VCPUAcc_A.vcpu_update Fl4SpecA64.vcpuUpdate
  refine mrel_bind (getVcpu_equiv vr) fun vH vL hv => ?_
  subst hv
  rw [hf vH]
  exact setVcpu_equiv vr (fH vH)

theorem vgicUpdate_equiv
    {fH : MachineTypes.gic_vcpu_interface → MachineTypes.gic_vcpu_interface}
    {fL : GicVcpuInterface → GicVcpuInterface}
    (hf : ∀ g, fL (embGicVcpuInterface g) = embGicVcpuInterface (fH g)) (vr : ObjRef) :
    MRel SR Eq
      (VCPUAcc_A.vgic_update vr fH) (Fl4SpecA64.vgicUpdate vr fL) :=
  vcpuUpdate_equiv (fun v => by
    simp [embVcpu, MachineTypes.vcpu_state.vcpu_vgic_update, hf v.vcpu_vgic]) vr

theorem vgicUpdateLr_equiv (vr : ObjRef) (irqIdx : Nat) (virq : Virq) :
    MRel SR Eq
      (VCPUAcc_A.vgic_update_lr vr irqIdx virq) (Fl4SpecA64.vgicUpdateLr vr irqIdx virq) :=
  vgicUpdate_equiv (fun g => by
    simp only [embGicVcpuInterface, MachineTypes.gic_vcpu_interface.vgic_lr_update]
    congr 1; funext k
    by_cases hk : k = irqIdx <;> simp [Function.update, holFunUpd_eq, hk]) vr

theorem vcpuSaveReg_equiv (vr : ObjRef) (reg : MachineTypes.vcpureg) :
    MRel SR Eq
      (VCPUAcc_A.vcpu_save_reg vr reg) (Fl4SpecA64.vcpuSaveReg vr (embVCPUReg reg)) := by
  unfold VCPUAcc_A.vcpu_save_reg Fl4SpecA64.vcpuSaveReg
  refine mrel_bind (mrel_doMachineOp (readVCPUHardwareReg_equiv reg)) fun rH rL hr => ?_
  subst hr
  refine vcpuUpdate_equiv (fun v => ?_) vr
  simp only [embVcpu, MachineTypes.vcpu_state.vcpu_regs_update]
  congr 1; congr 1
  unfold embVcpuRegs
  funext r
  generalize hr : unembVCPUReg r = r'
  have hre : r = embVCPUReg r' := by rw [← hr, embVCPUReg_unemb]
  subst hre
  unfold holFunUpd Function.update
  split_ifs with h1 h2 h3
  · simp
  · exfalso; exact h2 (embVCPUReg_injective h1)
  · exfalso; exact h1 (congrArg embVCPUReg h3)
  · dsimp only; rw [unembVCPUReg_emb]

theorem vcpuSaveRegRange_equiv (vr : ObjRef) (fromReg toReg : MachineTypes.vcpureg) :
    MRel SR Eq
      (VCPUAcc_A.vcpu_save_reg_range vr fromReg toReg)
      (Fl4SpecA64.vcpuSaveRegRange vr (embVCPUReg fromReg) (embVCPUReg toReg)) := by
  unfold VCPUAcc_A.vcpu_save_reg_range Fl4SpecA64.vcpuSaveRegRange
  exact mrel_mapMx (fun rH rL hr => by subst hr; exact vcpuSaveReg_equiv vr rH)
    ((listRel_funRel embVCPUReg _ _).mpr (vcpuReg_uptoEnum_eq fromReg toReg))

theorem vcpuRestoreReg_equiv (hop : OpaqueRel RestRel)
    (vr : ObjRef) (reg : MachineTypes.vcpureg) :
    MRel SR Eq
      (VCPUAcc_A.vcpu_restore_reg vr reg) (Fl4SpecA64.vcpuRestoreReg vr (embVCPUReg reg)) := by
  unfold VCPUAcc_A.vcpu_restore_reg Fl4SpecA64.vcpuRestoreReg
  refine mrel_bind (getVcpu_equiv vr) fun vH vL hv => ?_
  subst hv
  simp only [embVcpu, embVcpuRegs_apply]
  exact mrel_doMachineOp (writeVCPUHardwareReg_equiv hop reg (vH.vcpu_regs reg))

theorem vcpuRestoreRegRange_equiv (hop : OpaqueRel RestRel)
    (vr : ObjRef) (fromReg toReg : MachineTypes.vcpureg) :
    MRel SR Eq
      (VCPUAcc_A.vcpu_restore_reg_range vr fromReg toReg)
      (Fl4SpecA64.vcpuRestoreRegRange vr (embVCPUReg fromReg) (embVCPUReg toReg)) := by
  unfold VCPUAcc_A.vcpu_restore_reg_range Fl4SpecA64.vcpuRestoreRegRange
  exact mrel_mapMx (fun rH rL hr => by subst hr; exact vcpuRestoreReg_equiv hop vr rH)
    ((listRel_funRel embVCPUReg _ _).mpr (vcpuReg_uptoEnum_eq fromReg toReg))

theorem vcpuReadReg_equiv (vr : ObjRef) (reg : MachineTypes.vcpureg) :
    MRel SR Eq
      (VCPUAcc_A.vcpu_read_reg vr reg) (Fl4SpecA64.vcpuReadReg vr (embVCPUReg reg)) := by
  unfold VCPUAcc_A.vcpu_read_reg Fl4SpecA64.vcpuReadReg
  refine mrel_bind (getVcpu_equiv vr) fun vH vL hv => ?_
  subst hv
  exact mrel_return (by simp [embVcpu, embVcpuRegs_apply])

theorem vcpuWriteReg_equiv (vr : ObjRef) (reg : MachineTypes.vcpureg) (val : Word) :
    MRel SR Eq
      (VCPUAcc_A.vcpu_write_reg vr reg val) (Fl4SpecA64.vcpuWriteReg vr (embVCPUReg reg) val) := by
  unfold VCPUAcc_A.vcpu_write_reg Fl4SpecA64.vcpuWriteReg
  refine vcpuUpdate_equiv (fun v => ?_) vr
  simp only [embVcpu, MachineTypes.vcpu_state.vcpu_regs_update]
  congr 1; congr 1
  unfold embVcpuRegs
  funext r
  generalize hr : unembVCPUReg r = r'
  have hre : r = embVCPUReg r' := by rw [← hr, embVCPUReg_unemb]
  subst hre
  unfold holFunUpd Function.update
  split_ifs with h1 h2 h3
  · simp
  · exfalso; exact h2 (embVCPUReg_injective h1)
  · exfalso; exact h1 (congrArg embVCPUReg h3)
  · dsimp only; rw [unembVCPUReg_emb]

theorem disableVirtTimer_equiv (hop : OpaqueRel RestRel) (vcpuPtrOpt : Option ObjRef) :
    MRel SR Eq
      (VCPUAcc_A.disable_virt_timer vcpuPtrOpt) (Fl4SpecA64.disableVirtTimer vcpuPtrOpt) := by
  unfold VCPUAcc_A.disable_virt_timer Fl4SpecA64.disableVirtTimer
  have htail : MRel SR Eq
      (holBind (Structures_A.do_machine_op (MachineOps.writeVCPUHardwareReg .VCPURegCNTV_CTL (HolZero.zeroVal (α := BitVec 64))))
        (holKBind (Structures_A.do_machine_op MachineOps.check_export_arch_timer)))
      (NonDet.bind (Fl4SpecA64.doMachineOp (Fl4SpecA64.writeVCPUHardwareReg .vcpuRegCNTV_CTL 0))
        fun _ => Fl4SpecA64.doMachineOp Fl4SpecA64.checkExportArchTimer) :=
    mrel_kbind (mrel_doMachineOp (writeVCPUHardwareReg_equiv hop .VCPURegCNTV_CTL 0))
      (mrel_doMachineOp (checkExportArchTimer_equiv hop))
  cases vcpuPtrOpt with
  | none =>
    simp only [holCaseOption_none, holBind_return_left, holKBind_eq]
    exact htail
  | some p =>
    simp only [holCaseOption_some]
    rw [holBind_assoc]; refine mrel_bind (vcpuSaveReg_equiv p .VCPURegCNTV_CTL) fun _ _ _ => ?_
    simp only [holKBind_eq]
    rw [holBind_assoc]; refine mrel_bind (vcpuSaveReg_equiv p .VCPURegCNTV_CVAL) fun _ _ _ => ?_
    simp only [holKBind_eq]
    rw [holBind_assoc]; refine mrel_bind (vcpuSaveReg_equiv p .VCPURegCNTVOFF) fun _ _ _ => ?_
    simp only [holKBind_eq]
    exact mrel_kbind (vcpuSaveReg_equiv p .VCPURegCNTKCTL_EL1) htail

theorem restoreVirtTimer_equiv (hop : OpaqueRel RestRel) (vcpuPtr : ObjRef) :
    MRel SR Eq
      (VCPUAcc_A.restore_virt_timer vcpuPtr) (Fl4SpecA64.restoreVirtTimer vcpuPtr) := by
  unfold VCPUAcc_A.restore_virt_timer Fl4SpecA64.restoreVirtTimer
  refine mrel_kbind (vcpuRestoreReg_equiv hop vcpuPtr .VCPURegCNTV_CVAL) ?_
  refine mrel_kbind (vcpuRestoreReg_equiv hop vcpuPtr .VCPURegCNTKCTL_EL1) ?_
  refine mrel_kbind (vcpuRestoreReg_equiv hop vcpuPtr .VCPURegCNTVOFF) ?_
  refine mrel_bind (getVcpu_equiv vcpuPtr) fun vH vL hv => ?_
  subst hv
  have hvppi : (embVcpu vH).vcpuVppiMasked (the (Fl4SpecA64.irqVppiEventIndex Fl4SpecA64.irqVTimerEvent)) =
      vH.more.vcpu_vppi_masked (holTheOpt (VCPUAcc_A.irq_vppi_event_index Platform.irqVTimerEvent)) := by
    rw [irqVTimerEvent_eq, irqVppiEventIndex_eq]
    simp [VCPUAcc_A.irq_vppi_event_index, holEq, holTheOpt, the, embVcpu, embVppiMasked_apply]
  refine mrel_bind (mrel_return hvppi.symm) fun mH mL hm => ?_
  subst hm
  refine mrel_bind (by rw [irqVTimerEvent_eq]; exact isIrqActive_equiv Platform.irqVTimerEvent)
    fun sH sL hs => ?_
  subst hs
  refine mrel_kbind (mrel_when Iff.rfl fun _ => by
    rw [irqVTimerEvent_eq]; exact mrel_doMachineOp (maskInterrupt_equiv mH Platform.irqVTimerEvent)) ?_
  exact vcpuRestoreReg_equiv hop vcpuPtr .VCPURegCNTV_CTL

theorem vcpuDisable_equiv (hop : OpaqueRel RestRel) (vcpuPtrOpt : Option ObjRef) :
    MRel SR Eq
      (VCPUAcc_A.vcpu_disable vcpuPtrOpt) (Fl4SpecA64.vcpuDisable vcpuPtrOpt) := by
  unfold VCPUAcc_A.vcpu_disable Fl4SpecA64.vcpuDisable
  refine mrel_kbind (mrel_doMachineOp (dsb_equiv hop)) ?_
  have htail : MRel SR Eq
      (holBind (Structures_A.do_machine_op
          (holBind (MachineOps.set_gic_vcpu_ctrl_hcr (HolZero.zeroVal (α := BitVec 32)))
            (holKBind (holBind MachineOps.dsb
              (holKBind (holBind (MachineOps.setSCTLR MachineTypes.sctlrDefault)
                (holKBind (holBind (MachineOps.writeTCR MachineTypes.tcrEL1Native)
                  (holKBind (holBind (MachineOps.setHCR MachineTypes.hcrNative)
                    (holKBind (holBind MachineOps.isb
                      (holKBind MachineOps.enableFpuEL01)))))))))))))
        (holKBind (holBind (VCPUAcc_A.disable_virt_timer vcpuPtrOpt)
          (holKBind (Structures_A.do_machine_op (MachineOps.maskInterrupt true Platform.irqVTimerEvent))))))
      (NonDet.bind (Fl4SpecA64.doMachineOp (do
          Fl4SpecA64.setGicVcpuCtrlHcr 0
          Fl4SpecA64.dsb
          Fl4SpecA64.setSCTLR Fl4SpecA64.sctlrDefault
          Fl4SpecA64.writeTCR Fl4SpecA64.tcrEL1Native
          Fl4SpecA64.setHCR Fl4SpecA64.hcrNative
          Fl4SpecA64.isb
          Fl4SpecA64.enableFpuEL01))
        fun _ => NonDet.bind (Fl4SpecA64.disableVirtTimer vcpuPtrOpt)
          fun _ => Fl4SpecA64.doMachineOp (Fl4SpecA64.maskInterrupt true Fl4SpecA64.irqVTimerEvent)) := by
    refine mrel_kbind (Ra := Eq) (mrel_doMachineOp (Ra := Eq) ?_) ?_
    · exact mrel_kbind (setGicVcpuCtrlHcr_equiv hop 0) <|
        mrel_kbind (dsb_equiv hop) <|
        mrel_kbind (by rw [sctlrDefault_eq]; exact setSCTLR_equiv hop _) <|
        mrel_kbind (by rw [tcrEL1Native_eq]; exact writeTCR_equiv hop _) <|
        mrel_kbind (by rw [hcrNative_eq]; exact setHCR_equiv hop _) <|
        mrel_kbind (isb_equiv hop) (enableFpuEL01_equiv hop)
    · refine mrel_kbind (disableVirtTimer_equiv hop vcpuPtrOpt) ?_
      rw [irqVTimerEvent_eq]
      exact mrel_doMachineOp (maskInterrupt_equiv true Platform.irqVTimerEvent)
  cases vcpuPtrOpt with
  | none =>
    simp only [holCaseOption_none, holBind_return_left, holKBind_eq]
    exact htail
  | some vr =>
    simp only [holCaseOption_some]
    rw [holBind_assoc]
    refine mrel_bind (mrel_doMachineOp getGicVcpuCtrlHcr_equiv) fun hH hL hh => ?_
    subst hh
    rw [holBind_assoc]; refine mrel_bind (vgicUpdate_equiv (fun _ => rfl) vr) fun _ _ _ => ?_
    simp only [holKBind_eq]
    rw [holBind_assoc]; refine mrel_bind (vcpuSaveReg_equiv vr .VCPURegSCTLR) fun _ _ _ => ?_
    simp only [holKBind_eq]
    rw [holBind_assoc]; refine mrel_bind (vcpuSaveReg_equiv vr .VCPURegCPACR) fun _ _ _ => ?_
    simp only [holKBind_eq]
    exact mrel_kbind (vcpuSaveReg_equiv vr .VCPURegTCR) htail

theorem vcpuEnable_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel) (vr : ObjRef) :
    MRel SR Eq
      (VCPUAcc_A.vcpu_enable vr) (Fl4SpecA64.vcpuEnable vr) := by
  unfold VCPUAcc_A.vcpu_enable Fl4SpecA64.vcpuEnable
  refine mrel_kbind (vcpuRestoreReg_equiv hop vr .VCPURegTCR) ?_
  refine mrel_kbind (vcpuRestoreReg_equiv hop vr .VCPURegSCTLR) ?_
  refine mrel_bind (getVcpu_equiv vr) fun vH vL hv => ?_
  subst hv
  refine mrel_kbind (Ra := Eq) (mrel_doMachineOp (Ra := Eq) (RestRel := RestRel) (ZH := ZH) (ZL := ZL) ?_) ?_
  · refine mrel_kbind (Ra := Eq) ?_ <|
      mrel_kbind (Ra := Eq) (isb_equiv hop) (setGicVcpuCtrlHcr_equiv hop vH.vcpu_vgic.vgic_hcr)
    rw [hcrVCPU_eq hc]
    exact setHCR_equiv hop _
  · exact mrel_kbind (vcpuRestoreReg_equiv hop vr .VCPURegCPACR) (restoreVirtTimer_equiv hop vr)

theorem vcpuInvalidateActive_equiv (hop : OpaqueRel RestRel) :
    MRel SR Eq
      VCPUAcc_A.vcpu_invalidate_active Fl4SpecA64.vcpuInvalidateActive := by
  unfold VCPUAcc_A.vcpu_invalidate_active Fl4SpecA64.vcpuInvalidateActive
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
    fun oH oL ho => ?_
  subst ho
  have hmod : MRel SR Eq
      (holModify fun s : Structures_A.state ZH =>
        Structures_A.abstract_state.arch_state_update
          (fun _ => Arch_Structs_A.arch_state.arm_current_vcpu_update (fun _ => none) s.arch_state) s)
      (NonDet.modify fun s : State ZL =>
        { s with archState := { s.archState with armCurrentVcpu := none } }) :=
    mrel_modify fun _ _ hs =>
      { hs with archState_eq := by rw [hs.archState_eq]; rfl }
  cases oH with
  | none =>
    simp only [holCaseOption_none, holBind_return_left, holKBind_eq]
    exact hmod
  | some p =>
    rcases p with ⟨vr, b⟩
    cases b with
    | true =>
      simp only [holCaseOption_some, holCaseProd_eq, holCaseBool_true]
      exact mrel_kbind (vcpuDisable_equiv hop none) hmod
    | false =>
      simp only [holCaseOption_some, holCaseProd_eq, holCaseBool_false, holBind_return_left, holKBind_eq]
      exact hmod

theorem vcpuSave_equiv (hop : OpaqueRel RestRel) (vb : Option (ObjRef × Bool)) :
    MRel SR Eq
      (VCPUAcc_A.vcpu_save vb) (Fl4SpecA64.vcpuSave vb) := by
  unfold VCPUAcc_A.vcpu_save Fl4SpecA64.vcpuSave
  cases vb with
  | none => exact mrel_fail
  | some p =>
    rcases p with ⟨vr, active⟩
    simp only [holCaseOption_some, holCaseProd_eq]
    refine mrel_kbind (mrel_doMachineOp (dsb_equiv hop)) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ =>
      mrel_kbind (vcpuSaveReg_equiv vr .VCPURegSCTLR) <|
      mrel_bind (mrel_doMachineOp getGicVcpuCtrlHcr_equiv) fun hH hL hh => by
        subst hh
        exact mrel_kbind (vgicUpdate_equiv (fun _ => rfl) vr)
          (disableVirtTimer_equiv hop (some vr))) ?_
    refine mrel_bind (mrel_doMachineOp getGicVcpuCtrlVmcr_equiv) fun vH vL hv => ?_
    subst hv
    refine mrel_kbind (vgicUpdate_equiv (fun _ => rfl) vr) ?_
    refine mrel_bind (mrel_doMachineOp getGicVcpuCtrlApr_equiv) fun aH aL ha => ?_
    subst ha
    refine mrel_kbind (vgicUpdate_equiv (fun _ => rfl) vr) ?_
    refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
      fun nH nL hn => ?_
    subst hn
    have hupt : List.range nH = holListUpt (HolZero.zeroVal (α := Nat)) nH := by
      simp [holListUpt, HolZero.zeroVal, List.range_eq_range']
    refine mrel_bind (mrel_return hupt.symm) fun gH gL hg => ?_
    subst hg
    refine mrel_kbind (mrel_mapM (fun iH iL hi => by
      subst hi
      exact mrel_bind (mrel_doMachineOp (getGicVcpuCtrlLr_equiv hop (BitVec.ofNat 64 iH)))
        fun valH valL hval => by subst hval; exact vgicUpdateLr_equiv vr iH valH)
      (listRel_eq gH)) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ =>
      mrel_kbind (vcpuSaveReg_equiv vr .VCPURegCPACR) (vcpuSaveReg_equiv vr .VCPURegTCR)) ?_
    rw [vcpuRegSaveRangeStart_eq, vcpuRegSaveRangeEnd_eq]
    exact vcpuSaveRegRange_equiv vr _ _

theorem vcpuRestore_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel) (vr : ObjRef) :
    MRel SR Eq
      (VCPUAcc_A.vcpu_restore vr) (Fl4SpecA64.vcpuRestore vr) := by
  unfold VCPUAcc_A.vcpu_restore Fl4SpecA64.vcpuRestore
  refine mrel_kbind (mrel_doMachineOp (setGicVcpuCtrlHcr_equiv hop 0)) ?_
  refine mrel_kbind (mrel_doMachineOp (isb_equiv hop)) ?_
  refine mrel_bind (getVcpu_equiv vr) fun vH vL hv => ?_
  subst hv
  refine mrel_bind (mrel_return (Ra := FunRel embGicVcpuInterface) rfl) fun gH gL hg => ?_
  subst hg
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
    fun nH nL hn => ?_
  subst hn
  have hupt : List.range nH = holListUpt (HolZero.zeroVal (α := Nat)) nH := by
    simp [holListUpt, HolZero.zeroVal, List.range_eq_range']
  refine mrel_bind (mrel_return hupt.symm) fun idxH idxL hidx => ?_
  subst hidx
  simp only [holFunApp]
  refine mrel_kbind (Ra := fun _ _ => True) ?_ ?_
  · refine mrel_doMachineOp (Ra := fun _ _ => True) ?_
    refine mrel_kbind (setGicVcpuCtrlVmcr_equiv hop gH.vgic_vmcr) ?_
    refine mrel_kbind (setGicVcpuCtrlApr_equiv hop gH.vgic_apr) ?_
    have hmap := mrel_mapM (Rs := MachineStateRel RestRel)
      (fun pH pL (hp : pH = pL) => by
        subst hp; exact setGicVcpuCtrlLr_equiv hop (BitVec.ofNat 64 pH.1) pH.2)
      (listRel_eq (idxH.map fun i => (i, gH.vgic_lr i)))
    intro msH msL hms
    obtain ⟨hf, h1, h2⟩ := hmap msH msL hms
    refine ⟨?_, ?_, ?_⟩
    · simp only [NonDet.bind, NonDet.pure, Bind.bind, Pure.pure, holListMap_eq]
      constructor
      · intro h; exact Or.inl (hf.mp h)
      · rintro (h | ⟨⟨_, _⟩, _, hf'⟩)
        · exact hf.mpr h
        · simp at hf'
    · intro aH msH' hm
      obtain ⟨aL, msL', hmL, _, hms'⟩ := h1 aH msH' hm
      exact ⟨(), msL', ⟨(aL, msL'), hmL, rfl⟩, trivial, hms'⟩
    · rintro aL msL' ⟨⟨xsL, msL''⟩, hmL, hmP⟩
      simp only [NonDet.pure, Pure.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmP
      rcases hmP with ⟨haL, hmsL⟩
      subst hmsL
      obtain ⟨aH, msH', hmH, _, hms'⟩ := h2 xsL msL' hmL
      exact ⟨aH, msH', hmH, trivial, hms'⟩
  · refine mrel_kbind (Ra := Eq) ?_ (vcpuEnable_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) hc hop vr)
    rw [vcpuRegSaveRangeStart_eq, vcpuRegSaveRangeEnd_eq]
    exact vcpuRestoreRegRange_equiv hop vr _ _

theorem vcpuSwitch_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel) (v : Option ObjRef) :
    MRel SR Eq
      (VCPUAcc_A.vcpu_switch v) (Fl4SpecA64.vcpuSwitch v) := by
  unfold VCPUAcc_A.vcpu_switch Fl4SpecA64.vcpuSwitch
  cases v with
  | none =>
    simp only [holCaseOption_none]
    refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
      fun cH cL hc => ?_
    subst hc
    cases cH with
    | none => exact mrel_return rfl
    | some p =>
      rcases p with ⟨vr, active⟩
      simp only [holCaseOption_some, holCaseProd_eq]
      refine mrel_kbind (Ra := Eq) (mrel_when Iff.rfl fun _ =>
        mrel_kbind (vcpuDisable_equiv hop (some vr))
          (mrel_modify fun _ _ hs => { hs with archState_eq := by rw [hs.archState_eq]; rfl }))
        (mrel_return rfl)
  | some new =>
    simp only [holCaseOption_some]
    refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
      fun cH cL hcv => ?_
    subst hcv
    cases cH with
    | none =>
      exact mrel_kbind (vcpuRestore_equiv hc hop new)
        (mrel_modify fun _ _ hs => { hs with archState_eq := by rw [hs.archState_eq]; rfl })
    | some p =>
      rcases p with ⟨vr, active⟩
      simp only [holCaseOption_some, holCaseProd_eq]
      refine mrel_if (by simp [holNot_eq_true, ne_eq, holEq_eq_true])
        (fun _ => mrel_kbind (vcpuSave_equiv hop (some (vr, active))) <|
          mrel_kbind (vcpuRestore_equiv hc hop new)
            (mrel_modify fun _ _ hs => { hs with archState_eq := by rw [hs.archState_eq]; rfl }))
        (fun _ => mrel_when (by simp [holNot_eq_true]) fun _ =>
          mrel_kbind (mrel_doMachineOp (isb_equiv hop)) <|
          mrel_kbind (vcpuEnable_equiv hc hop new)
            (mrel_modify fun _ _ hs => { hs with archState_eq := by rw [hs.archState_eq]; rfl }))

theorem vcpuFlush_equiv (hop : OpaqueRel RestRel) :
    MRel SR Eq
      VCPUAcc_A.vcpu_flush Fl4SpecA64.vcpuFlush := by
  unfold VCPUAcc_A.vcpu_flush Fl4SpecA64.vcpuFlush
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
    fun cH cL hc => ?_
  subst hc
  exact mrel_when (by simp [holNot_eq_true, ne_eq, holEq_eq_true]) fun _ =>
    mrel_kbind (vcpuSave_equiv hop cH) (vcpuInvalidateActive_equiv hop)

theorem vcpuFlushIfCurrent_equiv (hop : OpaqueRel RestRel) (t : ObjRef) :
    MRel SR Eq
      (VCPUAcc_A.vcpu_flush_if_current t) (Fl4SpecA64.vcpuFlushIfCurrent t) := by
  unfold VCPUAcc_A.vcpu_flush_if_current Fl4SpecA64.vcpuFlushIfCurrent
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
    fun cH cL hc => ?_
  subst hc
  refine mrel_bind (archThreadGet_equiv (Ra := Eq) (fun _ => rfl) t) fun vH vL hv => ?_
  subst hv
  exact mrel_when (by cases cH <;> cases vH <;> simp [holEq_eq_true, holMapOption])
    fun _ => vcpuFlush_equiv hop

theorem archPrepareSetDomain_equiv (hop : OpaqueRel RestRel) (t : ObjRef) (newDom : Domain) :
    MRel SR Eq
      (VCPUAcc_A.arch_prepare_set_domain t newDom) (Fl4SpecA64.archPrepareSetDomain t newDom) := by
  unfold VCPUAcc_A.arch_prepare_set_domain Fl4SpecA64.archPrepareSetDomain
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curDomain_eq.symm) fun dH dL hd => ?_
  subst hd
  simp only [holFunApp, holWhen, NonDet.when]
  split_ifs with h1 h2 h3
  · exact mrel_kbind (vcpuFlushIfCurrent_equiv hop t) (fpuRelease_equiv hop t)
  · exfalso; simp [holNot, holEq] at h1; exact h2 h1
  · exfalso; simp [holNot, holEq] at h1; exact h3 h1
  · exact mrel_return rfl

theorem dissociateVcpuTcb_equiv (hop : OpaqueRel RestRel) (vr t : ObjRef) :
    MRel SR Eq
      (VCPUAcc_A.dissociate_vcpu_tcb vr t) (Fl4SpecA64.dissociateVcpuTcb vr t) := by
  unfold VCPUAcc_A.dissociate_vcpu_tcb Fl4SpecA64.dissociateVcpuTcb
  refine mrel_bind (archThreadGet_equiv (Ra := Eq) (fun _ => rfl) t) fun tvH tvL htv => ?_
  subst htv
  refine mrel_bind (getVcpu_equiv vr) fun vH vL hv => ?_
  subst hv
  refine mrel_kbind (mrel_assert (by
    simp [holConj_eq_true, holEq_eq_true, embVcpu, Arch_Structs_A.vcpu.vcpu_tcb])) ?_
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
    fun cH cL hc => ?_
  subst hc
  refine mrel_kbind (mrel_when (by simp [holEx_eq_true, holEq_eq_true])
    fun _ => vcpuInvalidateActive_equiv hop) ?_
  refine mrel_kbind (archThreadSet_equiv (fun _ => rfl) t) ?_
  refine mrel_kbind (setVcpu_equiv vr _) ?_
  refine asUser_equiv ?_ t
  refine mrel_bind (getRegister_equiv .SPSR_EL1) fun srH srL hsr => ?_
  subst hsr
  have hsr' := sanitiseRegister_eq false .SPSR_EL1 srH
  dsimp only [embRegister] at hsr'
  rw [hsr']
  exact setRegister_equiv .SPSR_EL1 _

theorem associateVcpuTcb_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel) (vcpuPtr t : ObjRef) :
    MRel SR Eq
      (VCPUAcc_A.associate_vcpu_tcb vcpuPtr t) (Fl4SpecA64.associateVcpuTcb vcpuPtr t) := by
  unfold VCPUAcc_A.associate_vcpu_tcb Fl4SpecA64.associateVcpuTcb
  refine mrel_bind (archThreadGet_equiv (Ra := Eq) (fun _ => rfl) t) fun tvH tvL htv => ?_
  subst htv
  have hcont : MRel SR Eq
      (holBind (VCPUAcc_A.get_vcpu vcpuPtr) fun v =>
        holBind (holCaseOption (holReturn ()) (fun p => VCPUAcc_A.dissociate_vcpu_tcb vcpuPtr p)
          (Arch_Structs_A.vcpu.vcpu_tcb v))
          (holKBind (holBind (KHeap_A.arch_thread_set
              (fun x => Arch_Structs_A.arch_tcb.tcb_vcpu_update (fun _ => some vcpuPtr) x) t)
            (holKBind (holBind (VCPUAcc_A.set_vcpu vcpuPtr
                (Arch_Structs_A.vcpu.vcpu_tcb_update (fun _ => some t) v))
              (holKBind (holBind (holGets Structures_A.abstract_state_ext.cur_thread) fun ct =>
                holFunApp (holWhen (holEq t ct)) (VCPUAcc_A.vcpu_switch (some vcpuPtr)))))))))
      (do
        let v ← Fl4SpecA64.getVcpu vcpuPtr
        match v.vcpuTcb with
        | some p => Fl4SpecA64.dissociateVcpuTcb vcpuPtr p
        | _ => pure ()
        Fl4SpecA64.archThreadSet (fun x => { x with tcbVcpu := some vcpuPtr }) t
        Fl4SpecA64.setVcpu vcpuPtr { v with vcpuTcb := some t }
        let ct ← NonDet.gets fun s : State ZL => s.curThread
        NonDet.when (t = ct) (Fl4SpecA64.vcpuSwitch (some vcpuPtr))) := by
    refine mrel_bind (getVcpu_equiv vcpuPtr) fun vH vL hv => ?_
    subst hv
    have hcont2 : MRel SR Eq
        (holBind (KHeap_A.arch_thread_set
            (fun x => Arch_Structs_A.arch_tcb.tcb_vcpu_update (fun _ => some vcpuPtr) x) t)
          (holKBind (holBind (VCPUAcc_A.set_vcpu vcpuPtr
              (Arch_Structs_A.vcpu.vcpu_tcb_update (fun _ => some t) vH))
            (holKBind (holBind (holGets Structures_A.abstract_state_ext.cur_thread) fun ct =>
              holFunApp (holWhen (holEq t ct)) (VCPUAcc_A.vcpu_switch (some vcpuPtr)))))))
        (do
          Fl4SpecA64.archThreadSet (fun x => { x with tcbVcpu := some vcpuPtr }) t
          Fl4SpecA64.setVcpu vcpuPtr { embVcpu vH with vcpuTcb := some t }
          let ct ← NonDet.gets fun s : State ZL => s.curThread
          NonDet.when (t = ct) (Fl4SpecA64.vcpuSwitch (some vcpuPtr))) := by
      refine mrel_kbind (archThreadSet_equiv (fun _ => rfl) t) ?_
      refine mrel_kbind (setVcpu_equiv vcpuPtr _) ?_
      refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun ctH ctL hct => ?_
      subst hct
      exact mrel_when (by simp [holEq_eq_true]) fun _ => vcpuSwitch_equiv hc hop (some vcpuPtr)
    cases hvt : vH.more.vcpu_tcb with
    | none =>
      have hvt' : Arch_Structs_A.vcpu.vcpu_tcb vH = none := hvt
      simp only [hvt', holCaseOption_none, holBind_return_left, holKBind_eq, embVcpu, hvt]
      exact hcont2
    | some p =>
      have hvt' : Arch_Structs_A.vcpu.vcpu_tcb vH = some p := hvt
      simp only [hvt', holCaseOption_some, embVcpu, hvt]
      exact mrel_kbind (dissociateVcpuTcb_equiv hop vcpuPtr p) hcont2
  cases tvH with
  | none =>
    simp only [holCaseOption_none, holBind_return_left, holKBind_eq]
    exact hcont
  | some p =>
    simp only [holCaseOption_some]
    exact mrel_kbind (dissociateVcpuTcb_equiv hop p t) hcont

theorem vcpuFinalise_equiv (hop : OpaqueRel RestRel) (vr : ObjRef) :
    MRel SR Eq
      (VCPUAcc_A.vcpu_finalise vr) (Fl4SpecA64.vcpuFinalise vr) := by
  unfold VCPUAcc_A.vcpu_finalise Fl4SpecA64.vcpuFinalise
  refine mrel_bind (getVcpu_equiv vr) fun vH vL hv => ?_
  subst hv
  cases hvt : vH.more.vcpu_tcb with
  | none =>
    have hvt' : Arch_Structs_A.vcpu.vcpu_tcb vH = none := hvt
    simp only [hvt', holCaseOption_none, embVcpu, hvt]
    exact mrel_return rfl
  | some t =>
    have hvt' : Arch_Structs_A.vcpu.vcpu_tcb vH = some t := hvt
    simp only [hvt', holCaseOption_some, embVcpu, hvt]
    exact dissociateVcpuTcb_equiv hop vr t

end VCPUMonad

end
end L4vRefA64.Equiv.ArchVCPU
