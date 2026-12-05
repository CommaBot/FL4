/-
Equivalence proofs for `Fl4SpecA64/AARCH64/Arch.lean` against `L4vRefA64.Spec.{VCPU_A, Arch_A}`
and the patched CSpace overlay (`get_cap_p`, `set_cap_p`, `cap_insert_p`, `Patched.retype_region`).

Key highlights:
- Direct equivalence of **all 13 `VCPU_A` definitions** directly against unmodified `Spec.VCPU_A`
  (including `decodeVcpuAckVppi_equiv`, proving `ucast irqLen mr0 = embIrq (holUcast (w := 9) mr0)`
  from the `archCheckIrq` bound `mr0 ≤ maxIRQ = 383 < 512`).
- Direct equivalence of **fixed functions 6/7 & 7/7 (`performPgInvUnmap`, `performPtInvUnmap`)**
  directly against unmodified `Spec.Arch_A` on `CommaBot/FL4@772da453c` (confirming both
  `do`-block early-return bugs caught during blind validation on `82371d59` are fixed).
- Full equivalence of all remaining `Arch_A` hooks and invocation performers
  (`archSwitchToThread`, `archSwitchToIdleThread`, `archPrepareNextDomain`,
  `archActivateIdleThread`, `storeAsidPoolEntry`, `doFlush`, `performFlush`,
  `performPgInvGetAddr`, `performPgInvMap`, `performPtInvMap`, `performVspaceInvocation`,
  `performSgiInvocation`, `performSmcInvocation`, `performAsidControlInvocation`,
  `performAsidPoolInvocation`, `archInvokeIrqControl`, `archPerformInvocation`).
-/
import L4vRefA64.Equiv.CSpace

namespace L4vRefA64.Equiv.Arch

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Invocations
open L4vRefA64.Equiv.Deterministic
open L4vRefA64.Equiv.KHeap
open L4vRefA64.Equiv.CSpaceAcc
open L4vRefA64.Equiv.ArchVCPU
open L4vRefA64.Equiv.Retype
open L4vRefA64.Equiv.ArchVSpace
open L4vRefA64.Equiv.SchedContext
open L4vRefA64.Equiv.CSpace
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## `VCPUReg.toEnum` and pure `VCPU_A` / `Arch_A` helpers -/

theorem vcpuReg_maxBound_eq :
    VCPUReg.fromEnum .vcpuRegCNTKCTL_EL1 =
      holFromEnum (holMaxBound (α := MachineTypes.vcpureg)) := by
  have hmb : holMaxBound (α := MachineTypes.vcpureg) = MachineTypes.vcpureg.VCPURegCNTKCTL_EL1 := rfl
  rw [hmb, ← vcpuReg_fromEnum_eq]; rfl

theorem vcpuReg_toEnum_eq (n : Nat)
    (hle : n ≤ VCPUReg.fromEnum .vcpuRegCNTKCTL_EL1) :
    VCPUReg.toEnum n = embVCPUReg (holToEnum (α := MachineTypes.vcpureg) n) := by
  have hlen : n < (HolEnum.enumList (α := MachineTypes.vcpureg)).length := by
    have h1 : VCPUReg.fromEnum .vcpuRegCNTKCTL_EL1 < VCPUReg.enum.length := by decide
    have h2 : (HolEnum.enumList (α := MachineTypes.vcpureg)).length = VCPUReg.enum.length := by
      rw [← List.length_map embVCPUReg, ← vcpuReg_enum_eq]
    omega
  unfold VCPUReg.toEnum holToEnum holNth holTheOpt the
  rw [vcpuReg_enum_eq, List.getElem?_map]
  have hget : (HolEnum.enumList (α := MachineTypes.vcpureg))[n]? =
      some ((HolEnum.enumList (α := MachineTypes.vcpureg))[n]'hlen) :=
    List.getElem?_eq_getElem hlen
  rw [hget]
  rfl

theorem virqTypeShift_eq (hc : ConfigRel) :
    Fl4SpecA64.virqTypeShift = VCPU_A.virq_type_shift := by
  unfold Fl4SpecA64.virqTypeShift VCPU_A.virq_type_shift
  rw [hc.configArmGicV3_eq]; cases Kernel_Config.config_ARM_GIC_V3 <;> rfl

theorem eoiirqenShift_eq (hc : ConfigRel) :
    Fl4SpecA64.eoiirqenShift = VCPU_A.eoiirqen_shift := by
  unfold Fl4SpecA64.eoiirqenShift VCPU_A.eoiirqen_shift
  rw [hc.configArmGicV3_eq]; cases Kernel_Config.config_ARM_GIC_V3 <;> rfl

theorem makeVirq_eq (hc : ConfigRel) (grp prio irq : Word) :
    Fl4SpecA64.makeVirq grp prio irq = VCPU_A.make_virq grp prio irq := by
  unfold Fl4SpecA64.makeVirq VCPU_A.make_virq
  rw [hc.configArmGicV3_eq, virqTypeShift_eq hc, eoiirqenShift_eq hc]
  unfold VCPU_A.virq_type_shift VCPU_A.eoiirqen_shift
  cases Kernel_Config.config_ARM_GIC_V3 <;>
    simp [holLet, holIf_true, holIf_false, holWordShiftl, holWordMask, Fl4SpecA64.mask,
      holWordOr, holWordAnd, HolOne.oneVal, HolNumeral.ofNatVal, HolAdd.addVal, BitVec.or_assoc]

theorem virqType_eq (hc : ConfigRel) (virq : Virq) :
    Fl4SpecA64.virqType virq = VCPU_A.virq_type virq := by
  unfold Fl4SpecA64.virqType VCPU_A.virq_type
  rw [virqTypeShift_eq hc]; rfl

theorem doFlush_equiv {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (ty : Arch_Structs_B.flush_type) (vstart vend pstart : Word) :
    MRel (MachineStateRel RestRel) Eq
      (Arch_A.do_flush ty vstart vend pstart)
      (Fl4SpecA64.doFlush (embFlushType ty) vstart vend pstart) := by
  cases ty with
  | Clean => exact cleanCacheRange_RAM_equiv hop vstart vend pstart
  | Invalidate => exact invalidateCacheRange_RAM_equiv hop vstart vend pstart
  | CleanInvalidate => exact cleanInvalidateCacheRange_RAM_equiv hop vstart vend pstart
  | Unify =>
    unfold Arch_A.do_flush Fl4SpecA64.doFlush
    simp only [Arch_Structs_B.case_flush_type, embFlushType]
    refine mrel_kbind (cleanCacheRange_PoU_equiv hop vstart vend pstart) ?_
    refine mrel_kbind (dsb_equiv hop) ?_
    refine mrel_kbind (invalidateCacheRange_I_equiv hop vstart vend pstart) ?_
    refine mrel_kbind (dsb_equiv hop) ?_
    exact isb_equiv hop

/-! ## Monadic `VCPU_A` & `Arch_A` equivalence proofs -/

section ArchMonad
variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

/-! ### `VCPU_A` (100% direct against unmodified `Spec.VCPU_A`) -/

theorem archCheckIrq_equiv (hc : ConfigRel) (irq : Data) :
    MRelE SR (FunRel embSyscallError) Eq
      (VCPU_A.arch_check_irq irq) (Fl4SpecA64.archCheckIrq irq) := by
  unfold VCPU_A.arch_check_irq Fl4SpecA64.archCheckIrq
  have hmin : Fl4SpecA64.ucast 64 Fl4SpecA64.minIRQ = holUcast (w := 64) Platform.minIRQ := by
    rw [minIRQ_eq]; rfl
  have hmax := maxIRQ_64_eq hc
  simp only [holFunApp]
  refine mrele_whenE (by
    rw [hmin, hmax]
    simp [holDisj_eq_true, holLt_eq_true, HolOrd.ltVal, gt_iff_lt]) fun _ => ?_
  exact mrele_throwError (by simp [FunRel, embSyscallError, hmin, hmax])

theorem decodeVcpuSetTcb_equiv (cap : Arch_Structs_A.arch_cap)
    (extras : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (VCPU_A.decode_vcpu_set_tcb cap extras)
      (Fl4SpecA64.decodeVcpuSetTcb (embArchCap cap) (extras.map fun p => (embCap p.1, p.2))) := by
  unfold VCPU_A.decode_vcpu_set_tcb Fl4SpecA64.decodeVcpuSetTcb
  simp only [holCaseProd_eq]
  cases cap with
  | VCPUCap v =>
    cases extras with
    | nil => exact mrele_throwError rfl
    | cons fs rest =>
      rcases fs with ⟨c, sl⟩
      cases c with
      | ThreadCap t => exact mrele_returnOk rfl
      | _ => exact mrele_throwError rfl
  | _ => exact mrele_throwError rfl

theorem readVcpuRegister_equiv (vcpuPtr : ObjRef) (reg : MachineTypes.vcpureg) :
    MRel SR Eq
      (VCPU_A.read_vcpu_register vcpuPtr reg)
      (Fl4SpecA64.readVcpuRegister vcpuPtr (embVCPUReg reg)) := by
  unfold VCPU_A.read_vcpu_register Fl4SpecA64.readVcpuRegister
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by
    simp only [holComp, hs.archState_eq, embArchState]) fun cvH cvL hcv => ?_
  subst hcv
  have hpair : (match cvH with
      | some (vcpuPtr', a) => (decide (vcpuPtr' = vcpuPtr), a)
      | _ => (false, false)) =
      holCaseOption (false, false) (fun aa => holCaseProd (fun vcpuPtr' a => (holEq vcpuPtr' vcpuPtr, a)) aa) cvH := by
    cases cvH with
    | none => rfl
    | some p => rcases p with ⟨vp, a⟩; simp [holCaseOption, holCaseProd_eq, holEq]
  refine mrel_bind (mrel_return (Ra := Eq) hpair.symm) fun pH pL hp => ?_
  subst hp
  rcases pH with ⟨onCur, active⟩
  simp only [holCaseProd_eq]
  refine mrel_if Iff.rfl (fun _ => ?_) (fun _ => vcpuReadReg_equiv vcpuPtr reg)
  refine mrel_if (by
    rw [vcpuRegSavedWhenDisabled_eq]
    simp [holConj_eq_true, holNot_eq_true])
    (fun _ => vcpuReadReg_equiv vcpuPtr reg)
    (fun _ => mrel_doMachineOp (readVCPUHardwareReg_equiv reg))

theorem writeVcpuRegister_equiv (hop : OpaqueRel RestRel)
    (vcpuPtr : ObjRef) (reg : MachineTypes.vcpureg) (val : Word) :
    MRel SR Eq
      (VCPU_A.write_vcpu_register vcpuPtr reg val)
      (Fl4SpecA64.writeVcpuRegister vcpuPtr (embVCPUReg reg) val) := by
  unfold VCPU_A.write_vcpu_register Fl4SpecA64.writeVcpuRegister
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by
    simp only [holComp, hs.archState_eq, embArchState]) fun cvH cvL hcv => ?_
  subst hcv
  have hpair : (match cvH with
      | some (cv, a) => (decide (cv = vcpuPtr), a)
      | _ => (false, false)) =
      holCaseOption (false, false) (fun aa => holCaseProd (fun cv a => (holEq cv vcpuPtr, a)) aa) cvH := by
    cases cvH with
    | none => rfl
    | some p => rcases p with ⟨vp, a⟩; simp [holCaseOption, holCaseProd_eq, holEq]
  refine mrel_bind (mrel_return (Ra := Eq) hpair.symm) fun pH pL hp => ?_
  subst hp
  rcases pH with ⟨onCur, active⟩
  simp only [holCaseProd_eq]
  refine mrel_if Iff.rfl (fun _ => ?_) (fun _ => vcpuWriteReg_equiv vcpuPtr reg val)
  refine mrel_if (by
    rw [vcpuRegSavedWhenDisabled_eq]
    simp [holConj_eq_true, holNot_eq_true])
    (fun _ => vcpuWriteReg_equiv vcpuPtr reg val)
    (fun _ => mrel_doMachineOp (writeVCPUHardwareReg_equiv hop reg val))

theorem decodeVcpuReadRegister_equiv (args : List Word) (cap : Arch_Structs_A.arch_cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (VCPU_A.decode_vcpu_read_register args cap)
      (Fl4SpecA64.decodeVcpuReadRegister args (embArchCap cap)) := by
  unfold VCPU_A.decode_vcpu_read_register Fl4SpecA64.decodeVcpuReadRegister
  simp only [holCaseProd_eq]
  cases args with
  | nil => exact mrele_throwError rfl
  | cons reg rest =>
    cases cap with
    | VCPUCap p =>
      simp only [holCaseList, Arch_Structs_A.case_arch_cap, embArchCap, holFunApp]
      have hcmp : holLt (holFromEnum (holMaxBound (α := MachineTypes.vcpureg))) (holUnsigned reg) = true ↔
          VCPUReg.fromEnum .vcpuRegCNTKCTL_EL1 < Fl4SpecA64.unat reg := by
        rw [vcpuReg_maxBound_eq]; simp [holLt_eq_true, HolOrd.ltVal, holUnsigned, Fl4SpecA64.unat]
      refine mrele_if hcmp (fun _ => mrele_throwError rfl) (fun hle => ?_)
      have hle' : Fl4SpecA64.unat reg ≤ VCPUReg.fromEnum .vcpuRegCNTKCTL_EL1 := Nat.le_of_not_lt hle
      exact mrele_returnOk (by
        unfold FunRel embArchInv embVcpuInv
        rw [vcpuReg_toEnum_eq (Fl4SpecA64.unat reg) hle']; rfl)
    | _ => exact mrele_throwError rfl

theorem decodeVcpuWriteRegister_equiv (args : List Word) (cap : Arch_Structs_A.arch_cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (VCPU_A.decode_vcpu_write_register args cap)
      (Fl4SpecA64.decodeVcpuWriteRegister args (embArchCap cap)) := by
  unfold VCPU_A.decode_vcpu_write_register Fl4SpecA64.decodeVcpuWriteRegister
  simp only [holCaseProd_eq]
  cases args with
  | nil => exact mrele_throwError rfl
  | cons reg rest =>
    cases rest with
    | nil => exact mrele_throwError rfl
    | cons val rest' =>
      cases cap with
      | VCPUCap p =>
        simp only [holCaseList, Arch_Structs_A.case_arch_cap, embArchCap, holFunApp]
        have hcmp : holLt (holFromEnum (holMaxBound (α := MachineTypes.vcpureg))) (holUnsigned reg) = true ↔
            VCPUReg.fromEnum .vcpuRegCNTKCTL_EL1 < Fl4SpecA64.unat reg := by
          rw [vcpuReg_maxBound_eq]; simp [holLt_eq_true, HolOrd.ltVal, holUnsigned, Fl4SpecA64.unat]
        refine mrele_if hcmp (fun _ => mrele_throwError rfl) (fun hle => ?_)
        have hle' : Fl4SpecA64.unat reg ≤ VCPUReg.fromEnum .vcpuRegCNTKCTL_EL1 := Nat.le_of_not_lt hle
        exact mrele_returnOk (by
          unfold FunRel embArchInv embVcpuInv
          rw [vcpuReg_toEnum_eq (Fl4SpecA64.unat reg) hle']; rfl)
      | _ => exact mrele_throwError rfl

theorem invokeVcpuReadRegister_equiv (v : ObjRef) (reg : MachineTypes.vcpureg) :
    MRel SR Eq
      (VCPU_A.invoke_vcpu_read_register v reg)
      (Fl4SpecA64.invokeVcpuReadRegister v (embVCPUReg reg)) := by
  unfold VCPU_A.invoke_vcpu_read_register Fl4SpecA64.invokeVcpuReadRegister
  refine mrel_bind (readVcpuRegister_equiv v reg) fun xH xL hx => ?_
  subst hx; exact mrel_return rfl

theorem invokeVcpuWriteRegister_equiv (hop : OpaqueRel RestRel)
    (v : ObjRef) (reg : MachineTypes.vcpureg) (val : Word) :
    MRel SR Eq
      (VCPU_A.invoke_vcpu_write_register v reg val)
      (Fl4SpecA64.invokeVcpuWriteRegister v (embVCPUReg reg) val) :=
  writeVcpuRegister_equiv hop v reg val

theorem decodeVcpuInjectIrq_equiv (hc : ConfigRel) (ptrs : List ObjRef)
    (cap : Arch_Structs_A.arch_cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (VCPU_A.decode_vcpu_inject_irq ptrs cap)
      (Fl4SpecA64.decodeVcpuInjectIrq ptrs (embArchCap cap)) := by
  unfold VCPU_A.decode_vcpu_inject_irq Fl4SpecA64.decodeVcpuInjectIrq
  simp only [holCaseProd_eq]
  cases ptrs with
  | nil => exact mrele_throwError rfl
  | cons mr0 rest =>
    cases cap with
    | VCPUCap p =>
      simp only [holCaseList, Arch_Structs_A.case_arch_cap, embArchCap, holFunApp]
      refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun vidH vidL hvid => ?_; subst hvid
      refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun prioH prioL hprio => ?_; subst hprio
      refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun grpH grpL hgrp => ?_; subst hgrp
      refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun idxH idxL hidx => ?_; subst hidx
      refine mrele_kbindE (rangeCheck_equiv vidH 0 ((1 <<< 10) - 1)) ?_
      refine mrele_kbindE (rangeCheck_equiv prioH 0 31) ?_
      refine mrele_kbindE (rangeCheck_equiv grpH 0 1) ?_
      refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun _ _ hs => by
        simp only [holComp, hs.archState_eq, embArchState])) fun nlrH nlrL hnlr => ?_
      subst hnlr
      refine mrele_kbindE (mrele_whenE (by
        simp [holLe_eq_true, HolOrd.leVal, holOfNat, HolNumeral.ofNatVal, ge_iff_le])
        fun _ => mrele_throwError rfl) ?_
      refine mrele_bindE (mrele_returnOk (Ra := Eq) (makeVirq_eq hc grpH prioH vidH).symm) fun vH vL hv => ?_
      subst hv
      exact mrele_returnOk rfl
    | _ => exact mrele_throwError rfl

theorem invokeVcpuInjectIrq_equiv (hop : OpaqueRel RestRel)
    (vr : ObjRef) (index : Nat) (virq : Virq) :
    MRel SR Eq
      (VCPU_A.invoke_vcpu_inject_irq vr index virq)
      (Fl4SpecA64.invokeVcpuInjectIrq vr index virq) := by
  unfold VCPU_A.invoke_vcpu_inject_irq Fl4SpecA64.invokeVcpuInjectIrq
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by
    simp only [holComp, hs.archState_eq, embArchState]) fun cvH cvL hcv => ?_
  subst hcv
  refine mrel_if (by
    cases cvH with
    | none => simp [holConj_eq_true, holNot_eq_true, holEq_eq_true]
    | some p => simp [holConj_eq_true, holNot_eq_true, holEq_eq_true, holTheOpt, the])
    (fun _ => mrel_doMachineOp (setGicVcpuCtrlLr_equiv hop (BitVec.ofNat 64 index) virq))
    (fun _ => vgicUpdateLr_equiv vr index virq)

theorem decodeVcpuAckVppi_equiv (hc : ConfigRel) (mrs : List ObjRef)
    (cap : Arch_Structs_A.arch_cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (VCPU_A.decode_vcpu_ack_vppi mrs cap)
      (Fl4SpecA64.decodeVcpuAckVppi mrs (embArchCap cap)) := by
  intro sH sL hs
  unfold VCPU_A.decode_vcpu_ack_vppi Fl4SpecA64.decodeVcpuAckVppi
  simp only [holCaseProd_eq]
  cases mrs with
  | nil =>
    cases cap <;> exact mrele_throwError (Re := FunRel embSyscallError) (Ra := FunRel embArchInv) rfl sH sL hs
  | cons mr0 rest =>
    cases cap with
    | VCPUCap vcpuPtr =>
      simp only [holCaseList, Arch_Structs_A.case_arch_cap, embArchCap, holFunApp]
      refine mrelEStep_bindE_mem (archCheckIrq_equiv hc mr0 sH sL hs) fun _ _ _ s1H s1L hs1 hm1 => ?_
      have hle : mr0.toNat ≤ 383 := by
        unfold VCPU_A.arch_check_irq at hm1
        simp only [holFunApp, holWhenE] at hm1
        cases hcond : holDisj (holLt (Platform.maxIRQ : BitVec 64) mr0)
            (holLt mr0 (holUcast (w := 64) Platform.minIRQ)) with
        | true => simp [hcond, holThrowError, holReturn] at hm1
        | false =>
          have hnot : ¬((Platform.maxIRQ : BitVec 64) < mr0) := by
            intro hlt
            have ht : holDisj (holLt (Platform.maxIRQ : BitVec 64) mr0)
                (holLt mr0 (holUcast (w := 64) Platform.minIRQ)) = true := by
              rw [holDisj_eq_true]; exact Or.inl (by simp [holLt_eq_true, HolOrd.ltVal, hlt])
            rw [ht] at hcond; simp at hcond
          have hmax : (Platform.maxIRQ : BitVec 64).toNat = 383 := by decide
          have hbv : mr0 ≤ (Platform.maxIRQ : BitVec 64) := BitVec.not_lt.mp hnot
          have hnat : mr0.toNat ≤ (Platform.maxIRQ : BitVec 64).toNat := BitVec.le_def.mp hbv
          omega
      have hirq_eq : Fl4SpecA64.ucast Fl4SpecA64.irqLen mr0 = embIrq (holUcast (w := 9) mr0) := by
        apply BitVec.eq_of_toNat_eq
        have hlt512 : mr0.toNat < 2 ^ 9 := by omega
        have hlt8192 : mr0.toNat < 2 ^ 13 := by omega
        have hL : (Fl4SpecA64.ucast Fl4SpecA64.irqLen mr0).toNat = mr0.toNat :=
          (BitVec.toNat_setWidth 13 mr0).trans (Nat.mod_eq_of_lt hlt8192)
        have h9 : (holUcast (w := 9) mr0).toNat = mr0.toNat :=
          (BitVec.toNat_setWidth 9 mr0).trans (Nat.mod_eq_of_lt hlt512)
        have hR : (embIrq (holUcast (w := 9) mr0)).toNat = mr0.toNat := by
          refine (BitVec.toNat_setWidth 13 (holUcast (w := 9) mr0)).trans ?_
          rw [h9]; exact Nat.mod_eq_of_lt hlt8192
        rw [hL, hR]
      rw [hirq_eq, irqVppiEventIndex_eq]
      cases hvi : VCPUAcc_A.irq_vppi_event_index (holUcast (w := 9) mr0) with
      | none =>
        simp only [holCaseOption, Option.map]
        exact mrele_throwError (Re := FunRel embSyscallError) (Ra := FunRel embArchInv) rfl s1H s1L hs1
      | some vppi =>
        simp only [holCaseOption, Option.map]
        exact mrele_returnOk (Re := FunRel embSyscallError) (Ra := FunRel embArchInv) rfl s1H s1L hs1
    | _ => exact mrele_throwError (Re := FunRel embSyscallError) (Ra := FunRel embArchInv) rfl sH sL hs

theorem invokeVcpuAckVppi_equiv (vcpuPtr : ObjRef) (vppi : MachineTypes.vppievent_irq) :
    MRel SR Eq
      (VCPU_A.invoke_vcpu_ack_vppi vcpuPtr vppi)
      (Fl4SpecA64.invokeVcpuAckVppi vcpuPtr (embVPPIEventIRQ vppi)) := by
  unfold VCPU_A.invoke_vcpu_ack_vppi Fl4SpecA64.invokeVcpuAckVppi
  refine vcpuUpdate_equiv (fun v => ?_) vcpuPtr
  simp only [embVcpu, Arch_Structs_A.vcpu.vcpu_vppi_masked_update]
  congr 1; funext i
  generalize hi : unembVPPIEventIRQ i = i'
  have hie : i = embVPPIEventIRQ i' := by rw [← hi, embVPPIEventIRQ_unemb]
  rw [hie]
  simp only [holFunUpd, Function.update]
  by_cases h : i' = vppi <;> simp [h]

theorem performVcpuInvocation_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (iv : ArchInvocation_A.vcpu_invocation) :
    MRel SR Eq
      (VCPU_A.perform_vcpu_invocation iv)
      (Fl4SpecA64.performVcpuInvocation (embVcpuInv iv)) := by
  cases iv with
  | VCPUSetTCB vcpu tcb =>
    exact mrel_kbind (associateVcpuTcb_equiv hc hop vcpu tcb) (mrel_return rfl)
  | VCPUInjectIRQ vcpu idx vir =>
    exact mrel_kbind (invokeVcpuInjectIrq_equiv hop vcpu idx vir) (mrel_return rfl)
  | VCPUReadRegister vcpu reg =>
    exact invokeVcpuReadRegister_equiv vcpu reg
  | VCPUWriteRegister vcpu reg val =>
    exact mrel_kbind (invokeVcpuWriteRegister_equiv hop vcpu reg val) (mrel_return rfl)
  | VCPUAckVPPI vcpu vppi =>
    exact mrel_kbind (invokeVcpuAckVppi_equiv vcpu vppi) (mrel_return rfl)

theorem decodeVcpuInvocation_equiv (hc : ConfigRel) (label : Word) (args : List Word)
    (cap : Arch_Structs_A.arch_cap) (extras : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (VCPU_A.decode_vcpu_invocation label args cap extras)
      (Fl4SpecA64.decodeVcpuInvocation label args (embArchCap cap)
        (extras.map fun p => (embCap p.1, p.2))) := by
  cases cap with
  | VCPUCap p =>
    unfold VCPU_A.decode_vcpu_invocation Fl4SpecA64.decodeVcpuInvocation
    simp only [Arch_Structs_A.case_arch_cap, embArchCap, invocationType_eq]
    cases InvocationLabels_A.invocation_type label with
    | GenInvocationLabel g => exact mrele_throwError rfl
    | ArchInvocationLabel a =>
      cases a with
      | ARMVCPUSetTCB => exact decodeVcpuSetTcb_equiv (.VCPUCap p) extras
      | ARMVCPUInjectIRQ => exact decodeVcpuInjectIrq_equiv hc args (.VCPUCap p)
      | ARMVCPUReadReg => exact decodeVcpuReadRegister_equiv args (.VCPUCap p)
      | ARMVCPUWriteReg => exact decodeVcpuWriteRegister_equiv args (.VCPUCap p)
      | ARMVCPUAckVPPI => exact decodeVcpuAckVppi_equiv hc args (.VCPUCap p)
      | _ => exact mrele_throwError rfl
  | _ => exact mrele_throwError rfl

/-! ### `Arch_A` switch hooks, ASID, Flush, SGI, SMC -/

theorem archActivateIdleThread_equiv (t : ObjRef) :
    MRel SR Eq
      (Arch_A.arch_activate_idle_thread t) (Fl4SpecA64.archActivateIdleThread t) :=
  mrel_return rfl

theorem archPrepareNextDomain_equiv (hop : OpaqueRel RestRel) :
    MRel SR Eq
      (Arch_A.arch_prepare_next_domain (tv_z := ZH)) (Fl4SpecA64.archPrepareNextDomain (Z := ZL)) :=
  mrel_kbind (vcpuFlush_equiv hop) (switchLocalFpuOwner_equiv hop none)

theorem archSwitchToIdleThread_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel) :
    MRel SR Eq
      (Arch_A.arch_switch_to_idle_thread (tv_z := ZH))
      (Fl4SpecA64.archSwitchToIdleThread (Z := ZL)) :=
  mrel_kbind (vcpuSwitch_equiv hc hop none) (setGlobalUserVspace_equiv hop hc)

theorem archSwitchToThread_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel) (t : ObjRef) :
    MRel SR Eq
      (Arch_A.arch_switch_to_thread t) (Fl4SpecA64.archSwitchToThread t) := by
  unfold Arch_A.arch_switch_to_thread Fl4SpecA64.archSwitchToThread
  refine mrel_bind (mrel_getsThe (getTcb_equiv t)) fun tcbH tcbL htcb => ?_
  subst htcb
  refine mrel_kbind (vcpuSwitch_equiv hc hop tcbH.tcb_arch.tcb_vcpu) ?_
  refine mrel_kbind (setVmRoot_equiv hop hc t) ?_
  exact lazyFpuRestore_equiv hop t

theorem storeAsidPoolEntry_equiv (poolPtr : ObjRef) (asid : Asid)
    (entry : Option Arch_Structs_A.asid_pool_entry) :
    MRel SR Eq
      (Arch_A.store_asid_pool_entry poolPtr asid entry)
      (Fl4SpecA64.storeAsidPoolEntry poolPtr asid (entry.map embAsidPoolEntry)) := by
  unfold Arch_A.store_asid_pool_entry Fl4SpecA64.storeAsidPoolEntry
  refine mrel_bind (getAsidPool_equiv poolPtr) fun pH pL hp => ?_
  subst hp
  have hupd : Function.update (embAsidPool pH) (Fl4SpecA64.asidLowBitsOf asid) (entry.map embAsidPoolEntry) =
      embAsidPool (holFunUpd pH (ArchVSpaceAcc_A.asid_low_bits_of asid) entry) := by
    funext k; rw [asidLowBitsOf_eq]
    by_cases hk : k = ArchVSpaceAcc_A.asid_low_bits_of asid <;>
      simp [hk, embAsidPool, holFunUpd, Function.update]
  refine mrel_bind (mrel_return (Ra := FunRel embAsidPool) hupd) fun p'H p'L hp' => ?_
  subst hp'
  exact setAsidPool_equiv poolPtr p'H

theorem performFlush_equiv (hop : OpaqueRel RestRel)
    (ty : Arch_Structs_B.flush_type) (vstart vend pstart space : Word) (asid : Asid) :
    MRel SR Eq
      (Arch_A.perform_flush ty vstart vend pstart space asid)
      (Fl4SpecA64.performFlush (embFlushType ty) vstart vend pstart space asid) := by
  unfold Arch_A.perform_flush Fl4SpecA64.performFlush
  refine mrel_bind (mrel_return (Ra := Eq) (ptrFromPAddr_eq pstart).symm) fun stH stL hst => ?_
  subst hst
  refine mrel_bind (mrel_return (Ra := Eq) rfl) fun endH endL hend => ?_
  subst hend
  exact mrel_when (by simp [holLt_eq_true, HolOrd.ltVal]) fun _ =>
    mrel_doMachineOp (doFlush_equiv hop ty stH endH pstart)

theorem performPgInvGetAddr_equiv (ptr : ObjRef) :
    MRel SR Eq
      (Arch_A.perform_pg_inv_get_addr ptr) (Fl4SpecA64.performPgInvGetAddr ptr) :=
  mrel_return (by rw [addrFromPPtr_eq])

theorem performVspaceInvocation_equiv (hop : OpaqueRel RestRel)
    (iv : ArchInvocation_A.vspace_invocation) :
    MRel SR Eq
      (Arch_A.perform_vspace_invocation iv)
      (Fl4SpecA64.performVspaceInvocation (embVSpaceInv iv)) := by
  cases iv with
  | VSpaceNothing => exact mrel_return rfl
  | VSpaceFlush ty s e p sp asid => exact performFlush_equiv hop ty s e p sp asid

theorem performSgiInvocation_equiv (hop : OpaqueRel RestRel)
    (iv : ArchInvocation_A.sgi_signal_invocation) :
    MRel SR Eq
      (Arch_A.perform_sgi_invocation iv)
      (Fl4SpecA64.performSgiInvocation (embSgiSignalInv iv)) := by
  cases iv with
  | SGISignalGenerate irq target =>
    unfold Arch_A.perform_sgi_invocation Fl4SpecA64.performSgiInvocation
    simp only [ArchInvocation_A.case_sgi_signal_invocation, embSgiSignalInv, holFunApp]
    have h1 : Fl4SpecA64.ucast 64 irq = holUcast (w := 64) irq := rfl
    have h2 : Fl4SpecA64.ucast 64 (embSgiTarget target) = holUcast (w := 64) target := by
      apply BitVec.eq_of_toNat_eq
      simp only [Fl4SpecA64.ucast, embSgiTarget, holUcast, BitVec.toNat_setWidth]
      have ht : target.toNat < 2 ^ 3 := target.isLt
      have h32 : target.toNat < 2 ^ 32 := by omega
      have h64 : target.toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64]
    have hsend := sendSGI_equiv hop (holUcast (w := 64) irq) (holUcast (w := 64) target)
    rw [← h1, ← h2] at hsend
    exact mrel_doMachineOp hsend

theorem performSmcInvocation_equiv (hop : OpaqueRel RestRel)
    (iv : ArchInvocation_A.smc_invocation) :
    MRel SR Eq
      (Arch_A.perform_smc_invocation iv)
      (Fl4SpecA64.performSmcInvocation (embSmcInv iv)) := by
  cases iv with
  | SMCCall args =>
    unfold Arch_A.perform_smc_invocation Fl4SpecA64.performSmcInvocation
    simp only [ArchInvocation_A.case_smc_invocation, embSmcInv, holFunApp]
    refine mrel_bind (mrel_doMachineOp (doSMC_mop_equiv hop args)) fun rH rL hr => ?_
    subst hr
    rcases rH with ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
    exact mrel_return rfl

/-! ### `performPgInvMap`, `performPgInvUnmap` (**FIXED 6/7**), `performPtInvMap`, `performPtInvUnmap` (**FIXED 7/7**) -/

theorem performPgInvMap_equiv_nonExt (hop : OpaqueRel RestRel)
    (cap : Arch_Structs_A.arch_cap) (ctSlot : CslotPtr) (pte : Arch_Structs_A.pte)
    (slot : ObjRef) (level : Fin 5) (hct : NonExtTcbSlot ctSlot.2)
    (hF : cap.is_FrameCap = true) :
    MRel SR Eq
      (Arch_A.perform_pg_inv_map cap ctSlot pte slot level)
      (Fl4SpecA64.performPgInvMap (embArchCap cap) ctSlot (embPTE pte) slot level) := by
  unfold Arch_A.perform_pg_inv_map Fl4SpecA64.performPgInvMap
  rw [levelType_eq level]
  refine mrel_bind (getPte_equiv (Arch_Structs_A.level_type level) slot) fun pteH pteL hpte => ?_
  subst hpte
  refine mrel_kbind (setCap_equiv_nonExt (.ArchObjectCap cap) ctSlot hct) ?_
  refine mrel_kbind (storePte_equiv (Arch_Structs_A.level_type level) slot pte) ?_
  refine mrel_kbind (by rw [addrFromPPtr_eq]; exact mrel_doMachineOp (cleanByVA_PoU_equiv hop slot _)) ?_
  refine mrel_when (by cases pteH <;> simp [holNot_eq_true, holEq_eq_true, embPTE]) fun _ => ?_
  refine mrel_bind (mrel_assertOpt (Ra := Eq) (by
    cases cap with
    | FrameCap _ _ _ _ md => cases md <;> simp [OptRel, embArchCap, ArchCap.acapMapData, Arch_Structs_A.arch_cap.acap_map_data, Arch_Structs_A.case_arch_cap]
    | _ => simp [Arch_Structs_A.arch_cap.is_FrameCap, holEx, holEq] at hF)) fun mH mL hm => ?_
  subst hm
  rcases mH with ⟨asid, vaddr⟩
  exact invalidateTlbByAsidVa_equiv hop asid vaddr

/-- Helper: `update_map_data` commutes with `embArchCap` on `FrameCap` and `PageTableCap`. -/
theorem updateMapData_eq {c : Arch_Structs_A.arch_cap}
    (h : c.is_FrameCap = true ∨ c.is_PageTableCap = true) (m : Option (Asid × VSpaceRef)) :
    Fl4SpecA64.updateMapData (embArchCap c) m =
      embArchCap (Arch_Structs_A.update_map_data c m) := by
  cases c with
  | FrameCap _ _ _ _ _ => rfl
  | PageTableCap _ _ _ => rfl
  | _ => simp [Arch_Structs_A.arch_cap.is_FrameCap, Arch_Structs_A.arch_cap.is_PageTableCap, holEx, holEq] at h

/-- Helper: `the_arch_cap` commutes with `embArchCap` on any `ArchObjectCap`. -/
theorem theArchCap_eq_of_isArch {c : Structures_A.cap} (h : c.is_ArchObjectCap = true) :
    (embCap c).theArchCap = embArchCap c.the_arch_cap := by
  cases c with
  | ArchObjectCap ac => rfl
  | _ => simp [Structures_A.cap.is_ArchObjectCap, holEx, holEq] at h

/-- Associativity of `holBind` (functional form, flattens arbitrarily deep left-nested binds). -/
private theorem holBind_assoc {σ α β γ : Type}
    (m : HolNonDet σ α) (f : α → HolNonDet σ β) (g : β → HolNonDet σ γ) :
    holBind (holBind m f) g = holBind m (fun a => holBind (f a) g) := by
  funext s
  apply Prod.ext
  · ext ⟨c, s''⟩
    simp only [holBind, Prod.exists]
    constructor
    · rintro ⟨b, s', ⟨a, s1, h1, h2⟩, h3⟩; exact ⟨a, s1, h1, b, s', h2, h3⟩
    · rintro ⟨a, s1, h1, b, s', h2, h3⟩; exact ⟨b, s', ⟨a, s1, h1, h2⟩, h3⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [holBind, decide_eq_true_eq, Prod.exists]
    constructor
    · rintro ((h | ⟨a, s1, h1, h2⟩) | ⟨b, s', ⟨a, s1, h1, h2⟩, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, s1, h1, Or.inl h2⟩
      · exact Or.inr ⟨a, s1, h1, Or.inr ⟨b, s', h2, h3⟩⟩
    · rintro (h | ⟨a, s1, h1, (h2 | ⟨b, s', h2, h3⟩)⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨a, s1, h1, h2⟩)
      · exact Or.inr ⟨b, s', ⟨a, s1, h1, h2⟩, h3⟩

/-- Left unit of `holBind` on `holReturn`. -/
private theorem holBind_holReturn {σ α β : Type} (a : α) (f : α → HolNonDet σ β) (s : σ) :
    holBind (holReturn a) f s = f a s := by
  apply Prod.ext
  · ext x; simp [holBind, holReturn]
  · simp [holBind, holReturn]

/-- Left unit of `NonDet.bind` on `Pure.pure`. -/
private theorem nonDet_bind_pure {σ α β : Type} (a : α) (f : α → NonDet σ β) (s : σ) :
    (Pure.pure a >>= f) s = f a s := by
  apply Prod.ext
  · ext x; simp [Bind.bind, NonDet.bind, Pure.pure, NonDet.pure]
  · simp [Bind.bind, NonDet.bind, Pure.pure, NonDet.pure]

/-- Monadic prefix of `perform_pt_inv_unmap` before reading `ctSlot` when `md = some (asid, vaddr)`. -/
def ptUnmapPrefix (p : ObjRef) (ptT : MachineTypes.pt_type) (asid : BitVec 16) (vaddr : VSpaceRef) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (ArchVSpace_A.unmap_page_table asid vaddr p) (holKBind
    (holBind (holMapMx (fun slot => ArchVSpaceAcc_A.store_pte ptT slot .InvalidPTE)
      (holUptoEnumStep p
        (HolAdd.addVal p (holWordShiftl (HolOne.oneVal (α := BitVec 64)) Arch_Structs_A.pte_bits))
        (HolAdd.addVal p (holWordMask (w := 64) (Arch_Structs_A.pt_bits ptT))))) (holKBind
      (Structures_A.do_machine_op (MachineOps.cleanCacheRange_PoU p
        (HolAdd.addVal p (holWordMask (w := 64) (Arch_Structs_A.pt_bits ptT)))
        (Platform.addrFromPPtr p))))))

/-- Run-guarded `ArchObjectCap` slot check for `perform_pg_inv_unmap` (unmodified `get_cap`). -/
def PgUnmapSlotSafeDirect (cap : Arch_Structs_A.arch_cap) (ctSlot : CslotPtr)
    (sH : Structures_A.state ZH) : Prop :=
  match cap with
  | .FrameCap p _ fsz _ md =>
    match md with
    | none =>
      ∀ c s2, (c, s2) ∈ (CSpaceAcc_A.get_cap ctSlot sH).1 →
        c.is_ArchObjectCap = true ∧
        (c.the_arch_cap.is_FrameCap = true ∨ c.the_arch_cap.is_PageTableCap = true)
    | some (asid, vaddr) =>
      ∀ s1, ((), s1) ∈ (ArchVSpace_A.unmap_page fsz asid vaddr p sH).1 →
        ∀ c s2, (c, s2) ∈ (CSpaceAcc_A.get_cap ctSlot s1).1 →
          c.is_ArchObjectCap = true ∧
          (c.the_arch_cap.is_FrameCap = true ∨ c.the_arch_cap.is_PageTableCap = true)
  | _ => True

/-- Run-guarded `ArchObjectCap` slot check for `perform_pt_inv_unmap` (unmodified `get_cap`). -/
def PtUnmapSlotSafeDirect (cap : Arch_Structs_A.arch_cap) (ctSlot : CslotPtr)
    (sH : Structures_A.state ZH) : Prop :=
  match cap with
  | .PageTableCap p ptT md =>
    match md with
    | none =>
      ∀ c s2, (c, s2) ∈ (CSpaceAcc_A.get_cap ctSlot sH).1 →
        c.is_ArchObjectCap = true ∧
        (c.the_arch_cap.is_FrameCap = true ∨ c.the_arch_cap.is_PageTableCap = true)
    | some (asid, vaddr) =>
      ∀ s1, ((), s1) ∈ (ptUnmapPrefix p ptT asid vaddr sH).1 →
        ∀ c s2, (c, s2) ∈ (CSpaceAcc_A.get_cap ctSlot s1).1 →
          c.is_ArchObjectCap = true ∧
          (c.the_arch_cap.is_FrameCap = true ∨ c.the_arch_cap.is_PageTableCap = true)
  | _ => True

/-- **FIXED FUNCTION 6/7 (direct equivalence against unmodified `Spec.Arch_A.perform_pg_inv_unmap`
on `CommaBot/FL4@772da453c`)**:
Previously failed blind validation on `main@82371d59` due to `| _ => return ()` short-circuiting
the `do`-block and skipping `getCap ctSlot` + `setCap` when `cap.acapMapData = none`.
Now fixed to `| _ => pure ()` in `772da453c`, and directly bisimilar to unmodified
`Arch_A.perform_pg_inv_unmap`! -/
theorem performPgInvUnmap_equiv_direct (hop : OpaqueRel RestRel)
    (cap : Arch_Structs_A.arch_cap) (ctSlot : CslotPtr)
    (hct : NonExtTcbSlot ctSlot.2)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (harch : PgUnmapSlotSafeDirect cap ctSlot sH) :
    MRelStep SR Eq
      (Arch_A.perform_pg_inv_unmap cap ctSlot sH)
      (Fl4SpecA64.performPgInvUnmap (embArchCap cap) ctSlot sL) := by
  unfold Arch_A.perform_pg_inv_unmap Fl4SpecA64.performPgInvUnmap
  have hisF : cap.is_FrameCap = true ↔ (embArchCap cap).isFrameCap = true := by
    cases cap <;> simp [Arch_Structs_A.arch_cap.is_FrameCap, ArchCap.isFrameCap, embArchCap, holEx, holEq]
  refine mrelStep_bind_mem (mrel_assert hisF sH sL hs) fun _ _ _ s1H s1L hs1 hm1 => ?_
  have hF : cap.is_FrameCap = true ∧ s1H = sH := by
    simp only [holFunApp, holAssert, Set.mem_ofPred_eq, Prod.mk.injEq] at hm1
    exact ⟨hm1.1, hm1.2.2⟩
  rcases hF with ⟨hF, rfl⟩
  cases cap with
  | FrameCap p rs fsz dev md =>
    simp only [Arch_Structs_A.arch_cap.acap_map_data, Arch_Structs_A.case_arch_cap,
      ArchCap.acapMapData, embArchCap, holFunApp]
    have hcont : ∀ s2H s2L, SR s2H s2L →
        (∀ c s3, (c, s3) ∈ (CSpaceAcc_A.get_cap ctSlot s2H).1 →
          c.is_ArchObjectCap = true ∧
          (c.the_arch_cap.is_FrameCap = true ∨ c.the_arch_cap.is_PageTableCap = true)) →
        MRelStep SR Eq
          (holBind (CSpaceAcc_A.get_cap ctSlot) (fun old_cap =>
            CSpaceAcc_A.set_cap (.ArchObjectCap (Arch_Structs_A.update_map_data old_cap.the_arch_cap none)) ctSlot) s2H)
          ((do
            let oldCap ← Fl4SpecA64.getCap ctSlot
            Fl4SpecA64.setCap (.archObjectCap (Fl4SpecA64.updateMapData oldCap.theArchCap none)) ctSlot) s2L) := by
      intro s2H s2L hs2 hslot
      refine mrelStep_bind_mem (getCap_equiv_nonExt ctSlot hct s2H s2L hs2) fun ocH ocL hoc s3H s3L hs3 hm3 => ?_
      subst hoc
      have ⟨ha, hfp⟩ := hslot ocH s3H hm3
      rw [theArchCap_eq_of_isArch ha, updateMapData_eq hfp]
      exact setCap_equiv_nonExt (.ArchObjectCap (Arch_Structs_A.update_map_data ocH.the_arch_cap none))
        ctSlot hct s3H s3L hs3
    cases md with
    | none =>
      simp only [holCaseOption, holBind_holReturn, holKBind]
      exact hcont s1H s1L hs1 harch
    | some av =>
      rcases av with ⟨asid, vaddr⟩
      simp only [holCaseOption, holCaseProd_eq]
      refine mrelStep_bind_mem (unmapPage_equiv hop fsz asid vaddr p s1H s1L hs1)
        fun uH _ _ s2H s2L hs2 hm2 => ?_
      cases uH
      simp only [holKBind]
      exact hcont s2H s2L hs2 (harch s2H hm2)
  | _ => simp [Arch_Structs_A.arch_cap.is_FrameCap, holEx, holEq] at hF

theorem performPtInvMap_equiv_nonExt (hop : OpaqueRel RestRel)
    (cap : Arch_Structs_A.arch_cap) (ctSlot : CslotPtr) (pte : Arch_Structs_A.pte)
    (slot : ObjRef) (level : Fin 5) (hct : NonExtTcbSlot ctSlot.2) :
    MRel SR Eq
      (Arch_A.perform_pt_inv_map cap ctSlot pte slot level)
      (Fl4SpecA64.performPtInvMap (embArchCap cap) ctSlot (embPTE pte) slot level) := by
  unfold Arch_A.perform_pt_inv_map Fl4SpecA64.performPtInvMap
  rw [levelType_eq level]
  refine mrel_kbind (setCap_equiv_nonExt (.ArchObjectCap cap) ctSlot hct) ?_
  refine mrel_kbind (storePte_equiv (Arch_Structs_A.level_type level) slot pte) ?_
  rw [addrFromPPtr_eq]
  exact mrel_doMachineOp (cleanByVA_PoU_equiv hop slot _)

/-- **FIXED FUNCTION 7/7 (direct equivalence against unmodified `Spec.Arch_A.perform_pt_inv_unmap`
on `CommaBot/FL4@772da453c`)**:
Previously failed blind validation on `main@82371d59` due to `| _ => return ()` short-circuiting
the `do`-block and skipping `getCap ctSlot` + `setCap` when `cap.acapMapData = none`.
Now fixed to `| _ => pure ()` in `772da453c`, and directly bisimilar to unmodified
`Arch_A.perform_pt_inv_unmap`! -/
theorem performPtInvUnmap_equiv_direct (hop : OpaqueRel RestRel)
    (cap : Arch_Structs_A.arch_cap) (ctSlot : CslotPtr)
    (hct : NonExtTcbSlot ctSlot.2)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (harch : PtUnmapSlotSafeDirect cap ctSlot sH) :
    MRelStep SR Eq
      (Arch_A.perform_pt_inv_unmap cap ctSlot sH)
      (Fl4SpecA64.performPtInvUnmap (embArchCap cap) ctSlot sL) := by
  unfold Arch_A.perform_pt_inv_unmap Fl4SpecA64.performPtInvUnmap
  have hisPT : cap.is_PageTableCap = true ↔ (embArchCap cap).isPageTableCap = true := by
    cases cap <;> simp [Arch_Structs_A.arch_cap.is_PageTableCap, ArchCap.isPageTableCap, embArchCap, holEx, holEq]
  refine mrelStep_bind_mem (mrel_assert hisPT sH sL hs) fun _ _ _ s1H s1L hs1 hm1 => ?_
  have hPT : cap.is_PageTableCap = true ∧ s1H = sH := by
    simp only [holFunApp, holAssert, Set.mem_ofPred_eq, Prod.mk.injEq] at hm1
    exact ⟨hm1.1, hm1.2.2⟩
  rcases hPT with ⟨hPT, rfl⟩
  cases cap with
  | PageTableCap p ptT md =>
    simp only [Arch_Structs_A.arch_cap.acap_map_data, Arch_Structs_A.arch_cap.acap_obj,
      Arch_Structs_A.arch_cap.acap_pt_type, Arch_Structs_A.case_arch_cap,
      ArchCap.acapMapData, ArchCap.acapObj, ArchCap.acapPtType, embArchCap]
    have hcont : ∀ s2H s2L, SR s2H s2L →
        (∀ c s3, (c, s3) ∈ (CSpaceAcc_A.get_cap ctSlot s2H).1 →
          c.is_ArchObjectCap = true ∧
          (c.the_arch_cap.is_FrameCap = true ∨ c.the_arch_cap.is_PageTableCap = true)) →
        MRelStep SR Eq
          (holBind (holFunApp (holLiftM Structures_A.cap.the_arch_cap) (CSpaceAcc_A.get_cap ctSlot)) (fun old_cap =>
            CSpaceAcc_A.set_cap (.ArchObjectCap (Arch_Structs_A.update_map_data old_cap none)) ctSlot) s2H)
          ((do
            let oldCap ← NonDet.liftM Cap.theArchCap (Fl4SpecA64.getCap ctSlot)
            Fl4SpecA64.setCap (.archObjectCap (Fl4SpecA64.updateMapData oldCap none)) ctSlot) s2L) := by
      intro s2H s2L hs2 hslot
      unfold holFunApp holLiftM NonDet.liftM
      refine mrelStep_bind (mrelStep_bind_mem (getCap_equiv_nonExt ctSlot hct s2H s2L hs2)
          fun ocH ocL hoc s3H s3L hs3 hm3 => by
            subst hoc
            have ⟨ha, hfp⟩ := hslot ocH s3H hm3
            exact mrel_return (Ra := fun aH aL => aL = embArchCap aH ∧ (aH.is_FrameCap = true ∨ aH.is_PageTableCap = true))
              ⟨theArchCap_eq_of_isArch ha, hfp⟩ s3H s3L hs3)
        fun acH acL hac s4H s4L hs4 => ?_
      obtain ⟨hac_eq, hfp⟩ := hac
      subst hac_eq
      rw [updateMapData_eq hfp]
      exact setCap_equiv_nonExt (.ArchObjectCap (Arch_Structs_A.update_map_data acH none))
        ctSlot hct s4H s4L hs4
    cases md with
    | none =>
      simp only [holCaseOption, holBind_holReturn, holKBind]
      exact hcont s1H s1L hs1 harch
    | some av =>
      rcases av with ⟨asid, vaddr⟩
      simp only [holCaseOption, holCaseProd_eq, holFunApp, holBind_assoc, holKBind]
      refine mrelStep_bind_mem (mrel_return (Ra := Eq) rfl s1H s1L hs1)
        fun p'H p'L hp' s2H s2L hs2 hm2 => ?_
      subst hp'
      have ⟨hpEq, hs2Eq⟩ : p'H = p ∧ s2H = s1H := by
        simpa [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] using hm2
      subst hpEq; subst hs2Eq
      refine mrelStep_bind_mem (unmapPageTable_equiv hop asid vaddr p'H s2H s2L hs2)
        fun u3 _ _ s3H s3L hs3 hm3 => ?_
      cases u3
      have hsl : Fl4SpecA64.uptoEnumStep p'H (p'H + ((1 : Word) <<< Fl4SpecA64.pteBits))
          (p'H + Fl4SpecA64.mask (Fl4SpecA64.ptBits (embPtType ptT))) =
          holUptoEnumStep p'H
            (HolAdd.addVal p'H (holWordShiftl (HolOne.oneVal (α := BitVec 64)) Arch_Structs_A.pte_bits))
            (HolAdd.addVal p'H (holWordMask (w := 64) (Arch_Structs_A.pt_bits ptT))) := by
        rw [holUptoEnumStep_eq, pteBits_eq, ptBits_eq, mask_eq]; rfl
      refine mrelStep_bind_mem (mrel_return hsl.symm s3H s3L hs3)
        fun slH slL hsl' s4H s4L hs4 hm4 => ?_
      subst hsl'
      have hslRel : ListRel Eq slH slH := by
        clear hm4
        induction slH with
        | nil => exact ListRel.nil
        | cons _ _ ih => exact ListRel.cons rfl ih
      have ⟨hslEq, hs4Eq⟩ : slH = holUptoEnumStep p'H
            (HolAdd.addVal p'H (holWordShiftl (HolOne.oneVal (α := BitVec 64)) Arch_Structs_A.pte_bits))
            (HolAdd.addVal p'H (holWordMask (w := 64) (Arch_Structs_A.pt_bits ptT))) ∧ s4H = s3H := by
        simpa [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] using hm4
      subst s4H
      refine mrelStep_bind_mem (mrel_mapMx (fun aH aL ha => by
        subst ha; exact storePte_equiv ptT aH .InvalidPTE) hslRel s3H s4L hs4)
        fun u5 _ _ s5H s5L hs5 hm5 => ?_
      cases u5
      subst hslEq
      have hclean : MRelStep SR Eq
          (Structures_A.do_machine_op (MachineOps.cleanCacheRange_PoU p'H
            (HolAdd.addVal p'H (holWordMask (w := 64) (Arch_Structs_A.pt_bits ptT)))
            (Platform.addrFromPPtr p'H)) s5H)
          (Fl4SpecA64.doMachineOp (Fl4SpecA64.cleanCacheRange_PoU p'H
            (p'H + Fl4SpecA64.mask (Fl4SpecA64.ptBits (embPtType ptT)))
            (Fl4SpecA64.addrFromPPtr p'H)) s5L) := by
        rw [ptBits_eq, mask_eq, addrFromPPtr_eq]
        exact mrel_doMachineOp (cleanCacheRange_PoU_equiv hop p'H _ _) s5H s5L hs5
      refine mrelStep_bind_mem hclean fun u6 _ _ s6H s6L hs6 hm6 => ?_
      cases u6
      have hpre : ((), s6H) ∈ (ptUnmapPrefix p'H ptT asid vaddr s2H).1 := by
        unfold ptUnmapPrefix
        simp only [holBind, holKBind, Set.mem_ofPred_eq]
        exact ⟨((), s3H), hm3, ((), s5H), hm5, hm6⟩
      exact hcont s6H s6L hs6 (harch s6H hpre)
  | _ => simp [Arch_Structs_A.arch_cap.is_PageTableCap, holEx, holEq] at hPT

/-! ### Patched `Arch_A` performers (composing `get_cap_p`, `set_cap_p`, `cap_insert_p`, `Patched.retype_region`) -/

def perform_pg_inv_map_p (cap : Arch_Structs_A.arch_cap) (ct_slot : CslotPtr)
    (pte : Arch_Structs_A.pte) (slot : ObjRef) (level : Fin 5) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holGetsMap (holSwp (fun s pt_t p =>
      ArchVSpaceAcc_A.level_pte_of pt_t p (holOptMap (holOptMap s.kheap Structures_A.aobj_of) Arch_Structs_A.pt_of))
    (Arch_Structs_A.level_type level)) slot) fun old_pte =>
    holBind (set_cap_p (.ArchObjectCap cap) ct_slot) (holKBind
      (holBind (ArchVSpaceAcc_A.store_pte (Arch_Structs_A.level_type level) slot pte) (holKBind
        (holBind (Structures_A.do_machine_op (MachineOps.cleanByVA_PoU slot (Platform.addrFromPPtr slot))) (holKBind
          (holWhen (holNot (holEq old_pte .InvalidPTE))
            (holBind (holAssertOpt cap.acap_map_data) fun (asid, vaddr) =>
              ArchVSpace_A.invalidate_tlb_by_asid_va asid vaddr)))))))

def perform_pg_inv_unmap_p (cap : Arch_Structs_A.arch_cap) (ct_slot : CslotPtr) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holAssert cap.is_FrameCap) (holKBind
    (holBind (holCaseOption (holReturn ())
        (fun a => holCaseProd (fun asid vaddr =>
          ArchVSpace_A.unmap_page cap.acap_fsize asid vaddr cap.acap_obj) a)
        cap.acap_map_data) (holKBind
      (holBind (get_cap_p ct_slot) fun old_cap =>
        set_cap_p (.ArchObjectCap (Arch_Structs_A.update_map_data old_cap.the_arch_cap none)) ct_slot))))

def perform_page_invocation_p : ArchInvocation_A.page_invocation → HolNonDet (Structures_A.state ZH) (List Word)
  | .PageMap cap ct_slot (pte, slot, level) =>
    holBind (perform_pg_inv_map_p cap ct_slot pte slot level) (holKBind (holReturn []))
  | .PageUnmap cap ct_slot =>
    holBind (perform_pg_inv_unmap_p cap ct_slot) (holKBind (holReturn []))
  | .PageGetAddr ptr => Arch_A.perform_pg_inv_get_addr ptr
  | .PageFlush ty s e p sp asid =>
    holBind (Arch_A.perform_flush ty s e p sp asid) (holKBind (holReturn []))

def perform_pt_inv_map_p (cap : Arch_Structs_A.arch_cap) (ct_slot : CslotPtr)
    (pte : Arch_Structs_A.pte) (slot : ObjRef) (level : Fin 5) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (set_cap_p (.ArchObjectCap cap) ct_slot) (holKBind
    (holBind (ArchVSpaceAcc_A.store_pte (Arch_Structs_A.level_type level) slot pte) (holKBind
      (Structures_A.do_machine_op (MachineOps.cleanByVA_PoU slot (Platform.addrFromPPtr slot))))))

def perform_pt_inv_unmap_p (cap : Arch_Structs_A.arch_cap) (ct_slot : CslotPtr) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holAssert cap.is_PageTableCap) (holKBind
    (holBind (holCaseOption (holReturn ())
        (holCaseProd fun asid vaddr =>
          holBind (holReturn cap.acap_obj) fun p =>
            holBind (ArchVSpace_A.unmap_page_table asid vaddr p) (holKBind
              (holBind (holReturn (holUptoEnumStep p
                  (HolAdd.addVal p (holWordShiftl (HolOne.oneVal (α := BitVec 64)) Arch_Structs_A.pte_bits))
                  (HolAdd.addVal p (holWordMask (w := 64) (Arch_Structs_A.pt_bits cap.acap_pt_type))))) fun slots =>
                holBind (holMapMx (holSwp (ArchVSpaceAcc_A.store_pte cap.acap_pt_type) .InvalidPTE) slots) (holKBind
                  (Structures_A.do_machine_op
                    (MachineOps.cleanCacheRange_PoU p
                      (HolAdd.addVal p (holWordMask (w := 64) (Arch_Structs_A.pt_bits cap.acap_pt_type)))
                      (Platform.addrFromPPtr p))))))) cap.acap_map_data) (holKBind
      (holBind (holLiftM Structures_A.cap.the_arch_cap (get_cap_p ct_slot)) fun old_cap =>
        set_cap_p (.ArchObjectCap (Arch_Structs_A.update_map_data old_cap none)) ct_slot))))

def perform_page_table_invocation_p : ArchInvocation_A.page_table_invocation → HolNonDet (Structures_A.state ZH) Unit
  | .PageTableMap cap ct_slot pte slot level => perform_pt_inv_map_p cap ct_slot pte slot level
  | .PageTableUnmap cap ct_slot => perform_pt_inv_unmap_p cap ct_slot

def perform_asid_control_invocation_p : ArchInvocation_A.asid_control_invocation → HolNonDet (Structures_A.state ZH) Unit
  | .MakePool frame slot parent base =>
    holBind (Retype_A.delete_objects frame MachineTypes.pageBits) (holKBind
      (holBind (get_cap_p parent) fun pcap =>
        holBind (set_cap_p (CSpace_A.free_index_update (fun _ => CSpace_A.max_free_index (CSpace_A.untyped_sz_bits pcap)) pcap) parent) (holKBind
          (holBind (Patched.retype_region frame 1 0 (.ArchObject .ASIDPoolObj) false) (holKBind
            (holBind (cap_insert_p (.ArchObjectCap (.ASIDPoolCap frame base)) parent slot) (holKBind
              (holBind (holAssert (holEq (ArchVSpaceAcc_A.asid_low_bits_of base) 0#9)) (holKBind
                (holBind (holGets fun s => s.arch_state.arm_asid_table) fun asid_table =>
                  holBind (holReturn (holFunUpd asid_table (ArchVSpaceAcc_A.asid_high_bits_of base) (some frame))) fun asid_table' =>
                    holModify fun s =>
                      Structures_A.abstract_state.arch_state_update
                        (fun _ => Arch_Structs_A.arch_state.arm_asid_table_update (fun _ => asid_table') s.arch_state) s))))))))))

def perform_asid_pool_invocation_p : ArchInvocation_A.asid_pool_invocation → HolNonDet (Structures_A.state ZH) Unit
  | .Assign asid pool_ptr ct_slot =>
    holBind (get_cap_p ct_slot) fun pt_cap =>
      holBind (holAssert pt_cap.is_ArchObjectCap) (holKBind
        (holBind (holReturn pt_cap.the_arch_cap) fun acap =>
          holBind (holAssert acap.is_PageTableCap) (holKBind
            (holBind (set_cap_p (.ArchObjectCap (Arch_Structs_A.update_map_data acap (some (asid, 0#64)))) ct_slot) (holKBind
              (holBind (holReturn acap.acap_obj) fun pt_base =>
                Arch_A.store_asid_pool_entry pool_ptr asid (some (.ASIDPoolVSpace pt_base))))))))

def arch_invoke_irq_control_p : ArchInvocation_A.arch_irq_control_invocation →
    HolNonDet (Structures_A.state ZH) (Sum Unit Unit)
  | .ARMIRQControlInvocation irq handler_slot control_slot trigger =>
    Exceptions_A.without_preemption
      (holBind (Structures_A.do_machine_op (MachineOps.setIRQTrigger irq trigger)) (holKBind
        (holBind (KHeap_A.set_irq_state .IRQSignal irq) (holKBind
          (cap_insert_p (.IRQHandlerCap irq) control_slot handler_slot)))))
  | .IssueSGISignal irq target control_slot sgi_slot =>
    Exceptions_A.without_preemption
      (cap_insert_p (.ArchObjectCap (.SGISignalCap irq target)) control_slot sgi_slot)

def arch_perform_invocation_p : ArchInvocation_A.arch_invocation →
    HolNonDet (Structures_A.state ZH) (Sum Unit (List Word))
  | .InvokeVSpace oper => holLiftE (holBind (Arch_A.perform_vspace_invocation oper) (holKBind (holReturn [])))
  | .InvokePageTable oper => holLiftE (holBind (perform_page_table_invocation_p oper) (holKBind (holReturn [])))
  | .InvokePage oper => holLiftE (perform_page_invocation_p oper)
  | .InvokeASIDControl oper => holLiftE (holBind (perform_asid_control_invocation_p oper) (holKBind (holReturn [])))
  | .InvokeASIDPool oper => holLiftE (holBind (perform_asid_pool_invocation_p oper) (holKBind (holReturn [])))
  | .InvokeVCPU oper => holLiftE (VCPU_A.perform_vcpu_invocation oper)
  | .InvokeSGISignal oper => holLiftE (holBind (Arch_A.perform_sgi_invocation oper) (holKBind (holReturn [])))
  | .InvokeSMCCall oper => holLiftE (Arch_A.perform_smc_invocation oper)

/-- Run-guarded `ArchObjectCap` slot check for patched `perform_pg_inv_unmap_p`. -/
def PgUnmapSlotSafe (cap : Arch_Structs_A.arch_cap) (ctSlot : CslotPtr)
    (sH : Structures_A.state ZH) : Prop :=
  match cap with
  | .FrameCap p _ fsz _ md =>
    match md with
    | none =>
      ∀ c s2, (c, s2) ∈ (get_cap_p ctSlot sH).1 →
        c.is_ArchObjectCap = true ∧
        (c.the_arch_cap.is_FrameCap = true ∨ c.the_arch_cap.is_PageTableCap = true)
    | some (asid, vaddr) =>
      ∀ s1, ((), s1) ∈ (ArchVSpace_A.unmap_page fsz asid vaddr p sH).1 →
        ∀ c s2, (c, s2) ∈ (get_cap_p ctSlot s1).1 →
          c.is_ArchObjectCap = true ∧
          (c.the_arch_cap.is_FrameCap = true ∨ c.the_arch_cap.is_PageTableCap = true)
  | _ => True

/-- Run-guarded `ArchObjectCap` slot check for patched `perform_pt_inv_unmap_p`. -/
def PtUnmapSlotSafe (cap : Arch_Structs_A.arch_cap) (ctSlot : CslotPtr)
    (sH : Structures_A.state ZH) : Prop :=
  match cap with
  | .PageTableCap p ptT md =>
    match md with
    | none =>
      ∀ c s2, (c, s2) ∈ (get_cap_p ctSlot sH).1 →
        c.is_ArchObjectCap = true ∧
        (c.the_arch_cap.is_FrameCap = true ∨ c.the_arch_cap.is_PageTableCap = true)
    | some (asid, vaddr) =>
      ∀ s1, ((), s1) ∈ (ptUnmapPrefix p ptT asid vaddr sH).1 →
        ∀ c s2, (c, s2) ∈ (get_cap_p ctSlot s1).1 →
          c.is_ArchObjectCap = true ∧
          (c.the_arch_cap.is_FrameCap = true ∨ c.the_arch_cap.is_PageTableCap = true)
  | _ => True

/-- Monadic prefix of `perform_asid_control_invocation_p (.MakePool ...)` before `cap_insert_p`. -/
def makePoolPrefix (frame : ObjRef) (parent : CslotPtr) :
    HolNonDet (Structures_A.state ZH) (List ObjRef) :=
  holBind (Retype_A.delete_objects frame MachineTypes.pageBits) (holKBind
    (holBind (get_cap_p parent) fun pcap =>
      holBind (set_cap_p (CSpace_A.max_free_index_update pcap) parent) (holKBind
        (Patched.retype_region frame 1 0 (.ArchObject .ASIDPoolObj) false))))

/-- Clean, state-indexed, run-guarded side condition for patched `arch_perform_invocation_p`. -/
def ArchPerformSafe (i : ArchInvocation_A.arch_invocation) (sH : Structures_A.state ZH) : Prop :=
  match i with
  | .InvokePage (.PageMap cap ctSlot _) => cap.is_FrameCap = true ∧ NonExtTcbSlot ctSlot.2
  | .InvokePage (.PageUnmap cap ctSlot) =>
      NonExtTcbSlot ctSlot.2 ∧ PgUnmapSlotSafe cap ctSlot sH
  | .InvokePageTable (.PageTableMap _ ctSlot _ _ _) => NonExtTcbSlot ctSlot.2
  | .InvokePageTable (.PageTableUnmap cap ctSlot) =>
      NonExtTcbSlot ctSlot.2 ∧ PtUnmapSlotSafe cap ctSlot sH
  | .InvokeASIDControl (.MakePool frame slot parent base) =>
      NonExtTcbSlot parent.2 ∧ NonExtTcbSlot slot.2 ∧
      ∀ rs s1, (rs, s1) ∈ (makePoolPrefix frame parent sH).1 →
        CapInsertSrcValid (.ArchObjectCap (.ASIDPoolCap frame base)) parent s1
  | .InvokeASIDPool (.Assign _ _ ctSlot) => NonExtTcbSlot ctSlot.2
  | _ => True

def ArchInvokeIrqControlSafe (i : ArchInvocation_A.arch_irq_control_invocation)
    (sH : Structures_A.state ZH) : Prop :=
  match i with
  | .ARMIRQControlInvocation irq hSlot cSlot trigger =>
      NonExtTcbSlot cSlot.2 ∧ NonExtTcbSlot hSlot.2 ∧
      ∀ s1, ((), s1) ∈ (holBind (Structures_A.do_machine_op (MachineOps.setIRQTrigger irq trigger))
          (holKBind (KHeap_A.set_irq_state .IRQSignal irq)) sH).1 →
        CapInsertSrcValid (.IRQHandlerCap irq) cSlot s1
  | .IssueSGISignal irq target cSlot sSlot =>
      NonExtTcbSlot cSlot.2 ∧ NonExtTcbSlot sSlot.2 ∧
      CapInsertSrcValid (.ArchObjectCap (.SGISignalCap irq target)) cSlot sH

theorem patched_performPgInvMap_equiv (hop : OpaqueRel RestRel)
    (cap : Arch_Structs_A.arch_cap) (ctSlot : CslotPtr) (pte : Arch_Structs_A.pte)
    (slot : ObjRef) (level : Fin 5) (hct : NonExtTcbSlot ctSlot.2)
    (hF : cap.is_FrameCap = true) :
    MRel SR Eq
      (perform_pg_inv_map_p cap ctSlot pte slot level)
      (Fl4SpecA64.performPgInvMap (embArchCap cap) ctSlot (embPTE pte) slot level) := by
  unfold perform_pg_inv_map_p Fl4SpecA64.performPgInvMap
  rw [levelType_eq level]
  refine mrel_bind (getPte_equiv (Arch_Structs_A.level_type level) slot) fun pteH pteL hpte => ?_
  subst hpte
  refine mrel_kbind (fun _ _ hs => patched_setCap_equiv_at (.ArchObjectCap cap) ctSlot hs (Or.inl (Or.inl hct))) ?_
  refine mrel_kbind (storePte_equiv (Arch_Structs_A.level_type level) slot pte) ?_
  refine mrel_kbind (by rw [addrFromPPtr_eq]; exact mrel_doMachineOp (cleanByVA_PoU_equiv hop slot _)) ?_
  refine mrel_when (by cases pteH <;> simp [holNot_eq_true, holEq_eq_true, embPTE]) fun _ => ?_
  refine mrel_bind (mrel_assertOpt (Ra := Eq) (by
    cases cap with
    | FrameCap _ _ _ _ md => cases md <;> simp [OptRel, embArchCap, ArchCap.acapMapData, Arch_Structs_A.arch_cap.acap_map_data, Arch_Structs_A.case_arch_cap]
    | _ => simp [Arch_Structs_A.arch_cap.is_FrameCap, holEx, holEq] at hF)) fun mH mL hm => ?_
  subst hm
  rcases mH with ⟨asid, vaddr⟩
  exact invalidateTlbByAsidVa_equiv hop asid vaddr

theorem patched_performPgInvUnmap_equiv (hop : OpaqueRel RestRel)
    (cap : Arch_Structs_A.arch_cap) (ctSlot : CslotPtr) (hct : NonExtTcbSlot ctSlot.2)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (harch : PgUnmapSlotSafe cap ctSlot sH) :
    MRelStep SR Eq
      (perform_pg_inv_unmap_p cap ctSlot sH)
      (Fl4SpecA64.performPgInvUnmap (embArchCap cap) ctSlot sL) := by
  unfold perform_pg_inv_unmap_p Fl4SpecA64.performPgInvUnmap
  have hisF : cap.is_FrameCap = true ↔ (embArchCap cap).isFrameCap = true := by
    cases cap <;> simp [Arch_Structs_A.arch_cap.is_FrameCap, ArchCap.isFrameCap, embArchCap, holEx, holEq]
  refine mrelStep_bind_mem (mrel_assert hisF sH sL hs) fun _ _ _ s1H s1L hs1 hm1 => ?_
  have hF : cap.is_FrameCap = true ∧ s1H = sH := by
    simp only [holAssert, Set.mem_ofPred_eq, Prod.mk.injEq] at hm1
    exact ⟨hm1.1, hm1.2.2⟩
  rcases hF with ⟨hF, rfl⟩
  cases cap with
  | FrameCap p rs fsz dev md =>
    simp only [Arch_Structs_A.arch_cap.acap_map_data, Arch_Structs_A.case_arch_cap,
      ArchCap.acapMapData, embArchCap]
    have hcont : ∀ s2H s2L, SR s2H s2L →
        (∀ c s3, (c, s3) ∈ (get_cap_p ctSlot s2H).1 →
          c.is_ArchObjectCap = true ∧
          (c.the_arch_cap.is_FrameCap = true ∨ c.the_arch_cap.is_PageTableCap = true)) →
        MRelStep SR Eq
          (holBind (get_cap_p ctSlot) (fun old_cap =>
            set_cap_p (.ArchObjectCap (Arch_Structs_A.update_map_data old_cap.the_arch_cap none)) ctSlot) s2H)
          ((do
            let oldCap ← Fl4SpecA64.getCap ctSlot
            Fl4SpecA64.setCap (.archObjectCap (Fl4SpecA64.updateMapData oldCap.theArchCap none)) ctSlot) s2L) := by
      intro s2H s2L hs2 hslot
      refine mrelStep_bind_mem (patched_getCap_equiv ctSlot s2H s2L hs2) fun ocH ocL hoc s3H s3L hs3 hm3 => ?_
      subst hoc
      have ⟨ha, hfp⟩ := hslot ocH s3H hm3
      rw [theArchCap_eq_of_isArch ha, updateMapData_eq hfp]
      exact patched_setCap_equiv_at (.ArchObjectCap (Arch_Structs_A.update_map_data ocH.the_arch_cap none))
        ctSlot hs3 (Or.inl (Or.inl hct))
    cases md with
    | none =>
      simp only [holCaseOption, holBind_holReturn, holKBind]
      exact hcont s1H s1L hs1 harch
    | some av =>
      rcases av with ⟨asid, vaddr⟩
      simp only [holCaseOption, holCaseProd_eq]
      refine mrelStep_bind_mem (unmapPage_equiv hop fsz asid vaddr p s1H s1L hs1)
        fun u2 _ _ s2H s2L hs2 hm2 => ?_
      cases u2
      simp only [holKBind]; exact hcont s2H s2L hs2 (harch s2H hm2)
  | _ => simp [Arch_Structs_A.arch_cap.is_FrameCap, holEx, holEq] at hF

theorem patched_performPtInvMap_equiv (hop : OpaqueRel RestRel)
    (cap : Arch_Structs_A.arch_cap) (ctSlot : CslotPtr) (pte : Arch_Structs_A.pte)
    (slot : ObjRef) (level : Fin 5) (hct : NonExtTcbSlot ctSlot.2) :
    MRel SR Eq
      (perform_pt_inv_map_p cap ctSlot pte slot level)
      (Fl4SpecA64.performPtInvMap (embArchCap cap) ctSlot (embPTE pte) slot level) := by
  unfold perform_pt_inv_map_p Fl4SpecA64.performPtInvMap
  rw [levelType_eq level]
  refine mrel_kbind (fun _ _ hs => patched_setCap_equiv_at (.ArchObjectCap cap) ctSlot hs (Or.inl (Or.inl hct))) ?_
  refine mrel_kbind (storePte_equiv (Arch_Structs_A.level_type level) slot pte) ?_
  rw [addrFromPPtr_eq]
  exact mrel_doMachineOp (cleanByVA_PoU_equiv hop slot _)

theorem patched_performPtInvUnmap_equiv (hop : OpaqueRel RestRel)
    (cap : Arch_Structs_A.arch_cap) (ctSlot : CslotPtr) (hct : NonExtTcbSlot ctSlot.2)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (harch : PtUnmapSlotSafe cap ctSlot sH) :
    MRelStep SR Eq
      (perform_pt_inv_unmap_p cap ctSlot sH)
      (Fl4SpecA64.performPtInvUnmap (embArchCap cap) ctSlot sL) := by
  unfold perform_pt_inv_unmap_p Fl4SpecA64.performPtInvUnmap
  have hisPT : cap.is_PageTableCap = true ↔ (embArchCap cap).isPageTableCap = true := by
    cases cap <;> simp [Arch_Structs_A.arch_cap.is_PageTableCap, ArchCap.isPageTableCap, embArchCap, holEx, holEq]
  refine mrelStep_bind_mem (mrel_assert hisPT sH sL hs) fun _ _ _ s1H s1L hs1 hm1 => ?_
  have hPT : cap.is_PageTableCap = true ∧ s1H = sH := by
    simp only [holAssert, Set.mem_ofPred_eq, Prod.mk.injEq] at hm1
    exact ⟨hm1.1, hm1.2.2⟩
  rcases hPT with ⟨hPT, rfl⟩
  cases cap with
  | PageTableCap p ptT md =>
    simp only [Arch_Structs_A.arch_cap.acap_map_data, Arch_Structs_A.arch_cap.acap_obj,
      Arch_Structs_A.arch_cap.acap_pt_type, Arch_Structs_A.case_arch_cap,
      ArchCap.acapMapData, ArchCap.acapObj, ArchCap.acapPtType, embArchCap]
    have hcont : ∀ s2H s2L, SR s2H s2L →
        (∀ c s3, (c, s3) ∈ (get_cap_p ctSlot s2H).1 →
          c.is_ArchObjectCap = true ∧
          (c.the_arch_cap.is_FrameCap = true ∨ c.the_arch_cap.is_PageTableCap = true)) →
        MRelStep SR Eq
          (holBind (holLiftM Structures_A.cap.the_arch_cap (get_cap_p ctSlot)) (fun old_cap =>
            set_cap_p (.ArchObjectCap (Arch_Structs_A.update_map_data old_cap none)) ctSlot) s2H)
          ((do
            let oldCap ← NonDet.liftM Cap.theArchCap (Fl4SpecA64.getCap ctSlot)
            Fl4SpecA64.setCap (.archObjectCap (Fl4SpecA64.updateMapData oldCap none)) ctSlot) s2L) := by
      intro s2H s2L hs2 hslot
      unfold holLiftM NonDet.liftM
      refine mrelStep_bind (mrelStep_bind_mem (patched_getCap_equiv ctSlot s2H s2L hs2)
          fun ocH ocL hoc s3H s3L hs3 hm3 => by
            subst hoc
            have ⟨ha, hfp⟩ := hslot ocH s3H hm3
            exact mrel_return (Ra := fun aH aL => aL = embArchCap aH ∧ (aH.is_FrameCap = true ∨ aH.is_PageTableCap = true))
              ⟨theArchCap_eq_of_isArch ha, hfp⟩ s3H s3L hs3)
        fun acH acL hac s4H s4L hs4 => ?_
      obtain ⟨hac_eq, hfp⟩ := hac
      subst hac_eq
      rw [updateMapData_eq hfp]
      exact patched_setCap_equiv_at (.ArchObjectCap (Arch_Structs_A.update_map_data acH none))
        ctSlot hs4 (Or.inl (Or.inl hct))
    cases md with
    | none =>
      simp only [holCaseOption, holBind_holReturn, holKBind]
      exact hcont s1H s1L hs1 harch
    | some av =>
      rcases av with ⟨asid, vaddr⟩
      simp only [holCaseOption, holCaseProd_eq, holBind_assoc, holKBind]
      refine mrelStep_bind_mem (mrel_return (Ra := Eq) rfl s1H s1L hs1)
        fun p'H p'L hp' s2H s2L hs2 hm2 => ?_
      subst hp'
      have ⟨hpEq, hs2Eq⟩ : p'H = p ∧ s2H = s1H := by
        simpa [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] using hm2
      subst hpEq; subst hs2Eq
      refine mrelStep_bind_mem (unmapPageTable_equiv hop asid vaddr p'H s2H s2L hs2)
        fun u3 _ _ s3H s3L hs3 hm3 => ?_
      cases u3
      have hsl : Fl4SpecA64.uptoEnumStep p'H (p'H + ((1 : Word) <<< Fl4SpecA64.pteBits))
          (p'H + Fl4SpecA64.mask (Fl4SpecA64.ptBits (embPtType ptT))) =
          holUptoEnumStep p'H
            (HolAdd.addVal p'H (holWordShiftl (HolOne.oneVal (α := BitVec 64)) Arch_Structs_A.pte_bits))
            (HolAdd.addVal p'H (holWordMask (w := 64) (Arch_Structs_A.pt_bits ptT))) := by
        rw [holUptoEnumStep_eq, pteBits_eq, ptBits_eq, mask_eq]; rfl
      refine mrelStep_bind_mem (mrel_return hsl.symm s3H s3L hs3)
        fun slH slL hsl' s4H s4L hs4 hm4 => ?_
      subst hsl'
      have hslRel : ListRel Eq slH slH := by
        clear hm4
        induction slH with
        | nil => exact ListRel.nil
        | cons _ _ ih => exact ListRel.cons rfl ih
      have ⟨hslEq, hs4Eq⟩ : slH = holUptoEnumStep p'H
            (HolAdd.addVal p'H (holWordShiftl (HolOne.oneVal (α := BitVec 64)) Arch_Structs_A.pte_bits))
            (HolAdd.addVal p'H (holWordMask (w := 64) (Arch_Structs_A.pt_bits ptT))) ∧ s4H = s3H := by
        simpa [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] using hm4
      subst s4H
      refine mrelStep_bind_mem (mrel_mapMx (fun aH aL ha => by
        subst ha; exact storePte_equiv ptT aH .InvalidPTE) hslRel s3H s4L hs4)
        fun u5 _ _ s5H s5L hs5 hm5 => ?_
      cases u5
      subst hslEq
      have hclean : MRelStep SR Eq
          (Structures_A.do_machine_op (MachineOps.cleanCacheRange_PoU p'H
            (HolAdd.addVal p'H (holWordMask (w := 64) (Arch_Structs_A.pt_bits ptT)))
            (Platform.addrFromPPtr p'H)) s5H)
          (Fl4SpecA64.doMachineOp (Fl4SpecA64.cleanCacheRange_PoU p'H
            (p'H + Fl4SpecA64.mask (Fl4SpecA64.ptBits (embPtType ptT)))
            (Fl4SpecA64.addrFromPPtr p'H)) s5L) := by
        rw [ptBits_eq, mask_eq, addrFromPPtr_eq]
        exact mrel_doMachineOp (cleanCacheRange_PoU_equiv hop p'H _ _) s5H s5L hs5
      refine mrelStep_bind_mem hclean fun u6 _ _ s6H s6L hs6 hm6 => ?_
      cases u6
      have hpre : ((), s6H) ∈ (ptUnmapPrefix p'H ptT asid vaddr s2H).1 := by
        unfold ptUnmapPrefix
        simp only [holBind, holKBind, Set.mem_ofPred_eq]
        exact ⟨((), s3H), hm3, ((), s5H), hm5, hm6⟩
      exact hcont s6H s6L hs6 (harch s6H hpre)
  | _ => simp [Arch_Structs_A.arch_cap.is_PageTableCap, holEx, holEq] at hPT

theorem patched_performAsidControlInvocation_equiv (hc : ConfigRel)
    (iv : ArchInvocation_A.asid_control_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hpar : match iv with | .MakePool _ _ parent _ => NonExtTcbSlot parent.2)
    (hslot : match iv with | .MakePool _ slot _ _ => NonExtTcbSlot slot.2)
    (hsrc : match iv with
      | .MakePool frame _ parent base =>
        ∀ rs s1, (rs, s1) ∈ (makePoolPrefix frame parent sH).1 →
          CapInsertSrcValid (.ArchObjectCap (.ASIDPoolCap frame base)) parent s1) :
    MRelStep SR Eq
      (perform_asid_control_invocation_p iv sH)
      (Fl4SpecA64.performAsidControlInvocation (embAsidControlInv iv) sL) := by
  cases iv with
  | MakePool frame slot parent base =>
    unfold perform_asid_control_invocation_p Fl4SpecA64.performAsidControlInvocation embAsidControlInv
    refine mrelStep_bind_mem (deleteObjects_equiv frame MachineTypes.pageBits sH sL hs)
      fun u1 _ _ s1H s1L hs1 hm1 => ?_
    cases u1
    refine mrelStep_bind_mem (patched_getCap_equiv parent s1H s1L hs1)
      fun pcH pcL hpc s2H s2L hs2 hm2 => ?_
    subst hpc
    refine mrelStep_bind_mem (by
      have hmfu := maxFreeIndexUpdate_eq pcH
      unfold CSpace_A.max_free_index_update at hmfu
      rw [hmfu]
      exact patched_setCap_equiv_at _ parent hs2 (Or.inl (Or.inl hpar)))
      fun u3 _ _ s3H s3L hs3 hm3 => ?_
    cases u3
    refine mrelStep_bind_mem (Patched.patched_retypeRegion_equiv hc frame 1 0 (.ArchObject .ASIDPoolObj) false s3H s3L hs3)
      fun rs4 _ _ s4H s4L hs4 hm4 => ?_
    have hpre : (rs4, s4H) ∈ (makePoolPrefix frame parent sH).1 := by
      unfold makePoolPrefix
      simp only [holBind, holKBind, Set.mem_ofPred_eq]
      exact ⟨((), s1H), hm1, (pcH, s2H), hm2, ((), s3H), hm3, hm4⟩
    refine mrelStep_bind (patched_capInsert_equiv (.ArchObjectCap (.ASIDPoolCap frame base)) parent slot hs4
      (hsrc rs4 s4H hpre) (Or.inl hpar) (Or.inl hslot)) fun _ _ _ s5H s5L hs5 => ?_
    refine mrelStep_bind (mrel_assert (by simp [asidLowBitsOf_eq, holEq_eq_true]) s5H s5L hs5)
      fun _ _ _ s6H s6L hs6 => ?_
    refine mrelStep_bind (mrel_gets (Rs := SR) (fun _ _ h => (asidTable_eq h).symm) s6H s6L hs6)
      fun tH tL ht s7H s7L hs7 => ?_
    subst ht
    refine mrelStep_bind (mrel_return (Rs := SR) (Ra := Eq) (by
      rw [asidHighBitsOf_eq]
      funext k; simp only [holFunUpd, Function.update]) s7H s7L hs7)
      fun t'H t'L ht' s8H s8L hs8 => ?_
    subst ht'
    refine (mrel_modify (Rs := SR) ?_) s8H s8L hs8
    intro _ _ h
    exact { h with
      archState_eq := by
        simp only [Structures_A.abstract_state.arch_state_update,
          Arch_Structs_A.arch_state.arm_asid_table_update, h.archState_eq, embArchState] }

theorem patched_performAsidPoolInvocation_equiv
    (iv : ArchInvocation_A.asid_pool_invocation)
    (hct : match iv with | .Assign _ _ ctSlot => NonExtTcbSlot ctSlot.2) :
    MRel SR Eq
      (perform_asid_pool_invocation_p iv)
      (Fl4SpecA64.performAsidPoolInvocation (embAsidPoolInv iv)) := by
  cases iv with
  | Assign asid poolPtr ctSlot =>
    intro sH sL hs
    unfold perform_asid_pool_invocation_p Fl4SpecA64.performAsidPoolInvocation embAsidPoolInv
    refine mrelStep_bind (patched_getCap_equiv ctSlot sH sL hs) fun ptH ptL hpt s1H s1L hs1 => ?_
    subst hpt
    have hisA : ptH.is_ArchObjectCap = true ↔ Fl4SpecA64.isArchCap (embCap ptH) = true := by
      cases ptH <;> simp [Structures_A.cap.is_ArchObjectCap, Fl4SpecA64.isArchCap, embCap, holEx, holEq]
    refine mrelStep_bind_mem (mrel_assert hisA s1H s1L hs1) fun _ _ _ s2H s2L hs2 hm2 => ?_
    have hA : ptH.is_ArchObjectCap = true := by simp [holAssert] at hm2; exact hm2.1
    refine mrelStep_bind (mrel_return (Ra := FunRel embArchCap) (theArchCap_eq_of_isArch hA) s2H s2L hs2)
      fun acH acL hac s3H s3L hs3 => ?_
    subst hac
    have hisPT : acH.is_PageTableCap = true ↔ (embArchCap acH).isPageTableCap = true := by
      cases acH <;> simp [Arch_Structs_A.arch_cap.is_PageTableCap, ArchCap.isPageTableCap, embArchCap, holEx, holEq]
    refine mrelStep_bind_mem (mrel_assert hisPT s3H s3L hs3) fun _ _ _ s4H s4L hs4 hm4 => ?_
    have hPT : acH.is_PageTableCap = true := by simp [holAssert] at hm4; exact hm4.1
    refine mrelStep_bind (by
      rw [updateMapData_eq (Or.inr hPT)]
      exact patched_setCap_equiv_at (.ArchObjectCap (Arch_Structs_A.update_map_data acH (some (asid, 0#64))))
        ctSlot hs4 (Or.inl (Or.inl hct))) fun _ _ _ s5H s5L hs5 => ?_
    have hobj : (embArchCap acH).acapObj = acH.acap_obj := by
      cases acH <;> simp [Arch_Structs_A.arch_cap.is_PageTableCap, holEx, holEq] at hPT; rfl
    refine mrelStep_bind (mrel_return (Ra := Eq) hobj.symm s5H s5L hs5) fun pbH pbL hpb s6H s6L hs6 => ?_
    subst hpb
    exact storeAsidPoolEntry_equiv poolPtr asid (some (.ASIDPoolVSpace pbH)) s6H s6L hs6

theorem patched_archInvokeIrqControl_equiv (hop : OpaqueRel RestRel)
    (aic : ArchInvocation_A.arch_irq_control_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : ArchInvokeIrqControlSafe aic sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (arch_invoke_irq_control_p aic sH)
      (Fl4SpecA64.archInvokeIrqControl (embArchIrqControlInv aic) sL) := by
  cases aic with
  | ARMIRQControlInvocation irq hSlot cSlot trigger =>
    unfold arch_invoke_irq_control_p Fl4SpecA64.archInvokeIrqControl embArchIrqControlInv
    refine withoutPreemption_step_equiv ?_
    refine mrelStep_bind_mem (mrel_doMachineOp (setIRQTrigger_equiv hop irq trigger) sH sL hs)
      fun u1 _ _ s1H s1L hs1 hm1 => ?_
    cases u1
    refine mrelStep_bind_mem (setIrqState_equiv .IRQSignal irq s1H s1L hs1)
      fun u2 _ _ s2H s2L hs2 hm2 => ?_
    cases u2
    have hpre : ((), s2H) ∈ (holBind (Structures_A.do_machine_op (MachineOps.setIRQTrigger irq trigger))
        (holKBind (KHeap_A.set_irq_state .IRQSignal irq)) sH).1 := by
      simp only [holBind, holKBind, Set.mem_ofPred_eq]
      exact ⟨((), s1H), hm1, hm2⟩
    exact patched_capInsert_equiv (.IRQHandlerCap irq) cSlot hSlot hs2
      (hsafe.2.2 s2H hpre) (Or.inl hsafe.1) (Or.inl hsafe.2.1)
  | IssueSGISignal irq target cSlot sSlot =>
    unfold arch_invoke_irq_control_p Fl4SpecA64.archInvokeIrqControl embArchIrqControlInv
    exact withoutPreemption_step_equiv
      (patched_capInsert_equiv (.ArchObjectCap (.SGISignalCap irq target)) cSlot sSlot hs
        hsafe.2.2 (Or.inl hsafe.1) (Or.inl hsafe.2.1))

private theorem mrelStep_liftE {εH εL αH αL : Type} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet (Structures_A.state ZH) αH} {mL : NonDet (State ZL) αL}
    {sH : Structures_A.state ZH} {sL : State ZL}
    (hm : MRelStep SR Ra (mH sH) (mL sL)) :
    MRelStep SR (SumExceptRel Re Ra) (holLiftE mH sH) (ExceptT.run (NonDetE.liftE mL) sL) := by
  unfold holLiftE holLiftM ExceptT.run NonDetE.liftE
  exact mrelStep_bind hm fun aH aL ha s1H s1L hs1 =>
    mrel_return (Ra := SumExceptRel Re Ra) (show SumExceptRel Re Ra (.inr aH) (.ok aL) from ha) s1H s1L hs1

theorem patched_archPerformInvocation_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (i : ArchInvocation_A.arch_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : ArchPerformSafe i sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (arch_perform_invocation_p i sH)
      (Fl4SpecA64.archPerformInvocation (embArchInv i) sL) := by
  cases i with
  | InvokeVSpace oper =>
    exact mrele_liftE (mrel_kbind (performVspaceInvocation_equiv hop oper) (mrel_return rfl)) sH sL hs
  | InvokePageTable oper =>
    cases oper with
    | PageTableMap cap ctSlot pte slot level =>
      exact mrele_liftE (mrel_kbind (patched_performPtInvMap_equiv hop cap ctSlot pte slot level hsafe)
        (mrel_return rfl)) sH sL hs
    | PageTableUnmap cap ctSlot =>
      exact mrelStep_liftE (mrelStep_bind (patched_performPtInvUnmap_equiv hop cap ctSlot hsafe.1 hs hsafe.2)
        fun _ _ _ s1H s1L hs1 => mrel_return rfl s1H s1L hs1)
  | InvokePage oper =>
    cases oper with
    | PageMap cap ctSlot p =>
      rcases p with ⟨pte, slot, level⟩
      exact mrele_liftE (mrel_kbind (patched_performPgInvMap_equiv hop cap ctSlot pte slot level hsafe.2 hsafe.1)
        (mrel_return rfl)) sH sL hs
    | PageUnmap cap ctSlot =>
      exact mrelStep_liftE (mrelStep_bind (patched_performPgInvUnmap_equiv hop cap ctSlot hsafe.1 hs hsafe.2)
        fun _ _ _ s1H s1L hs1 => mrel_return rfl s1H s1L hs1)
    | PageGetAddr ptr =>
      exact mrele_liftE (performPgInvGetAddr_equiv ptr) sH sL hs
    | PageFlush ty s e p sp asid =>
      exact mrele_liftE (mrel_kbind (performFlush_equiv hop ty s e p sp asid) (mrel_return rfl)) sH sL hs
  | InvokeASIDControl oper =>
    cases oper with
    | MakePool frame slot parent base =>
      exact mrelStep_liftE (mrelStep_bind
        (patched_performAsidControlInvocation_equiv hc (.MakePool frame slot parent base)
          hs hsafe.1 hsafe.2.1 hsafe.2.2)
        fun _ _ _ s1H s1L hs1 => mrel_return rfl s1H s1L hs1)
  | InvokeASIDPool oper =>
    cases oper with
    | Assign asid poolPtr ctSlot =>
      exact mrele_liftE (mrel_kbind
        (patched_performAsidPoolInvocation_equiv (.Assign asid poolPtr ctSlot) hsafe)
        (mrel_return rfl)) sH sL hs
  | InvokeVCPU oper =>
    exact mrele_liftE (performVcpuInvocation_equiv hc hop oper) sH sL hs
  | InvokeSGISignal oper =>
    exact mrele_liftE (mrel_kbind (performSgiInvocation_equiv hop oper) (mrel_return rfl)) sH sL hs
  | InvokeSMCCall oper =>
    exact mrele_liftE (performSmcInvocation_equiv hop oper) sH sL hs

end ArchMonad

end
end L4vRefA64.Equiv.Arch
