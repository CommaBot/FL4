/-
Equivalence proofs for `Fl4SpecA64/Machine.lean` directly against unmodified
`L4vRefA64.Spec.{Aligned, More_Word_Operations, Lib, Kernel_Config, Platform,
Time, MachineTypes, MachineMonad, MachineOps, Machine_A, MiscMachine_A}`.
-/
import L4vRefA64.Rel

namespace L4vRefA64.Equiv.Machine

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## Word_Lib & Lib helpers -/

theorem wordBits_eq : Fl4SpecA64.wordBits = Machine_Word_64_Basics.word_bits := rfl
theorem wordSize_eq : Fl4SpecA64.wordSize = Machine_Word_64_Basics.word_size := rfl
theorem wordSizeBits_eq : Fl4SpecA64.wordSizeBits = Machine_Word_64_Basics.word_size_bits := rfl

theorem alignUp_eq {w : Nat} (x : BitVec w) (n : Nat) :
    Fl4SpecA64.alignUp x n = More_Word_Operations.alignUp x n := by
  unfold Fl4SpecA64.alignUp More_Word_Operations.alignUp
  simp only [holWordAnd, holWordNot, HolAdd.addVal, HolSub.subVal, HolPow.powVal,
    HolNumeral.ofNatVal, HolOne.oneVal]
  have hbv : BitVec.ofNat w ((BitVec.ofNat w 2).toNat ^ n) = BitVec.ofNat w (2 ^ n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    exact (Nat.pow_mod 2 n (2 ^ w)).symm
  rw [hbv]; rfl

theorem ptrAdd_eq {w : Nat} (ptr : BitVec w) (n : Nat) :
    Fl4SpecA64.ptrAdd ptr n = More_Word_Operations.ptr_add ptr n := rfl

theorem isAligned_iff {w : Nat} (x : BitVec w) (n : Nat) :
    Aligned.is_aligned x n = true ↔ Fl4SpecA64.isAligned x n := by
  have hdvd : ∀ a b : Int, holDvd a b = true ↔ a ∣ b := fun _ _ => by
    simp [holDvd, HolDvd.dvdVal]
  unfold Aligned.is_aligned Fl4SpecA64.isAligned
  simp only [holMapFun, hdvd, holWordRep, holId, HolPow.powVal, HolNumeral.ofNatVal,
    holWordTakeBit, HolTakeBit.takeBitVal]
  have hlt : x.toNat < 2 ^ w := x.isLt
  have hmod : (Int.ofNat x.toNat) % ((2 : Int) ^ w) = Int.ofNat x.toNat := by
    have : (Int.ofNat x.toNat) % Int.ofNat (2 ^ w) = Int.ofNat (x.toNat % 2 ^ w) := rfl
    rw [show ((2 : Int) ^ w) = Int.ofNat (2 ^ w) by norm_cast, this, Nat.mod_eq_of_lt hlt]
  rw [hmod, show (Int.ofNat 2) ^ n = Int.ofNat (2 ^ n) by norm_cast]
  exact Int.ofNat_dvd

theorem partialInv_eq {α β : Type} [Nonempty α] [Nonempty β] (f : α → β) (x : β) :
    Lib.partial_inv f x = Fl4SpecA64.partialInv f x := by
  unfold Lib.partial_inv Fl4SpecA64.partialInv
  simp only [holIf_eq, holEx1_eq_true, holEq_eq_true, holThe, Fl4SpecA64.The]
  split_ifs <;> rfl

theorem holTheIndex_eq_theIndex {α : Type} [DecidableEq α] (xs : List α) (y : α) :
    holTheIndex xs y = Fl4SpecA64.theIndex xs y := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold holTheIndex Fl4SpecA64.theIndex
    split_ifs <;> simp [ih]

theorem holUptoEnum_bv_eq {w : Nat} (a b : BitVec w) :
    holUptoEnum a b = Fl4SpecA64.uptoEnum a b := by
  have hfrom : ∀ x : BitVec w, holFromEnum x = x.toNat := by
    intro x
    unfold holFromEnum
    change holTheIndex ((List.range (2 ^ w)).map (BitVec.ofNat w)) x = x.toNat
    have hgen : ∀ (k n : Nat) (x : BitVec w), x.toNat < k + n → k ≤ x.toNat →
        holTheIndex ((List.range' k n).map (BitVec.ofNat w)) x = x.toNat - k := by
      intro k n
      induction n generalizing k with
      | zero => intro x h1 h2; omega
      | succ n ih =>
        intro x h1 h2
        simp only [List.range'_succ, List.map_cons, holTheIndex]
        have hlt : k < 2 ^ w := by have := x.isLt; omega
        by_cases hkx : BitVec.ofNat w k = x
        · have heq : k = x.toNat := by
            have := congrArg BitVec.toNat hkx
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
            exact this
          simp [heq]
        · have hne : k ≠ x.toNat := fun he => hkx (by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, he])
          simp only [hkx, ↓reduceIte]
          rw [ih (k + 1) x (by omega) (by omega)]
          omega
    have := hgen 0 (2 ^ w) x (by simpa using x.isLt) (Nat.zero_le _)
    simpa [List.range_eq_range'] using this
  unfold holUptoEnum Fl4SpecA64.uptoEnum holListUpt
  rw [hfrom a, hfrom b]
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range'] at hk
  have hlt : k < 2 ^ w := by have := b.isLt; omega
  unfold holToEnum holNth holTheOpt
  simp [HolEnum.enumList, hlt]

theorem holUptoEnumStep_eq {w : Nat} (a b c : BitVec w) :
    holUptoEnumStep a b c = Fl4SpecA64.uptoEnumStep a b c := by
  unfold holUptoEnumStep Fl4SpecA64.uptoEnumStep
  rw [holUptoEnum_bv_eq]

/-! ## Platform & Time Constants -/

theorem domainBits_eq : Fl4SpecA64.domainBits = Kernel_Config_Lemmas.domainBits := rfl
theorem maxIRQ_eq (hc : ConfigRel) :
    Fl4SpecA64.maxIRQ (w := 13) = embIrq (Platform.maxIRQ : BitVec 9) := by
  unfold Fl4SpecA64.maxIRQ Platform.maxIRQ
  rw [hc.maxIRQ_eq]
  change BitVec.ofNat 13 383 = embIrq (BitVec.ofNat 9 383)
  exact (embIrq_ofNat 383 (by decide)).symm

theorem maxIRQ_64_eq (hc : ConfigRel) :
    Fl4SpecA64.maxIRQ (w := 64) = (Platform.maxIRQ : BitVec 64) := by
  unfold Fl4SpecA64.maxIRQ Platform.maxIRQ
  rw [hc.maxIRQ_eq]; rfl

theorem numSGIsBits_eq : Fl4SpecA64.numSGIsBits = Platform.numSGIs_bits := rfl
theorem numSGIs_eq : Fl4SpecA64.numSGIs = Platform.numSGIs := rfl

theorem gicNumTargetsBits_eq (hc : ConfigRel) :
    Fl4SpecA64.gicNumTargetsBits = Platform.gicNumTargets_bits := by
  unfold Fl4SpecA64.gicNumTargetsBits Platform.gicNumTargets_bits
  rw [hc.configArmGicV3_eq]; rfl

theorem gicNumTargets_eq (hc : ConfigRel) :
    Fl4SpecA64.gicNumTargets = Platform.gicNumTargets := by
  unfold Fl4SpecA64.gicNumTargets Platform.gicNumTargets
  rw [gicNumTargetsBits_eq hc]; rfl

theorem toPAddr_eq (x : Word) : Fl4SpecA64.toPAddr x = Platform.toPAddr x := rfl
theorem fromPAddr_eq (x : Paddr) : Fl4SpecA64.fromPAddr x = Platform.fromPAddr x := rfl
theorem canonicalBit_eq : Fl4SpecA64.canonicalBit = Platform.canonical_bit := rfl
theorem cacheLineBits_eq (hc : ConfigRel) :
    Fl4SpecA64.cacheLineBits = Platform.cacheLineBits := hc.l1CacheLineSizeBits_eq
theorem kdevBase_eq : Fl4SpecA64.kdevBase = Platform.kdevBase := rfl
theorem kernelELFBase_eq : Fl4SpecA64.kernelELFBase = Platform.kernelELFBase := rfl
theorem kernelELFPAddrBase_eq (hc : ConfigRel) :
    Fl4SpecA64.kernelELFPAddrBase = Platform.kernelELFPAddrBase := hc.physBase_eq
theorem kernelELFBaseOffset_eq (hc : ConfigRel) :
    Fl4SpecA64.kernelELFBaseOffset = Platform.kernelELFBaseOffset := by
  unfold Fl4SpecA64.kernelELFBaseOffset Platform.kernelELFBaseOffset
  rw [kernelELFPAddrBase_eq hc]; rfl
theorem pptrBase_eq : Fl4SpecA64.pptrBase = Platform.pptrBase := rfl
theorem pptrUserTop_eq : Fl4SpecA64.pptrUserTop = Platform.pptrUserTop := rfl
theorem pptrTop_eq : Fl4SpecA64.pptrTop = Platform.pptrTop := rfl
theorem paddrBase_eq : Fl4SpecA64.paddrBase = Platform.paddrBase := rfl
theorem pptrBaseOffset_eq : Fl4SpecA64.pptrBaseOffset = Platform.pptrBaseOffset := rfl
theorem paddrTop_eq : Fl4SpecA64.paddrTop = Platform.paddrTop := rfl
theorem ptrFromPAddr_eq (p : Paddr) : Fl4SpecA64.ptrFromPAddr p = Platform.ptrFromPAddr p := rfl
theorem addrFromPPtr_eq (p : Word) : Fl4SpecA64.addrFromPPtr p = Platform.addrFromPPtr p := rfl
theorem addrFromKPPtr_eq (hc : ConfigRel) (p : Word) :
    Fl4SpecA64.addrFromKPPtr p = Platform.addrFromKPPtr p := by
  unfold Fl4SpecA64.addrFromKPPtr Platform.addrFromKPPtr
  rw [kernelELFBaseOffset_eq hc]; rfl
theorem minIRQ_eq : Fl4SpecA64.minIRQ = embIrq Platform.minIRQ := by
  exact (embIrq_ofNat 0 (by decide)).symm
theorem timerIRQ_eq (hc : ConfigRel) : Fl4SpecA64.timerIRQ = embIrq Platform.timerIRQ :=
  maxIRQ_eq hc
theorem irqVGICMaintenance_eq : Fl4SpecA64.irqVGICMaintenance = embIrq Platform.irqVGICMaintenance := by
  exact (embIrq_ofNat 25 (by decide)).symm
theorem irqVTimerEvent_eq : Fl4SpecA64.irqVTimerEvent = embIrq Platform.irqVTimerEvent := by
  exact (embIrq_ofNat 27 (by decide)).symm
theorem vsIndexBits_eq : Fl4SpecA64.vsIndexBits = Platform.vs_index_bits := rfl

theorem maxTime_eq : Fl4SpecA64.maxTime = Time.max_time := rfl
theorem usInMs_eq : Fl4SpecA64.μsInMs = Time.us_in_ms := rfl
theorem MAX_PERIOD_US_eq : Fl4SpecA64.MAX_PERIOD_US = Time.MAX_PERIOD_US := rfl

theorem usToTicks_eq {RestRel} (ho : OpaqueRel RestRel) (us : Ticks) :
    Fl4SpecA64.usToTicks us = Time.us_to_ticks us := by
  unfold Fl4SpecA64.usToTicks Time.us_to_ticks
  rw [ho.ticksPerTimerUnit_eq, ho.timerUnit_eq]; rfl

theorem ticksToUs_eq {RestRel} (ho : OpaqueRel RestRel) (t : Ticks) :
    Fl4SpecA64.ticksToUs t = Time.ticks_to_us t := by
  unfold Fl4SpecA64.ticksToUs Time.ticks_to_us
  rw [ho.ticksPerTimerUnit_eq, ho.timerUnit_eq]; rfl

theorem MAX_PERIOD_eq {RestRel} (ho : OpaqueRel RestRel) :
    Fl4SpecA64.MAX_PERIOD = Time.MAX_PERIOD := usToTicks_eq ho _

theorem kernelWCETTicks_eq {RestRel} (ho : OpaqueRel RestRel) :
    Fl4SpecA64.kernelWCETTicks = Time.kernelWCET_ticks := by
  unfold Fl4SpecA64.kernelWCETTicks Time.kernelWCET_ticks
  rw [ho.kernelWCETUs_eq]; exact usToTicks_eq ho _

theorem getCurrentTimeBuffer_eq {RestRel} (ho : OpaqueRel RestRel) :
    Fl4SpecA64.getCurrentTimeBuffer = Time.getCurrentTime_buffer := by
  unfold Fl4SpecA64.getCurrentTimeBuffer Time.getCurrentTime_buffer
  rw [MAX_PERIOD_eq ho]; rfl

theorem MAX_RELEASE_TIME_eq {RestRel} (ho : OpaqueRel RestRel) :
    Fl4SpecA64.MAX_RELEASE_TIME = Time.MAX_RELEASE_TIME := by
  unfold Fl4SpecA64.MAX_RELEASE_TIME Time.MAX_RELEASE_TIME
  rw [MAX_PERIOD_eq ho]; rfl

/-! ## MachineTypes Constants & Enums -/

theorem register_enum_eq :
    MachineTypes.enum_register.map embRegister =
      [Register.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9,
       .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19,
       .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30,
       .spEl0, .nextIP, .spsrEl1, .faultIP, .tpidrEl0, .tpidrroEl0] := rfl

theorem vcpureg_enum_eq :
    MachineTypes.enum_vcpureg.map embVCPUReg = VCPUReg.enum := rfl

theorem holTheIndex_map {α β : Type} {f : α → β} (hf : Function.Injective f)
    (xs : List α) (y : α) :
    holTheIndex (xs.map f) (f y) = holTheIndex xs y := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, holTheIndex, hf.eq_iff, ih]

theorem register_uptoEnum_eq (a b : MachineTypes.register) :
    (holUptoEnum a b).map embRegister =
      (List.range' (holFromEnum a) (holFromEnum b + 1 - holFromEnum a)).map
        fun k => embRegister (holToEnum k) := by
  simp [holUptoEnum, holListUpt, List.map_map, Function.comp_def]

theorem capRegister_eq : Fl4SpecA64.capRegister = embRegister MachineTypes.capRegister := rfl
theorem msgInfoRegister_eq : Fl4SpecA64.msgInfoRegister = embRegister MachineTypes.msgInfoRegister := rfl
theorem badgeRegister_eq : Fl4SpecA64.badgeRegister = embRegister MachineTypes.badgeRegister := rfl
theorem replyRegister_eq : Fl4SpecA64.replyRegister = embRegister MachineTypes.replyRegister := rfl
theorem nbsendRecvDest_eq : Fl4SpecA64.nbsendRecvDest = embRegister MachineTypes.nbsendRecvDest := rfl
theorem tlsBaseRegister_eq : Fl4SpecA64.tlsBaseRegister = embRegister MachineTypes.tlsBaseRegister := rfl
theorem faultRegister_eq : Fl4SpecA64.faultRegister = embRegister MachineTypes.faultRegister := rfl
theorem nextInstructionRegister_eq :
    Fl4SpecA64.nextInstructionRegister = embRegister MachineTypes.nextInstructionRegister := rfl
theorem pstateUser_eq : Fl4SpecA64.pstateUser = MachineTypes.pstateUser := rfl
theorem initContext_eq :
    Fl4SpecA64.initContext = MachineTypes.initContext.map fun (r, w) => (embRegister r, w) := rfl
theorem exceptionMessage_eq :
    Fl4SpecA64.exceptionMessage = MachineTypes.exceptionMessage.map embRegister := rfl

private theorem holTheIndex_register_val (r : MachineTypes.register) :
    holFromEnum r =
      ([Register.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9,
        .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19,
        .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30,
        .spEl0, .nextIP, .spsrEl1, .faultIP, .tpidrEl0, .tpidrroEl0]).idxOf (embRegister r) := by
  cases r <;> simp [holFromEnum, HolEnum.enumList, MachineTypes.enum_register, holTheIndex,
    embRegister, List.idxOf, List.findIdx, List.findIdx.go]

theorem msgRegisters_eq :
    Fl4SpecA64.msgRegisters = MachineTypes.msgRegisters.map embRegister := by
  unfold Fl4SpecA64.msgRegisters Register.x2ToX5 MachineTypes.msgRegisters
  rw [register_uptoEnum_eq, holTheIndex_register_val, holTheIndex_register_val]
  simp [List.idxOf, List.findIdx, List.findIdx.go, List.range', holToEnum, holNth, holTheOpt,
    HolEnum.enumList, MachineTypes.enum_register, embRegister]

theorem frameRegisters_eq :
    Fl4SpecA64.frameRegisters = MachineTypes.frameRegisters.map embRegister := by
  unfold Fl4SpecA64.frameRegisters Register.x0ToX8 MachineTypes.frameRegisters
  simp only [holListAppend_eq, List.map_cons, List.map_append, List.map_nil]
  rw [register_uptoEnum_eq, holTheIndex_register_val, holTheIndex_register_val]
  simp [List.idxOf, List.findIdx, List.findIdx.go, List.range', holToEnum, holNth, holTheOpt,
    HolEnum.enumList, MachineTypes.enum_register, embRegister]

theorem gpRegisters_eq :
    Fl4SpecA64.gpRegisters = MachineTypes.gpRegisters.map embRegister := by
  unfold Fl4SpecA64.gpRegisters Register.x9ToX15 Register.x19ToX28 MachineTypes.gpRegisters
  simp only [holListAppend_eq, List.map_cons, List.map_append, List.map_nil]
  rw [register_uptoEnum_eq, register_uptoEnum_eq,
      holTheIndex_register_val, holTheIndex_register_val,
      holTheIndex_register_val, holTheIndex_register_val]
  simp [List.idxOf, List.findIdx, List.findIdx.go, List.range', holToEnum, holNth, holTheOpt,
    HolEnum.enumList, MachineTypes.enum_register, embRegister]

theorem syscallMessage_eq :
    Fl4SpecA64.syscallMessage = MachineTypes.syscallMessage.map embRegister := by
  unfold Fl4SpecA64.syscallMessage Register.x0ToX7 MachineTypes.syscallMessage
  simp only [holListAppend_eq, List.map_cons, List.map_append, List.map_nil]
  rw [register_uptoEnum_eq, holTheIndex_register_val, holTheIndex_register_val]
  simp [List.idxOf, List.findIdx, List.findIdx.go, List.range', holToEnum, holNth, holTheOpt,
    HolEnum.enumList, MachineTypes.enum_register, embRegister]

theorem timeoutMessage_eq :
    Fl4SpecA64.timeoutMessage = MachineTypes.timeoutMessage.map embRegister := by
  unfold Fl4SpecA64.timeoutMessage Register.x0ToX30 MachineTypes.timeoutMessage
  simp only [holListAppend_eq, List.map_cons, List.map_append, List.map_nil]
  rw [register_uptoEnum_eq, holTheIndex_register_val, holTheIndex_register_val]
  simp [List.idxOf, List.findIdx, List.findIdx.go, List.range', holToEnum, holNth, holTheOpt,
    HolEnum.enumList, MachineTypes.enum_register, embRegister]

theorem vcpuRegSaveRangeStart_eq :
    Fl4SpecA64.vcpuRegSaveRangeStart = embVCPUReg MachineTypes.vcpuRegSaveRangeStart := rfl
theorem vcpuRegSaveRangeEnd_eq :
    Fl4SpecA64.vcpuRegSaveRangeEnd = embVCPUReg MachineTypes.vcpuRegSaveRangeEnd := rfl

theorem vcpuRegNum_eq : Fl4SpecA64.vcpuRegNum = MachineTypes.vcpuRegNum := by
  unfold Fl4SpecA64.vcpuRegNum VCPUReg.fromEnum VCPUReg.enum MachineTypes.vcpuRegNum
  simp [holMaxBound, holLast, holTheOpt, holFromEnum, HolEnum.enumList,
    MachineTypes.enum_vcpureg, holTheIndex, List.idxOf, List.findIdx, List.findIdx.go]

theorem vcpuRegSavedWhenDisabled_eq (r : MachineTypes.vcpureg) :
    Fl4SpecA64.vcpuRegSavedWhenDisabled (embVCPUReg r) = MachineTypes.vcpuRegSavedWhenDisabled r := by
  cases r <;> rfl

theorem pageBits_eq : Fl4SpecA64.pageBits = MachineTypes.pageBits := rfl
theorem ptTranslationBits_eq (pt : MachineTypes.pt_type) :
    Fl4SpecA64.ptTranslationBits (embPtType pt) = MachineTypes.ptTranslationBits pt := by
  cases pt <;> simp [Fl4SpecA64.ptTranslationBits, MachineTypes.ptTranslationBits, embPtType,
    Fl4SpecA64.config_ARM_PA_SIZE_BITS_40, Kernel_Config.config_ARM_PA_SIZE_BITS_40,
    holIf_eq, holConj_eq_true, holEq_eq_true, HolNumeral.ofNatVal]
theorem pageBitsForSize_eq (sz : MachineTypes.vmpage_size) :
    Fl4SpecA64.pageBitsForSize (embVMPageSize sz) = MachineTypes.pageBitsForSize sz := by
  have hpt : Fl4SpecA64.ptTranslationBits .normalPtT =
      MachineTypes.ptTranslationBits .NormalPT_T := ptTranslationBits_eq .NormalPT_T
  cases sz <;> simp [Fl4SpecA64.pageBitsForSize, MachineTypes.pageBitsForSize,
    MachineTypes.case_vmpage_size, embVMPageSize, pageBits_eq, hpt, HolAdd.addVal]
theorem hcrCommon_eq : Fl4SpecA64.hcrCommon = MachineTypes.hcrCommon := by decide
theorem hcrTWE_eq : Fl4SpecA64.hcrTWE = MachineTypes.hcrTWE := by decide
theorem hcrTWI_eq : Fl4SpecA64.hcrTWI = MachineTypes.hcrTWI := by decide
theorem hcrVCPU_eq (hc : ConfigRel) : Fl4SpecA64.hcrVCPU = MachineTypes.hcrVCPU := by
  unfold Fl4SpecA64.hcrVCPU MachineTypes.hcrVCPU
  rw [hc.configDisableWfiWfeTraps_eq]; decide
theorem hcrNative_eq : Fl4SpecA64.hcrNative = MachineTypes.hcrNative := by decide
theorem sctlrEL1VM_eq : Fl4SpecA64.sctlrEL1VM = MachineTypes.sctlrEL1VM := rfl
theorem sctlrDefault_eq : Fl4SpecA64.sctlrDefault = MachineTypes.sctlrDefault := rfl
theorem tcrEL1Native_eq : Fl4SpecA64.tcrEL1Native = MachineTypes.tcrEL1Native := rfl
theorem vgicHCREN_eq : Fl4SpecA64.vgicHCREN = MachineTypes.vgicHCREN := rfl
theorem vgicHCRTALL0_eq (hc : ConfigRel) : Fl4SpecA64.vgicHCRTALL0 = MachineTypes.vgicHCRTALL0 := by
  unfold Fl4SpecA64.vgicHCRTALL0 MachineTypes.vgicHCRTALL0
  rw [hc.configArmGicV3_eq]; rfl
theorem gicVCPUMaxNumLR_eq : Fl4SpecA64.gicVCPUMaxNumLR = MachineTypes.gicVCPUMaxNumLR := rfl
theorem vcpuBits_eq : Fl4SpecA64.vcpuBits = MachineTypes.vcpuBits := rfl
theorem defaultVcpuState_eq :
    Fl4SpecA64.defaultVcpuState = embVcpuState MachineTypes.default_vcpu_state := by
  unfold Fl4SpecA64.defaultVcpuState MachineTypes.default_vcpu_state embVcpuState
  simp only [embGicVcpuInterface, MachineTypes.default_gic_vcpu_interface,
    MachineTypes.defaultGicVcpuInterface, holFunUpd_eq, embVcpuRegs_update]
  rfl

/-! ## Machine_A & MiscMachine_A Constants -/

theorem vmidReserved_eq : Fl4SpecA64.vmidReserved = Machine_A.vmid_reserved := rfl
theorem vmidMin_eq : Fl4SpecA64.vmidMin = Machine_A.vmid_min := rfl
theorem orefToData_eq (x : Word) : Fl4SpecA64.orefToData x = Machine_A.oref_to_data x := rfl
theorem dataToOref_eq (x : Word) : Fl4SpecA64.dataToOref x = Machine_A.data_to_oref x := rfl
theorem vrefToData_eq (x : Word) : Fl4SpecA64.vrefToData x = Machine_A.vref_to_data x := rfl
theorem dataToVref_eq (x : Word) : Fl4SpecA64.dataToVref x = Machine_A.data_to_vref x := rfl
theorem natToLen_eq (n : Nat) : Fl4SpecA64.natToLen n = Machine_A.nat_to_len n := rfl
theorem dataToNat_eq (x : Word) : Fl4SpecA64.dataToNat x = Machine_A.data_to_nat x := rfl
theorem dataTo16_eq (x : Word) : Fl4SpecA64.dataTo16 x = Machine_A.data_to_16 x := rfl
theorem dataToCptr_eq (x : Word) : Fl4SpecA64.dataToCptr x = Machine_A.data_to_cptr x := rfl
theorem combineNtfnBadges_eq (a b : Word) :
    Fl4SpecA64.combineNtfnBadges a b = Machine_A.combine_ntfn_badges a b := rfl
theorem combineNtfnMsgs_eq (a b : Word) :
    Fl4SpecA64.combineNtfnMsgs a b = Machine_A.combine_ntfn_msgs a b := rfl
theorem slotBits_eq : Fl4SpecA64.slotBits = Machine_A.slot_bits := rfl
theorem msgLabelBits_eq : Fl4SpecA64.msgLabelBits = Machine_A.msg_label_bits := rfl
theorem newContext_eq : Fl4SpecA64.newContext = embUserContext Machine_A.new_context := by
  unfold Fl4SpecA64.newContext Machine_A.new_context embUserContext
  simp only [embFpuState, holFunUpd_eq, embUserRegs_update]
  rfl
theorem pptr_base_eq : Fl4SpecA64.pptr_base = Machine_A.pptr_base := rfl
/-- **Delta #6a (`PORTING.md` — `userVtop` EL1 `USER_TOP`)**:
Unmodified `l4v` (`Machine_A.user_vtop`) equals `Platform.pptrUserTop` (`0x0000_0fff_ffff_ffff`,
`mask 44`, TX2 44-bit hypervisor config), whereas `Fl4SpecA64.userVtop` equals `fl4UserVtop`
(`0x0000_7fff_ffff_ffff`, `2^47 - 1`, EL1 Stage-1 user half). -/
theorem userVtop_delta :
    Fl4SpecA64.userVtop = Fl4SpecA64.fl4UserVtop ∧
    Machine_A.user_vtop = Platform.pptrUserTop ∧
    Fl4SpecA64.userVtop = (0x0000_7fff_ffff_ffff : BitVec 64) ∧
    Machine_A.user_vtop = (0x0000_0fff_ffff_ffff : BitVec 64) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold Machine_A.user_vtop Platform.pptrUserTop Kernel_Config.config_ARM_PA_SIZE_BITS_40
  simp [holWordMask, HolNumeral.ofNatVal]
theorem kdev_base_eq : Fl4SpecA64.kdev_base = Machine_A.kdev_base := rfl
theorem kernel_elf_base_eq : Fl4SpecA64.kernel_elf_base = Machine_A.kernel_elf_base := rfl
theorem idleThreadPtr_eq : Fl4SpecA64.idleThreadPtr = Machine_A.idle_thread_ptr := rfl
theorem idleScPtr_eq : Fl4SpecA64.idleScPtr = Machine_A.idle_sc_ptr := rfl
theorem natToCref_eq (len n : Nat) :
    Fl4SpecA64.natToCref len n = Machine_A.nat_to_cref len n := rfl
theorem msg_info_register_eq :
    Fl4SpecA64.msg_info_register = embRegister Machine_A.msg_info_register := rfl
theorem msg_registers_eq :
    Fl4SpecA64.msg_registers = Machine_A.msg_registers.map embRegister := msgRegisters_eq
theorem cap_register_eq :
    Fl4SpecA64.cap_register = embRegister Machine_A.cap_register := rfl
theorem badge_register_eq :
    Fl4SpecA64.badge_register = embRegister Machine_A.badge_register := rfl
theorem frame_registers_eq :
    Fl4SpecA64.frame_registers = Machine_A.frame_registers.map embRegister := frameRegisters_eq
theorem gp_registers_eq :
    Fl4SpecA64.gp_registers = Machine_A.gp_registers.map embRegister := gpRegisters_eq
theorem exception_message_eq :
    Fl4SpecA64.exception_message = Machine_A.exception_message.map embRegister := exceptionMessage_eq
theorem syscall_message_eq :
    Fl4SpecA64.syscall_message = Machine_A.syscall_message.map embRegister := syscallMessage_eq
theorem asidHighBits_eq : Fl4SpecA64.asidHighBits = MiscMachine_A.asid_high_bits := rfl
theorem asidLowBits_eq : Fl4SpecA64.asidLowBits = MiscMachine_A.asid_low_bits := rfl
theorem asidBits_eq : Fl4SpecA64.asidBits = MiscMachine_A.asid_bits := rfl
theorem ipaSize_eq : Fl4SpecA64.ipaSize = MiscMachine_A.ipa_size := rfl

/-! ## MachineOps & UserMonad Equivalence Theorems -/

section MachineOpsEquiv
variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}

theorem loadWord_equiv (p : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.loadWord p) (Fl4SpecA64.loadWord p) := by
  unfold MachineOps.loadWord Fl4SpecA64.loadWord
  refine mrel_bind (mrel_gets fun msH msL hms => hms.underlyingMemory_eq.symm) ?_
  rintro mH mL rfl
  refine mrel_kbind (mrel_assert ?_) (mrel_return ?_)
  · have hm : Fl4SpecA64.mask (w := 64) 3 = 7#64 := by decide
    simp [holEq_eq_true, holWordAnd, holWordMask, hm, HolZero.zeroVal, HolNumeral.ofNatVal]
  · rfl

theorem storeWord_equiv (p w : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.storeWord p w) (Fl4SpecA64.storeWord p w) := by
  unfold MachineOps.storeWord Fl4SpecA64.storeWord
  refine mrel_kbind (mrel_assert ?_) (mrel_modify ?_)
  · have hm : Fl4SpecA64.mask (w := 64) 3 = 7#64 := by decide
    simp [holEq_eq_true, holWordAnd, holWordMask, hm, HolZero.zeroVal, HolNumeral.ofNatVal]
  · intro msH msL hms
    refine { hms with underlyingMemory_eq := ?_ }
    simp only [MachineTypes.machine_state.underlying_memory_update, holListFold,
      holFunUpd_eq, holOfInt, holIntToNat,
      holNth, holTheOpt, HolZero.zeroVal, HolNumeral.ofNatVal, HolAdd.addVal, HolSub.subVal]
    rw [hms.underlyingMemory_eq]
    have hupto : holListUpto (0 : Int) (Int.ofNat 7) = Fl4SpecA64.intUpto 0 7 := by
      simp [holListUpto, Fl4SpecA64.intUpto]
    have hwr : holWordRsplit (m := 8) w = Fl4SpecA64.wordRsplit (m := 8) w := rfl
    rw [hupto, hwr]
    have hlen : (Fl4SpecA64.wordRsplit (m := 8) w).length = 8 := by
      simp [Fl4SpecA64.wordRsplit]
    have hstep : ∀ (m : Word → Word8) (a : Int),
        Function.update m (p + BitVec.ofInt 64 a)
          ((Fl4SpecA64.wordRsplit (m := 8) w).getD (7 - a.toNat) 0) =
        @Function.update Word (fun _ => Word8) (Classical.decEq Word) m
          (BitVec.add p (BitVec.ofInt 64 a))
          (match (Fl4SpecA64.wordRsplit (m := 8) w)[Nat.sub 7 a.toNat]? with
           | some v => v | none => holUndefined) := by
      intro m a
      have hx : 7 - a.toNat < (Fl4SpecA64.wordRsplit (m := 8) w).length := by rw [hlen]; omega
      have hget : (Fl4SpecA64.wordRsplit (m := 8) w).getD (7 - a.toNat) 0 =
          match (Fl4SpecA64.wordRsplit (m := 8) w)[Nat.sub 7 a.toNat]? with
          | some v => v | none => holUndefined := by
        simp [List.getD, List.getElem?_eq_getElem hx]
      rw [hget]; funext k; simp [Function.update]
    have hfold : ∀ (is : List Int) (m : Word → Word8),
        List.foldl (fun m a => Function.update m (p + BitVec.ofInt 64 a)
          ((Fl4SpecA64.wordRsplit (m := 8) w).getD (7 - a.toNat) 0)) m is =
        List.foldl (fun m a => @Function.update Word (fun _ => Word8) (Classical.decEq Word) m
          (BitVec.add p (BitVec.ofInt 64 a))
          (match (Fl4SpecA64.wordRsplit (m := 8) w)[Nat.sub 7 a.toNat]? with
           | some v => v | none => holUndefined)) m is := by
      intro is m; simp only [hstep]
    exact hfold (Fl4SpecA64.intUpto 0 7) msH.underlying_memory

theorem getMemoryRegions_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq
      MachineOps.getMemoryRegions Fl4SpecA64.getMemoryRegions := by
  unfold MachineOps.getMemoryRegions Fl4SpecA64.getMemoryRegions
  rw [ho.memoryRegions_eq]; exact mrel_return rfl

theorem storeWordVM_equiv (w p : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.storeWordVM w p) (Fl4SpecA64.storeWordVM w p) := mrel_return rfl

theorem configureTimer_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) (FunRel embIrq)
      MachineOps.configureTimer Fl4SpecA64.configureTimer := by
  unfold MachineOps.configureTimer Fl4SpecA64.configureTimer
  exact mrel_kbind (mrel_machineOpLift ho.configureTimerImpl_rel)
    (mrel_gets fun msH msL hms => ho.configureTimerVal_eq msH msL hms)

theorem getCurrentTime_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq
      MachineOps.getCurrentTime Fl4SpecA64.getCurrentTime := by
  unfold MachineOps.getCurrentTime Fl4SpecA64.getCurrentTime
  refine mrel_kbind (mrel_modify fun msH msL hms => by
    refine { hms with timeState_eq := ?_ }
    simp [MachineTypes.machine_state.time_state_update, HolAdd.addVal, HolOne.oneVal, hms.timeState_eq]) ?_
  refine mrel_bind (mrel_gets (Ra := Eq) fun msH msL hms => by
    simp [hms.timeState_eq, ho.timeOracle_eq]) ?_
  rintro pH pL rfl
  refine mrel_bind (mrel_gets fun msH msL hms => hms.lastMachineTime_eq.symm) ?_
  rintro lH lL rfl
  refine mrel_bind (mrel_return (Ra := Eq) rfl) ?_
  rintro lnH lnL rfl
  refine mrel_bind (mrel_return (Ra := Eq) ?_) ?_
  · simp [holMin, HolOrd.leVal, holUnsigned, HolNeg.negVal, HolAdd.addVal, HolOne.oneVal,
      getCurrentTimeBuffer_eq ho]; rfl
  rintro cH cL rfl
  refine mrel_kbind (mrel_modify fun msH msL hms => { hms with lastMachineTime_eq := rfl }) ?_
  exact mrel_return rfl

theorem setDeadline_equiv (ho : OpaqueRel RestRel) (d : Word64) :
    MRel (MachineStateRel RestRel) Eq (MachineOps.setDeadline d) (Fl4SpecA64.setDeadline d) :=
  mrel_machineOpLift (ho.setDeadlineImpl_rel d)

theorem initTimer_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.initTimer Fl4SpecA64.initTimer :=
  mrel_machineOpLift ho.initTimerImpl_rel

theorem resetTimer_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.resetTimer Fl4SpecA64.resetTimer :=
  mrel_machineOpLift ho.resetTimerImpl_rel

theorem debugPrint_equiv (m : List Unit) :
    MRel (MachineStateRel RestRel) Eq (MachineOps.debugPrint m) (Fl4SpecA64.debugPrint m) :=
  mrel_return rfl

theorem setIRQTrigger_equiv (ho : OpaqueRel RestRel) (irq : BitVec 9) (t : Bool) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.setIRQTrigger irq t) (Fl4SpecA64.setIRQTrigger (embIrq irq) t) :=
  mrel_machineOpLift (ho.setIRQTriggerImpl_rel irq t)

theorem getActiveIRQ_equiv (ho : OpaqueRel RestRel) (inK : Bool) :
    MRel (MachineStateRel RestRel) (OptRel (FunRel embIrq))
      (MachineOps.getActiveIRQ inK) (Fl4SpecA64.getActiveIRQ inK) := by
  unfold MachineOps.getActiveIRQ Fl4SpecA64.getActiveIRQ
  refine mrel_bind (mrel_gets (Ra := fun mH mL => ∀ i, mL (embIrq i) = mH i)
    fun msH msL hms => hms.irqMasks_eq) ?_
  intro mH mL hm
  refine mrel_kbind (mrel_modify fun msH msL hms => by
    refine { hms with irqState_eq := ?_ }
    simp [MachineTypes.machine_state.irq_state_update, HolAdd.addVal, HolOne.oneVal, hms.irqState_eq]) ?_
  refine mrel_bind (mrel_gets (Ra := FunRel embIrq) fun msH msL hms => by
    simp [hms.irqState_eq, ho.irqOracle_eq]) ?_
  rintro aH aL rfl
  refine mrel_if ?_ (fun _ => mrel_return trivial) (fun _ => mrel_return rfl)
  simp only [holDisj_eq_true, holConj_eq_true, holMember_eq_true, hm,
    MachineOps.non_kernel_IRQs, Fl4SpecA64.nonKernelIRQs, holInsert_eq,
    HolCompleteLattice.holBot, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, or_false,
    irqVGICMaintenance_eq, irqVTimerEvent_eq, embIrq_eq_iff]

theorem maskInterrupt_equiv (m : Bool) (irq : BitVec 9) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.maskInterrupt m irq) (Fl4SpecA64.maskInterrupt m (embIrq irq)) := by
  unfold MachineOps.maskInterrupt Fl4SpecA64.maskInterrupt
  refine mrel_modify fun msH msL hms => { hms with irqMasks_eq := fun i => ?_ }
  simp only [MachineTypes.machine_state.irq_masks_update, holFunUpd_eq]
  by_cases hi : i = irq
  · subst hi; simp [Function.update]
  · have hi' : embIrq i ≠ embIrq irq := fun h => hi (embIrq_injective h)
    simp [Function.update, hi, hi', hms.irqMasks_eq i]

theorem ackInterrupt_equiv (irq : BitVec 9) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.ackInterrupt irq) (Fl4SpecA64.ackInterrupt (embIrq irq)) := mrel_return rfl

theorem ackDeadlineIRQ_equiv :
    MRel (MachineStateRel RestRel) Eq
      MachineOps.ackDeadlineIRQ Fl4SpecA64.ackDeadlineIRQ := mrel_return rfl

theorem setInterruptMode_equiv (irq : BitVec 9) (l p : Bool) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.setInterruptMode irq l p) (Fl4SpecA64.setInterruptMode (embIrq irq) l p) :=
  mrel_return rfl

theorem sendSGI_equiv (ho : OpaqueRel RestRel) (a b : Word) :
    MRel (MachineStateRel RestRel) Eq (MachineOps.sendSGI a b) (Fl4SpecA64.sendSGI a b) :=
  mrel_machineOpLift (ho.sendSGIImpl_rel a b)

theorem deactivateInterrupt_equiv (hc : ConfigRel) (irq : BitVec 9) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.deactivateInterrupt irq) (Fl4SpecA64.deactivateInterrupt (embIrq irq)) := by
  unfold MachineOps.deactivateInterrupt Fl4SpecA64.deactivateInterrupt
  exact mrel_kbind (mrel_assert (by rw [hc.configArmGicV3_eq])) (maskInterrupt_equiv false irq)

-- UserMonad ops
theorem getRegister_equiv (r : MachineTypes.register) :
    MRel (FunRel embUserContext) Eq
      (MachineOps.getRegister r) (Fl4SpecA64.getRegister (embRegister r)) := by
  unfold MachineOps.getRegister Fl4SpecA64.getRegister
  refine mrel_gets fun ucH ucL huc => ?_
  cases ucH; subst huc
  simp [embUserContext, MachineOps.user_context.user_regs, MachineOps.case_user_context]

theorem setRegister_equiv (r : MachineTypes.register) (v : Word) :
    MRel (FunRel embUserContext) Eq
      (MachineOps.setRegister r v) (Fl4SpecA64.setRegister (embRegister r) v) := by
  unfold MachineOps.setRegister Fl4SpecA64.setRegister
  refine mrel_modify fun ucH ucL huc => ?_
  cases ucH; subst huc
  simp [FunRel, embUserContext, holFunUpd_eq,
    MachineOps.user_context.user_regs, MachineOps.user_context.user_fpu_state,
    MachineOps.case_user_context]

theorem getRestartPC_equiv :
    MRel (FunRel embUserContext) Eq MachineOps.getRestartPC Fl4SpecA64.getRestartPC :=
  getRegister_equiv .FaultIP

theorem setNextPC_equiv (v : Word) :
    MRel (FunRel embUserContext) Eq (MachineOps.setNextPC v) (Fl4SpecA64.setNextPC v) :=
  setRegister_equiv .NextIP v

theorem getFPUState_equiv :
    MRel (FunRel embUserContext) (FunRel embFpuState)
      MachineOps.getFPUState Fl4SpecA64.getFPUState := by
  unfold MachineOps.getFPUState Fl4SpecA64.getFPUState
  refine mrel_gets fun ucH ucL huc => ?_
  cases ucH; subst huc; rfl

theorem setFPUState_equiv (fc : MachineTypes.fpu_state) :
    MRel (FunRel embUserContext) Eq
      (MachineOps.setFPUState fc) (Fl4SpecA64.setFPUState (embFpuState fc)) := by
  unfold MachineOps.setFPUState Fl4SpecA64.setFPUState
  refine mrel_modify fun ucH ucL huc => ?_
  cases ucH; subst huc; rfl

-- FPU, fault regs, control regs, GIC, VCPU, cache, clearMemory, VSpace, SMC
theorem enableFpuEL01_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.enableFpuEL01 Fl4SpecA64.enableFpuEL01 := by
  unfold MachineOps.enableFpuEL01 Fl4SpecA64.enableFpuEL01
  refine mrel_kbind (mrel_modify fun msH msL hms => { hms with vcpuState_eq := ?_ }) (mrel_machineOpLift ho.enableFpuEL01Impl_rel)
  simp only [hms.vcpuState_eq, embVcpuState, MachineTypes.machine_state.vcpu_state_update,
    MachineTypes.vcpu_state.vcpu_regs_update, holFunUpd_eq, embVcpuRegs_update,
    ho.enableFpuEL01Val_eq]
  rfl

theorem readFpuState_equiv :
    MRel (MachineStateRel RestRel) (FunRel embFpuState)
      MachineOps.readFpuState Fl4SpecA64.readFpuState := by
  unfold MachineOps.readFpuState Fl4SpecA64.readFpuState
  exact mrel_kbind (mrel_stateAssert fun msH msL hms => by simp [hms.fpuEnabled_eq])
    (mrel_gets fun msH msL hms => hms.fpuState_eq)

theorem writeFpuState_equiv (ho : OpaqueRel RestRel) (fpu : MachineTypes.fpu_state) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.writeFpuState fpu) (Fl4SpecA64.writeFpuState (embFpuState fpu)) := by
  unfold MachineOps.writeFpuState Fl4SpecA64.writeFpuState
  refine mrel_kbind (mrel_stateAssert fun msH msL hms => by simp [hms.fpuEnabled_eq]) ?_
  refine mrel_kbind (mrel_modify fun msH msL hms => { hms with fpuState_eq := rfl }) ?_
  exact mrel_machineOpLift (ho.writeFpuStateImpl_rel fpu)

theorem enableFpu_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.enableFpu Fl4SpecA64.enableFpu :=
  mrel_kbind (mrel_machineOpLift ho.enableFpuImpl_rel)
    (mrel_modify fun _msH _msL hms => { hms with fpuEnabled_eq := rfl })

theorem disableFpu_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.disableFpu Fl4SpecA64.disableFpu :=
  mrel_kbind (mrel_machineOpLift ho.disableFpuImpl_rel)
    (mrel_modify fun _msH _msL hms => { hms with fpuEnabled_eq := rfl })

theorem isFpuEnable_equiv :
    MRel (MachineStateRel RestRel) Eq MachineOps.isFpuEnable Fl4SpecA64.isFpuEnable :=
  mrel_gets fun _msH _msL hms => hms.fpuEnabled_eq.symm

theorem getFAR_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.getFAR Fl4SpecA64.getFAR :=
  mrel_gets fun msH msL hms => (ho.FARVal_eq msH msL hms).symm

theorem getDFSR_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.getDFSR Fl4SpecA64.getDFSR :=
  mrel_gets fun msH msL hms => (ho.DFSRVal_eq msH msL hms).symm

theorem getIFSR_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.getIFSR Fl4SpecA64.getIFSR :=
  mrel_gets fun msH msL hms => (ho.IFSRVal_eq msH msL hms).symm

theorem getHSR_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.getHSR Fl4SpecA64.getHSR :=
  mrel_gets fun msH msL hms => (ho.HSRVal_eq msH msL hms).symm

theorem getESR_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.getESR Fl4SpecA64.getESR :=
  mrel_gets fun msH msL hms => (ho.ESRVal_eq msH msL hms).symm

theorem getSCTLR_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.getSCTLR Fl4SpecA64.getSCTLR :=
  mrel_gets fun msH msL hms => (ho.SCTLRVal_eq msH msL hms).symm

theorem setHCR_equiv (ho : OpaqueRel RestRel) (w : Word) :
    MRel (MachineStateRel RestRel) Eq (MachineOps.setHCR w) (Fl4SpecA64.setHCR w) :=
  mrel_machineOpLift (ho.setHCRImpl_rel w)

theorem setSCTLR_equiv (ho : OpaqueRel RestRel) (w : Word) :
    MRel (MachineStateRel RestRel) Eq (MachineOps.setSCTLR w) (Fl4SpecA64.setSCTLR w) := by
  unfold MachineOps.setSCTLR Fl4SpecA64.setSCTLR
  refine mrel_kbind (mrel_modify fun msH msL hms => { hms with vcpuState_eq := ?_ }) (mrel_machineOpLift (ho.setSCTLRImpl_rel w))
  simp only [hms.vcpuState_eq, embVcpuState, MachineTypes.machine_state.vcpu_state_update,
    MachineTypes.vcpu_state.vcpu_regs_update, holFunUpd_eq, embVcpuRegs_update, ho.setSCTLRVal_eq]
  rfl

theorem writeTCR_equiv (ho : OpaqueRel RestRel) (w : Word) :
    MRel (MachineStateRel RestRel) Eq (MachineOps.writeTCR w) (Fl4SpecA64.writeTCR w) := by
  unfold MachineOps.writeTCR Fl4SpecA64.writeTCR
  refine mrel_kbind (mrel_modify fun msH msL hms => { hms with vcpuState_eq := ?_ }) (mrel_machineOpLift (ho.writeTCRImpl_rel w))
  simp only [hms.vcpuState_eq, embVcpuState, MachineTypes.machine_state.vcpu_state_update,
    MachineTypes.vcpu_state.vcpu_regs_update, holFunUpd_eq, embVcpuRegs_update, ho.writeTCRVal_eq]
  rfl

theorem addressTranslateS1_equiv (ho : OpaqueRel RestRel) (w : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.addressTranslateS1 w) (Fl4SpecA64.addressTranslateS1 w) :=
  mrel_kbind (mrel_machineOpLift (ho.addressTranslateS1Impl_rel w))
    (mrel_gets fun msH msL hms => (ho.addressTranslateS1Val_eq w msH msL hms).symm)

theorem getGicVcpuCtrlHcr_equiv :
    MRel (MachineStateRel RestRel) Eq MachineOps.get_gic_vcpu_ctrl_hcr Fl4SpecA64.getGicVcpuCtrlHcr :=
  mrel_gets fun msH msL hms => by simp [hms.vcpuState_eq, embVcpuState, embGicVcpuInterface]

theorem setGicVcpuCtrlHcr_equiv (ho : OpaqueRel RestRel) (w : Word32) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.set_gic_vcpu_ctrl_hcr w) (Fl4SpecA64.setGicVcpuCtrlHcr w) := by
  unfold MachineOps.set_gic_vcpu_ctrl_hcr Fl4SpecA64.setGicVcpuCtrlHcr
  refine mrel_kbind (mrel_modify fun msH msL hms => { hms with vcpuState_eq := ?_ })
    (mrel_machineOpLift (ho.setGicVcpuCtrlHcrImpl_rel w))
  simp [hms.vcpuState_eq, embVcpuState, embGicVcpuInterface,
    MachineTypes.machine_state.vcpu_state_update, MachineTypes.vcpu_state.vcpu_vgic_update,
    MachineTypes.gic_vcpu_interface.vgic_hcr_update]

theorem getGicVcpuCtrlVmcr_equiv :
    MRel (MachineStateRel RestRel) Eq MachineOps.get_gic_vcpu_ctrl_vmcr Fl4SpecA64.getGicVcpuCtrlVmcr :=
  mrel_gets fun msH msL hms => by simp [hms.vcpuState_eq, embVcpuState, embGicVcpuInterface]

theorem setGicVcpuCtrlVmcr_equiv (ho : OpaqueRel RestRel) (w : Word32) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.set_gic_vcpu_ctrl_vmcr w) (Fl4SpecA64.setGicVcpuCtrlVmcr w) := by
  unfold MachineOps.set_gic_vcpu_ctrl_vmcr Fl4SpecA64.setGicVcpuCtrlVmcr
  refine mrel_kbind (mrel_modify fun msH msL hms => { hms with vcpuState_eq := ?_ })
    (mrel_machineOpLift (ho.setGicVcpuCtrlVmcrImpl_rel w))
  simp [hms.vcpuState_eq, embVcpuState, embGicVcpuInterface,
    MachineTypes.machine_state.vcpu_state_update, MachineTypes.vcpu_state.vcpu_vgic_update,
    MachineTypes.gic_vcpu_interface.vgic_vmcr_update]

theorem getGicVcpuCtrlApr_equiv :
    MRel (MachineStateRel RestRel) Eq MachineOps.get_gic_vcpu_ctrl_apr Fl4SpecA64.getGicVcpuCtrlApr :=
  mrel_gets fun msH msL hms => by simp [hms.vcpuState_eq, embVcpuState, embGicVcpuInterface]

theorem setGicVcpuCtrlApr_equiv (ho : OpaqueRel RestRel) (w : Word32) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.set_gic_vcpu_ctrl_apr w) (Fl4SpecA64.setGicVcpuCtrlApr w) := by
  unfold MachineOps.set_gic_vcpu_ctrl_apr Fl4SpecA64.setGicVcpuCtrlApr
  refine mrel_kbind (mrel_modify fun msH msL hms => { hms with vcpuState_eq := ?_ })
    (mrel_machineOpLift (ho.setGicVcpuCtrlAprImpl_rel w))
  simp [hms.vcpuState_eq, embVcpuState, embGicVcpuInterface,
    MachineTypes.machine_state.vcpu_state_update, MachineTypes.vcpu_state.vcpu_vgic_update,
    MachineTypes.gic_vcpu_interface.vgic_apr_update]

theorem getGicVcpuCtrlVtr_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.get_gic_vcpu_ctrl_vtr Fl4SpecA64.getGicVcpuCtrlVtr :=
  mrel_gets fun msH msL hms => (ho.gicVcpuCtrlVtrVal_eq msH msL hms).symm

theorem setGicVcpuCtrlVtr_equiv (ho : OpaqueRel RestRel) (w : Word32) :
    MRel (MachineStateRel RestRel) Eq (MachineOps.set_gic_vcpu_ctrl_vtr w) (Fl4SpecA64.setGicVcpuCtrlVtr w) :=
  mrel_machineOpLift (ho.setGicVcpuCtrlVtrImpl_rel w)

theorem getGicVcpuCtrlMisr_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.get_gic_vcpu_ctrl_misr Fl4SpecA64.getGicVcpuCtrlMisr :=
  mrel_gets fun msH msL hms => (ho.gicVcpuCtrlMisrVal_eq msH msL hms).symm

theorem getGicVcpuCtrlEisr0_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.get_gic_vcpu_ctrl_eisr0 Fl4SpecA64.getGicVcpuCtrlEisr0 :=
  mrel_gets fun msH msL hms => (ho.gicVcpuCtrlEisr0Val_eq msH msL hms).symm

theorem getGicVcpuCtrlEisr1_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.get_gic_vcpu_ctrl_eisr1 Fl4SpecA64.getGicVcpuCtrlEisr1 :=
  mrel_gets fun msH msL hms => (ho.gicVcpuCtrlEisr1Val_eq msH msL hms).symm

theorem getGicVcpuCtrlLr_equiv (ho : OpaqueRel RestRel) (n : Word) :
    MRel (MachineStateRel RestRel) Eq (MachineOps.get_gic_vcpu_ctrl_lr n) (Fl4SpecA64.getGicVcpuCtrlLr n) :=
  mrel_kbind (mrel_machineOpLift (ho.getGicVcpuCtrlLrImpl_rel n))
    (mrel_gets fun msH msL hms => by simp [hms.vcpuState_eq, embVcpuState, embGicVcpuInterface, holUnsigned])

theorem setGicVcpuCtrlLr_equiv (ho : OpaqueRel RestRel) (n w : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.set_gic_vcpu_ctrl_lr n w) (Fl4SpecA64.setGicVcpuCtrlLr n w) := by
  unfold MachineOps.set_gic_vcpu_ctrl_lr Fl4SpecA64.setGicVcpuCtrlLr
  refine mrel_kbind (mrel_modify fun msH msL hms => { hms with vcpuState_eq := ?_ })
    (mrel_machineOpLift (ho.setGicVcpuCtrlLrImpl_rel n w))
  simp only [hms.vcpuState_eq, embVcpuState, embGicVcpuInterface, holFunUpd_eq, holUnsigned,
    Fl4SpecA64.unat, MachineTypes.machine_state.vcpu_state_update,
    MachineTypes.vcpu_state.vcpu_vgic_update, MachineTypes.gic_vcpu_interface.vgic_lr_update]
  congr 2; funext k; simp [Function.update]

theorem checkExportArchTimer_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq
      MachineOps.check_export_arch_timer Fl4SpecA64.checkExportArchTimer := by
  unfold MachineOps.check_export_arch_timer Fl4SpecA64.checkExportArchTimer
  refine mrel_kbind (mrel_modify fun msH msL hms => { hms with vcpuState_eq := ?_ })
    (mrel_machineOpLift ho.checkExportArchTimerImpl_rel)
  simp only [hms.vcpuState_eq, embVcpuState, MachineTypes.machine_state.vcpu_state_update,
    MachineTypes.vcpu_state.vcpu_regs_update, holFunUpd_eq, embVcpuRegs_update,
    ho.checkExportArchTimerVal_eq]
  rfl

theorem readVCPUHardwareReg_equiv (r : MachineTypes.vcpureg) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.readVCPUHardwareReg r) (Fl4SpecA64.readVCPUHardwareReg (embVCPUReg r)) :=
  mrel_gets fun msH msL hms => by simp [hms.vcpuState_eq, embVcpuState]

theorem writeVCPUHardwareReg_equiv (ho : OpaqueRel RestRel) (r : MachineTypes.vcpureg) (v : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.writeVCPUHardwareReg r v) (Fl4SpecA64.writeVCPUHardwareReg (embVCPUReg r) v) := by
  unfold MachineOps.writeVCPUHardwareReg Fl4SpecA64.writeVCPUHardwareReg
  refine mrel_kbind (mrel_modify fun msH msL hms => { hms with vcpuState_eq := ?_ })
    (mrel_machineOpLift (ho.writeVCPUHardwareRegImpl_rel r v))
  simp only [hms.vcpuState_eq, embVcpuState, MachineTypes.machine_state.vcpu_state_update,
    MachineTypes.vcpu_state.vcpu_regs_update, holFunUpd_eq, embVcpuRegs_update]

theorem initL2Cache_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.initL2Cache Fl4SpecA64.initL2Cache :=
  mrel_machineOpLift ho.initL2CacheImpl_rel

theorem isb_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.isb Fl4SpecA64.isb :=
  mrel_machineOpLift ho.isbImpl_rel

theorem dsb_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.dsb Fl4SpecA64.dsb :=
  mrel_machineOpLift ho.dsbImpl_rel

theorem invalidateTranslationASID_equiv (ho : OpaqueRel RestRel) (a : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.invalidateTranslationASID a) (Fl4SpecA64.invalidateTranslationASID a) :=
  mrel_machineOpLift (ho.invalidateTranslationASIDImpl_rel a)

theorem invalidateTranslationSingle_equiv (ho : OpaqueRel RestRel) (r : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.invalidateTranslationSingle r) (Fl4SpecA64.invalidateTranslationSingle r) :=
  mrel_machineOpLift (ho.invalidateTranslationSingleImpl_rel r)

theorem cleanByVA_PoU_equiv (ho : OpaqueRel RestRel) (v p : Word) :
    MRel (MachineStateRel RestRel) Eq (MachineOps.cleanByVA_PoU v p) (Fl4SpecA64.cleanByVA_PoU v p) :=
  mrel_machineOpLift (ho.cleanByVA_PoUImpl_rel v p)

theorem cleanInvalidateCacheRange_RAM_equiv (ho : OpaqueRel RestRel) (a b c : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.cleanInvalidateCacheRange_RAM a b c) (Fl4SpecA64.cleanInvalidateCacheRange_RAM a b c) :=
  mrel_machineOpLift (ho.cleanInvalidateCacheRange_RAMImpl_rel a b c)

theorem cleanCacheRange_RAM_equiv (ho : OpaqueRel RestRel) (a b c : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.cleanCacheRange_RAM a b c) (Fl4SpecA64.cleanCacheRange_RAM a b c) :=
  mrel_machineOpLift (ho.cleanCacheRange_RAMImpl_rel a b c)

theorem cleanCacheRange_PoU_equiv (ho : OpaqueRel RestRel) (a b c : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.cleanCacheRange_PoU a b c) (Fl4SpecA64.cleanCacheRange_PoU a b c) :=
  mrel_machineOpLift (ho.cleanCacheRange_PoUImpl_rel a b c)

theorem invalidateCacheRange_RAM_equiv (ho : OpaqueRel RestRel) (a b c : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.invalidateCacheRange_RAM a b c) (Fl4SpecA64.invalidateCacheRange_RAM a b c) :=
  mrel_machineOpLift (ho.invalidateCacheRange_RAMImpl_rel a b c)

theorem invalidateCacheRange_I_equiv (ho : OpaqueRel RestRel) (a b c : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.invalidateCacheRange_I a b c) (Fl4SpecA64.invalidateCacheRange_I a b c) :=
  mrel_machineOpLift (ho.invalidateCacheRange_IImpl_rel a b c)

theorem invalidate_I_PoU_equiv (ho : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.invalidate_I_PoU Fl4SpecA64.invalidate_I_PoU :=
  mrel_machineOpLift ho.invalidate_I_PoUImpl_rel

theorem branchFlushRange_equiv (ho : OpaqueRel RestRel) (a b c : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.branchFlushRange a b c) (Fl4SpecA64.branchFlushRange a b c) :=
  mrel_machineOpLift (ho.branchFlushRangeImpl_rel a b c)

theorem clearMemory_equiv (ptr : Word) (bytelength : Nat) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.clearMemory ptr bytelength) (Fl4SpecA64.clearMemory ptr bytelength) := by
  unfold MachineOps.clearMemory Fl4SpecA64.clearMemory
  rw [holUptoEnumStep_eq]
  refine mrel_mapMx (fun a b hab => by subst hab; exact storeWord_equiv a 0) (listRel_eq _)

theorem clearMemoryVM_equiv (ptr : Word) (bits : Nat) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.clearMemoryVM ptr bits) (Fl4SpecA64.clearMemoryVM ptr bits) := mrel_return rfl

theorem initMemory_equiv (ptr : Word) (bytelength : Nat) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.initMemory ptr bytelength) (Fl4SpecA64.initMemory ptr bytelength) :=
  clearMemory_equiv ptr bytelength

theorem freeMemory_equiv (ptr : Word) (bits : Nat) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.freeMemory ptr bits) (Fl4SpecA64.freeMemory ptr bits) := by
  unfold MachineOps.freeMemory Fl4SpecA64.freeMemory
  rw [holUptoEnumStep_eq]
  have hpow : HolPow.powVal (HolNumeral.ofNatVal (α := BitVec 64) 2) bits = (2 : Word) ^ bits := by
    apply BitVec.eq_of_toNat_eq
    simp [HolPow.powVal, HolNumeral.ofNatVal, BitVec.toNat_pow]
  have harg :
      Fl4SpecA64.uptoEnumStep ptr (HolAdd.addVal ptr Machine_Word_64_Basics.word_size)
        (HolSub.subVal (HolAdd.addVal ptr (HolPow.powVal (HolNumeral.ofNatVal (α := BitVec 64) 2) bits))
          (HolOne.oneVal (α := BitVec 64))) =
      Fl4SpecA64.uptoEnumStep ptr (ptr + BitVec.ofNat 64 wordSize) (ptr + 2 ^ bits - 1) := by
    rw [hpow]; rfl
  rw [harg]
  exact mrel_mapMx (fun a b hab => by subst hab; exact storeWord_equiv a 0) (listRel_eq _)

theorem setVSpaceRoot_equiv (ho : OpaqueRel RestRel) (pt : Paddr) (asid : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.setVSpaceRoot pt asid) (Fl4SpecA64.setVSpaceRoot pt asid) :=
  mrel_machineOpLift (ho.setVSpaceRootImpl_rel pt asid)

theorem doSMC_mop_equiv (ho : OpaqueRel RestRel) (args : EightTuple Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.doSMC_mop args) (Fl4SpecA64.doSMC_mop args) :=
  mrel_kbind (mrel_machineOpLift (ho.doSMC_mopImpl_rel args))
    (mrel_gets fun msH msL hms => (ho.doSMC_mopVal_eq args msH msL hms).symm)

end MachineOpsEquiv

end
end L4vRefA64.Equiv.Machine
