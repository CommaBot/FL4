import L4vRefX64.Spec.Aligned
import L4vRefX64.Spec.More_Word_Operations
import L4vRefX64.Rel.State

namespace L4vRefX64.Equiv.Machine

open L4vRefX64.Prim
open L4vRefX64.Rel
open L4vRefX64.Spec
open Fl4Spec
open Classical

noncomputable section

variable {RestRel : MachineTypes.machine_state_rest → Fl4Spec.MachineStateRest → Prop}

theorem usToTicks_eq (hop : OpaqueRel RestRel) (us : Fl4Spec.Ticks) :
    Fl4Spec.usToTicks us = Time.us_to_ticks us := by
  unfold Fl4Spec.usToTicks Time.us_to_ticks
  rw [hop.ticksPerTimerUnit_eq, hop.timerUnit_eq]
  rfl

theorem ticksToUs_eq (hop : OpaqueRel RestRel) (t : Fl4Spec.Ticks) :
    Fl4Spec.ticksToUs t = Time.ticks_to_us t := by
  unfold Fl4Spec.ticksToUs Time.ticks_to_us
  rw [hop.ticksPerTimerUnit_eq, hop.timerUnit_eq]
  rfl

theorem MAX_PERIOD_eq (hop : OpaqueRel RestRel) :
    Fl4Spec.MAX_PERIOD = Time.MAX_PERIOD := by
  unfold Fl4Spec.MAX_PERIOD Time.MAX_PERIOD
  rw [hop.maxPeriodUs_eq]
  exact usToTicks_eq hop _

theorem MAX_RELEASE_TIME_eq (hop : OpaqueRel RestRel) :
    Fl4Spec.MAX_RELEASE_TIME = Time.MAX_RELEASE_TIME := by
  unfold Fl4Spec.MAX_RELEASE_TIME Time.MAX_RELEASE_TIME
  rw [MAX_PERIOD_eq hop]
  rfl

theorem getCurrentTime_equiv (hop : OpaqueRel RestRel) :
    MRel (MachineStateRel RestRel) Eq MachineOps.getCurrentTime Fl4Spec.getCurrentTime := by
  unfold MachineOps.getCurrentTime Fl4Spec.getCurrentTime
  refine mrel_kbind (mrel_modify fun msH msL hms => ?_) ?_
  · refine { hms with timeState_eq := ?_ }
    simp [MachineTypes.machine_state.time_state_update, HolAdd.addVal, HolOne.oneVal,
      hms.timeState_eq]
  refine mrel_bind (mrel_gets (Ra := Eq) fun msH msL hms => ?_) ?_
  · simp [holComp, hms.timeState_eq, hop.timeOracle_eq]
  rintro _ _ rfl
  refine mrel_bind (mrel_gets fun _ _ hms => hms.lastMachineTime_eq.symm) ?_
  rintro _ _ rfl
  refine mrel_bind (mrel_return (Ra := Eq) rfl) ?_
  rintro _ _ rfl
  refine mrel_bind (mrel_return (Ra := Eq) ?_) ?_
  · simp [holMin, HolOrd.leVal, holUnsigned, HolNeg.negVal, HolAdd.addVal, HolOne.oneVal,
      HolMul.mulVal, HolNumeral.ofNatVal, Fl4Spec.timeBufferConst, MAX_PERIOD_eq hop]
    rfl
  rintro _ _ rfl
  refine mrel_kbind (mrel_modify fun msH msL hms => { hms with lastMachineTime_eq := rfl }) ?_
  exact mrel_return rfl

theorem getActiveIRQ_equiv (hop : OpaqueRel RestRel) (inKernel : Bool) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.getActiveIRQ inKernel) (Fl4Spec.getActiveIRQ inKernel) := by
  unfold MachineOps.getActiveIRQ Fl4Spec.getActiveIRQ
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hms => hms.irqMasks_eq.symm) ?_
  rintro mask _ rfl
  refine mrel_kbind (mrel_modify fun msH msL hms => ?_) ?_
  · refine { hms with irqState_eq := ?_ }
    simp [MachineTypes.machine_state.irq_state_update, HolAdd.addVal, HolOne.oneVal,
      hms.irqState_eq]
  refine mrel_bind (mrel_gets (Ra := Eq) fun msH msL hms => ?_) ?_
  · simp [holComp, hms.irqState_eq, hop.irqOracle_eq]
  rintro irq _ rfl
  refine mrel_if ?_ (fun _ => mrel_return rfl) (fun _ => mrel_return rfl)
  simp [holDisj_eq_true, holConj_eq_true, holMember_eq_true,
    MachineOps.non_kernel_IRQs, Fl4Spec.nonKernelIRQs, HolCompleteLattice.holBot,
    HolNumeral.ofNatVal]

theorem maskInterrupt_equiv (masked : Bool) (irq : BitVec 8) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.maskInterrupt masked irq) (Fl4Spec.maskInterrupt masked irq) := by
  unfold MachineOps.maskInterrupt Fl4Spec.maskInterrupt
  refine mrel_modify fun msH msL hms => { hms with irqMasks_eq := ?_ }
  simp only [MachineTypes.machine_state.irq_masks_update, holFunUpd_eq, hms.irqMasks_eq]
  funext i
  by_cases h : i = irq
  · subst i
    simp
  · simp [Function.update, h]

theorem getRegister_equiv (reg : MachineTypes.register) :
    MRel (FunRel embUserContext) Eq (MachineOps.getRegister reg) (Fl4Spec.getRegister (embRegister reg)) := by
  unfold MachineOps.getRegister Fl4Spec.getRegister
  refine mrel_gets fun ctxH ctxL hctx => ?_
  subst ctxL
  cases ctxH
  simp [embUserContext, MachineOps.user_context.user_regs, MachineOps.case_user_context]

theorem setRegister_equiv (reg : MachineTypes.register) (value : Fl4Spec.Word) :
    MRel (FunRel embUserContext) Eq
      (MachineOps.setRegister reg value) (Fl4Spec.setRegister (embRegister reg) value) := by
  unfold MachineOps.setRegister Fl4Spec.setRegister
  refine mrel_modify fun ctxH ctxL hctx => ?_
  subst ctxL
  cases ctxH
  simp [FunRel, embUserContext, holFunUpd_eq,
    MachineOps.user_context.user_regs, MachineOps.user_context.user_fpu_state,
    MachineOps.case_user_context]
  symm
  exact fun_update_comp unembRegister_emb embRegister_unemb _ _ _

theorem wordSize_eq : Fl4Spec.wordSize = Machine_Word_64_Basics.word_size := rfl

theorem pageBitsForSize_eq (sz : MachineTypes.vmpage_size) :
    Fl4Spec.pageBitsForSize (embVMPageSize sz) = MachineTypes.pageBitsForSize sz := by
  cases sz <;> rfl

theorem ptrAdd_eq {w : Nat} (ptr : BitVec w) (n : Nat) :
    Fl4Spec.ptrAdd ptr n = More_Word_Operations.ptr_add ptr n := rfl

theorem holUptoEnum_bv_eq {w : Nat} (a b : BitVec w) :
    holUptoEnum a b = Fl4Spec.uptoEnum a b := by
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
  unfold holUptoEnum Fl4Spec.uptoEnum holListUpt
  rw [hfrom a, hfrom b]
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range'] at hk
  have hlt : k < 2 ^ w := by have := b.isLt; omega
  unfold holToEnum holNth holTheOpt
  simp [HolEnum.enumList, hlt]

theorem holUptoEnumStep_eq {w : Nat} (a b c : BitVec w) :
    holUptoEnumStep a b c = Fl4Spec.uptoEnumStep a b c := by
  unfold holUptoEnumStep Fl4Spec.uptoEnumStep
  rw [holUptoEnum_bv_eq]

theorem wordBits_eq : Fl4Spec.wordBits = Machine_Word_64_Basics.word_bits := rfl

theorem dataToCptr_eq (x : Word) : Fl4Spec.dataToCptr x = Machine_A.data_to_cptr x := rfl

theorem natToLen_eq (n : Nat) : Fl4Spec.natToLen n = Machine_A.nat_to_len n := rfl

theorem msg_info_register_eq :
    Fl4Spec.msg_info_register = embRegister Machine_A.msg_info_register := rfl

theorem msg_registers_eq :
    Fl4Spec.msg_registers = Machine_A.msg_registers.map embRegister := rfl

theorem badge_register_eq : Fl4Spec.badge_register = embRegister Machine_A.badge_register := rfl

theorem nextInstructionRegister_eq :
    Fl4Spec.nextInstructionRegister = embRegister MachineTypes.nextInstructionRegister := rfl

theorem faultRegister_eq : Fl4Spec.faultRegister = embRegister MachineTypes.faultRegister := rfl

theorem getRestartPC_equiv :
    MRel (FunRel embUserContext) Eq MachineOps.getRestartPC Fl4Spec.getRestartPC :=
  getRegister_equiv .FaultIP

theorem setNextPC_equiv (value : Word) :
    MRel (FunRel embUserContext) Eq (MachineOps.setNextPC value) (Fl4Spec.setNextPC value) :=
  setRegister_equiv .NextIP value

theorem loadWord_equiv (p : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.loadWord p) (Fl4Spec.loadWord p) := by
  unfold MachineOps.loadWord Fl4Spec.loadWord
  refine mrel_bind (mrel_gets fun msH msL hms => hms.underlyingMemory_eq.symm) ?_
  rintro mH mL rfl
  refine mrel_kbind (mrel_assert ?_) (mrel_return ?_)
  · have hm : Fl4Spec.mask (w := 64) 3 = 7#64 := by decide
    simp [holEq_eq_true, holWordAnd, holWordMask, hm, HolZero.zeroVal, HolNumeral.ofNatVal]
  · rfl

theorem storeWord_equiv (p w : Word) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.storeWord p w) (Fl4Spec.storeWord p w) := by
  unfold MachineOps.storeWord Fl4Spec.storeWord
  refine mrel_kbind (mrel_assert ?_) (mrel_modify ?_)
  · have hm : Fl4Spec.mask (w := 64) 3 = 7#64 := by decide
    simp [holEq_eq_true, holWordAnd, holWordMask, hm, HolZero.zeroVal, HolNumeral.ofNatVal]
  · intro msH msL hms
    refine { hms with underlyingMemory_eq := ?_ }
    simp only [MachineTypes.machine_state.underlying_memory_update, holListFold,
      holFunUpd_eq, holOfInt, holIntToNat,
      holNth, holTheOpt, HolZero.zeroVal, HolNumeral.ofNatVal, HolAdd.addVal, HolSub.subVal]
    rw [hms.underlyingMemory_eq]
    have hupto : holListUpto (0 : Int) (Int.ofNat 7) = Fl4Spec.intUpto 0 7 := by
      simp [holListUpto, Fl4Spec.intUpto]
    have hwr : holWordRsplit (m := 8) w = Fl4Spec.wordRsplit (m := 8) w := rfl
    rw [hupto, hwr]
    have hlen : (Fl4Spec.wordRsplit (m := 8) w).length = 8 := by
      simp [Fl4Spec.wordRsplit]
    have hstep : ∀ (m : Word → Word8) (a : Int),
        Function.update m (p + BitVec.ofInt 64 a)
          ((Fl4Spec.wordRsplit (m := 8) w).getD (7 - a.toNat) 0) =
        @Function.update Word (fun _ => Word8) (Classical.decEq Word) m
          (BitVec.add p (BitVec.ofInt 64 a))
          (match (Fl4Spec.wordRsplit (m := 8) w)[Nat.sub 7 a.toNat]? with
           | some v => v | none => holUndefined) := by
      intro m a
      have hx : 7 - a.toNat < (Fl4Spec.wordRsplit (m := 8) w).length := by rw [hlen]; omega
      have hget : (Fl4Spec.wordRsplit (m := 8) w).getD (7 - a.toNat) 0 =
          match (Fl4Spec.wordRsplit (m := 8) w)[Nat.sub 7 a.toNat]? with
          | some v => v | none => holUndefined := by
        simp [List.getD, List.getElem?_eq_getElem hx]
      rw [hget]; funext k; simp [Function.update]
    have hfold : ∀ (is : List Int) (m : Word → Word8),
        List.foldl (fun m a => Function.update m (p + BitVec.ofInt 64 a)
          ((Fl4Spec.wordRsplit (m := 8) w).getD (7 - a.toNat) 0)) m is =
        List.foldl (fun m a => @Function.update Word (fun _ => Word8) (Classical.decEq Word) m
          (BitVec.add p (BitVec.ofInt 64 a))
          (match (Fl4Spec.wordRsplit (m := 8) w)[Nat.sub 7 a.toNat]? with
           | some v => v | none => holUndefined)) m is := by
      intro is m; simp only [hstep]
    exact hfold (Fl4Spec.intUpto 0 7) msH.underlying_memory

theorem clearMemory_equiv (ptr : Word) (bytelength : Nat) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.clearMemory ptr bytelength) (Fl4Spec.clearMemory ptr bytelength) := by
  unfold MachineOps.clearMemory Fl4Spec.clearMemory
  rw [holUptoEnumStep_eq]
  refine mrel_mapMx (fun a b hab => by subst hab; exact storeWord_equiv a 0) (listRel_eq _)

theorem clearMemoryVM_equiv (ptr : Word) (bits : Nat) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.clearMemoryVM ptr bits) (Fl4Spec.clearMemoryVM ptr bits) := mrel_return rfl

theorem initMemory_equiv (ptr : Word) (bytelength : Nat) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.initMemory ptr bytelength) (Fl4Spec.initMemory ptr bytelength) :=
  clearMemory_equiv ptr bytelength

theorem freeMemory_equiv (ptr : Word) (bits : Nat) :
    MRel (MachineStateRel RestRel) Eq
      (MachineOps.freeMemory ptr bits) (Fl4Spec.freeMemory ptr bits) := by
  unfold MachineOps.freeMemory Fl4Spec.freeMemory
  rw [holUptoEnumStep_eq]
  have hpow : HolPow.powVal (HolNumeral.ofNatVal (α := BitVec 64) 2) bits = (2 : Word) ^ bits := by
    apply BitVec.eq_of_toNat_eq
    simp [HolPow.powVal, HolNumeral.ofNatVal, BitVec.toNat_pow]
  have harg :
      Fl4Spec.uptoEnumStep ptr (HolAdd.addVal ptr Machine_Word_64_Basics.word_size)
        (HolSub.subVal (HolAdd.addVal ptr (HolPow.powVal (HolNumeral.ofNatVal (α := BitVec 64) 2) bits))
          (HolOne.oneVal (α := BitVec 64))) =
      Fl4Spec.uptoEnumStep ptr (ptr + BitVec.ofNat 64 wordSize) (ptr + 2 ^ bits - 1) := by
    rw [hpow]; rfl
  rw [harg]
  exact mrel_mapMx (fun a b hab => by subst hab; exact storeWord_equiv a 0) (listRel_eq _)

theorem isAligned_iff {w : Nat} (x : BitVec w) (n : Nat) :
    Aligned.is_aligned x n = true ↔ Fl4Spec.isAligned x n := by
  have hdvd : ∀ a b : Int, holDvd a b = true ↔ a ∣ b := fun _ _ => by
    simp [holDvd, HolDvd.dvdVal]
  unfold Aligned.is_aligned Fl4Spec.isAligned
  simp only [holMapFun, hdvd, holWordRep, holId, HolPow.powVal, HolNumeral.ofNatVal,
    holWordTakeBit, HolTakeBit.takeBitVal]
  have hlt : x.toNat < 2 ^ w := x.isLt
  have hmod : (Int.ofNat x.toNat) % ((2 : Int) ^ w) = Int.ofNat x.toNat := by
    have : (Int.ofNat x.toNat) % Int.ofNat (2 ^ w) = Int.ofNat (x.toNat % 2 ^ w) := rfl
    rw [show ((2 : Int) ^ w) = Int.ofNat (2 ^ w) by norm_cast, this, Nat.mod_eq_of_lt hlt]
  rw [hmod, show (Int.ofNat 2) ^ n = Int.ofNat (2 ^ n) by norm_cast]
  exact Int.ofNat_dvd

end

end L4vRefX64.Equiv.Machine
