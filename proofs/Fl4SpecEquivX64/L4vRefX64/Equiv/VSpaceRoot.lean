import L4vRefX64.Equiv.ArchVSpace

namespace L4vRefX64.Equiv.VSpaceRoot

open L4vRefX64.Prim L4vRefX64.Spec L4vRefX64.Rel
open L4vRefX64.Equiv.KHeap L4vRefX64.Equiv.CSpaceAcc L4vRefX64.Equiv.IpcCancel
open Fl4Spec Classical

noncomputable section

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem asidLowBitsOf_eq (asid : Asid) :
    Fl4Spec.asidLowBitsOf asid = ArchVSpaceAcc_A.asid_low_bits_of asid := rfl

theorem asidHighBitsOf_cast (asid : Asid) :
    (Fl4Spec.asidHighBitsOf asid).setWidth 3 = ArchVSpaceAcc_A.asid_high_bits_of asid := by
  change ((asid >>> 9).setWidth 11).setWidth 3 = (asid >>> 9).setWidth 3
  apply BitVec.eq_of_toNat_eq
  simp

theorem asidHighBitsOf_lt (asid : Asid) (h : BaseAsid asid) :
    (Fl4Spec.asidHighBitsOf asid).toNat < 8 := by
  change ((asid >>> 9).setWidth 11).toNat < 8
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  change asid.toNat < 4096 at h
  rw [Nat.shiftRight_eq_div_pow]
  have hs : asid.toNat / 512 < 8 := by omega
  exact lt_of_le_of_lt (Nat.mod_le _ _) hs

theorem asidTable_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (asid : Asid) (h : BaseAsid asid) :
    sL.archState.x64AsidTable (Fl4Spec.asidHighBitsOf asid) =
      sH.arch_state.x64_asid_table (ArchVSpaceAcc_A.asid_high_bits_of asid) := by
  rw [hs.archState_eq]
  change (if (Fl4Spec.asidHighBitsOf asid).toNat < 8 then
    sH.arch_state.x64_asid_table ((Fl4Spec.asidHighBitsOf asid).setWidth 3) else none) = _
  rw [ite_eq_left (asidHighBitsOf_lt asid h), asidHighBitsOf_cast]

theorem getAsidPool_equiv (ptr : ObjRef) :
    MRel SR Eq (ArchVSpaceAcc_A.get_asid_pool ptr) (Fl4Spec.getAsidPool ptr) := by
  unfold ArchVSpaceAcc_A.get_asid_pool Fl4Spec.getAsidPool
  refine mrel_bind (getObject_equiv ptr) fun kH kL hk => ?_
  subst hk
  cases kH with
  | ArchObj archObj =>
    cases archObj <;> first | exact mrel_return rfl | exact mrel_fail
  | _ => exact mrel_fail

omit [StateExt ZL] in
theorem getAsidPool_member {sH sH' : Structures_A.state ZH} {ptr : ObjRef}
    {entries : AsidLowIndex → Option ObjRef}
    (hm : (entries, sH') ∈ (ArchVSpaceAcc_A.get_asid_pool ptr sH).1) :
    sH' = sH ∧ sH.kheap ptr = some (.ArchObj (.ASIDPool entries)) := by
  unfold ArchVSpaceAcc_A.get_asid_pool at hm
  simp only [holBind, Set.mem_ofPred_eq, Prod.exists] at hm
  obtain ⟨obj, s1, hread, hpool⟩ := hm
  obtain ⟨hk, rfl⟩ := getObject_member hread
  cases obj with
  | ArchObj arch =>
    cases arch <;>
      simp only [Structures_A.case_kernel_object, Arch_Structs_A.case_arch_kernel_obj,
        holReturn, holFail, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_empty_iff_false] at hpool
    next table =>
      obtain ⟨rfl, rfl⟩ := hpool
      exact ⟨rfl, hk⟩
  | _ => simp only [Structures_A.case_kernel_object, holFail, Set.mem_empty_iff_false] at hpool

private theorem holReturnOk_member {σ ε α : Type} {s s' : σ} {a b : α}
    (hm : (Sum.inr (α := ε) b, s') ∈ (holReturnOk a s).1) : s' = s ∧ b = a := by
  simpa [holReturnOk, holReturn, and_comm] using hm

theorem findVspaceForAsid_equiv (asid : Asid) (hasid : BaseAsid asid)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hb : BaseCarriers sL) :
    MRelStep SR (SumExceptRel (FunRel embLookupFailure) Eq)
      (ArchVSpace_A.find_vspace_for_asid asid sH)
      ((Fl4Spec.findVspaceForAsid asid).run sL) := by
  unfold ArchVSpace_A.find_vspace_for_asid Fl4Spec.findVspaceForAsid
  refine mrelStep_kbindE_mem
    (mrele_assertE (Re := FunRel embLookupFailure) (by
      simp [holLt_eq_true, HolOrd.ltVal, HolZero.zeroVal]) sH sL hs)
    fun u s1H s1L hs1 hm1 => ?_
  have hstate : s1H = sH := by
    unfold holAssertE holLiftE holLiftM holAssert at hm1
    cases h : holLt (HolZero.zeroVal (α := BitVec 64)) asid <;>
      simp_all [holBind, holReturn]
  subst s1H
  refine mrelStep_bindE_mem (mrelStep_liftE
    ((mrel_gets (Rs := SR) (Ra := fun tableH tableL =>
        tableL (Fl4Spec.asidHighBitsOf asid) = tableH (ArchVSpaceAcc_A.asid_high_bits_of asid))
      (fun _ _ h => asidTable_eq h asid hasid)) sH s1L hs1))
    fun tableH tableL ht s2H s2L hs2 hm2 => ?_
  have hs2eq : s2H = sH := by
    simp [holLiftE, holLiftM, holBind, holGets, holReturn] at hm2
    exact hm2.2
  subst s2H
  refine mrelStep_bindE_mem ((mrele_returnOk (Ra := Eq) ht.symm) sH s2L hs2)
    fun ptrH ptrL hp s3H s3L hs3 hm3 => ?_
  obtain ⟨hs3eq, hptrEq⟩ := holReturnOk_member hm3
  subst s3H
  subst ptrH
  subst ptrL
  cases hptr : tableH (ArchVSpaceAcc_A.asid_high_bits_of asid) with
  | none =>
    simp only [holCaseOption_none]
    refine mrelStep_bindE_mem
      ((mrele_throwError (Ra := Eq) (Re := FunRel embLookupFailure) rfl) sH s3L hs3)
      fun _ _ _ _ _ _ hnone => ?_
    simp [holThrowError, holReturn] at hnone
  | some ptr =>
    simp only [holCaseOption_some]
    refine mrelStep_bindE_mem (mrelStep_liftE ((getAsidPool_equiv ptr) sH s3L hs3))
      fun entriesH entriesL he s4H s4L hs4 hm4 => ?_
    subst he
    have hpool : (entriesH, s4H) ∈ (ArchVSpaceAcc_A.get_asid_pool ptr sH).1 := by
      simpa [holLiftE, holLiftM, holBind, holReturn] using hm4
    have hheap := (getAsidPool_member hpool).2
    have hheapL : sL.kheap ptr = some (.archObj (.asidPool entriesH)) := by
      rw [hs.kheap_eq, hheap]
      rfl
    have hnative : Fl4Spec.nativeAsidRoot (entriesH (Fl4Spec.asidLowBitsOf asid)) =
        entriesH (ArchVSpaceAcc_A.asid_low_bits_of asid) := by
      rw [asidLowBitsOf_eq]
      cases hentry : entriesH (ArchVSpaceAcc_A.asid_low_bits_of asid) with
      | none => rfl
      | some root =>
        change (if root &&& (1 : Word) = 0 then some root else none) = some root
        rw [ite_eq_left (hb.untaggedAsidEntries _ _ _ _ hheapL hentry)]
    refine mrelStep_bindE_mem ((mrele_returnOk (Ra := Eq) hnative.symm) s4H s4L hs4)
      fun aH aL ha s5H s5L hs5 _ => ?_
    subst ha
    cases aH with
    | none => exact (mrele_throwError (Ra := Eq) (Re := FunRel embLookupFailure) rfl) s5H s5L hs5
    | some root => exact (mrele_returnOk (Ra := Eq) rfl) s5H s5L hs5

theorem getCurrentCr3_equiv :
    MRel SR (FunRel embCr3) ArchVSpace_A.get_current_cr3 Fl4Spec.getCurrentCr3 :=
  mrel_gets fun _ _ hs => by rw [hs.archState_eq]; rfl

theorem embCr3_injective : Function.Injective embCr3 := by
  rintro ⟨baseH, asidH⟩ ⟨baseL, asidL⟩ h
  cases h
  rfl

theorem setCurrentCr3_equiv (c : Arch_Structs_A.cr3) :
    MRel SR Eq (ArchVSpace_A.set_current_cr3 c) (Fl4Spec.setCurrentCr3 (embCr3 c)) := by
  unfold ArchVSpace_A.set_current_cr3 Fl4Spec.setCurrentCr3
  refine mrel_modify fun sH sL hs => ?_
  have harch := congrArg (fun ar : ArchState => { ar with x64CurrentCr3 := embCr3 c }) hs.archState_eq
  exact { hs with archState_eq := harch }

theorem makeCr3_eq (vspace : ObjRef) (asid : Asid) :
    embCr3 (ArchVSpace_A.make_cr3 vspace asid) = Fl4Spec.makeCr3 vspace asid := rfl

theorem setCurrentVspaceRoot_equiv (vspace : ObjRef) (asid : Asid) :
    MRel SR Eq (ArchVSpace_A.set_current_vspace_root vspace asid)
      (Fl4Spec.setCurrentVspaceRoot vspace asid) :=
  setCurrentCr3_equiv (ArchVSpace_A.make_cr3 vspace asid)

theorem addrFromPPtr_eq (ptr : ObjRef) : Platform.addrFromPPtr ptr = Fl4Spec.addrFromPPtr ptr := rfl

theorem addrFromKPPtr_eq (ptr : ObjRef) : Platform.addrFromKPPtr ptr = Fl4Spec.addrFromKPPtr ptr := rfl

private theorem getVTable_base {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (hb : BaseCarriers sL) (thread : ObjRef) (cap : Structures_A.cap)
    (hcap : (match sH.kheap thread with
      | some (.CNode _ caps) => caps (Structures_A.tcb_cnode_index 1)
      | some (.TCB tcb) => Structures_A.tcb_cnode_map tcb (Structures_A.tcb_cnode_index 1)
      | _ => none) = some cap) : BaseCap (embCap cap) := by
  cases hk : sH.kheap thread with
  | none => simp [hk] at hcap
  | some obj =>
    cases obj with
    | CNode n cs =>
      have hkL : sL.kheap thread = some (.cnode n fun slot => (cs slot).map embCap) := by
        rw [hs.kheap_eq, hk]
        rfl
      refine hb.cnodeCaps thread n _ (Structures_A.tcb_cnode_index 1) (embCap cap) hkL ?_
      have hentry : cs (Structures_A.tcb_cnode_index 1) = some cap := by simpa [hk] using hcap
      rw [hentry]
      rfl
    | TCB t =>
      have hkL : sL.kheap thread = some (.tcb (embTcb t)) := by
        rw [hs.kheap_eq, hk]
        rfl
      have hslot : Structures_A.tcb_cnode_map t (Structures_A.tcb_cnode_index 1) =
          some t.tcb_vtable := by
        have h12 : Structures_A.tcb_cnode_index 1 ≠ Structures_A.tcb_cnode_index 2 := by decide
        have h13 : Structures_A.tcb_cnode_index 1 ≠ Structures_A.tcb_cnode_index 3 := by decide
        have h14 : Structures_A.tcb_cnode_index 1 ≠ Structures_A.tcb_cnode_index 4 := by decide
        simp [Structures_A.tcb_cnode_map, holFunUpd, Function.update,
          HolOne.oneVal, HolNumeral.ofNatVal, h12, h13, h14]
      have hv : t.tcb_vtable = cap := by
        simpa [hk, hslot] using hcap
      rw [← hv]
      exact (hb.tcbs thread (embTcb t) hkL).vtable
    | _ => simp [hk] at hcap

private theorem globalRoot_equiv :
    MRel SR Eq
      (holBind (holGets (holComp Arch_Structs_A.arch_state_ext.x64_global_pml4
        Structures_A.abstract_state_ext.arch_state)) fun global =>
        ArchVSpace_A.set_current_vspace_root (Platform.addrFromKPPtr global) 0)
      (do
        let global ← NonDet.gets fun s : State ZL => s.archState.x64GlobalPml4
        Fl4Spec.setCurrentVspaceRoot (Fl4Spec.addrFromKPPtr global) 0) := by
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ h => by rw [h.archState_eq]; rfl) ?_
  intro gH gL hg
  subst hg
  exact setCurrentVspaceRoot_equiv _ _

theorem setVmRoot_equiv (thread : ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hb : BaseCarriers sL) :
    MRelStep SR Eq (ArchVSpace_A.set_vm_root thread sH) (Fl4Spec.setVmRoot thread sL) := by
  unfold ArchVSpace_A.set_vm_root Fl4Spec.setVmRoot
  change MRelStep SR Eq _ (NonDet.bind (NonDet.pure (thread, Fl4Spec.tcbCnodeIndex 1)) _ sL)
  rw [KHeap.holBind_return_left, nonDet_bind_pure_left]
  refine mrelStep_bind_mem
    ((getCap_equiv_nonExt (thread, Fl4Spec.tcbCnodeIndex 1)
      (show Fl4Spec.tcbCnodeIndex 1 ≠ Fl4Spec.tcbCnodeIndex 5 from by decide)) sH sL hs)
    fun cH cL hc s1H s1L hs1 hm => ?_
  subst hc
  obtain ⟨hs1eq, hheap⟩ := getCap_member_heap hm
  subst s1H
  have hbase := getVTable_base hs hb thread cH hheap
  have hb1 := hs1.baseCarriers_iff.mpr (hs.baseCarriers_iff.mp hb)
  have hglobal := globalRoot_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
  have hinvalid : MRelStep SR Eq
      (holCatch (holThrowError ExceptionTypes_A.lookup_failure.InvalidRoot) (fun _ =>
        holBind (holGets (holComp Arch_Structs_A.arch_state_ext.x64_global_pml4
          Structures_A.abstract_state_ext.arch_state)) fun global =>
          ArchVSpace_A.set_current_vspace_root (Platform.addrFromKPPtr global) 0) sH)
      (NonDetE.catch (NonDetE.throwError LookupFailure.invalidRoot) (fun _ => do
        let global ← NonDet.gets fun s : State ZL => s.archState.x64GlobalPml4
        Fl4Spec.setCurrentVspaceRoot (Fl4Spec.addrFromKPPtr global) 0) s1L) := by
    refine mrelStep_catch_mem
      ((mrele_throwError (Re := FunRel embLookupFailure) (Ra := Eq) rfl) sH s1L hs1)
      fun _ _ _ stH stL hst _ => hglobal stH stL hst
  cases cH with
  | ArchObjectCap ac =>
    cases ac with
    | PML4Cap p mapping =>
      cases mapping with
      | none => exact hinvalid
      | some asid =>
        have hasid : BaseAsid asid := hbase asid rfl
        simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap, holCaseOption_some,
          embCap, embArchCap]
        refine mrelStep_catch_mem (Re := FunRel embLookupFailure) ?_ fun _ _ _ stH stL hst _ => hglobal stH stL hst
        refine mrelStep_bindE_mem (findVspaceForAsid_equiv asid hasid hs1 hb1)
          fun pH pL hp stH stL hst _ => ?_
        subst hp
        refine mrelStep_kbindE_mem
          ((mrele_whenE (Re := FunRel embLookupFailure) (by simp [holNot_eq_true, holEq_eq_true])
            fun _ => mrele_throwError rfl) stH stL hst)
          fun _ st2H st2L hst2 _ => ?_
        refine mrelStep_bindE_mem
          (mrelStep_liftE (getCurrentCr3_equiv st2H st2L hst2))
          fun crH crL hcr st3H st3L hst3 _ => ?_
        subst hcr
        refine (mrele_whenE (Re := FunRel embLookupFailure) ?_ fun _ =>
          mrele_liftE (setCurrentCr3_equiv _)) st3H st3L hst3
        rw [holNot_eq_true, ← makeCr3_eq, ← addrFromPPtr_eq]
        exact not_congr ((holEq_eq_true _ _).trans embCr3_injective.eq_iff.symm)
    | _ => exact hinvalid
  | _ => exact hinvalid

end

end L4vRefX64.Equiv.VSpaceRoot
