import L4vRefX64.Equiv.VSpaceAccess
import L4vRefX64.Equiv.VSpaceRoot
import L4vRefX64.Equiv.Hardware

namespace L4vRefX64.Equiv.VSpaceUnmap

open L4vRefX64.Prim L4vRefX64.Spec L4vRefX64.Rel
open L4vRefX64.Equiv.Machine L4vRefX64.Equiv.VSpaceRoot L4vRefX64.Equiv.VSpaceAccess
open L4vRefX64.Equiv.Hardware L4vRefX64.Equiv.KHeap
open Fl4Spec Classical

noncomputable section

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem invalidatePageStructureCacheAsid_equiv (hop : OpaqueRel RestRel) (root : ObjRef) (asid : Asid) :
    MRel SR Eq (ArchVSpace_A.invalidate_page_structure_cache_asid root asid)
      (Fl4Spec.invalidatePageStructureCacheAsid root asid) :=
  mrel_doMachineOp (invalidateLocalPageStructureCacheASID_equiv hop root asid)

theorem flushAll_equiv (hop : OpaqueRel RestRel) (root : ObjRef) (asid : Asid) :
    MRel SR Eq (ArchVSpace_A.flush_all root asid) (Fl4Spec.flushAll root asid) :=
  mrel_doMachineOp (invalidateASID_equiv hop root asid)

theorem flushTable_equiv (hop : OpaqueRel RestRel) (root addr table : ObjRef) (asid : Asid) :
    MRel SR Eq (ArchVSpace_A.flush_table root addr table asid) (Fl4Spec.flushTable root addr table asid) := by
  unfold ArchVSpace_A.flush_table Fl4Spec.flushTable
  simp only [holFunApp]
  refine mrel_kbind (mrel_assert (by rw [holEq_eq_true]; rfl)) ?_
  refine mrel_bind (getPt_equiv table) fun ptH ptL hpt => ?_
  subst hpt
  unfold NonDet.forMx
  rw [holUptoEnum_bv_eq]
  refine mrel_mapMx (Rb := Eq) (fun idxH idxL hidx => ?_) (listRel_eq _)
  subst hidx
  refine mrel_bind (mrel_return (Ra := FunRel embPTE) rfl) fun eH eL he => ?_
  subst he
  cases eH with
  | InvalidPTE => exact mrel_return rfl
  | SmallPagePTE _ _ _ =>
    exact mrel_doMachineOp (invalidateTranslationSingleASID_equiv hop
      (addr + (BitVec.setWidth 64 idxH <<< MachineTypes.pageBits)) asid)

private theorem decide_irrel {p : Prop} (a b : Decidable p) : @decide p a = @decide p b :=
  congrArg (fun d => @decide p d) (Subsingleton.elim a b)

theorem checkMappingPptr_eq (ptr : ObjRef) (entry : Arch_Structs_A.vm_page_entry) :
    ArchVSpace_A.check_mapping_pptr ptr entry = Fl4Spec.checkMappingPptr ptr (embVMPageEntry entry) := by
  cases entry with
  | VMPTE e => cases e <;> simp [ArchVSpace_A.check_mapping_pptr, Fl4Spec.checkMappingPptr,
      Arch_Structs_A.case_vm_page_entry, Arch_Structs_A.case_pte, embVMPageEntry, embPTE, holEq, addrFromPPtr_eq]; exact decide_irrel _ _
  | VMPDE e => cases e <;> simp [ArchVSpace_A.check_mapping_pptr, Fl4Spec.checkMappingPptr,
      Arch_Structs_A.case_vm_page_entry, Arch_Structs_A.case_pde, embVMPageEntry, embPDE, holEq, addrFromPPtr_eq]; exact decide_irrel _ _
  | VMPDPTE e => cases e <;> simp [ArchVSpace_A.check_mapping_pptr, Fl4Spec.checkMappingPptr,
      Arch_Structs_A.case_vm_page_entry, Arch_Structs_A.case_pdpte, embVMPageEntry, embPDPTE, holEq, addrFromPPtr_eq]; exact decide_irrel _ _


/-- [P] The input state and the ASID admit the original native carrier. -/
theorem unmapPage_equiv (hop : OpaqueRel RestRel) (size : MachineTypes.vmpage_size)
    (asid : Asid) (addr ptr : ObjRef) (hasid : BaseAsid asid)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hb : BaseCarriers sL) :
    MRelStep SR Eq (ArchVSpace_A.unmap_page size asid addr ptr sH)
      (Fl4Spec.unmapPage (embVMPageSize size) asid addr ptr sL) := by
  unfold ArchVSpace_A.unmap_page Fl4Spec.unmapPage
  simp only [holFunApp]
  refine mrelStep_catch_mem (Re := FunRel embLookupFailure) ?_ (fun _ _ _ uH uL hu _ => mrel_return rfl uH uL hu)
  refine mrelStep_bindE_mem (findVspaceForAsid_equiv asid hasid hs hb) fun rootH rootL hroot tH tL ht _ => ?_
  subst hroot
  have hinv := mrel_doMachineOp (ExstRel := ser.exstRel) (invalidateTranslationSingleASID_equiv hop addr asid)
  cases size <;> simp only [MachineTypes.case_vmpage_size, embVMPageSize, holBindE_assoc, holKBind]
  · refine (mrele_bindE (lookupPtSlot_equiv rootH addr) fun slotH slotL hslot => ?_) tH tL ht
    subst hslot
    refine mrele_bindE (mrele_liftE (getPte_equiv slotH)) fun eH eL he => ?_
    subst he
    refine mrele_kbindE (mrele_unlessE (by rw [checkMappingPptr_eq]; rfl) (fun _ => mrele_throwError rfl)) ?_
    exact mrele_kbindE (mrele_liftE (storePte_equiv slotH .InvalidPTE)) (mrele_liftE hinv)
  · refine (mrele_bindE (lookupPdSlot_equiv rootH addr) fun slotH slotL hslot => ?_) tH tL ht
    subst hslot
    refine mrele_bindE (mrele_liftE (getPde_equiv slotH)) fun eH eL he => ?_
    subst he
    refine mrele_kbindE (mrele_unlessE (by rw [checkMappingPptr_eq]; rfl) (fun _ => mrele_throwError rfl)) ?_
    exact mrele_kbindE (mrele_liftE (storePde_equiv slotH .InvalidPDE)) (mrele_liftE hinv)
  · refine (mrele_bindE (lookupPdptSlot_equiv rootH addr) fun slotH slotL hslot => ?_) tH tL ht
    subst hslot
    refine mrele_bindE (mrele_liftE (getPdpte_equiv slotH)) fun eH eL he => ?_
    subst he
    refine mrele_kbindE (mrele_unlessE (by rw [checkMappingPptr_eq]; rfl) (fun _ => mrele_throwError rfl)) ?_
    exact mrele_kbindE (mrele_liftE (storePdpte_equiv slotH .InvalidPDPTE)) (mrele_liftE hinv)

private theorem unmapTableFinish_equiv (hop : OpaqueRel RestRel) (vspace : ObjRef) (asid : Asid)
    {mH nH : HolNonDet (Structures_A.state ZH) Unit} {mL nL : SMonad ZL Unit}
    (hm : MRel SR Eq mH mL) (hn : MRel SR Eq nH nL) :
    MRelE SR (FunRel embLookupFailure) Eq
      (holLiftE (holBind mH (holKBind (holBind nH
        (holKBind (ArchVSpace_A.invalidate_page_structure_cache_asid (Platform.addrFromPPtr vspace) asid))))))
      (NonDetE.liftE (do
        mL
        nL
        Fl4Spec.invalidatePageStructureCacheAsid (Fl4Spec.addrFromPPtr vspace) asid)) := by
  rw [addrFromPPtr_eq]
  exact mrele_liftE (mrel_kbind hm (mrel_kbind hn (invalidatePageStructureCacheAsid_equiv hop (Fl4Spec.addrFromPPtr vspace) asid)))

/-- [P] The input state and the ASID admit the original native carrier. -/
theorem unmapPageTable_equiv (hop : OpaqueRel RestRel) (asid : Asid) (addr table : ObjRef)
    (hasid : BaseAsid asid) {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hb : BaseCarriers sL) :
    MRelStep SR Eq (ArchVSpace_A.unmap_page_table asid addr table sH) (Fl4Spec.unmapPageTable asid addr table sL) := by
  unfold ArchVSpace_A.unmap_page_table Fl4Spec.unmapPageTable
  simp only [holFunApp]
  refine mrelStep_catch_mem (Re := FunRel embLookupFailure) ?_
    (fun _ _ _ tH tL ht _ => mrel_return rfl tH tL ht)
  refine mrelStep_bindE_mem (findVspaceForAsid_equiv asid hasid hs hb) fun rootH rootL hr tH tL ht _ => ?_
  subst hr
  refine (mrele_bindE (lookupPdSlot_equiv rootH addr) fun slotH slotL hslot => ?_) tH tL ht
  subst hslot
  refine mrele_bindE (mrele_liftE (getPde_equiv slotH)) fun eH eL he => ?_
  subst he
  cases eH with
  | PageTablePDE base _ _ =>
    simp only [Arch_Structs_A.case_pde, embPDE, holIf_eq]
    have hcheck : holEq (Platform.addrFromPPtr table) base = true ↔ Fl4Spec.addrFromPPtr table = base := by
      rw [holEq_eq_true, addrFromPPtr_eq]
    have hfinish := unmapTableFinish_equiv hop rootH asid
      (flushTable_equiv (ZH := ZH) (ZL := ZL) hop rootH addr table asid) (storePde_equiv slotH .InvalidPDE)
    by_cases h : Fl4Spec.addrFromPPtr table = base
    · rw [ite_eq_left (hcheck.mpr h), ite_eq_left h]
      exact mrele_kbindE (mrele_returnOk (Ra := Eq) rfl) hfinish
    · rw [ite_eq_right (mt hcheck.mp h), ite_eq_right h]
      exact mrele_kbindE (mrele_throwError (Ra := Eq) rfl) hfinish
  | _ =>
    exact mrele_kbindE (mrele_throwError (Ra := Eq) rfl)
      (unmapTableFinish_equiv hop rootH asid
        (flushTable_equiv hop rootH addr table asid) (storePde_equiv slotH .InvalidPDE))

/-- [P] The input state and the ASID admit the original native carrier. -/
theorem unmapPd_equiv (hop : OpaqueRel RestRel) (asid : Asid) (addr table : ObjRef)
    (hasid : BaseAsid asid) {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hb : BaseCarriers sL) :
    MRelStep SR Eq (ArchVSpace_A.unmap_pd asid addr table sH) (Fl4Spec.unmapPd asid addr table sL) := by
  unfold ArchVSpace_A.unmap_pd Fl4Spec.unmapPd
  simp only [holFunApp]
  refine mrelStep_catch_mem (Re := FunRel embLookupFailure) ?_
    (fun _ _ _ tH tL ht _ => mrel_return rfl tH tL ht)
  refine mrelStep_bindE_mem (findVspaceForAsid_equiv asid hasid hs hb) fun rootH rootL hr tH tL ht _ => ?_
  subst hr
  refine (mrele_bindE (lookupPdptSlot_equiv rootH addr) fun slotH slotL hslot => ?_) tH tL ht
  subst hslot
  refine mrele_bindE (mrele_liftE (getPdpte_equiv slotH)) fun eH eL he => ?_
  subst he
  cases eH with
  | PageDirectoryPDPTE base _ _ =>
    simp only [Arch_Structs_A.case_pdpte, embPDPTE, holIf_eq]
    have hcheck : holEq base (Platform.addrFromPPtr table) = true ↔ base = Fl4Spec.addrFromPPtr table := by
      rw [holEq_eq_true, addrFromPPtr_eq]
    have hfinish := unmapTableFinish_equiv hop rootH asid
      (flushAll_equiv (ZH := ZH) (ZL := ZL) hop rootH asid) (storePdpte_equiv slotH .InvalidPDPTE)
    by_cases h : base = Fl4Spec.addrFromPPtr table
    · rw [ite_eq_left (hcheck.mpr h), ite_eq_left h]
      exact mrele_kbindE (mrele_returnOk (Ra := Eq) rfl) hfinish
    · rw [ite_eq_right (mt hcheck.mp h), ite_eq_right h]
      exact mrele_kbindE (mrele_throwError (Ra := Eq) rfl) hfinish
  | _ =>
    exact mrele_kbindE (mrele_throwError (Ra := Eq) rfl)
      (unmapTableFinish_equiv hop rootH asid
        (flushAll_equiv hop rootH asid) (storePdpte_equiv slotH .InvalidPDPTE))

/-- [P] The input state and the ASID admit the original native carrier. -/
theorem unmapPdpt_equiv (hop : OpaqueRel RestRel) (asid : Asid) (addr table : ObjRef)
    (hasid : BaseAsid asid) {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hb : BaseCarriers sL) :
    MRelStep SR Eq (ArchVSpace_A.unmap_pdpt asid addr table sH) (Fl4Spec.unmapPdpt asid addr table sL) := by
  unfold ArchVSpace_A.unmap_pdpt Fl4Spec.unmapPdpt
  simp only [holFunApp]
  refine mrelStep_catch_mem (Re := FunRel embLookupFailure) ?_
    (fun _ _ _ tH tL ht _ => mrel_return rfl tH tL ht)
  refine mrelStep_bindE_mem (findVspaceForAsid_equiv asid hasid hs hb) fun rootH rootL hr tH tL ht _ => ?_
  subst hr
  refine (mrele_bindE (mrele_returnOk (Ra := Eq) (lookupPml4Slot_eq rootH addr).symm) fun slotH slotL hslot => ?_)
    tH tL ht
  subst hslot
  refine mrele_bindE (mrele_liftE (getPml4e_equiv slotH)) fun eH eL he => ?_
  subst he
  have hfinish := mrele_liftE (Re := FunRel embLookupFailure)
    (mrel_kbind (flushAll_equiv (ZH := ZH) (ZL := ZL) hop rootH asid) (storePml4e_equiv slotH .InvalidPML4E))
  cases eH with
  | PDPointerTablePML4E base _ _ =>
    simp only [Arch_Structs_A.case_pml4e, embPML4E, holIf_eq]
    have hcheck : holEq base (Platform.addrFromPPtr table) = true ↔ base = Fl4Spec.addrFromPPtr table := by
      rw [holEq_eq_true, addrFromPPtr_eq]
    by_cases h : base = Fl4Spec.addrFromPPtr table
    · rw [ite_eq_left (hcheck.mpr h), ite_eq_left h]
      exact mrele_kbindE (mrele_returnOk (Ra := Eq) rfl) hfinish
    · rw [ite_eq_right (mt hcheck.mp h), ite_eq_right h]
      exact mrele_kbindE (mrele_throwError (Ra := Eq) rfl) hfinish
  | _ => exact mrele_kbindE (mrele_throwError (Ra := Eq) rfl) hfinish

private theorem setAsidPool_equiv (ptr : ObjRef) (pool : AsidLowIndex → Option ObjRef) :
    MRel SR Eq (ArchVSpaceAcc_A.set_asid_pool ptr pool) (Fl4Spec.setAsidPool ptr pool) :=
  setObject_equiv ptr (.ArchObj (.ASIDPool pool))

private theorem hwAsidInvalidate_equiv (hop : OpaqueRel RestRel) (asid : Asid) (root : ObjRef) :
    MRel SR Eq (ArchVSpace_A.hw_asid_invalidate asid root) (Fl4Spec.hwAsidInvalidate asid root) :=
  mrel_doMachineOp (invalidateASID_equiv hop root asid)

/-- [P] The deleted ASID lies in the common range, and an actual pool write
leaves the base carriers that the subsequent root switch consumes. -/
def DeleteAsidSafe (asid : Asid) (root : ObjRef) (s : Structures_A.state ZH) : Prop :=
  BaseAsid asid ∧
    ∀ ptr, s.arch_state.x64_asid_table (ArchVSpaceAcc_A.asid_high_bits_of asid) = some ptr →
      ∀ pool t, (pool, t) ∈ (ArchVSpaceAcc_A.get_asid_pool ptr s).1 →
        pool (ArchVSpaceAcc_A.asid_low_bits_of asid) = some root →
        ∀ u, ((), u) ∈ (ArchVSpace_A.hw_asid_invalidate asid root t).1 →
          ∀ v, ((), v) ∈ (ArchVSpaceAcc_A.set_asid_pool ptr
            (holFunUpd pool (ArchVSpaceAcc_A.asid_low_bits_of asid) none) u).1 →
            ReferenceBaseCarriers v

theorem deleteAsid_equiv (hop : OpaqueRel RestRel) (asid : Asid) (root : ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hb : BaseCarriers sL) (hi : DeleteAsidSafe asid root sH) :
    MRelStep SR Eq (ArchVSpace_A.delete_asid asid root sH) (Fl4Spec.deleteAsid asid root sL) := by
  unfold ArchVSpace_A.delete_asid Fl4Spec.deleteAsid
  refine mrelStep_bind_mem
    (mrel_gets (Rs := SR) (Ra := fun f g => g (Fl4Spec.asidHighBitsOf asid) =
      f (ArchVSpaceAcc_A.asid_high_bits_of asid)) (fun _ _ h => asidTable_eq h asid hi.1) sH sL hs)
    fun f g ht tH tL hrel hread => ?_
  have ⟨hf, hstate⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hread)
  subst f
  subst tH
  rw [ht]
  simp only [holComp]
  generalize hptr : sH.arch_state.x64_asid_table (ArchVSpaceAcc_A.asid_high_bits_of asid) = found
  cases found with
  | none => exact mrel_return rfl sH tL hrel
  | some ptr =>
    simp only [holCaseOption_some]
    refine mrelStep_bind_mem (getAsidPool_equiv ptr sH tL hrel) fun poolH poolL hp uH uL hu hpool => ?_
    subst hp
    have hheap := (getAsidPool_member hpool).2
    have hheapL : sL.kheap ptr = some (.archObj (.asidPool poolH)) := by
      rw [hs.kheap_eq, hheap]
      rfl
    rw [asidLowBitsOf_eq]
    generalize hentry : poolH (ArchVSpaceAcc_A.asid_low_bits_of asid) = entry
    cases entry with
    | none =>
      have hfalse : holEq (none : Option ObjRef) (some root) = false := by
        simp [holEq]
      simp only [holFunApp, hfalse, holWhen, Bool.false_eq_true, ↓reduceIte]
      change MRelStep SR Eq (holReturn () uH) (NonDet.pure () uL)
      exact mrel_return rfl uH uL hu
    | some p =>
      have htag := hb.untaggedAsidEntries _ _ _ _ hheapL hentry
      have hroot : Fl4Spec.asidEntryRoot p = p := by
        have hmask : ((~~~(1 : Word)) ||| 1) = -1 := by decide
        calc
          Fl4Spec.asidEntryRoot p = (p &&& ~~~1) ||| (p &&& 1) := by
            rw [htag]
            exact BitVec.or_zero.symm
          _ = p &&& (~~~1 ||| 1) := BitVec.and_or_distrib_left.symm
          _ = p := by
            rw [hmask]
            change p &&& BitVec.allOnes 64 = p
            exact BitVec.and_allOnes
      simp only [holFunApp, hroot, htag, ↓reduceIte]
      by_cases hpRoot : p = root
      swap
      · have hfalse : holEq (some p) (some root) = false := by
          apply Bool.eq_false_iff.mpr
          intro hm
          exact hpRoot (Option.some.inj ((holEq_eq_true _ _).mp hm))
        simp only [hfalse, holWhen, Bool.false_eq_true, ↓reduceIte, NonDet.when, ite_eq_right hpRoot]
        exact mrel_return rfl uH uL hu
      subst p
      simp only [holEq, decide_true, holWhen, NonDet.when, ↓reduceIte]
      refine mrelStep_bind_mem (hwAsidInvalidate_equiv hop asid root uH uL hu)
        fun a _ _ vH vL hv hinv => ?_
      cases a
      change MRelStep SR Eq (holBind (holReturn (holFunUpd poolH _ none)) _ vH)
        (NonDet.bind (NonDet.pure (Function.update poolH _ none)) _ vL)
      let updated := @Function.update AsidLowIndex (fun _ => Option ObjRef) instDecidableEqBitVec
        poolH (ArchVSpaceAcc_A.asid_low_bits_of asid) none
      have hupdate : holFunUpd poolH (ArchVSpaceAcc_A.asid_low_bits_of asid) none = updated := by
        funext k
        by_cases hk : k = ArchVSpaceAcc_A.asid_low_bits_of asid <;>
          simp [updated, holFunUpd, Function.update, hk]
      rw [KHeap.holBind_return_left, hupdate, IpcCancel.nonDet_bind_pure_left]
      simp only [Bind.bind]
      refine mrelStep_bind_mem (Rs := SR) (Rs' := SR) (Ra := Eq) ?_
        fun b _ _ xH xL hx hwrite => ?_
      · exact setAsidPool_equiv ptr updated vH vL hv
      cases b
      have hb' := hx.baseCarriers_iff.mpr (hi.2 ptr hptr poolH uH hpool hentry vH hinv xH
        (by rwa [hupdate]))
      refine mrelStep_bind_mem (mrel_gets (Rs := SR) (Ra := Eq)
        (fun _ _ h => h.curThread_eq.symm) xH xL hx) fun thH thL hth yH yL hy hyread => ?_
      subst hth
      have hyState : yH = xH := (Prod.mk.inj (Set.mem_singleton_iff.mp hyread)).2
      subst yH
      exact setVmRoot_equiv thH hy (hy.baseCarriers_iff.mpr (hx.baseCarriers_iff.mp hb'))
theorem widenAsidTable_update (table : BitVec 3 → Option ObjRef)
    (idx : AsidHighIndex) (val : Option ObjRef) (hi : idx.toNat < 8) :
    Function.update (Patched.widen_asid_table table) idx val =
      Patched.widen_asid_table (Function.update table (idx.setWidth 3) val) := by
  funext j
  by_cases he : j = idx
  · subst j
    simp [Patched.widen_asid_table, hi]
  · rw [Function.update_of_ne he]
    unfold Patched.widen_asid_table
    by_cases hj : j.toNat < 8
    · rw [ite_eq_left hj, ite_eq_left hj, Function.update_of_ne]
      intro he'
      apply he
      apply BitVec.eq_of_toNat_eq
      have hcast := congrArg BitVec.toNat he'
      simpa only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] using hcast
    · rw [ite_eq_right hj, ite_eq_right hj]


private def asid_pool_offsets : List Asid := holUptoEnum 0 (((1 : Asid) <<< MiscMachine_A.asid_low_bits) - 1)

private def invalidate_asid_pool (base : Asid) (pool : AsidLowIndex → Option ObjRef) :
    HolNonDet (Structures_A.state ZH) (List Unit) :=
  holMapM (fun offset =>
    holWhen (holNot (holEq (pool (holUcast offset)) none))
      (ArchVSpace_A.hw_asid_invalidate (base + offset) (holTheOpt (pool (holUcast offset))))) asid_pool_offsets

private def clear_asid_table (base : Asid) (table : BitVec 3 → Option ObjRef) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holModify fun s => Structures_A.abstract_state.arch_state_update
    (fun _ => Arch_Structs_A.arch_state.x64_asid_table_update
      (fun _ => holFunUpd table (ArchVSpaceAcc_A.asid_high_bits_of base) none) s.arch_state) s

/-- [P] The pool's ASID lies in range and the table write leaves base carriers
for the subsequent root switch. -/
def DeleteAsidPoolSafe (base : Asid) (ptr : ObjRef) (s : Structures_A.state ZH) : Prop :=
  BaseAsid base ∧
    (ArchVSpaceAcc_A.asid_low_bits_of base = 0 →
    s.arch_state.x64_asid_table (ArchVSpaceAcc_A.asid_high_bits_of base) = some ptr →
      ∀ pool t, (pool, t) ∈ (ArchVSpaceAcc_A.get_asid_pool ptr s).1 →
        ∀ results u, (results, u) ∈ (invalidate_asid_pool base pool t).1 →
          ∀ v, ((), v) ∈ (clear_asid_table base s.arch_state.x64_asid_table u).1 →
            ReferenceBaseCarriers v)

private theorem clearAsidTable_equiv (base : Asid) (table : BitVec 3 → Option ObjRef)
    (hbase : BaseAsid base) :
    MRel SR Eq (clear_asid_table base table)
      (NonDet.modify fun s : State ZL => { s with archState := { s.archState with
        x64AsidTable := Function.update (Patched.widen_asid_table table) (Fl4Spec.asidHighBitsOf base) none } }) := by
  unfold clear_asid_table
  apply mrel_modify
  intro sH sL hs
  have htable : Function.update (Patched.widen_asid_table table) (Fl4Spec.asidHighBitsOf base) none =
      Patched.widen_asid_table (holFunUpd table (ArchVSpaceAcc_A.asid_high_bits_of base) none) := by
    rw [widenAsidTable_update table _ _ (asidHighBitsOf_lt base hbase), asidHighBitsOf_cast]
    apply congrArg Patched.widen_asid_table
    funext k
    by_cases hk : k = ArchVSpaceAcc_A.asid_high_bits_of base <;> simp [holFunUpd, Function.update, hk]
  let wide := Function.update (Patched.widen_asid_table table) (Fl4Spec.asidHighBitsOf base) none
  have harch : ({sL.archState with x64AsidTable := wide} : ArchState) =
      embArchState sL.archState.x64Plat
        (Arch_Structs_A.arch_state.x64_asid_table_update
          (fun _ => holFunUpd table (ArchVSpaceAcc_A.asid_high_bits_of base) none) sH.arch_state) := by
    conv => lhs; rw [hs.archState_eq]
    dsimp only [wide]
    rw [htable]
    rfl
  exact { hs with archState_eq := harch }

private def invalidateAsidPool (base : Asid) (pool : AsidLowIndex → Option ObjRef) :
    SMonad ZL (List Unit) :=
  NonDet.mapM (fun offset : Asid =>
    NonDet.when (nativeAsidRoot (pool (ucast asidLowLen offset)) ≠ none) <|
      hwAsidInvalidate (base + offset) (the (nativeAsidRoot (pool (ucast asidLowLen offset)))))
    (uptoEnum 0 (((1 : Asid) <<< asidLowBits) - 1))

private theorem invalidateAsidPool_equiv (hop : OpaqueRel RestRel) (base : Asid)
    (pool : AsidLowIndex → Option ObjRef)
    (hpool : ∀ index root, pool index = some root → root &&& 1 = 0) :
    MRel SR (ListRel Eq) (invalidate_asid_pool base pool) (invalidateAsidPool base pool) := by
  unfold invalidate_asid_pool asid_pool_offsets invalidateAsidPool
  rw [holUptoEnum_bv_eq]
  refine mrel_mapM (Ra := Eq) (fun oH oL ho => ?_) (listRel_eq _)
  subst ho
  have hnative : nativeAsidRoot (pool (ucast asidLowLen oH)) = pool (holUcast oH) := by
    change nativeAsidRoot (pool (holUcast oH)) = _
    cases hr : pool (holUcast oH) with
    | none => rfl
    | some root =>
      change (if root &&& (1 : Word) = 0 then some root else none) = some root
      rw [ite_eq_left (hpool _ _ hr)]
  rw [hnative]
  apply mrel_when (by simp [holNot_eq_true, holEq_eq_true])
  intro _
  exact hwAsidInvalidate_equiv hop _ _

set_option maxRecDepth 20000 in
theorem deleteAsidPool_equiv (hop : OpaqueRel RestRel) (base : Asid) (ptr : ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hb : BaseCarriers sL) (hi : DeleteAsidPoolSafe base ptr sH) :
    MRelStep SR Eq (ArchVSpace_A.delete_asid_pool base ptr sH) (Fl4Spec.deleteAsidPool base ptr sL) := by
  unfold ArchVSpace_A.delete_asid_pool Fl4Spec.deleteAsidPool
  simp only [holFunApp, Bind.bind]
  have hassert : MRelStep SR Eq
      (holAssert (holEq (ArchVSpaceAcc_A.asid_low_bits_of base) 0) sH)
      (NonDet.assert (Fl4Spec.asidLowBitsOf base = 0) sL) :=
    mrel_assert (by rw [asidLowBitsOf_eq, holEq_eq_true]) sH sL hs
  refine mrelStep_bind_mem hassert fun a _ _ tH tL ht hr => ?_
  cases a
  have ⟨hlow, hstate⟩ : ArchVSpaceAcc_A.asid_low_bits_of base = 0 ∧ tH = sH := by
    simpa [holAssert, holEq_eq_true, HolZero.zeroVal] using hr
  subst tH
  refine mrelStep_bind_mem (mrel_gets (Rs := SR)
    (Ra := fun f g => g = Patched.widen_asid_table f)
    (fun _ _ h => congrArg ArchState.x64AsidTable h.archState_eq) sH tL ht)
    fun f g hfg uH uL hu htread => ?_
  subst g
  obtain ⟨hf, hstate⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp htread)
  subst f
  subst uH
  simp only [holComp]
  have hidx : Patched.widen_asid_table sH.arch_state.x64_asid_table (Fl4Spec.asidHighBitsOf base) =
      sH.arch_state.x64_asid_table (ArchVSpaceAcc_A.asid_high_bits_of base) := by
    simp only [Patched.widen_asid_table, asidHighBitsOf_lt base hi.1, ↓reduceIte, asidHighBitsOf_cast]
  by_cases hptr : sH.arch_state.x64_asid_table (ArchVSpaceAcc_A.asid_high_bits_of base) = some ptr
  · have hwide : Patched.widen_asid_table sH.arch_state.x64_asid_table (Fl4Spec.asidHighBitsOf base) =
        some ptr := hidx.trans hptr
    simp only [holWhen, holEq, hptr, decide_true, NonDet.when, hwide, ↓reduceIte]
    refine mrelStep_bind_mem (getAsidPool_equiv ptr sH uL hu) fun poolH poolL hp vH vL hv hm => ?_
    subst hp
    have hheapL : sL.kheap ptr = some (.archObj (.asidPool poolH)) := by
      rw [hs.kheap_eq, (getAsidPool_member hm).2]
      rfl
    change MRelStep SR Eq (holBind (invalidate_asid_pool base poolH) _ vH)
      (NonDet.bind (invalidateAsidPool base poolH) _ vL)
    have hguard := hi.2 hlow hptr poolH vH hm
    have hmap := invalidateAsidPool_equiv hop base poolH
      (fun index root => hb.untaggedAsidEntries ptr poolH index root hheapL) vH vL hv
    generalize haction : invalidate_asid_pool (ZH := ZH) base poolH = action at hguard hmap ⊢
    refine mrelStep_bind_mem (Rs' := SR) (Ra := ListRel Eq) (mH := action)
      (mL := invalidateAsidPool base poolH) hmap fun xsH _ _ wH wL hw hrmap => ?_
    have hafter := hguard xsH wH hrmap
    simp only [Pure.pure, KHeap.holBind_return_left, IpcCancel.nonDet_bind_pure_left]
    refine mrelStep_bind_mem (mH := clear_asid_table base sH.arch_state.x64_asid_table)
      (clearAsidTable_equiv base sH.arch_state.x64_asid_table hi.1 wH wL hw)
      fun b _ _ xH xL hx hwrite => ?_
    cases b
    have hb' : ReferenceBaseCarriers xH := hafter xH hwrite
    refine mrelStep_bind_mem (mrel_gets (Rs := SR) (Ra := Eq)
      (fun _ _ h => h.curThread_eq.symm) xH xL hx) fun thH thL hth yH yL hy hthread => ?_
    subst hth
    have hstate : yH = xH := (Prod.mk.inj (Set.mem_singleton_iff.mp hthread)).2
    subst yH
    exact setVmRoot_equiv thH hy (hy.baseCarriers_iff.mpr hb')
  · have hwide : Patched.widen_asid_table sH.arch_state.x64_asid_table (Fl4Spec.asidHighBitsOf base) ≠
        some ptr := fun h => hptr (hidx.symm.trans h)
    simp only [holWhen, holEq, NonDet.when, hwide, hptr, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact mrel_return rfl sH uL hu

end

end L4vRefX64.Equiv.VSpaceUnmap
