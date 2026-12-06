import L4vRefX64.Equiv.KHeap
import L4vRefX64.Spec.ArchVSpaceAcc_A

namespace L4vRefX64.Equiv.VSpaceAccess

open L4vRefX64.Prim L4vRefX64.Spec L4vRefX64.Rel
open L4vRefX64.Equiv.KHeap L4vRefX64.Equiv.Machine
open Fl4Spec Classical

noncomputable section

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

private theorem embedUpdate {ι α β : Type} [DecidableEq ι] (embed : α → β) (entries : ι → α)
    (index : ι) (value : α) :
    Function.update (embed ∘ entries) index (embed value) =
      embed ∘ holFunUpd entries index value := by
  funext i
  by_cases h : i = index <;> simp [Function.update, holFunUpd, h]

theorem getPt_equiv (ptr : ObjRef) :
    MRel SR (FunRel (fun table => embPTE ∘ table))
      (ArchVSpaceAcc_A.get_pt ptr) (Fl4Spec.getPt ptr) := by
  unfold ArchVSpaceAcc_A.get_pt Fl4Spec.getPt
  refine mrel_bind (getObject_equiv ptr) fun objectH objectL h => ?_
  subst h
  cases objectH with
  | ArchObj object => cases object <;> first | exact mrel_return rfl | exact mrel_fail
  | _ => exact mrel_fail

theorem setPt_equiv (ptr : ObjRef) (table : BitVec 9 → Arch_Structs_A.pte) :
    MRel SR Eq (ArchVSpaceAcc_A.set_pt ptr table) (Fl4Spec.setPt ptr (embPTE ∘ table)) :=
  setObject_equiv ptr (.ArchObj (.PageTable table))

theorem getPte_equiv (ptr : ObjRef) :
    MRel SR (FunRel embPTE) (ArchVSpaceAcc_A.get_pte ptr) (Fl4Spec.getPte ptr) := by
  unfold ArchVSpaceAcc_A.get_pte Fl4Spec.getPte
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun addrH addrL haddr => ?_
  subst haddr
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun offsetH offsetL hoffset => ?_
  subst hoffset
  refine mrel_bind (getPt_equiv addrH) fun tableH tableL htable => ?_
  subst htable
  exact mrel_return rfl

theorem storePte_equiv (ptr : ObjRef) (entry : Arch_Structs_A.pte) :
    MRel SR Eq (ArchVSpaceAcc_A.store_pte ptr entry) (Fl4Spec.storePte ptr (embPTE entry)) := by
  unfold ArchVSpaceAcc_A.store_pte Fl4Spec.storePte
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun addrH addrL haddr => ?_
  subst haddr
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun offsetH offsetL hoffset => ?_
  subst hoffset
  refine mrel_bind (getPt_equiv addrH) fun tableH tableL htable => ?_
  subst htable
  refine mrel_bind (mrel_return (Ra := FunRel (fun table => embPTE ∘ table))
    ?_) fun newH newL hnew => ?_
  · change _ = embPTE ∘ holFunUpd tableH (Fl4Spec.ucast 9 offsetH) entry
    exact embedUpdate embPTE tableH (Fl4Spec.ucast 9 offsetH) entry
  · subst hnew
    exact setPt_equiv addrH newH

theorem getPd_equiv (ptr : ObjRef) :
    MRel SR (FunRel (fun table => embPDE ∘ table))
      (ArchVSpaceAcc_A.get_pd ptr) (Fl4Spec.getPd ptr) := by
  unfold ArchVSpaceAcc_A.get_pd Fl4Spec.getPd
  refine mrel_bind (getObject_equiv ptr) fun objectH objectL h => ?_
  subst h
  cases objectH with
  | ArchObj object => cases object <;> first | exact mrel_return rfl | exact mrel_fail
  | _ => exact mrel_fail

theorem setPd_equiv (ptr : ObjRef) (table : BitVec 9 → Arch_Structs_A.pde) :
    MRel SR Eq (ArchVSpaceAcc_A.set_pd ptr table) (Fl4Spec.setPd ptr (embPDE ∘ table)) :=
  setObject_equiv ptr (.ArchObj (.PageDirectory table))

theorem getPde_equiv (ptr : ObjRef) :
    MRel SR (FunRel embPDE) (ArchVSpaceAcc_A.get_pde ptr) (Fl4Spec.getPde ptr) := by
  unfold ArchVSpaceAcc_A.get_pde Fl4Spec.getPde
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun addrH addrL haddr => ?_
  subst haddr
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun offsetH offsetL hoffset => ?_
  subst hoffset
  refine mrel_bind (getPd_equiv addrH) fun tableH tableL htable => ?_
  subst htable
  exact mrel_return rfl

theorem storePde_equiv (ptr : ObjRef) (entry : Arch_Structs_A.pde) :
    MRel SR Eq (ArchVSpaceAcc_A.store_pde ptr entry) (Fl4Spec.storePde ptr (embPDE entry)) := by
  unfold ArchVSpaceAcc_A.store_pde Fl4Spec.storePde
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun addrH addrL haddr => ?_
  subst haddr
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun offsetH offsetL hoffset => ?_
  subst hoffset
  refine mrel_bind (getPd_equiv addrH) fun tableH tableL htable => ?_
  subst htable
  refine mrel_bind (mrel_return (Ra := FunRel (fun table => embPDE ∘ table))
    ?_) fun newH newL hnew => ?_
  · change _ = embPDE ∘ holFunUpd tableH (Fl4Spec.ucast 9 offsetH) entry
    exact embedUpdate embPDE tableH (Fl4Spec.ucast 9 offsetH) entry
  · subst hnew
    exact setPd_equiv addrH newH

theorem getPdpt_equiv (ptr : ObjRef) :
    MRel SR (FunRel (fun table => embPDPTE ∘ table))
      (ArchVSpaceAcc_A.get_pdpt ptr) (Fl4Spec.getPdpt ptr) := by
  unfold ArchVSpaceAcc_A.get_pdpt Fl4Spec.getPdpt
  refine mrel_bind (getObject_equiv ptr) fun objectH objectL h => ?_
  subst h
  cases objectH with
  | ArchObj object => cases object <;> first | exact mrel_return rfl | exact mrel_fail
  | _ => exact mrel_fail

theorem setPdpt_equiv (ptr : ObjRef) (table : BitVec 9 → Arch_Structs_A.pdpte) :
    MRel SR Eq (ArchVSpaceAcc_A.set_pdpt ptr table) (Fl4Spec.setPdpt ptr (embPDPTE ∘ table)) :=
  setObject_equiv ptr (.ArchObj (.PDPointerTable table))

theorem getPdpte_equiv (ptr : ObjRef) :
    MRel SR (FunRel embPDPTE) (ArchVSpaceAcc_A.get_pdpte ptr) (Fl4Spec.getPdpte ptr) := by
  unfold ArchVSpaceAcc_A.get_pdpte Fl4Spec.getPdpte
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun addrH addrL haddr => ?_
  subst haddr
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun offsetH offsetL hoffset => ?_
  subst hoffset
  refine mrel_bind (getPdpt_equiv addrH) fun tableH tableL htable => ?_
  subst htable
  exact mrel_return rfl

theorem storePdpte_equiv (ptr : ObjRef) (entry : Arch_Structs_A.pdpte) :
    MRel SR Eq (ArchVSpaceAcc_A.store_pdpte ptr entry) (Fl4Spec.storePdpte ptr (embPDPTE entry)) := by
  unfold ArchVSpaceAcc_A.store_pdpte Fl4Spec.storePdpte
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun addrH addrL haddr => ?_
  subst haddr
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun offsetH offsetL hoffset => ?_
  subst hoffset
  refine mrel_bind (getPdpt_equiv addrH) fun tableH tableL htable => ?_
  subst htable
  refine mrel_bind (mrel_return (Ra := FunRel (fun table => embPDPTE ∘ table))
    ?_) fun newH newL hnew => ?_
  · change _ = embPDPTE ∘ holFunUpd tableH (Fl4Spec.ucast 9 offsetH) entry
    exact embedUpdate embPDPTE tableH (Fl4Spec.ucast 9 offsetH) entry
  · subst hnew
    exact setPdpt_equiv addrH newH

theorem getPml4_equiv (ptr : ObjRef) :
    MRel SR (FunRel (fun table => embPML4E ∘ table))
      (ArchVSpaceAcc_A.get_pml4 ptr) (Fl4Spec.getPml4 ptr) := by
  unfold ArchVSpaceAcc_A.get_pml4 Fl4Spec.getPml4
  refine mrel_bind (getObject_equiv ptr) fun objectH objectL h => ?_
  subst h
  cases objectH with
  | ArchObj object => cases object <;> first | exact mrel_return rfl | exact mrel_fail
  | _ => exact mrel_fail

theorem setPml4_equiv (ptr : ObjRef) (table : BitVec 9 → Arch_Structs_A.pml4e) :
    MRel SR Eq (ArchVSpaceAcc_A.set_pml4 ptr table) (Fl4Spec.setPml4 ptr (embPML4E ∘ table)) :=
  setObject_equiv ptr (.ArchObj (.PageMapL4 table))

theorem getPml4e_equiv (ptr : ObjRef) :
    MRel SR (FunRel embPML4E) (ArchVSpaceAcc_A.get_pml4e ptr) (Fl4Spec.getPml4e ptr) := by
  unfold ArchVSpaceAcc_A.get_pml4e Fl4Spec.getPml4e
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun addrH addrL haddr => ?_
  subst haddr
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun offsetH offsetL hoffset => ?_
  subst hoffset
  refine mrel_bind (getPml4_equiv addrH) fun tableH tableL htable => ?_
  subst htable
  exact mrel_return rfl

theorem storePml4e_equiv (ptr : ObjRef) (entry : Arch_Structs_A.pml4e) :
    MRel SR Eq (ArchVSpaceAcc_A.store_pml4e ptr entry) (Fl4Spec.storePml4e ptr (embPML4E entry)) := by
  unfold ArchVSpaceAcc_A.store_pml4e Fl4Spec.storePml4e
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun addrH addrL haddr => ?_
  subst haddr
  refine mrel_bind (mrel_return (Ra := Eq) (by rw [mask_eq]; rfl)) fun offsetH offsetL hoffset => ?_
  subst hoffset
  refine mrel_bind (getPml4_equiv addrH) fun tableH tableL htable => ?_
  subst htable
  refine mrel_bind (mrel_return (Ra := FunRel (fun table => embPML4E ∘ table))
    ?_) fun newH newL hnew => ?_
  · change _ = embPML4E ∘ holFunUpd tableH (Fl4Spec.ucast 9 offsetH) entry
    exact embedUpdate embPML4E tableH (Fl4Spec.ucast 9 offsetH) entry
  · subst hnew
    exact setPml4_equiv addrH newH
theorem getPtIndex_eq (address : ObjRef) :
    Fl4Spec.getPtIndex address = ArchVSpaceAcc_A.get_pt_index address := by
  unfold Fl4Spec.getPtIndex ArchVSpaceAcc_A.get_pt_index
  rw [mask_eq]
  rfl

theorem getPdIndex_eq (address : ObjRef) :
    Fl4Spec.getPdIndex address = ArchVSpaceAcc_A.get_pd_index address := by
  unfold Fl4Spec.getPdIndex ArchVSpaceAcc_A.get_pd_index
  rw [mask_eq]
  rfl

theorem getPdptIndex_eq (address : ObjRef) :
    Fl4Spec.getPdptIndex address = ArchVSpaceAcc_A.get_pdpt_index address := by
  unfold Fl4Spec.getPdptIndex ArchVSpaceAcc_A.get_pdpt_index
  rw [mask_eq]
  rfl

theorem getPml4Index_eq (address : ObjRef) :
    Fl4Spec.getPml4Index address = ArchVSpaceAcc_A.get_pml4_index address := by
  unfold Fl4Spec.getPml4Index ArchVSpaceAcc_A.get_pml4_index
  rw [mask_eq]
  rfl

theorem ptrFromPAddr_eq (address : ObjRef) :
    Fl4Spec.ptrFromPAddr address = Platform.ptrFromPAddr address := rfl

theorem lookupPml4Slot_eq (root address : ObjRef) :
    Fl4Spec.lookupPml4Slot root address = ArchVSpaceAcc_A.lookup_pml4_slot root address := by
  unfold Fl4Spec.lookupPml4Slot ArchVSpaceAcc_A.lookup_pml4_slot
  rw [getPml4Index_eq]
  rfl

theorem lookupPdptSlot_equiv (root address : ObjRef) :
    MRelE SR (FunRel embLookupFailure) Eq
      (ArchVSpaceAcc_A.lookup_pdpt_slot root address) (Fl4Spec.lookupPdptSlot root address) := by
  unfold ArchVSpaceAcc_A.lookup_pdpt_slot Fl4Spec.lookupPdptSlot
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (lookupPml4Slot_eq root address).symm) fun slotH slotL hslot => ?_
  subst hslot
  refine mrele_bindE (mrele_liftE (getPml4e_equiv slotH)) fun entryH entryL hentry => ?_
  subst hentry
  cases entryH with
  | PDPointerTablePML4E table attributes rights =>
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (ptrFromPAddr_eq table).symm) fun addrH addrL haddr => ?_
    subst haddr
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (getPdptIndex_eq address).symm) fun indexH indexL hindex => ?_
    subst hindex
    exact mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun _ _ hresult => mrele_returnOk hresult
  | _ => exact mrele_throwError rfl

theorem lookupPdSlot_equiv (root address : ObjRef) :
    MRelE SR (FunRel embLookupFailure) Eq
      (ArchVSpaceAcc_A.lookup_pd_slot root address) (Fl4Spec.lookupPdSlot root address) := by
  unfold ArchVSpaceAcc_A.lookup_pd_slot Fl4Spec.lookupPdSlot
  refine mrele_bindE (lookupPdptSlot_equiv root address) fun slotH slotL hslot => ?_
  subst hslot
  refine mrele_bindE (mrele_liftE (getPdpte_equiv slotH)) fun entryH entryL hentry => ?_
  subst hentry
  cases entryH with
  | PageDirectoryPDPTE table attributes rights =>
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (ptrFromPAddr_eq table).symm) fun addrH addrL haddr => ?_
    subst haddr
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (getPdIndex_eq address).symm) fun indexH indexL hindex => ?_
    subst hindex
    exact mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun _ _ hresult => mrele_returnOk hresult
  | _ => exact mrele_throwError rfl

theorem lookupPtSlot_equiv (root address : ObjRef) :
    MRelE SR (FunRel embLookupFailure) Eq
      (ArchVSpaceAcc_A.lookup_pt_slot root address) (Fl4Spec.lookupPtSlot root address) := by
  unfold ArchVSpaceAcc_A.lookup_pt_slot Fl4Spec.lookupPtSlot
  refine mrele_bindE (lookupPdSlot_equiv root address) fun slotH slotL hslot => ?_
  subst hslot
  refine mrele_bindE (mrele_liftE (getPde_equiv slotH)) fun entryH entryL hentry => ?_
  subst hentry
  cases entryH with
  | PageTablePDE table attributes rights =>
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (ptrFromPAddr_eq table).symm) fun addrH addrL haddr => ?_
    subst haddr
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (getPtIndex_eq address).symm) fun indexH indexL hindex => ?_
    subst hindex
    exact mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun _ _ hresult => mrele_returnOk hresult
  | _ => exact mrele_throwError rfl

theorem copyGlobalMappings_equiv (root : ObjRef) :
    MRel SR Eq (ArchVSpaceAcc_A.copy_global_mappings root) (Fl4Spec.copyGlobalMappings root) := by
  unfold ArchVSpaceAcc_A.copy_global_mappings Fl4Spec.copyGlobalMappings
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by rw [hs.archState_eq]; rfl) fun gpH gpL hgp => ?_
  subst hgp
  refine mrel_bind (mrel_return (Ra := Eq) (getPml4Index_eq Fl4Spec.pptr_base).symm) fun baseH baseL hbase => ?_
  subst hbase
  refine mrel_bind (mrel_return (Ra := Eq) rfl) fun sizeH sizeL hsize => ?_
  subst hsize
  refine mrel_bind (mrel_return (Ra := Eq) rfl) fun limitH limitL hlimit => ?_
  subst hlimit
  rw [holUptoEnum_bv_eq]
  refine mrel_mapMx (Rb := Eq) (fun iH iL hi => ?_) (listRel_eq _)
  subst hi
  refine mrel_bind (mrel_return (Ra := Eq) rfl) fun offH offL hoff => ?_
  subst hoff
  refine mrel_bind (getPml4e_equiv (gpH + offH)) fun entryH entryL hentry => ?_
  subst hentry
  exact storePml4e_equiv (root + offH) entryH

end

end L4vRefX64.Equiv.VSpaceAccess
