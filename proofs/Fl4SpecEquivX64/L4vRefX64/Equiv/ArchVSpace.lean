import L4vRefX64.Spec.ArchVSpace_A
import L4vRefX64.Equiv.IpcCancel
import L4vRefX64.Equiv.Types
import L4vRefX64.Patched

namespace L4vRefX64.Equiv.ArchVSpace

open L4vRefX64.Prim
open L4vRefX64.Rel
open L4vRefX64.Spec
open L4vRefX64.Equiv.Machine
open L4vRefX64.Equiv.Structures
open L4vRefX64.Equiv.Types
open L4vRefX64.Equiv.KHeap
open L4vRefX64.Equiv.CSpaceAcc
open L4vRefX64.Equiv.IpcCancel
open Fl4Spec
open Classical

noncomputable section

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem inUserFrame_iff {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (p : ObjRef) :
    ArchVSpace_A.in_user_frame p sH = true ↔ Fl4Spec.inUserFrame p sL := by
  unfold ArchVSpace_A.in_user_frame Fl4Spec.inUserFrame
  simp only [holEx_eq_true, holEq_eq_true]
  constructor
  · rintro ⟨sz, h⟩
    refine ⟨embVMPageSize sz, ?_⟩
    rw [pageBitsForSize_eq, mask_eq, hs.kheap_eq]
    change (sH.kheap (holWordAnd p (holWordNot (holWordMask (MachineTypes.pageBitsForSize sz))))).map
        embKernelObject = _
    rw [h]; rfl
  · rintro ⟨szL, h⟩
    refine ⟨unembVMPageSize szL, ?_⟩
    have hsz : embVMPageSize (unembVMPageSize szL) = szL := embVMPageSize_unemb szL
    rw [← hsz, pageBitsForSize_eq, mask_eq, hs.kheap_eq] at h
    cases hk : sH.kheap (holWordAnd p (holWordNot (holWordMask (MachineTypes.pageBitsForSize (unembVMPageSize szL))))) with
    | none =>
      simp only [holWordAnd, holWordNot] at hk
      simp [hk] at h
    | some ko =>
      simp only [holWordAnd, holWordNot] at hk
      simp only [hk, Option.map_some, Option.some.injEq] at h
      cases ko with
      | ArchObj ao =>
        cases ao with
        | DataPage dev sz' =>
          simp only [embKernelObject, embArchKobj, KernelObject.archObj.injEq,
            ArchKernelObj.dataPage.injEq] at h
          rcases h with ⟨rfl, hsz'⟩
          rw [embVMPageSize_injective hsz']
        | _ => simp [embKernelObject, embArchKobj] at h
      | _ => simp [embKernelObject] at h

theorem patched_lookupIpcBuffer_equiv (isReceiver : Bool) (thread : ObjRef) :
    MRel SR Eq (Patched.lookupIpcBuffer isReceiver thread) (Fl4Spec.lookupIpcBuffer isReceiver thread) := by
  unfold Patched.lookupIpcBuffer Patched.lookupIpcBufferAt Fl4Spec.lookupIpcBuffer
  refine mrel_bind (threadGet_equiv (fun _ => rfl) thread) fun ptrH ptrL hptr => ?_
  subst hptr
  change MRel SR Eq _ (NonDet.bind (NonDet.pure (thread, Fl4Spec.tcbCnodeIndex 2)) _)
  rw [KHeap.holBind_return_left, nonDet_bind_pure_left]
  refine mrel_bind (getCap_equiv_nonExt (thread, Fl4Spec.tcbCnodeIndex 2)
    (show Fl4Spec.tcbCnodeIndex 2 ≠ Fl4Spec.tcbCnodeIndex 5 from by decide)) fun capH capL hcap => ?_
  subst hcap
  cases capH with
  | ArchObjectCap ac =>
    cases ac with
    | PageCap dev base rights mapType size mapping =>
      simp only [Patched.ipcBufferAddress, embCap, embArchCap]
      have hreadWrite : VMRights_A.vm_read_write ⊆ rights ↔
          Fl4Spec.vmReadWrite ⊆ embRightsSet rights := by
        rw [vmReadWrite_eq]
        exact (Set.image_subset_image_iff embRights_injective).symm
      have hreadOnly : VMRights_A.vm_read_only ⊆ rights ↔
          Fl4Spec.vmReadOnly ⊆ embRightsSet rights := by
        rw [vmReadOnly_eq]
        exact (Set.image_subset_image_iff embRights_injective).symm
      have hcond : holDisj (holLe VMRights_A.vm_read_write rights)
            (holConj (holLe VMRights_A.vm_read_only rights) (holNot isReceiver)) = true ↔
          (Fl4Spec.vmReadWrite ⊆ embRightsSet rights ∨
            Fl4Spec.vmReadOnly ⊆ embRightsSet rights ∧ ¬ isReceiver) := by
        simp only [holDisj_eq_true, holConj_eq_true, holLe_eq_true, HolOrd.leVal,
          holNot_eq_true, hreadWrite, hreadOnly]
      by_cases h : Fl4Spec.vmReadWrite ⊆ embRightsSet rights ∨
          Fl4Spec.vmReadOnly ⊆ embRightsSet rights ∧ ¬ isReceiver
      · simp only [hcond.mpr h, holIf_true, ite_eq_left h]
        exact mrel_return (by rw [pageBitsForSize_eq, mask_eq]; rfl)
      · have hH : holDisj (holLe VMRights_A.vm_read_write rights)
            (holConj (holLe VMRights_A.vm_read_only rights) (holNot isReceiver)) = false :=
          Bool.eq_false_iff.mpr (h ∘ hcond.mp)
        simp only [hH, holIf_false, ite_eq_right h]
        exact mrel_return rfl
    | _ => exact mrel_return rfl
  | _ => exact mrel_return rfl

theorem checkValidIpcBuffer_equiv (vptr : VSpaceRef) (c : Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) Eq
      (ArchVSpace_A.check_valid_ipc_buffer vptr c)
      (Fl4Spec.checkValidIpcBuffer vptr (embCap c)) := by
  cases c with
  | ArchObjectCap a =>
    cases a with
    | PageCap dev p R m sz mp =>
      cases dev with
      | true => exact mrele_throwError rfl
      | false =>
        unfold ArchVSpace_A.check_valid_ipc_buffer Fl4Spec.checkValidIpcBuffer
        simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap, holCaseBool_false,
          embCap, embArchCap]
        refine mrele_kbindE (mrele_whenE (by rw [msgAlignBits_eq]; simp [holNot_eq_true, isAligned_iff])
          fun _ => mrele_throwError rfl) (mrele_returnOk rfl)
    | _ => exact mrele_throwError rfl
  | _ => exact mrele_throwError rfl

end

end L4vRefX64.Equiv.ArchVSpace
