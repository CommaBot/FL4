/-
Equivalence proofs for `Fl4SpecA64/Types.lean` directly against unmodified
`L4vRefA64.Spec.{CapRights_A, VMRights_A, ExceptionTypes_A,
ArchInvocationLabels_H, InvocationLabels_H, ArchLabelFuns_H, InvocationLabels_A}`.
-/
import L4vRefA64.Rel
import L4vRefA64.Equiv.Machine

namespace L4vRefA64.Equiv.Types

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open Fl4SpecA64
open Classical

noncomputable section

theorem AllowSend_eq : Fl4SpecA64.AllowSend = embRights CapRights_A.AllowSend := rfl
theorem AllowRecv_eq : Fl4SpecA64.AllowRecv = embRights CapRights_A.AllowRecv := rfl
theorem CanModify_eq : Fl4SpecA64.CanModify = embRights CapRights_A.CanModify := rfl

theorem allRights_eq : Fl4SpecA64.allRights = embRightsSet CapRights_A.all_rights := by
  unfold Fl4SpecA64.allRights CapRights_A.all_rights
  change Set.univ = embRightsSet Set.univ
  exact embRightsSet_univ.symm

theorem vmKernelOnly_eq : Fl4SpecA64.vmKernelOnly = embRightsSet VMRights_A.vm_kernel_only := by
  ext x; simp [Fl4SpecA64.vmKernelOnly, VMRights_A.vm_kernel_only, embRightsSet, HolCompleteLattice.holBot]

theorem vmReadOnly_eq : Fl4SpecA64.vmReadOnly = embRightsSet VMRights_A.vm_read_only := by
  ext x; simp [Fl4SpecA64.vmReadOnly, VMRights_A.vm_read_only, embRightsSet, embRights, HolCompleteLattice.holBot]

theorem vmReadWrite_eq : Fl4SpecA64.vmReadWrite = embRightsSet VMRights_A.vm_read_write := by
  ext x; simp [Fl4SpecA64.vmReadWrite, VMRights_A.vm_read_write, embRightsSet, embRights, HolCompleteLattice.holBot]

theorem validVmRights_eq :
    Fl4SpecA64.validVmRights = embRightsSet '' VMRights_A.valid_vm_rights := by
  ext s
  simp [Fl4SpecA64.validVmRights, VMRights_A.valid_vm_rights, vmReadWrite_eq, vmReadOnly_eq,
    vmKernelOnly_eq, HolCompleteLattice.holBot]

theorem validateVmRights_eq (rs : Set CapRights_A.rights) :
    Fl4SpecA64.validateVmRights (embRightsSet rs) = embRightsSet (VMRights_A.validate_vm_rights rs) := by
  unfold Fl4SpecA64.validateVmRights VMRights_A.validate_vm_rights
  simp only [holIf_eq, holMember_eq_true]
  by_cases hr : CapRights_A.rights.AllowRead ∈ rs
  · have hr' : Rights.allowRead ∈ embRightsSet rs := (embRightsSet_mem .AllowRead rs).mpr hr
    by_cases hw : CapRights_A.rights.AllowWrite ∈ rs
    · have hw' : Rights.allowWrite ∈ embRightsSet rs := (embRightsSet_mem .AllowWrite rs).mpr hw
      simp [hr, hr', hw, hw', vmReadWrite_eq]
    · have hw' : Rights.allowWrite ∉ embRightsSet rs := fun h => hw ((embRightsSet_mem .AllowWrite rs).mp h)
      simp [hr, hr', hw, hw', vmReadOnly_eq]
  · have hr' : Rights.allowRead ∉ embRightsSet rs := fun h => hr ((embRightsSet_mem .AllowRead rs).mp h)
    simp [hr, hr', vmKernelOnly_eq]

theorem maskVmRights_eq (V R : Set CapRights_A.rights) :
    Fl4SpecA64.maskVmRights (embRightsSet V) (embRightsSet R) =
      embRightsSet (VMRights_A.mask_vm_rights V R) := by
  unfold Fl4SpecA64.maskVmRights VMRights_A.mask_vm_rights
  rw [← embRightsSet_inter]
  exact validateVmRights_eq (V ∩ R)

theorem msgFromLookupFailure_eq (lf : ExceptionTypes_A.lookup_failure) :
    Fl4SpecA64.msgFromLookupFailure (embLookupFailure lf) =
      ExceptionTypes_A.msg_from_lookup_failure lf := by
  cases lf <;> rfl

theorem msgFromSyscallError_eq (e : ExceptionTypes_A.syscall_error) :
    Fl4SpecA64.msgFromSyscallError (embSyscallError e) =
      ExceptionTypes_A.msg_from_syscall_error e := by
  cases e with
  | FailedLookup b lf =>
    cases b <;> simp [Fl4SpecA64.msgFromSyscallError, ExceptionTypes_A.msg_from_syscall_error,
      embSyscallError, msgFromLookupFailure_eq, holListAppend_eq,
      HolNumeral.ofNatVal, HolZero.zeroVal, HolOne.oneVal]
  | _ => rfl

theorem archInvocationLabel_enum_eq :
    ArchInvocationLabels_H.enum_arch_invocation_label.map embArchInvocationLabel =
      ArchInvocationLabel.enum := rfl

theorem genInvocationLabels_enum_eq :
    InvocationLabels_H.enum_gen_invocation_labels.map embGenInvocationLabels =
      GenInvocationLabels.enum := rfl

theorem invocationLabel_enum_eq :
    InvocationLabels_H.enum_invocation_label.map embInvocationLabel =
      InvocationLabel.enum := by
  unfold InvocationLabels_H.enum_invocation_label InvocationLabel.enum
  simp only [holListAppend_eq, holListMap_eq, List.map_append, List.map_map]
  rw [← genInvocationLabels_enum_eq, ← archInvocationLabel_enum_eq]
  simp [List.map_map, Function.comp_def, embInvocationLabel]

theorem invocationLabel_fromEnum_eq (l : InvocationLabels_H.invocation_label) :
    (embInvocationLabel l).fromEnum = holFromEnum l := by
  unfold InvocationLabel.fromEnum holFromEnum
  change InvocationLabel.enum.idxOf (embInvocationLabel l) =
    holTheIndex InvocationLabels_H.enum_invocation_label l
  rw [← invocationLabel_enum_eq]
  have hidx : ∀ (xs : List InvocationLabels_H.invocation_label) (y : InvocationLabels_H.invocation_label),
      y ∈ xs → (xs.map embInvocationLabel).idxOf (embInvocationLabel y) = holTheIndex xs y := by
    intro xs y hy
    induction xs with
    | nil => cases hy
    | cons x xs ih =>
      simp only [List.map_cons, List.idxOf_cons, holTheIndex]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : embInvocationLabel x ≠ embInvocationLabel y := fun h => hxy (embInvocationLabel_injective h)
        have hmem : y ∈ xs := by rcases List.mem_cons.mp hy with rfl | h; exact (hxy rfl).elim; exact h
        simp [hxy, hne, ih hmem]
  apply hidx
  cases l with
  | GenInvocationLabel g => cases g <;> simp [InvocationLabels_H.enum_invocation_label, InvocationLabels_H.enum_gen_invocation_labels]
  | ArchInvocationLabel a => cases a <;> simp [InvocationLabels_H.enum_invocation_label, ArchInvocationLabels_H.enum_arch_invocation_label]

theorem invocationLabel_toEnum_eq (n : Nat) (hn : n < InvocationLabels_H.enum_invocation_label.length) :
    InvocationLabel.toEnum n = embInvocationLabel (holToEnum n) := by
  unfold InvocationLabel.toEnum holToEnum holNth holTheOpt
  simp only [HolEnum.enumList]
  rw [← invocationLabel_enum_eq, List.getElem?_map, List.getElem?_eq_getElem hn]
  rfl

theorem isVSpaceFlushLabel_eq (l : InvocationLabels_H.invocation_label) :
    Fl4SpecA64.isVSpaceFlushLabel (embInvocationLabel l) = ArchLabelFuns_H.isVSpaceFlushLabel l := by
  cases l with
  | GenInvocationLabel g => cases g <;> rfl
  | ArchInvocationLabel a => cases a <;> rfl

theorem isPageFlushLabel_eq (l : InvocationLabels_H.invocation_label) :
    Fl4SpecA64.isPageFlushLabel (embInvocationLabel l) = ArchLabelFuns_H.isPageFlushLabel l := by
  cases l with
  | GenInvocationLabel g => cases g <;> rfl
  | ArchInvocationLabel a => cases a <;> rfl

theorem invocationType_eq (x : Data) :
    Fl4SpecA64.invocationType x = embInvocationLabel (InvocationLabels_A.invocation_type x) := by
  unfold Fl4SpecA64.invocationType InvocationLabels_A.invocation_type
  simp only [holIf_eq, holEx_eq_true, holEq_eq_true]
  have hiff : (∃ v : InvocationLabel, v.fromEnum = Fl4SpecA64.dataToNat x) ↔
      (∃ v : InvocationLabels_H.invocation_label, holFromEnum v = Machine_A.data_to_nat x) := by
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨unembInvocationLabel v, ?_⟩
      rw [← invocationLabel_fromEnum_eq, embInvocationLabel_unemb]; exact hv
    · rintro ⟨v, hv⟩
      exact ⟨embInvocationLabel v, by rw [invocationLabel_fromEnum_eq]; exact hv⟩
  by_cases hL : ∃ v : InvocationLabel, v.fromEnum = Fl4SpecA64.dataToNat x
  · have hH : ∃ v : InvocationLabels_H.invocation_label, holFromEnum v = Machine_A.data_to_nat x := hiff.mp hL
    simp only [hL, hH, ↓reduceIte]
    rcases hH with ⟨v, hv⟩
    have hlt : Machine_A.data_to_nat x < InvocationLabels_H.enum_invocation_label.length := by
      rw [← hv, ← invocationLabel_fromEnum_eq, ← List.length_map embInvocationLabel, invocationLabel_enum_eq]
      unfold InvocationLabel.fromEnum
      have hmem : embInvocationLabel v ∈ InvocationLabel.enum := by
        rw [← invocationLabel_enum_eq]
        refine List.mem_map.mpr ⟨v, ?_, rfl⟩
        cases v with
        | GenInvocationLabel g => cases g <;> simp [InvocationLabels_H.enum_invocation_label, InvocationLabels_H.enum_gen_invocation_labels]
        | ArchInvocationLabel a => cases a <;> simp [InvocationLabels_H.enum_invocation_label, ArchInvocationLabels_H.enum_arch_invocation_label]
      exact List.idxOf_lt_length_of_mem hmem
    exact invocationLabel_toEnum_eq _ hlt
  · have hH : ¬ ∃ v : InvocationLabels_H.invocation_label, holFromEnum v = Machine_A.data_to_nat x :=
      fun h => hL (hiff.mpr h)
    simp only [hL, hH, ↓reduceIte]; rfl

theorem genInvocationType_eq (x : Data) :
    Fl4SpecA64.genInvocationType x = embGenInvocationLabels (InvocationLabels_A.gen_invocation_type x) := by
  unfold Fl4SpecA64.genInvocationType InvocationLabels_A.gen_invocation_type
  rw [invocationType_eq]
  cases InvocationLabels_A.invocation_type x <;> rfl

end
end L4vRefA64.Equiv.Types
