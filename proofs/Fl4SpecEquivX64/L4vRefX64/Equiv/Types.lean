import L4vRefX64.Rel.Embed
import L4vRefX64.Rel.Monad
import L4vRefX64.Spec.VMRights_A

namespace L4vRefX64.Equiv.Types

open L4vRefX64.Prim
open L4vRefX64.Rel
open L4vRefX64.Spec

theorem vmReadOnly_eq : Fl4Spec.vmReadOnly = embRightsSet VMRights_A.vm_read_only := by
  ext x; simp [Fl4Spec.vmReadOnly, VMRights_A.vm_read_only, embRightsSet, embRights, HolCompleteLattice.holBot]

theorem vmReadWrite_eq : Fl4Spec.vmReadWrite = embRightsSet VMRights_A.vm_read_write := by
  ext x; simp [Fl4Spec.vmReadWrite, VMRights_A.vm_read_write, embRightsSet, embRights, HolCompleteLattice.holBot]


theorem vmKernelOnly_eq : Fl4Spec.vmKernelOnly = embRightsSet VMRights_A.vm_kernel_only := by
  ext x
  simp [Fl4Spec.vmKernelOnly, VMRights_A.vm_kernel_only, HolCompleteLattice.holBot]

theorem validateVmRights_eq (rs : Set CapRights_A.rights) :
    Fl4Spec.validateVmRights (embRightsSet rs) = embRightsSet (VMRights_A.validate_vm_rights rs) := by
  unfold Fl4Spec.validateVmRights VMRights_A.validate_vm_rights
  simp only [holIf_eq, holMember_eq_true]
  by_cases hr : CapRights_A.rights.AllowRead ∈ rs
  · have hr' : Fl4Spec.Rights.allowRead ∈ embRightsSet rs := (embRightsSet_mem .AllowRead rs).mpr hr
    by_cases hw : CapRights_A.rights.AllowWrite ∈ rs
    · have hw' : Fl4Spec.Rights.allowWrite ∈ embRightsSet rs := (embRightsSet_mem .AllowWrite rs).mpr hw
      simp [hr, hr', hw, hw', vmReadWrite_eq]
    · have hw' : Fl4Spec.Rights.allowWrite ∉ embRightsSet rs := fun h => hw ((embRightsSet_mem .AllowWrite rs).mp h)
      simp [hr, hr', hw, hw', vmReadOnly_eq]
  · have hr' : Fl4Spec.Rights.allowRead ∉ embRightsSet rs := fun h => hr ((embRightsSet_mem .AllowRead rs).mp h)
    simp [hr, hr', vmKernelOnly_eq]

theorem maskVmRights_eq (V R : Set CapRights_A.rights) :
    Fl4Spec.maskVmRights (embRightsSet V) (embRightsSet R) =
      embRightsSet (VMRights_A.mask_vm_rights V R) := by
  unfold Fl4Spec.maskVmRights VMRights_A.mask_vm_rights
  rw [← embRightsSet_inter]
  exact validateVmRights_eq (V ∩ R)

end L4vRefX64.Equiv.Types
