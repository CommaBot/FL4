/-
Equivalence proofs for `Fl4SpecA64/AARCH64/VSpace.lean` directly against unmodified
`L4vRefA64.Spec.{ArchVSpace_A, ArchCSpace_A}`.

Includes:
- **Delta #2 (`lookupIpcBuffer_slot_delta`)**: explicit machine-checked delta theorem
  against unmodified `ArchVSpace_A.lookup_ipc_buffer` (l4v `rt` reads slot 4 =
  `tcb_timeout_handler`; `Fl4SpecA64.lookupIpcBuffer` reads slot 2 = `tcb_ipcframe`).
- Exact unconditional equivalence of all other `ArchVSpace_A` operations
  (`poolForAsid`, `entryForPool`, `vspaceForPool`, `entryForAsid`, `updateAsidPoolEntry`,
  `vspaceForAsid`, `findVspaceForAsid`, `loadVmid`, `updateAsidMap`, `storeVmid`,
  `invalidateTlbByAsid`, `invalidateTlbByAsidVa`, `invalidateAsid`, `invalidateVmidEntry`,
  `invalidateAsidEntry`, `findFreeVmid`, `getVmid`, `handleVmFault`, `armContextSwitch`,
  `setGlobalUserVspace`, `setVmRoot`, `deleteAsidPool`, `deleteAsid`, `unmapPageTable`,
  `vsLookupTable`, `vsLookupSlot`, `unmapPage`, `archDeriveCap`, `archUpdateCapData`,
  `archFinaliseCap`, `isValidVtableRoot`, `checkValidIpcBuffer`, `inUserFrame`,
  `prepareThreadDelete`).
- Exact equivalence of all `ArchCSpace_A` definitions (`cnodeGuardSizeBits`,
  `cnodePaddingBits`, `updateCnodeCapData`, `archIsPhysical`, `archSameRegionAs`,
  `isIrqControlDescendant`, `sameAobjectAs`, `archIsCapRevocable`, `shouldBeArchParentOf`).
-/
import L4vRefA64.Equiv.Retype
import L4vRefA64.Equiv.ArchVCPU

namespace L4vRefA64.Equiv.ArchVSpace

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Deterministic
open L4vRefA64.Equiv.KHeap
open L4vRefA64.Equiv.CSpaceAcc
open L4vRefA64.Equiv.ArchVCPU
open L4vRefA64.Equiv.Retype
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## `arch_cap` Discriminators -/

theorem isFrameCap_eq (c : Arch_Structs_A.arch_cap) :
    (embArchCap c).isFrameCap = c.is_FrameCap := by
  cases c <;> apply Bool.eq_iff_iff.mpr <;>
    simp [ArchCap.isFrameCap, Arch_Structs_A.arch_cap.is_FrameCap, embArchCap, holEx_eq_true, holEq_eq_true]

theorem isPageTableCap_eq (c : Arch_Structs_A.arch_cap) :
    (embArchCap c).isPageTableCap = c.is_PageTableCap := by
  cases c <;> apply Bool.eq_iff_iff.mpr <;>
    simp [ArchCap.isPageTableCap, Arch_Structs_A.arch_cap.is_PageTableCap, embArchCap, holEx_eq_true, holEq_eq_true]

theorem isSMCCap_eq (c : Arch_Structs_A.arch_cap) :
    (embArchCap c).isSMCCap = c.is_SMCCap := by
  cases c <;> apply Bool.eq_iff_iff.mpr <;>
    simp [ArchCap.isSMCCap, Arch_Structs_A.arch_cap.is_SMCCap, embArchCap, holEx_eq_true, holEq_eq_true]

theorem isSGISignalCap_eq (c : Arch_Structs_A.arch_cap) :
    (embArchCap c).isSGISignalCap = c.is_SGISignalCap := by
  cases c <;> apply Bool.eq_iff_iff.mpr <;>
    simp [ArchCap.isSGISignalCap, Arch_Structs_A.arch_cap.is_SGISignalCap, embArchCap, holEx_eq_true, holEq_eq_true]

/-! ## Pure `ArchVSpace_A` & `ArchCSpace_A` Helpers -/

theorem entryForPool_eq (poolPtr : ObjRef) (asid : Asid)
    (poolsH : ObjRef → Option (BitVec 9 → Option Arch_Structs_A.asid_pool_entry))
    (poolsL : ObjRef → Option AsidPool)
    (hpools : ∀ p, poolsL p = (poolsH p).map embAsidPool) :
    Fl4SpecA64.entryForPool poolPtr asid poolsL =
      (ArchVSpace_A.entry_for_pool poolPtr asid poolsH).map embAsidPoolEntry := by
  unfold Fl4SpecA64.entryForPool ArchVSpace_A.entry_for_pool
  simp only [Fl4SpecA64.oapply, Reader_Option_Monad.oapply, Bind.bind,
    ReaderT.bind, holOBind]
  rw [hpools poolPtr, asidLowBitsOf_eq]
  cases poolsH poolPtr with
  | none => rfl
  | some pool => rfl

theorem vspaceForPool_eq (poolPtr : ObjRef) (asid : Asid)
    (poolsH : ObjRef → Option (BitVec 9 → Option Arch_Structs_A.asid_pool_entry))
    (poolsL : ObjRef → Option AsidPool)
    (hpools : ∀ p, poolsL p = (poolsH p).map embAsidPool) :
    Fl4SpecA64.vspaceForPool poolPtr asid poolsL =
      ArchVSpace_A.vspace_for_pool poolPtr asid poolsH := by
  unfold Fl4SpecA64.vspaceForPool ArchVSpace_A.vspace_for_pool
  simp only [Bind.bind, ReaderT.bind, Lookup.oreturn, holOBind]
  rw [entryForPool_eq poolPtr asid poolsH poolsL hpools]
  cases ArchVSpace_A.entry_for_pool poolPtr asid poolsH with
  | none => rfl
  | some e => cases e; rfl

theorem archUpdateCapData_eq (preserve : Bool) (data : Data) (c : Arch_Structs_A.arch_cap) :
    Fl4SpecA64.archUpdateCapData preserve data (embArchCap c) =
      embCap (ArchVSpace_A.arch_update_cap_data preserve data c) := by
  cases c <;> simp [Fl4SpecA64.archUpdateCapData, ArchVSpace_A.arch_update_cap_data,
    embArchCap, embCap, ArchCap.isSMCCap, Arch_Structs_A.arch_cap.is_SMCCap,
    ArchCap.acapSmcBadge, Arch_Structs_A.arch_cap.acap_smc_badge, Arch_Structs_A.case_arch_cap,
    holIf_eq, holConj_eq_true, holNot_eq_true, holEq_eq_true, HolZero.zeroVal]
  split_ifs <;> rfl

theorem isValidVtableRoot_eq (c : Structures_A.cap) :
    Fl4SpecA64.isValidVtableRoot (embCap c) = ArchVSpace_A.is_valid_vtable_root c := by
  cases c with
  | ArchObjectCap a =>
    cases a with
    | PageTableCap _ ptT m => cases ptT <;> cases m <;> rfl
    | _ => rfl
  | _ => rfl

theorem cnodeGuardSizeBits_eq :
    Fl4SpecA64.cnodeGuardSizeBits = ArchCSpace_A.cnode_guard_size_bits := rfl

theorem cnodePaddingBits_eq :
    Fl4SpecA64.cnodePaddingBits = ArchCSpace_A.cnode_padding_bits := rfl

theorem updateCnodeCapData_eq (w : Data) :
    Fl4SpecA64.updateCnodeCapData w = ArchCSpace_A.update_cnode_cap_data w := by
  unfold Fl4SpecA64.updateCnodeCapData ArchCSpace_A.update_cnode_cap_data
  simp only [holLet_eq, cnodeGuardSizeBits_eq, cnodePaddingBits_eq, mask_eq]
  rfl

theorem archIsPhysical_eq (c : Arch_Structs_A.arch_cap) :
    Fl4SpecA64.archIsPhysical (embArchCap c) = ArchCSpace_A.arch_is_physical c := by
  cases c <;> rfl

theorem isIrqControlDescendant_eq (c : Arch_Structs_A.arch_cap) :
    Fl4SpecA64.isIrqControlDescendant (embArchCap c) = ArchCSpace_A.is_irq_control_descendant c :=
  isSGISignalCap_eq c

theorem archSameRegionAs_iff (c c' : Arch_Structs_A.arch_cap) :
    ArchCSpace_A.arch_same_region_as c c' = true ↔
      Fl4SpecA64.archSameRegionAs (embArchCap c) (embArchCap c') := by
  cases c with
  | FrameCap r R sz dev m =>
    unfold ArchCSpace_A.arch_same_region_as Fl4SpecA64.archSameRegionAs
    simp only [holConj_eq_true, holLet_eq, holLe_eq_true, HolOrd.leVal, HolSub.subVal,
      HolAdd.addVal, HolOne.oneVal, holWordShiftl, ← isFrameCap_eq]
    cases c' with
    | FrameCap r' R' sz' dev' m' =>
      simp only [ArchCap.isFrameCap, embArchCap,
        Arch_Structs_A.arch_cap.acap_obj, ArchCap.acapObj,
        Arch_Structs_A.arch_cap.acap_fsize, ArchCap.acapFsize,
        pageBitsForSize_eq, ge_iff_le]
      rfl
    | _ => simp [ArchCap.isFrameCap, embArchCap]
  | PageTableCap r ptT m =>
    unfold ArchCSpace_A.arch_same_region_as Fl4SpecA64.archSameRegionAs
    simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true]
    cases c' with
    | PageTableCap r' ptT' m' =>
      simp [embArchCap, embPtType_injective.eq_iff]
    | _ => simp [embArchCap]
  | ASIDControlCap =>
    unfold ArchCSpace_A.arch_same_region_as Fl4SpecA64.archSameRegionAs
    cases c' <;> simp [embArchCap, holEq]
  | ASIDPoolCap r b =>
    unfold ArchCSpace_A.arch_same_region_as Fl4SpecA64.archSameRegionAs
    simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true]
    cases c' with
    | ASIDPoolCap r' b' =>
      simp [embArchCap]
    | _ => simp [embArchCap]
  | VCPUCap r =>
    unfold ArchCSpace_A.arch_same_region_as Fl4SpecA64.archSameRegionAs
    simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true]
    cases c' with
    | VCPUCap r' =>
      simp [embArchCap]
    | _ => simp [embArchCap]
  | SGISignalCap irq tgt =>
    unfold ArchCSpace_A.arch_same_region_as Fl4SpecA64.archSameRegionAs
    cases c' with
    | SGISignalCap irq' tgt' =>
      simp only [embArchCap, holEq_eq_true, Arch_Structs_A.arch_cap.SGISignalCap.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h; injection h with h1 h2; exact ⟨h1, embSgiTarget_injective h2⟩
    | _ => simp [embArchCap, holEq]
  | SMCCap b =>
    unfold ArchCSpace_A.arch_same_region_as Fl4SpecA64.archSameRegionAs
    simp only [embArchCap]
    change c'.is_SMCCap = true ↔ (embArchCap c').isSMCCap = true
    rw [← isSMCCap_eq]

theorem sameAobjectAs_iff (c c' : Arch_Structs_A.arch_cap) :
    ArchCSpace_A.same_aobject_as c c' = true ↔
      Fl4SpecA64.sameAobjectAs (embArchCap c) (embArchCap c') := by
  cases c with
  | FrameCap ref R sz dev m =>
    cases c' with
    | FrameCap ref' R' sz' dev' m' =>
      unfold ArchCSpace_A.same_aobject_as Fl4SpecA64.sameAobjectAs
      simp only [holCaseProd_eq, Arch_Structs_A.case_arch_cap, embArchCap,
        holConj_eq_true, holEq_eq_true, holLe_eq_true, HolOrd.leVal, HolSub.subVal,
        HolAdd.addVal, HolPow.powVal, HolNumeral.ofNatVal, HolOne.oneVal,
        Prod.mk.injEq, embVMPageSize_eq_iff, pageBitsForSize_eq]
      have hpow : BitVec.ofNat 64 ((2#64).toNat ^ MachineTypes.pageBitsForSize sz) =
          (2 : Word) ^ MachineTypes.pageBitsForSize sz := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_pow]
      rw [hpow]; rfl
    | _ =>
      unfold ArchCSpace_A.same_aobject_as Fl4SpecA64.sameAobjectAs
      simp only [holCaseProd_eq, Arch_Structs_A.case_arch_cap, embArchCap]
      exact archSameRegionAs_iff (.FrameCap ref R sz dev m) _
  | SGISignalCap irq tgt =>
    simp [ArchCSpace_A.same_aobject_as, Fl4SpecA64.sameAobjectAs, embArchCap,
      holCaseProd_eq, Arch_Structs_A.case_arch_cap]
  | _ =>
    unfold ArchCSpace_A.same_aobject_as Fl4SpecA64.sameAobjectAs
    simp only [holCaseProd_eq, Arch_Structs_A.case_arch_cap, embArchCap]
    exact archSameRegionAs_iff _ c'

theorem archIsCapRevocable_iff (newCap srcCap : Structures_A.cap)
    (hsrc : (∃ b, newCap = .ArchObjectCap (.SMCCap b)) →
      ∃ b', srcCap = .ArchObjectCap (.SMCCap b')) :
    ArchCSpace_A.arch_is_cap_revocable newCap srcCap = true ↔
      Fl4SpecA64.archIsCapRevocable (embCap newCap) (embCap srcCap) := by
  cases newCap with
  | ArchObjectCap a =>
    cases a with
    | SGISignalCap irq tgt =>
      unfold ArchCSpace_A.arch_is_cap_revocable Fl4SpecA64.archIsCapRevocable
      cases srcCap <;> simp [embCap, embArchCap, Structures_A.case_cap, Arch_Structs_A.case_arch_cap, holEq]
    | SMCCap badge =>
      obtain ⟨b', rfl⟩ := hsrc ⟨badge, rfl⟩
      simp [ArchCSpace_A.arch_is_cap_revocable, Fl4SpecA64.archIsCapRevocable,
        embCap, embArchCap, Structures_A.case_cap, Arch_Structs_A.case_arch_cap,
        Structures_A.cap.the_arch_cap, Cap.theArchCap,
        Arch_Structs_A.arch_cap.acap_smc_badge, ArchCap.acapSmcBadge,
        holNot_eq_true, ne_eq, holEq_eq_true]
    | _ =>
      simp [ArchCSpace_A.arch_is_cap_revocable, Fl4SpecA64.archIsCapRevocable,
        embCap, embArchCap, Structures_A.case_cap, Arch_Structs_A.case_arch_cap]
  | _ =>
    simp [ArchCSpace_A.arch_is_cap_revocable, Fl4SpecA64.archIsCapRevocable,
      embCap, Structures_A.case_cap]

theorem shouldBeArchParentOf_iff (acap acap' : Arch_Structs_A.arch_cap) (orig' : Bool)
    (hsmc : acap.is_SMCCap = true → acap'.is_SMCCap = true) :
    ArchCSpace_A.should_be_arch_parent_of acap acap' orig' = true ↔
      Fl4SpecA64.shouldBeArchParentOf (embArchCap acap) (embArchCap acap') orig' := by
  unfold ArchCSpace_A.should_be_arch_parent_of Fl4SpecA64.shouldBeArchParentOf
  simp only [holConj_eq_true, holImp_eq_true, holNot_eq_true, ne_eq, holEq_eq_true,
    HolZero.zeroVal, isSGISignalCap_eq, isSMCCap_eq]
  cases acap with
  | SMCCap b =>
    have h' : acap'.is_SMCCap = true := hsmc (by rw [← isSMCCap_eq]; rfl)
    cases acap' with
    | SMCCap b' =>
      simp [← isSMCCap_eq, ← isSGISignalCap_eq, ArchCap.isSMCCap, ArchCap.isSGISignalCap,
        Arch_Structs_A.arch_cap.acap_smc_badge, Arch_Structs_A.case_arch_cap,
        ArchCap.acapSmcBadge, embArchCap]
    | _ => rw [← isSMCCap_eq] at h'; simp [embArchCap, ArchCap.isSMCCap] at h'
  | _ =>
    simp [← isSMCCap_eq, ← isSGISignalCap_eq, embArchCap, ArchCap.isSMCCap, ArchCap.isSGISignalCap]

/-! ## Monadic `ArchVSpace_A` Operations -/

section ArchVSpaceMonad

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

/-- Helper evaluating the cap-to-IPC-buffer-address decode logic shared by both
unmodified `ArchVSpace_A.lookup_ipc_buffer` (slot 4) and `Fl4SpecA64.lookupIpcBuffer` (slot 2). -/
def decodeIpcBufferCap (isReceiver : Bool) (bufferPtr : Word) :
    Structures_A.cap → Option ObjRef
  | .ArchObjectCap (.FrameCap p R vms false _) =>
    if VMRights_A.vm_read_write ⊆ R ∨ (VMRights_A.vm_read_only ⊆ R ∧ ¬isReceiver = true)
    then some (p + (bufferPtr &&& mask (Fl4SpecA64.pageBitsForSize (embVMPageSize vms))))
    else none
  | _ => none

/-- **Delta #2 (`PORTING.md` — `lookup_ipc_buffer` slot 4 vs slot 2)**:
On any `StateRel` state where `sH.kheap thread = some (.TCB tcb)`, unmodified
`ArchVSpace_A.lookup_ipc_buffer` reads slot 4 (`tcb.tcb_timeout_handler`), whereas
`Fl4SpecA64.lookupIpcBuffer` reads slot 2 (`tcb.tcb_ipcframe`). -/
theorem lookupIpcBuffer_slot_delta (isReceiver : Bool) (thread : ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    {tcb : Structures_A.tcb} (htcb : sH.kheap thread = some (.TCB tcb)) :
    ArchVSpace_A.lookup_ipc_buffer isReceiver thread sH =
      ({(decodeIpcBufferCap isReceiver tcb.tcb_ipc_buffer tcb.tcb_timeout_handler, sH)}, false) ∧
    Fl4SpecA64.lookupIpcBuffer isReceiver thread sL =
      ({(decodeIpcBufferCap isReceiver tcb.tcb_ipc_buffer tcb.tcb_ipcframe, sL)}, False) := by
  have htcbL : sL.kheap thread = some (.tcb (embTcb tcb)) := by
    rw [hs.kheap_eq thread, htcb]; rfl
  have hsubRW : ∀ R : Set CapRights_A.rights,
      (Fl4SpecA64.vmReadWrite ⊆ embRightsSet R ↔ VMRights_A.vm_read_write ⊆ R) := by
    intro R; rw [vmReadWrite_eq]; exact Set.image_subset_image_iff embRights_injective
  have hsubRO : ∀ R : Set CapRights_A.rights,
      (Fl4SpecA64.vmReadOnly ⊆ embRightsSet R ↔ VMRights_A.vm_read_only ⊆ R) := by
    intro R; rw [vmReadOnly_eq]; exact Set.image_subset_image_iff embRights_injective
  have hcapH : CSpaceAcc_A.get_cap (thread, Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 4)) sH =
      ({(tcb.tcb_timeout_handler, sH)}, false) := by
    unfold CSpaceAcc_A.get_cap KHeap_A.get_object KHeap_A.read_object holSwp
    have h4 : Structures_A.tcb_cnode_map tcb (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 4)) =
        some tcb.tcb_timeout_handler := by
      unfold Structures_A.tcb_cnode_map
      simp [holFunUpd_eq, Function.update, HolNumeral.ofNatVal]
    simp [holCaseProd_eq, holBind, holGetsThe, holAssertOpt, htcb,
      Structures_A.case_kernel_object, holReturn, h4]
  have hcapL : Fl4SpecA64.getCap (thread, Fl4SpecA64.tcbCnodeIndex 2) sL =
      ({(embCap tcb.tcb_ipcframe, sL)}, False) := by
    unfold Fl4SpecA64.getCap Fl4SpecA64.getObject Fl4SpecA64.readObject
    have h2 : Fl4SpecA64.tcbCnodeMap (embTcb tcb) (Fl4SpecA64.tcbCnodeIndex 2) =
        some (embCap tcb.tcb_ipcframe) := by
      unfold Fl4SpecA64.tcbCnodeMap
      have hne26 : Fl4SpecA64.tcbCnodeIndex 2 ≠ Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbHighVSpaceSlot := by decide
      have hne25 : Fl4SpecA64.tcbCnodeIndex 2 ≠ Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbStage2Slot := by decide
      have hne24 : Fl4SpecA64.tcbCnodeIndex 2 ≠ Fl4SpecA64.tcbCnodeIndex 4 := by decide
      have hne23 : Fl4SpecA64.tcbCnodeIndex 2 ≠ Fl4SpecA64.tcbCnodeIndex 3 := by decide
      simp [embTcb, hne26, hne25, hne24, hne23]
    simp [Bind.bind, Pure.pure, NonDet.bind, NonDet.getsThe, NonDet.assertOpt, NonDet.pure, htcbL, h2]
  have htgH : KHeap_A.thread_get Structures_A.tcb_ext.tcb_ipc_buffer thread sH =
      ({(tcb.tcb_ipc_buffer, sH)}, false) := by
    unfold KHeap_A.thread_get KHeap_A.get_tcb KHeap_A.read_object holSwp
    simp [holFunApp, holBind, holGetsThe, holAssertOpt, htcb, Structures_A.case_kernel_object, holReturn]
  have htgL : Fl4SpecA64.threadGet (fun t => t.tcbIpcBuffer) thread sL =
      ({(tcb.tcb_ipc_buffer, sL)}, False) := by
    unfold Fl4SpecA64.threadGet Fl4SpecA64.getTcb Fl4SpecA64.readObject
    simp [Bind.bind, Pure.pure, NonDet.bind, NonDet.getsThe, NonDet.assertOpt, NonDet.pure, htcbL, embTcb]
  have hbindH : ∀ {α β : Type} (m : Structures_A.state ZH → Set (α × Structures_A.state ZH) × Bool)
      (f : α → Structures_A.state ZH → Set (β × Structures_A.state ZH) × Bool) (v : α),
      m sH = ({(v, sH)}, false) → holBind m f sH = f v sH := by
    intro α β m f v hm
    unfold holBind; rw [hm]
    apply Prod.ext
    · ext p; simp
    · simp
  have hbindL : ∀ {α β : Type} (m : NonDet (State ZL) α) (f : α → NonDet (State ZL) β) (v : α),
      m sL = ({(v, sL)}, False) → (m >>= f) sL = f v sL := by
    intro α β m f v hm
    change NonDet.bind m f sL = f v sL
    unfold NonDet.bind; rw [hm]
    apply Prod.ext
    · ext p; simp
    · simp
  constructor
  · unfold ArchVSpace_A.lookup_ipc_buffer
    rw [hbindH _ _ _ htgH]
    simp only [holFunApp]
    rw [holBind_return_left]
    rw [hbindH _ _ _ hcapH]
    cases tcb.tcb_timeout_handler with
    | ArchObjectCap a =>
      cases a with
      | FrameCap p R vms dev mp =>
        cases dev with
        | true => rfl
        | false =>
          by_cases hcond : VMRights_A.vm_read_write ⊆ R ∨
              (VMRights_A.vm_read_only ⊆ R ∧ ¬isReceiver = true)
          · have hcondH : holDisj (holLe VMRights_A.vm_read_write R)
                (holConj (holLe VMRights_A.vm_read_only R) (holNot isReceiver)) = true := by
              simp only [holDisj_eq_true, holConj_eq_true, holLe_eq_true, HolOrd.leVal,
                holNot_eq_true]
              exact hcond
            simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap, holCaseBool_false,
              decodeIpcBufferCap, hcondH, hcond, holIf_true, ↓reduceIte, holReturn]
            rw [← pageBitsForSize_eq, ← mask_eq]
            rfl
          · have hcondH : holDisj (holLe VMRights_A.vm_read_write R)
                (holConj (holLe VMRights_A.vm_read_only R) (holNot isReceiver)) = false := by
              cases hb : holDisj (holLe VMRights_A.vm_read_write R)
                  (holConj (holLe VMRights_A.vm_read_only R) (holNot isReceiver))
              · rfl
              · simp only [holDisj_eq_true, holConj_eq_true, holLe_eq_true, HolOrd.leVal,
                  holNot_eq_true] at hb
                exact absurd hb hcond
            simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap, holCaseBool_false,
              decodeIpcBufferCap, hcondH, hcond, holIf_false, ↓reduceIte, holReturn]
      | _ => rfl
    | _ => rfl
  · unfold Fl4SpecA64.lookupIpcBuffer
    rw [hbindL _ _ _ htgL]
    rw [hbindL (pure _) _ _ rfl]
    rw [hbindL _ _ _ hcapL]
    cases tcb.tcb_ipcframe with
    | ArchObjectCap a =>
      cases a with
      | FrameCap p R vms dev mp =>
        cases dev with
        | true => rfl
        | false =>
          simp only [embCap, embArchCap, decodeIpcBufferCap, hsubRW, hsubRO]
          split_ifs <;> rfl
      | _ => rfl
    | _ => rfl

theorem poolForAsid_equiv (asid : Asid) :
    LookupRel SR Eq
      (ArchVSpace_A.pool_for_asid asid) (Fl4SpecA64.poolForAsid asid) := by
  intro sH sL hs
  unfold ArchVSpace_A.pool_for_asid Fl4SpecA64.poolForAsid
  rw [asidTable_eq hs, asidHighBitsOf_eq]
  unfold ArchVSpaceAcc_A.asid_table
  cases sH.arch_state.arm_asid_table (ArchVSpaceAcc_A.asid_high_bits_of asid) <;> simp [OptRel]

theorem entryForAsid_equiv (asid : Asid) :
    LookupRel SR (FunRel embAsidPoolEntry)
      (ArchVSpace_A.entry_for_asid asid) (Fl4SpecA64.entryForAsid asid) := by
  unfold ArchVSpace_A.entry_for_asid Fl4SpecA64.entryForAsid
  refine lookup_bind (poolForAsid_equiv asid) fun pH pL hp => ?_
  subst hp
  intro sH sL hs
  rw [optRel_funRel]
  exact entryForPool_eq pH asid (ArchVSpaceAcc_A.asid_pools_of sH) (Fl4SpecA64.asidPoolsOf sL)
    (asidPoolsOf_eq hs)

theorem updateAsidPoolEntry_equiv
    {fH : Arch_Structs_A.asid_pool_entry → Option Arch_Structs_A.asid_pool_entry}
    {fL : AsidPoolEntry → Option AsidPoolEntry}
    (hf : ∀ e, fL (embAsidPoolEntry e) = (fH e).map embAsidPoolEntry) (asid : Asid) :
    MRel SR Eq
      (ArchVSpace_A.update_asid_pool_entry fH asid)
      (Fl4SpecA64.updateAsidPoolEntry fL asid) := by
  unfold ArchVSpace_A.update_asid_pool_entry Fl4SpecA64.updateAsidPoolEntry
  refine mrel_bind (mrel_getsThe (poolForAsid_equiv asid)) fun pH pL hp => ?_
  subst hp
  refine mrel_bind (getAsidPool_equiv pH) fun poolH poolL hpool => ?_
  subst hpool
  refine mrel_bind (mrel_return (asidLowBitsOf_eq asid).symm) fun idxH idxL hidx => ?_
  subst hidx
  refine mrel_bind (mrel_assertOpt (Ra := FunRel embAsidPoolEntry)
    (by rw [optRel_funRel]; rfl)) fun eH eL he => ?_
  subst he
  have hupd : Function.update (embAsidPool poolH) idxH (fL (embAsidPoolEntry eH)) =
      embAsidPool (holFunUpd poolH idxH (fH eH)) := by
    funext k
    by_cases hk : k = idxH
    · subst hk; simp [Function.update, holFunUpd_eq, embAsidPool, hf]
    · simp [Function.update, holFunUpd_eq, embAsidPool, hk]
  rw [hupd]
  exact setAsidPool_equiv pH _

theorem vspaceForAsid_equiv (asid : Asid) :
    LookupRel SR Eq
      (ArchVSpace_A.vspace_for_asid asid) (Fl4SpecA64.vspaceForAsid asid) := by
  unfold ArchVSpace_A.vspace_for_asid Fl4SpecA64.vspaceForAsid
  have hlt : holLt (HolZero.zeroVal (α := BitVec 16)) asid = true ↔ (0 : Asid) < asid := by
    unfold holLt HolOrd.ltVal HolZero.zeroVal
    rw [decide_eq_true_eq]
    rfl
  refine lookup_bind (lookup_oassert' hlt) fun _ _ _ => ?_
  refine lookup_bind (entryForAsid_equiv asid) fun eH eL he => ?_
  subst he
  exact lookup_oreturn (by cases eH; rfl)

private theorem liftE_gets_bindE {σ ε α β : Type} (f : σ → α) (g : α → NonDetE σ ε β) (s : σ) :
    ExceptT.run (NonDetE.liftE (NonDet.gets f) >>= g) s = ExceptT.run (g (f s)) s := by
  change NonDet.bind (NonDet.bind (NonDet.gets f) (fun a => NonDet.pure (Except.ok a)))
    (fun r => match r with | Except.ok a => ExceptT.run (g a) | Except.error e => NonDet.pure (Except.error e)) s =
    ExceptT.run (g (f s)) s
  unfold NonDet.bind NonDet.gets NonDet.pure
  apply Prod.ext
  · ext p; simp
  · simp

theorem holBind_assoc {σ α β γ : Type}
    (m : HolNonDet σ α) (f : α → HolNonDet σ β) (g : β → HolNonDet σ γ) :
    holBind (holBind m f) g = holBind m (fun a => holBind (f a) g) := by
  funext s
  simp only [holBind]
  apply Prod.ext
  · ext p
    change (∃ q ∈ {r | ∃ r0 ∈ (m s).1, r ∈ (f r0.1 r0.2).1}, p ∈ (g q.1 q.2).1) ↔
      (∃ r0 ∈ (m s).1, p ∈ {q | ∃ q0 ∈ (f r0.1 r0.2).1, q ∈ (g q0.1 q0.2).1})
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨r, hr, hq⟩, hp⟩; exact ⟨r, hr, q, hq, hp⟩
    · rintro ⟨r, hr, q, hq, hp⟩; exact ⟨q, ⟨r, hr, hq⟩, hp⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Set.mem_ofPred_eq]
    constructor
    · rintro ((hm | ⟨r, hr, hrf⟩) | ⟨q, ⟨r, hr, hq⟩, hqf⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨r, hr, Or.inl hrf⟩
      · exact Or.inr ⟨r, hr, Or.inr ⟨q, hq, hqf⟩⟩
    · rintro (hm | ⟨r, hr, hrf | ⟨q, hq, hqf⟩⟩)
      · exact Or.inl (Or.inl hm)
      · exact Or.inl (Or.inr ⟨r, hr, hrf⟩)
      · exact Or.inr ⟨q, ⟨r, hr, hq⟩, hqf⟩

theorem holBindE_assoc {σ ε α β γ : Type}
    (m : HolNonDet σ (Sum ε α)) (f : α → HolNonDet σ (Sum ε β)) (g : β → HolNonDet σ (Sum ε γ)) :
    holBindE (holBindE m f) g = holBindE m (fun a => holBindE (f a) g) := by
  unfold holBindE
  rw [holBind_assoc]
  congr 1; funext x
  cases x with
  | inl e => unfold holThrowError; rw [holBind_return_left]
  | inr a => rfl

theorem findVspaceForAsid_equiv (asid : Asid) :
    MRelE SR (FunRel embLookupFailure) Eq
      (ArchVSpace_A.find_vspace_for_asid asid) (Fl4SpecA64.findVspaceForAsid asid) := by
  unfold ArchVSpace_A.find_vspace_for_asid Fl4SpecA64.findVspaceForAsid
  refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => ?_)) fun vH vL hv => ?_
  · have h := vspaceForAsid_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) asid sH sL hs
    cases h1 : ArchVSpace_A.vspace_for_asid asid sH <;>
      cases h2 : Fl4SpecA64.vspaceForAsid asid sL <;> simp [h1, h2, OptRel] at h ⊢
    exact h
  · subst hv
    intro sH sL hs
    have hfilt : ∀ p : ObjRef → Bool, (∀ r, vH = some r → p r = true) → vH.filter p = vH := by
      intro p hp
      cases vH with
      | none => rfl
      | some r => simp [Option.filter, hp r rfl]
    have hgoal : MRelE SR (FunRel embLookupFailure) Eq
        (holThrowOpt .InvalidRoot vH) (NonDetE.throwOpt LookupFailure.invalidRoot vH) :=
      mrele_throwOpt (Ra := Eq) (Re := FunRel embLookupFailure) (eH := .InvalidRoot)
        (eL := LookupFailure.invalidRoot) rfl (by cases vH <;> simp [OptRel])
    have hg := hgoal sH sL hs
    rw [liftE_gets_bindE, hfilt]
    · exact hg
    · intro r _
      have hk := hs.kheap_eq r
      cases hkh : sH.kheap r with
      | none => simp [hk, hkh]
      | some ko =>
        cases ko with
        | ArchObj ao => cases ao <;> simp [hk, hkh, embKernelObject, embArchKobj]
        | _ => simp [hk, hkh, embKernelObject]

theorem loadVmid_equiv (asid : Asid) :
    MRel SR Eq
      (ArchVSpace_A.load_vmid asid) (Fl4SpecA64.loadVmid asid) := by
  unfold ArchVSpace_A.load_vmid Fl4SpecA64.loadVmid
  refine mrel_bind (mrel_gets fun _ _ hs => (asidMap_eq hs).symm) fun mH mL hm => ?_
  subst hm; exact mrel_return rfl

theorem updateAsidMap_equiv (asid : Asid) (vmidOpt : Option Vmid) :
    MRel SR Eq
      (ArchVSpace_A.update_asid_map asid vmidOpt) (Fl4SpecA64.updateAsidMap asid vmidOpt) := by
  unfold ArchVSpace_A.update_asid_map Fl4SpecA64.updateAsidMap
  refine mrel_bind (mrel_gets fun _ _ hs => (asidMap_eq hs).symm) fun mH mL hm => ?_
  subst hm
  refine mrel_bind (mrel_return (by funext k; unfold holFunUpd Function.update; split_ifs <;> rfl))
    fun m'H m'L hm' => ?_
  subst hm'
  exact mrel_modify fun _ _ hs =>
    { hs with archState_eq := (by
        simp [hs.archState_eq, embArchState, Structures_A.abstract_state.arch_state_update,
          Arch_Structs_A.arch_state.arm_asid_map_update]) }

theorem storeVmid_equiv (asid : Asid) (hwAsid : Vmid) :
    MRel SR Eq
      (ArchVSpace_A.store_vmid asid hwAsid) (Fl4SpecA64.storeVmid asid hwAsid) := by
  unfold ArchVSpace_A.store_vmid Fl4SpecA64.storeVmid
  refine mrel_kbind (updateAsidMap_equiv asid (some hwAsid)) ?_
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
    fun tH tL ht => ?_
  subst ht
  refine mrel_bind (mrel_return (by funext k; unfold holFunUpd Function.update; split_ifs <;> rfl))
    fun t'H t'L ht' => ?_
  subst ht'
  exact mrel_modify fun _ _ hs =>
    { hs with archState_eq := (by
        simp [hs.archState_eq, embArchState, Structures_A.abstract_state.arch_state_update,
          Arch_Structs_A.arch_state.arm_vmid_table_update]) }

theorem invalidateTlbByAsid_equiv (hop : OpaqueRel RestRel) (asid : Asid) :
    MRel SR Eq
      (ArchVSpace_A.invalidate_tlb_by_asid asid) (Fl4SpecA64.invalidateTlbByAsid asid) := by
  unfold ArchVSpace_A.invalidate_tlb_by_asid Fl4SpecA64.invalidateTlbByAsid
  refine mrel_bind (loadVmid_equiv asid) fun oH oL ho => ?_
  subst ho
  cases oH with
  | none => exact mrel_return rfl
  | some vmid => exact mrel_doMachineOp (invalidateTranslationASID_equiv hop _)

theorem invalidateTlbByAsidVa_equiv (hop : OpaqueRel RestRel) (asid : Asid) (vaddr : VSpaceRef) :
    MRel SR Eq
      (ArchVSpace_A.invalidate_tlb_by_asid_va asid vaddr)
      (Fl4SpecA64.invalidateTlbByAsidVa asid vaddr) := by
  unfold ArchVSpace_A.invalidate_tlb_by_asid_va Fl4SpecA64.invalidateTlbByAsidVa
  refine mrel_bind (loadVmid_equiv asid) fun oH oL ho => ?_
  subst ho
  cases oH with
  | none => exact mrel_return rfl
  | some vmid =>
    rw [wordBits_eq, asidBits_eq, pageBits_eq]
    exact mrel_doMachineOp (invalidateTranslationSingle_equiv hop _)

theorem invalidateAsid_equiv (asid : Asid) :
    MRel SR Eq
      (ArchVSpace_A.invalidate_asid asid) (Fl4SpecA64.invalidateAsid asid) :=
  updateAsidMap_equiv asid none

theorem invalidateVmidEntry_equiv (vmid : Vmid) :
    MRel SR Eq
      (ArchVSpace_A.invalidate_vmid_entry vmid) (Fl4SpecA64.invalidateVmidEntry vmid) := by
  unfold ArchVSpace_A.invalidate_vmid_entry Fl4SpecA64.invalidateVmidEntry
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
    fun tH tL ht => ?_
  subst ht
  refine mrel_bind (mrel_return (by funext k; unfold holFunUpd Function.update; split_ifs <;> rfl))
    fun t'H t'L ht' => ?_
  subst ht'
  exact mrel_modify fun _ _ hs =>
    { hs with archState_eq := (by
        simp [hs.archState_eq, embArchState, Structures_A.abstract_state.arch_state_update,
          Arch_Structs_A.arch_state.arm_vmid_table_update]) }

theorem invalidateAsidEntry_equiv (asid : Asid) :
    MRel SR Eq
      (ArchVSpace_A.invalidate_asid_entry asid) (Fl4SpecA64.invalidateAsidEntry asid) := by
  unfold ArchVSpace_A.invalidate_asid_entry Fl4SpecA64.invalidateAsidEntry
  refine mrel_bind (loadVmid_equiv asid) fun oH oL ho => ?_
  subst ho
  refine mrel_kbind (mrel_when (by simp [holNot_eq_true, ne_eq, holEq_eq_true]) fun hne => ?_)
    (invalidateAsid_equiv asid)
  cases oH with
  | none => exact absurd rfl hne
  | some v => exact invalidateVmidEntry_equiv v

theorem findFreeVmid_equiv (hop : OpaqueRel RestRel) :
    MRel SR Eq
      ArchVSpace_A.find_free_vmid Fl4SpecA64.findFreeVmid := by
  unfold ArchVSpace_A.find_free_vmid Fl4SpecA64.findFreeVmid
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
    fun vtH vtL hvt => ?_
  subst hvt
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
    fun nvH nvL hnv => ?_
  subst hnv
  have hmax : (holMaxBound : BitVec 8) = BitVec.allOnes vmidLen := by
    unfold holMaxBound holLast HolEnum.enumList vmidLen
    decide
  have hlist : (Fl4SpecA64.uptoEnum nvH (BitVec.allOnes vmidLen) ++
      (Fl4SpecA64.uptoEnum Fl4SpecA64.vmidMin nvH).dropLast) =
      holListAppend (holUptoEnum nvH (holMaxBound (α := BitVec 8)))
        (holButlast (holUptoEnum Machine_A.vmid_min nvH)) := by
    rw [hmax, vmidMin_eq, holUptoEnum_bv_eq, holUptoEnum_bv_eq]; rfl
  have hfind : List.find? (fun a => decide (vtH a = none))
      (Fl4SpecA64.uptoEnum nvH (BitVec.allOnes vmidLen) ++
        (Fl4SpecA64.uptoEnum Fl4SpecA64.vmidMin nvH).dropLast) =
      holListFind (fun a => holEq (vtH a) none)
        (holListAppend (holUptoEnum nvH (holMaxBound (α := BitVec 8)))
          (holButlast (holUptoEnum Machine_A.vmid_min nvH))) := by
    rw [hlist]; unfold holListFind
    congr 1; funext a
    apply Bool.eq_iff_iff.mpr; simp [holEq_eq_true]
  refine mrel_bind (Ra := fun oH oL => oH = oL ∧ oH = List.find? (fun a => decide (vtH a = none))
      (Fl4SpecA64.uptoEnum nvH (BitVec.allOnes vmidLen) ++
        (Fl4SpecA64.uptoEnum Fl4SpecA64.vmidMin nvH).dropLast))
    (mrel_return ⟨hfind.symm, hfind.symm⟩) fun oH oL ⟨ho, hEqFind⟩ => ?_
  subst ho
  cases oH with
  | some v => exact mrel_return rfl
  | none =>
    simp only [holCaseOption_none]
    have hmem : nvH ∈ Fl4SpecA64.uptoEnum nvH (BitVec.allOnes vmidLen) := by
      unfold Fl4SpecA64.uptoEnum vmidLen
      have hle : nvH.toNat ≤ (BitVec.allOnes 8).toNat := by
        have := nvH.isLt; simp; omega
      simp only [List.mem_map, List.mem_range']
      exact ⟨nvH.toNat, ⟨0, by omega, by omega⟩, by simp⟩
    have hvt_ne : vtH nvH ≠ none := by
      intro h0
      have := List.find?_eq_none.mp hEqFind.symm nvH (List.mem_append_left _ hmem)
      simp [h0] at this
    have hthe : the (vtH nvH) = holTheOpt (vtH nvH) := by
      cases h1 : vtH nvH with
      | none => exact absurd h1 hvt_ne
      | some a => rfl
    rw [hthe]
    refine mrel_kbind (invalidateAsid_equiv (holTheOpt (vtH nvH))) ?_
    refine mrel_kbind (mrel_doMachineOp (invalidateTranslationASID_equiv hop _)) ?_
    refine mrel_kbind (invalidateVmidEntry_equiv nvH) ?_
    have hnv' : (if nvH = BitVec.allOnes vmidLen then Fl4SpecA64.vmidMin else nvH + 1) =
        holIf (holEq nvH (holMaxBound (α := BitVec 8))) Machine_A.vmid_min
          (HolAdd.addVal nvH (HolOne.oneVal (α := BitVec 8))) := by
      rw [hmax, vmidMin_eq]; simp [holIf_eq, holEq_eq_true, HolAdd.addVal, HolOne.oneVal]
    refine mrel_bind (mrel_return hnv'.symm) fun n'H n'L hn' => ?_
    subst hn'
    refine mrel_kbind (mrel_modify fun _ _ hs =>
      { hs with archState_eq := (by
          simp [hs.archState_eq, embArchState, Structures_A.abstract_state.arch_state_update,
            Arch_Structs_A.arch_state.arm_next_vmid_update]) }) ?_
    exact mrel_return rfl

theorem getVmid_equiv (hop : OpaqueRel RestRel) (asid : Asid) :
    MRel SR Eq
      (ArchVSpace_A.get_vmid asid) (Fl4SpecA64.getVmid asid) := by
  unfold ArchVSpace_A.get_vmid Fl4SpecA64.getVmid
  refine mrel_bind (loadVmid_equiv asid) fun oH oL ho => ?_
  subst ho
  cases oH with
  | some v => exact mrel_return rfl
  | none =>
    simp only [holCaseOption_none]
    refine mrel_bind (findFreeVmid_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) hop) fun nhH nhL hnh => ?_
    subst hnh
    exact mrel_kbind (storeVmid_equiv asid nhH) (mrel_return rfl)

theorem handleVmFault_equiv (hop : OpaqueRel RestRel)
    (thread : ObjRef) (fault : MachineTypes.vmfault_type) :
    MRelE SR (FunRel embFault) Eq
      (ArchVSpace_A.handle_vm_fault thread fault)
      (Fl4SpecA64.handleVmFault thread (embVMFaultType fault)) := by
  have hmask : (0xfffffffff000 : Word) = HolNumeral.ofNatVal (α := BitVec 64) 281474976706560 := by
    decide
  cases fault with
  | ARMDataAbort =>
    unfold ArchVSpace_A.handle_vm_fault Fl4SpecA64.handleVmFault
    simp only [MachineTypes.case_vmfault_type, embVMFaultType]
    refine mrele_bindE (mrele_liftE (mrel_doMachineOp (getFAR_equiv hop))) fun aH aL ha => ?_
    subst ha
    refine mrele_bindE (mrele_liftE (mrel_doMachineOp (getESR_equiv hop))) fun fH fL hf => ?_
    subst hf
    refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun _ _ hs => by
      simp [hs.archState_eq, embArchState])) fun cvH cvL hcv => ?_
    subst hcv
    have hcvCond : holEx (fun v : BitVec 64 => holEq cvH (some (v, true))) = true ↔
        ∃ v, cvH = some (v, true) := by
      simp [holEx_eq_true, holEq_eq_true]
    by_cases hact : ∃ v, cvH = some (v, true)
    · have hactH : holEx (fun v : BitVec 64 => holEq cvH (some (v, true))) = true := hcvCond.mpr hact
      simp only [hactH, holIf_true, hact, ↓reduceIte, holFunApp]
      rw [holBindE_assoc]
      refine mrele_bindE (mrele_returnOk hmask.symm) fun mH mL hm => ?_
      subst hm
      rw [holBindE_assoc]
      refine mrele_bindE (mrele_liftE (mrel_doMachineOp (addressTranslateS1_equiv hop aH)))
        fun pH pL hp => ?_
      subst hp
      refine mrele_bindE (Ra := Eq) (mrele_returnOk (by rw [pageBits_eq, mask_eq]; rfl)) fun a'H a'L ha' => ?_
      subst ha'
      exact mrele_throwError (by
        simp [FunRel, embFault, embArchFault, HolZero.zeroVal, mask_eq, holWordAnd,
          HolNumeral.ofNatVal])
    · have hactH : holEx (fun v : BitVec 64 => holEq cvH (some (v, true))) = false := by
        cases hb : holEx (fun v : BitVec 64 => holEq cvH (some (v, true)))
        · rfl
        · exact absurd (hcvCond.mp hb) hact
      simp only [hactH, holIf_false, hact, ↓reduceIte, holFunApp]
      refine mrele_bindE (Ra := Eq) (mrele_returnOk rfl) fun a'H a'L ha' => ?_
      subst ha'
      exact mrele_throwError (by
        simp [FunRel, embFault, embArchFault, HolZero.zeroVal, mask_eq, holWordAnd,
          HolNumeral.ofNatVal])
  | ARMPrefetchAbort =>
    unfold ArchVSpace_A.handle_vm_fault Fl4SpecA64.handleVmFault
    simp only [MachineTypes.case_vmfault_type, embVMFaultType]
    refine mrele_bindE (mrele_liftE (asUser_equiv getRestartPC_equiv thread)) fun pH pL hp => ?_
    subst hp
    refine mrele_bindE (mrele_liftE (mrel_doMachineOp (getESR_equiv hop))) fun fH fL hf => ?_
    subst hf
    refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun _ _ hs => by
      simp [hs.archState_eq, embArchState])) fun cvH cvL hcv => ?_
    subst hcv
    have hcvCond : holEx (fun v : BitVec 64 => holEq cvH (some (v, true))) = true ↔
        ∃ v, cvH = some (v, true) := by
      simp [holEx_eq_true, holEq_eq_true]
    by_cases hact : ∃ v, cvH = some (v, true)
    · have hactH : holEx (fun v : BitVec 64 => holEq cvH (some (v, true))) = true := hcvCond.mpr hact
      simp only [hactH, holIf_true, hact, ↓reduceIte, holFunApp]
      rw [holBindE_assoc]
      refine mrele_bindE (mrele_returnOk hmask.symm) fun mH mL hm => ?_
      subst hm
      rw [holBindE_assoc]
      refine mrele_bindE (mrele_liftE (mrel_doMachineOp (addressTranslateS1_equiv hop pH)))
        fun qH qL hq => ?_
      subst hq
      refine mrele_bindE (Ra := Eq) (mrele_returnOk (by rw [pageBits_eq, mask_eq]; rfl)) fun p'H p'L hp' => ?_
      subst hp'
      exact mrele_throwError (by
        simp [FunRel, embFault, embArchFault, HolOne.oneVal, mask_eq, holWordAnd,
          HolNumeral.ofNatVal])
    · have hactH : holEx (fun v : BitVec 64 => holEq cvH (some (v, true))) = false := by
        cases hb : holEx (fun v : BitVec 64 => holEq cvH (some (v, true)))
        · rfl
        · exact absurd (hcvCond.mp hb) hact
      simp only [hactH, holIf_false, hact, ↓reduceIte, holFunApp]
      refine mrele_bindE (Ra := Eq) (mrele_returnOk rfl) fun p'H p'L hp' => ?_
      subst hp'
      exact mrele_throwError (by
        simp [FunRel, embFault, embArchFault, HolOne.oneVal, mask_eq, holWordAnd,
          HolNumeral.ofNatVal])

theorem armContextSwitch_equiv (hop : OpaqueRel RestRel) (vspace : ObjRef) (asid : Asid) :
    MRel SR Eq
      (ArchVSpace_A.arm_context_switch vspace asid)
      (Fl4SpecA64.armContextSwitch vspace asid) := by
  unfold ArchVSpace_A.arm_context_switch Fl4SpecA64.armContextSwitch
  refine mrel_bind (getVmid_equiv hop asid) fun vH vL hv => ?_
  subst hv
  rw [addrFromPPtr_eq]
  exact mrel_doMachineOp (setVSpaceRoot_equiv hop _ _)

theorem setGlobalUserVspace_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel) :
    MRel SR Eq
      ArchVSpace_A.set_global_user_vspace Fl4SpecA64.setGlobalUserVspace := by
  unfold ArchVSpace_A.set_global_user_vspace Fl4SpecA64.setGlobalUserVspace
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState])
    fun gH gL hg => ?_
  subst hg
  rw [addrFromKPPtr_eq hc, vmidReserved_eq]
  exact mrel_doMachineOp (setVSpaceRoot_equiv hop _ _)

theorem setVmRoot_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel) (tcb : ObjRef) :
    MRel SR Eq
      (ArchVSpace_A.set_vm_root tcb) (Fl4SpecA64.setVmRoot tcb) := by
  unfold ArchVSpace_A.set_vm_root Fl4SpecA64.setVmRoot
  have hslot : (tcb, Fl4SpecA64.tcbCnodeIndex 1) =
      (tcb, Structures_A.tcb_cnode_index (HolOne.oneVal (α := Nat))) := by
    rw [tcbCnodeIndex_eq 1]; rfl
  refine mrel_bind (Ra := fun sH sL => sH = sL ∧ sH = (tcb, Structures_A.tcb_cnode_index (HolOne.oneVal (α := Nat))))
    (mrel_return ⟨hslot.symm, rfl⟩) fun sH sL ⟨hs, hsEq⟩ => ?_
  subst hs; subst hsEq
  have hne : NonExtTcbSlot (tcb, Structures_A.tcb_cnode_index (HolOne.oneVal (α := Nat))).2 := by
    simp only [NonExtTcbSlot, ← tcbCnodeIndex_eq 1, HolOne.oneVal]; decide
  refine mrel_bind (getCap_equiv_nonExt _ hne) fun cH cL hc' => ?_
  subst hc'
  refine mrele_catch (Re := FunRel embLookupFailure) ?_ (fun _ _ _ => setGlobalUserVspace_equiv hop hc)
  cases cH with
  | ArchObjectCap a =>
    cases a with
    | PageTableCap pt ptT m =>
      cases ptT with
      | VSRootPT_T =>
        cases m with
        | none => exact mrele_throwError rfl
        | some p =>
          rcases p with ⟨asid, vptr⟩
          simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap,
            MachineTypes.case_pt_type, holCaseOption_some, holCaseProd_eq, embCap, embArchCap, embPtType]
          refine mrele_bindE (findVspaceForAsid_equiv asid) fun p'H p'L hp' => ?_
          subst hp'
          refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, ne_eq, holEq_eq_true])
            fun _ => mrele_throwError rfl) ?_
          exact mrele_liftE (armContextSwitch_equiv hop pt asid)
      | NormalPT_T => exact mrele_throwError rfl
    | _ => exact mrele_throwError rfl
  | _ => exact mrele_throwError rfl

theorem deleteAsidPool_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel) (base : Asid) (ptr : ObjRef) :
    MRel SR Eq
      (ArchVSpace_A.delete_asid_pool base ptr) (Fl4SpecA64.deleteAsidPool base ptr) := by
  unfold ArchVSpace_A.delete_asid_pool Fl4SpecA64.deleteAsidPool
  refine mrel_kbind (mrel_assert (by simp [asidLowBitsOf_eq, holEq_eq_true, HolZero.zeroVal])) ?_
  refine mrel_bind (mrel_gets fun _ _ hs => (asidTable_eq hs).symm) fun atH atL hat => ?_
  subst hat
  refine mrel_when (by simp [asidHighBitsOf_eq, holEq_eq_true]) fun _ => ?_
  refine mrel_bind (getAsidPool_equiv ptr) fun pH pL hp => ?_
  subst hp
  have hu : Fl4SpecA64.uptoEnum (0 : Asid) (mask Fl4SpecA64.asidLowBits) =
      holUptoEnum (HolZero.zeroVal (α := BitVec 16))
        ((holWordMask (w := 16)) MiscMachine_A.asid_low_bits) := by
    rw [asidLowBits_eq, mask_eq, holUptoEnum_bv_eq]; rfl
  refine mrel_kbind (mrel_mapM (Ra := Eq) (Rb := Eq) (fun oH oL ho => by
    subst ho
    refine mrel_when (by simp [holNot_eq_true, ne_eq, holEq_eq_true, embAsidPool, ucast, holUcast])
      fun _ => mrel_kbind (invalidateTlbByAsid_equiv hop (base + oH))
        (invalidateAsidEntry_equiv (base + oH))) (by rw [hu]; exact listRel_eq _)) ?_
  refine mrel_bind (mrel_return (by rw [asidHighBitsOf_eq]; funext k; unfold holFunUpd Function.update; split_ifs <;> rfl))
    fun at'H at'L hat' => ?_
  subst hat'
  refine mrel_kbind (mrel_modify fun _ _ hs =>
    { hs with archState_eq := (by
        simp [hs.archState_eq, embArchState, Structures_A.abstract_state.arch_state_update,
          Arch_Structs_A.arch_state.arm_asid_table_update]) }) ?_
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun tH tL ht => ?_
  subst ht
  exact setVmRoot_equiv hop hc tH

theorem deleteAsid_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel) (asid : Asid) (pt : ObjRef) :
    MRel SR Eq
      (ArchVSpace_A.delete_asid asid pt) (Fl4SpecA64.deleteAsid asid pt) := by
  unfold ArchVSpace_A.delete_asid Fl4SpecA64.deleteAsid
  refine mrel_bind (mrel_gets (Ra := Eq) fun sH sL hs => by
    have h := poolForAsid_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) asid sH sL hs
    cases h1 : ArchVSpace_A.pool_for_asid asid sH <;>
      cases h2 : Fl4SpecA64.poolForAsid asid sL <;> simp [h1, h2, OptRel] at h ⊢
    exact h) fun poH poL hpo => ?_
  subst hpo
  cases poH with
  | none => exact mrel_return rfl
  | some poolPtr =>
    simp only [holCaseOption_some]
    refine mrel_bind (getAsidPool_equiv poolPtr) fun pH pL hp => ?_
    subst hp
    have heq : holEq (pH (ArchVSpaceAcc_A.asid_low_bits_of asid)) (some (.ASIDPoolVSpace pt)) = true ↔
        embAsidPool pH (Fl4SpecA64.asidLowBitsOf asid) = some (.asidPoolVSpace pt) := by
      rw [asidLowBitsOf_eq, holEq_eq_true]
      unfold embAsidPool
      cases pH (ArchVSpaceAcc_A.asid_low_bits_of asid) with
      | none => simp
      | some e => cases e; simp [embAsidPoolEntry]
    refine mrel_when heq fun _ => ?_
    refine mrel_kbind (invalidateTlbByAsid_equiv hop asid) ?_
    refine mrel_kbind (invalidateAsidEntry_equiv asid) ?_
    refine mrel_bind (getAsidPool_equiv poolPtr) fun p1H p1L hp1 => ?_
    subst hp1
    have hupd : Function.update (embAsidPool p1H) (Fl4SpecA64.asidLowBitsOf asid) none =
        embAsidPool (holFunUpd p1H (ArchVSpaceAcc_A.asid_low_bits_of asid) none) := by
      funext k; rw [asidLowBitsOf_eq]
      by_cases hk : k = ArchVSpaceAcc_A.asid_low_bits_of asid
      · subst hk; simp [Function.update, holFunUpd_eq, embAsidPool]
      · simp [Function.update, holFunUpd_eq, embAsidPool, hk]
    refine mrel_bind (mrel_return (Ra := FunRel embAsidPool) hupd) fun p'H p'L hp' => ?_
    subst hp'
    refine mrel_kbind (setAsidPool_equiv poolPtr p'H) ?_
    refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun tH tL ht => ?_
    subst ht
    exact setVmRoot_equiv hop hc tH

theorem unmapPageTable_equiv (hop : OpaqueRel RestRel)
    (asid : Asid) (vaddr : VSpaceRef) (pt : ObjRef) :
    MRel SR Eq
      (ArchVSpace_A.unmap_page_table asid vaddr pt)
      (Fl4SpecA64.unmapPageTable asid vaddr pt) := by
  unfold ArchVSpace_A.unmap_page_table Fl4SpecA64.unmapPageTable
  refine mrele_catch (Re := FunRel embLookupFailure) ?_ (fun _ _ _ => mrel_return rfl)
  refine mrele_bindE (findVspaceForAsid_equiv asid) fun topH topL htop => ?_
  subst htop
  refine mrele_bindE (by rw [maxPtLevel_eq]; exact ptLookupFromLevel_equiv _ topH vaddr pt) ?_
  rintro ⟨slotH, levH⟩ ⟨slotL, levL⟩ h
  cases h
  simp only [holCaseProd_eq]
  refine mrele_kbindE (mrele_liftE (by rw [levelType_eq]; exact storePte_equiv _ slotH .InvalidPTE)) ?_
  refine mrele_kbindE (mrele_liftE (by rw [addrFromPPtr_eq]; exact mrel_doMachineOp (cleanByVA_PoU_equiv hop _ _))) ?_
  exact mrele_liftE (invalidateTlbByAsid_equiv hop asid)

theorem vsLookupTable_equiv (botLevel : Fin 5) (asid : Asid) (vptr : VSpaceRef) :
    LookupRel SR Eq
      (ArchVSpace_A.vs_lookup_table botLevel asid vptr)
      (Fl4SpecA64.vsLookupTable botLevel asid vptr) := by
  unfold ArchVSpace_A.vs_lookup_table Fl4SpecA64.vsLookupTable
  refine lookup_bind (poolForAsid_equiv asid) fun pH pL hp => ?_
  subst hp
  split_ifs with hbotL
  · have hbot : botLevel = Arch_Structs_A.asid_pool_level := by
      rw [← asidPoolLevel_eq]; exact hbotL
    have hbotH : holEq botLevel Arch_Structs_A.asid_pool_level = true :=
      (holEq_eq_true _ _).mpr hbot
    rw [hbotH, holIf_true, asidPoolLevel_eq]
    exact lookup_oreturn rfl
  · have hbot : botLevel ≠ Arch_Structs_A.asid_pool_level := by
      rw [← asidPoolLevel_eq]; exact hbotL
    have hbotH : holEq botLevel Arch_Structs_A.asid_pool_level = false := by
      cases hb : holEq botLevel Arch_Structs_A.asid_pool_level
      · rfl
      · exact absurd ((holEq_eq_true _ _).mp hb) hbot
    rw [hbotH, holIf_false]
    refine lookup_bind (fun sH sL hs => by
      change OptRel Eq
        (ArchVSpace_A.vspace_for_pool pH asid (ArchVSpaceAcc_A.asid_pools_of sH))
        (Fl4SpecA64.vspaceForPool pH asid (Fl4SpecA64.asidPoolsOf sL))
      rw [vspaceForPool_eq pH asid _ _ (asidPoolsOf_eq hs)]
      cases ArchVSpace_A.vspace_for_pool pH asid (ArchVSpaceAcc_A.asid_pools_of sH) <;> simp [OptRel])
      fun topH topL htop => ?_
    subst htop
    intro sH sL hs
    rw [maxPtLevel_eq]
    exact ptWalk_equiv _ botLevel topH vptr _ _ (ptesOf_rel hs)

theorem vsLookupSlot_equiv (botLevel : Fin 5) (asid : Asid) (vref : VSpaceRef) :
    LookupRel SR Eq
      (ArchVSpace_A.vs_lookup_slot botLevel asid vref)
      (Fl4SpecA64.vsLookupSlot botLevel asid vref) := by
  unfold ArchVSpace_A.vs_lookup_slot Fl4SpecA64.vsLookupSlot
  refine lookup_bind (vsLookupTable_equiv botLevel asid vref) ?_
  rintro ⟨levH, tblH⟩ ⟨levL, tblL⟩ h
  cases h
  simp only [holCaseProd_eq]
  split_ifs with hlL
  · have hl : levH = Arch_Structs_A.asid_pool_level := by
      rw [← asidPoolLevel_eq]; exact hlL
    have hlH : holEq levH Arch_Structs_A.asid_pool_level = true :=
      (holEq_eq_true _ _).mpr hl
    rw [hlH, holIf_true]
    exact lookup_oreturn rfl
  · have hl : levH ≠ Arch_Structs_A.asid_pool_level := by
      rw [← asidPoolLevel_eq]; exact hlL
    have hlH : holEq levH Arch_Structs_A.asid_pool_level = false := by
      cases hb : holEq levH Arch_Structs_A.asid_pool_level
      · rfl
      · exact absurd ((holEq_eq_true _ _).mp hb) hl
    rw [hlH, holIf_false]
    exact lookup_oreturn (congrArg (Prod.mk levH) (ptSlotOffset_eq levH tblH vref).symm)

theorem unmapPage_equiv (hop : OpaqueRel RestRel)
    (pgsz : MachineTypes.vmpage_size) (asid : Asid) (vptr pptr : ObjRef) :
    MRel SR Eq
      (ArchVSpace_A.unmap_page pgsz asid vptr pptr)
      (Fl4SpecA64.unmapPage (embVMPageSize pgsz) asid vptr pptr) := by
  unfold ArchVSpace_A.unmap_page Fl4SpecA64.unmapPage
  refine mrele_catch (Re := FunRel embLookupFailure) ?_ (fun _ _ _ => mrel_return rfl)
  refine mrele_bindE (findVspaceForAsid_equiv asid) fun topH topL htop => ?_
  subst htop
  refine mrele_bindE (mrele_liftE (mrel_getsThe fun sH sL hs =>
    ptLookupSlot_equiv topH vptr _ _ (ptesOf_rel hs))) ?_
  rintro ⟨levH, slotH⟩ ⟨levL, slotL⟩ h
  cases h
  simp only [holCaseProd_eq]
  refine mrele_kbindE (mrele_unlessE (by rw [ptBitsLeft_eq levH]; simp [holEq_eq_true, pageBitsForSize_eq])
    fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_liftE (by rw [levelType_eq]; exact getPte_equiv _ slotH))
    fun pteH pteL hpte => ?_
  subst hpte
  refine mrele_kbindE (mrele_unlessE
    (by simp [holConj_eq_true, holEq_eq_true, pte_isPagePTE_eq, pptrFromPte_eq])
    fun _ => mrele_throwError rfl) ?_
  refine mrele_kbindE (mrele_liftE (by rw [levelType_eq]; exact storePte_equiv _ slotH .InvalidPTE)) ?_
  refine mrele_kbindE (mrele_liftE (by rw [addrFromPPtr_eq]; exact mrel_doMachineOp (cleanByVA_PoU_equiv hop _ _))) ?_
  exact mrele_liftE (invalidateTlbByAsidVa_equiv hop asid vptr)

theorem archDeriveCap_equiv (c : Arch_Structs_A.arch_cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embCap)
      (ArchVSpace_A.arch_derive_cap c) (Fl4SpecA64.archDeriveCap (embArchCap c)) := by
  cases c with
  | PageTableCap pt ptT m =>
    cases m with
    | none => exact mrele_throwError rfl
    | some p => exact mrele_returnOk rfl
  | FrameCap r R sz dev m => exact mrele_returnOk rfl
  | ASIDControlCap => exact mrele_returnOk rfl
  | ASIDPoolCap r b => exact mrele_returnOk rfl
  | VCPUCap r => exact mrele_returnOk rfl
  | SGISignalCap irq tgt => exact mrele_returnOk rfl
  | SMCCap b => exact mrele_returnOk rfl

theorem archFinaliseCap_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (c : Arch_Structs_A.arch_cap) (final : Bool) :
    MRel SR (ProdRel (FunRel embCap) (FunRel embCap))
      (ArchVSpace_A.arch_finalise_cap c final)
      (Fl4SpecA64.archFinaliseCap (embArchCap c) final) := by
  unfold ArchVSpace_A.arch_finalise_cap Fl4SpecA64.archFinaliseCap
  simp only [holCaseProd_eq]
  cases c with
  | ASIDPoolCap ptr b =>
    cases final with
    | true => exact mrel_kbind (deleteAsidPool_equiv hop hc b ptr) (mrel_return ⟨rfl, rfl⟩)
    | false => exact mrel_return ⟨rfl, rfl⟩
  | ASIDControlCap => exact mrel_return ⟨rfl, rfl⟩
  | FrameCap ptr R sz dev m =>
    cases m with
    | none => exact mrel_return ⟨rfl, rfl⟩
    | some p =>
      rcases p with ⟨a, v⟩
      exact mrel_kbind (unmapPage_equiv hop sz a v ptr) (mrel_return ⟨rfl, rfl⟩)
  | PageTableCap ptr ptT m =>
    cases ptT with
    | VSRootPT_T =>
      cases m with
      | none => exact mrel_return ⟨rfl, rfl⟩
      | some p =>
        rcases p with ⟨a, v⟩
        cases final with
        | true => exact mrel_kbind (deleteAsid_equiv hop hc a ptr) (mrel_return ⟨rfl, rfl⟩)
        | false => exact mrel_return ⟨rfl, rfl⟩
    | NormalPT_T =>
      cases m with
      | none => exact mrel_return ⟨rfl, rfl⟩
      | some p =>
        rcases p with ⟨a, v⟩
        cases final with
        | true => exact mrel_kbind (unmapPageTable_equiv hop a v ptr) (mrel_return ⟨rfl, rfl⟩)
        | false => exact mrel_return ⟨rfl, rfl⟩
  | VCPUCap vr =>
    cases final with
    | true => exact mrel_kbind (vcpuFinalise_equiv hop vr) (mrel_return ⟨rfl, rfl⟩)
    | false => exact mrel_return ⟨rfl, rfl⟩
  | SGISignalCap irq tgt => exact mrel_return ⟨rfl, rfl⟩
  | SMCCap b => exact mrel_return ⟨rfl, rfl⟩

theorem checkValidIpcBuffer_equiv (vptr : VSpaceRef) (c : Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) Eq
      (ArchVSpace_A.check_valid_ipc_buffer vptr c)
      (Fl4SpecA64.checkValidIpcBuffer vptr (embCap c)) := by
  cases c with
  | ArchObjectCap a =>
    cases a with
    | FrameCap p R sz dev mp =>
      cases dev with
      | true => exact mrele_throwError rfl
      | false =>
        unfold ArchVSpace_A.check_valid_ipc_buffer Fl4SpecA64.checkValidIpcBuffer
        simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap, holCaseBool_false,
          embCap, embArchCap]
        refine mrele_whenE (by rw [msgAlignBits_eq]; simp [holNot_eq_true, isAligned_iff])
          fun _ => mrele_throwError rfl
    | _ => exact mrele_throwError rfl
  | _ => exact mrele_throwError rfl

theorem inUserFrame_iff {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (p : ObjRef) :
    ArchVSpace_A.in_user_frame p sH = true ↔ Fl4SpecA64.inUserFrame p sL := by
  unfold ArchVSpace_A.in_user_frame Fl4SpecA64.inUserFrame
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

theorem prepareThreadDelete_equiv (hop : OpaqueRel RestRel) (threadPtr : ObjRef) :
    MRel SR Eq
      (ArchVSpace_A.prepare_thread_delete threadPtr)
      (Fl4SpecA64.prepareThreadDelete threadPtr) := by
  unfold ArchVSpace_A.prepare_thread_delete Fl4SpecA64.prepareThreadDelete
  refine mrel_bind (archThreadGet_equiv (Ra := Eq) (fun _ => rfl) threadPtr) fun tvH tvL htv => ?_
  subst htv
  cases tvH with
  | none =>
    simp only [holCaseOption_none, holBind_return_left, holKBind_eq]
    exact fpuRelease_equiv hop threadPtr
  | some v =>
    simp only [holCaseOption_some]
    exact mrel_kbind (dissociateVcpuTcb_equiv hop v threadPtr) (fpuRelease_equiv hop threadPtr)

end ArchVSpaceMonad

end
end L4vRefA64.Equiv.ArchVSpace
