import L4vRefX64.Patched
import L4vRefX64.Equiv.IpcCancel
import L4vRefX64.Equiv.Retype
import L4vRefX64.Equiv.VSpaceUnmap
import L4vRefX64.Equiv.Fpu
import L4vRefX64.Equiv.SchedContext
import L4vRefX64.Spec.CSpace_A
import Mathlib.Data.Set.Lattice.Order

namespace L4vRefX64.Equiv.CSpace

open L4vRefX64.Prim L4vRefX64.Rel L4vRefX64.Spec
open L4vRefX64.Equiv.Machine L4vRefX64.Equiv.Structures
open L4vRefX64.Equiv.Deterministic L4vRefX64.Equiv.KHeap L4vRefX64.Equiv.CSpaceAcc
open L4vRefX64.Equiv.IpcCancel
open L4vRefX64.Equiv.ArchCap L4vRefX64.Equiv.Retype L4vRefX64.Equiv.Types
open L4vRefX64.Equiv.VSpaceUnmap L4vRefX64.Equiv.Fpu L4vRefX64.Equiv.SchedContext
open Fl4Spec Classical

noncomputable section

def embRecDelCall : CSpace_A.rec_del_call → RecDelCall
  | .CTEDeleteCall slot exposed => .cTEDeleteCall slot exposed
  | .FinaliseSlotCall slot exposed => .finaliseSlotCall slot exposed
  | .ReduceZombieCall cap slot exposed => .reduceZombieCall (embCap cap) slot exposed

def embCapclass : CSpace_A.capclass → Capclass
  | .PhysicalClass => .physicalClass
  | .OtherCapClass => .otherCapClass

/-! ## Pure CSpace_A functions -/

theorem acapRightsUpdate_eq (R : Set CapRights_A.rights) (c : Arch_Structs_A.arch_cap) :
    Fl4Spec.acapRightsUpdate (embRightsSet R) (embArchCap c) =
      embArchCap (Arch_Structs_A.acap_rights_update R c) := by
  cases c with
  | PageCap dev ref _ mapType sz as =>
    simp [Fl4Spec.acapRightsUpdate, Arch_Structs_A.acap_rights_update,
      Arch_Structs_A.case_arch_cap, embArchCap, validateVmRights_eq]
  | _ => rfl

theorem capRightsUpdate_eq (R : Set CapRights_A.rights) (c : Structures_A.cap) :
    Fl4Spec.capRightsUpdate (embRightsSet R) (embCap c) =
      embCap (Structures_A.cap_rights_update R c) := by
  cases c with
  | EndpointCap r b _ => rfl
  | NotificationCap r b _ =>
    simp only [Fl4Spec.capRightsUpdate, Structures_A.cap_rights_update,
      Structures_A.case_cap, embCap, HolSub.subVal, holInsert_eq, HolCompleteLattice.holBot]
    congr 1; ext x; rw [← embRights_unemb x]
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      embRightsSet_mem, or_false]
    cases unembRights x <;> simp [embRights]
  | ReplyCap t _ =>
    simp only [Fl4Spec.capRightsUpdate, Structures_A.cap_rights_update,
      Structures_A.case_cap, embCap, HolCompleteLattice.holSup, HolSub.subVal,
      holInsert_eq, HolCompleteLattice.holBot]
    congr 1; ext x; rw [← embRights_unemb x]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, embRightsSet_mem, or_false]
    cases unembRights x <;> simp [embRights]
  | ArchObjectCap a =>
    simp only [Fl4Spec.capRightsUpdate, Structures_A.cap_rights_update,
      Structures_A.case_cap, embCap]
    rw [acapRightsUpdate_eq]
  | _ => rfl

theorem maskCap_eq (R : Set CapRights_A.rights) (c : Structures_A.cap) :
    Fl4Spec.maskCap (embRightsSet R) (embCap c) = embCap (Structures_A.mask_cap R c) := by
  cases c with
  | EndpointCap r b rs =>
    simp [Fl4Spec.maskCap, Structures_A.mask_cap, Structures_A.case_cap,
      Fl4Spec.capRights, Structures_A.cap_rights, embCap, Fl4Spec.capRightsUpdate,
      Structures_A.cap_rights_update, HolCompleteLattice.holInf, embRightsSet_inter]
  | NotificationCap r b rs =>
    unfold Fl4Spec.maskCap Structures_A.mask_cap
    change Fl4Spec.capRightsUpdate (embRightsSet rs ∩ embRightsSet R) (embCap (.NotificationCap r b rs)) =
      embCap (Structures_A.cap_rights_update (rs ∩ R) (.NotificationCap r b rs))
    rw [← embRightsSet_inter, capRightsUpdate_eq]
  | ReplyCap t rs =>
    unfold Fl4Spec.maskCap Structures_A.mask_cap
    change Fl4Spec.capRightsUpdate (embRightsSet rs ∩ embRightsSet R) (embCap (.ReplyCap t rs)) =
      embCap (Structures_A.cap_rights_update (rs ∩ R) (.ReplyCap t rs))
    rw [← embRightsSet_inter, capRightsUpdate_eq]
  | ArchObjectCap a =>
    cases a with
    | PageCap d p rs m sz mapping =>
      unfold Fl4Spec.maskCap Structures_A.mask_cap
      change Fl4Spec.capRightsUpdate (embRightsSet rs ∩ embRightsSet R) (embCap (.ArchObjectCap (.PageCap d p rs m sz mapping))) =
        embCap (Structures_A.cap_rights_update (rs ∩ R) (.ArchObjectCap (.PageCap d p rs m sz mapping)))
      rw [← embRightsSet_inter, capRightsUpdate_eq]
    | _ => rfl
  | _ => rfl

theorem dataToRights_eq (data : Data) :
    Fl4Spec.dataToRights data = embRightsSet (CSpace_A.data_to_rights data) := by
  ext r
  unfold Fl4Spec.dataToRights CSpace_A.data_to_rights embRightsSet
  simp only [holLet, holCollect, Set.mem_image, Set.mem_ofPred_eq]
  rw [show Fl4Spec.dataTo16 data = Machine_A.data_to_16 data from rfl]
  cases r with
  | allowRead =>
    constructor
    · intro h; exact ⟨.AllowRead, by simpa [CapRights_A.case_rights, holWordBit, testBit, HolOne.oneVal] using h, rfl⟩
    · rintro ⟨x, hx, hxe⟩; cases x <;> try cases hxe
      simpa [CapRights_A.case_rights, holWordBit, testBit, HolOne.oneVal] using hx
  | allowWrite =>
    constructor
    · intro h; exact ⟨.AllowWrite, by simpa [CapRights_A.case_rights, holWordBit, testBit, HolZero.zeroVal] using h, rfl⟩
    · rintro ⟨x, hx, hxe⟩; cases x <;> try cases hxe
      simpa [CapRights_A.case_rights, holWordBit, testBit, HolZero.zeroVal] using hx
  | allowGrant =>
    constructor
    · intro h; exact ⟨.AllowGrant, by simpa [CapRights_A.case_rights, holWordBit, testBit, HolNumeral.ofNatVal] using h, rfl⟩
    · rintro ⟨x, hx, hxe⟩; cases x <;> try cases hxe
      simpa [CapRights_A.case_rights, holWordBit, testBit, HolNumeral.ofNatVal] using hx
  | allowGrantReply =>
    constructor
    · intro h; exact ⟨.AllowGrantReply, by simpa [CapRights_A.case_rights, holWordBit, testBit, HolNumeral.ofNatVal] using h, rfl⟩
    · rintro ⟨x, hx, hxe⟩; cases x <;> try cases hxe
      simpa [CapRights_A.case_rights, holWordBit, testBit, HolNumeral.ofNatVal] using hx

theorem maxFreeIndex_eq (n : Nat) :
    Fl4Spec.maxFreeIndex n = CSpace_A.max_free_index n := rfl

theorem isUntypedCap_eq (c : Structures_A.cap) :
    Fl4Spec.isUntypedCap (embCap c) = Structures_A.is_untyped_cap c := by
  cases c <;> rfl

theorem freeIndexUpdate_eq (g : Nat → Nat) (c : Structures_A.cap) :
    Fl4Spec.freeIndexUpdate g (embCap c) = embCap (CSpace_A.free_index_update g c) := by
  cases c <;> rfl

theorem untypedSzBits_eq (c : Structures_A.cap) :
    Fl4Spec.untypedSzBits (embCap c) = CSpace_A.untyped_sz_bits c := by
  cases c with
  | UntypedCap _ _ _ _ => rfl
  | _ =>
    unfold Fl4Spec.untypedSzBits CSpace_A.untyped_sz_bits Fl4Spec.undefined holUndefined
    congr 1

theorem maxFreeIndexUpdate_eq (c : Structures_A.cap) :
    Fl4Spec.maxFreeIndexUpdate (embCap c) = embCap (CSpace_A.max_free_index_update c) := by
  unfold Fl4Spec.maxFreeIndexUpdate CSpace_A.max_free_index_update
  rw [untypedSzBits_eq, freeIndexUpdate_eq]; rfl

private theorem badgeUpdate_eq (w : Badge) (cap : Structures_A.cap) :
    Fl4Spec.badgeUpdate w (embCap cap) = embCap (Structures_A.badge_update w cap) := by
  cases cap <;> rfl

private theorem isArchCap_eq (cap : Structures_A.cap) :
    Fl4Spec.isArchCap (embCap cap) = Structures_A.is_arch_cap cap := by
  cases cap <;> rfl

theorem isEpCap_eq (c : Structures_A.cap) :
    Fl4Spec.isEpCap (embCap c) = Structures_A.is_ep_cap c := by cases c <;> rfl

theorem isNtfnCap_eq (c : Structures_A.cap) :
    Fl4Spec.isNtfnCap (embCap c) = Structures_A.is_ntfn_cap c := by cases c <;> rfl

theorem updateCapData_eq (preserve : Bool) (w : Data) (cap : Structures_A.cap) :
    Fl4Spec.updateCapData preserve w (embCap cap) =
      embCap (CSpace_A.update_cap_data preserve w cap) := by
  cases cap with
  | EndpointCap r b rs =>
    unfold Fl4Spec.updateCapData CSpace_A.update_cap_data
    simp only [isEpCap_eq, Structures_A.is_ep_cap, ↓reduceIte]
    have hb : Fl4Spec.capEpBadge (embCap (.EndpointCap r b rs)) = b := rfl
    simp only [hb, Structures_A.cap_ep_badge, holIf_eq, holConj_eq_true,
      holEq_eq_true, holNot_eq_true, HolZero.zeroVal, badgeUpdate_eq, apply_ite embCap, ite_true]
    cases preserve <;> simp [embCap]
  | NotificationCap r b rs =>
    unfold Fl4Spec.updateCapData CSpace_A.update_cap_data
    simp only [isEpCap_eq, isNtfnCap_eq, Structures_A.is_ep_cap, Structures_A.is_ntfn_cap,
      Bool.false_eq_true, ↓reduceIte, holIf_false]
    have hb : Fl4Spec.capEpBadge (embCap (.NotificationCap r b rs)) = b := rfl
    simp only [hb, Structures_A.cap_ep_badge, holIf_eq, holConj_eq_true,
      holEq_eq_true, holNot_eq_true, HolZero.zeroVal, badgeUpdate_eq, apply_ite embCap, ite_true]
    cases preserve <;> simp [embCap]
  | CNodeCap oref bits guard =>
    unfold Fl4Spec.updateCapData CSpace_A.update_cap_data
    rw [isEpCap_eq, isNtfnCap_eq, isCnodeCap_eq]
    simp only [Structures_A.is_ep_cap, Structures_A.is_ntfn_cap, Structures_A.is_cnode_cap,
      Structures_A.case_cap, Bool.false_eq_true, ↓reduceIte, holIf_false, holIf_true,
      embCap, Fl4Spec.theCnodeCap, Structures_A.the_cnode_cap,
      updateCnodeCapData_eq, holLet, holCaseProd_eq]
    rcases ArchCSpace_A.update_cnode_cap_data w with ⟨gs, guardWord⟩
    simp only [holSize_bv, holListDrop, holToBl, toBl, HolSub.subVal, HolAdd.addVal,
      holIf_eq, holLt_eq_true, HolOrd.ltVal, wordBits_eq, gt_iff_lt]
    by_cases h : Machine_Word_64_Basics.word_bits < gs + bits <;> simp [h]
  | ArchObjectCap ac => rfl
  | _ => rfl

theorem longRunningDelete_eq (c : Structures_A.cap) :
    Fl4Spec.longRunningDelete (embCap c) = CSpace_A.long_running_delete c := by
  cases c <;> rfl

theorem locateSlot_eq (slot : CslotPtr) (n : Nat) :
    Fl4Spec.locateSlot slot n = CSpace_A.locate_slot slot n := by
  rcases slot with ⟨a, b⟩
  rfl

theorem canFastFinalise_eq (c : Structures_A.cap) :
    Fl4Spec.canFastFinalise (embCap c) = CSpace_A.can_fast_finalise c := by
  cases c <;> rfl

/-- `capRemoveable` agrees on every `NullCap` and `Zombie` (the only caps ever produced as
`remainder` by `finalise_cap`). On other caps both sides are `undefined`. -/
theorem capRemoveable_iff_nullOrZombie (c : Structures_A.cap) (slot : CslotPtr)
    (h : c = .NullCap ∨ ∃ p b n, c = .Zombie p b n) :
    CSpace_A.cap_removeable c slot = true ↔ Fl4Spec.capRemoveable (embCap c) slot := by
  rcases h with rfl | ⟨p, b, n, rfl⟩
  · simp [CSpace_A.cap_removeable, Fl4Spec.capRemoveable, embCap]
  · simp [CSpace_A.cap_removeable, Fl4Spec.capRemoveable, embCap,
      holDisj_eq_true, holConj_eq_true, holEq_eq_true, holListReplicate,
      zombieCteBits_eq, HolZero.zeroVal, HolOne.oneVal]

theorem capCyclicZombie_iff (c : Structures_A.cap) (slot : CslotPtr) :
    CSpace_A.cap_cyclic_zombie c slot = true ↔ Fl4Spec.capCyclicZombie (embCap c) slot := by
  cases c with
  | Zombie p b n =>
    simp [CSpace_A.cap_cyclic_zombie, Fl4Spec.capCyclicZombie, embCap,
      Structures_A.case_cap, holEq_eq_true, holListReplicate, zombieCteBits_eq]
  | _ =>
    simp [CSpace_A.cap_cyclic_zombie, Fl4Spec.capCyclicZombie, embCap, Structures_A.case_cap]

theorem exposedRdcall_eq (c : CSpace_A.rec_del_call) :
    Fl4Spec.exposedRdcall (embRecDelCall c) = CSpace_A.exposed_rdcall c := by
  cases c <;> rfl

theorem isCTEDeleteCall_eq (c : CSpace_A.rec_del_call) :
    Fl4Spec.isCTEDeleteCall (embRecDelCall c) = CSpace_A.isCTEDeleteCall c := by
  cases c <;> rfl

theorem slotRdcall_eq (c : CSpace_A.rec_del_call) :
    Fl4Spec.slotRdcall (embRecDelCall c) = CSpace_A.slot_rdcall c := by
  cases c <;> rfl

theorem getBadge_eq (c : Structures_A.cap) :
    Fl4Spec.getBadge (embCap c) = CSpace_A.get_badge c := by
  cases c <;> rfl

theorem isPhysical_eq (c : Structures_A.cap) :
    Fl4Spec.isPhysical (embCap c) = CSpace_A.is_physical c := by
  cases c with
  | ArchObjectCap ac => exact archIsPhysical_eq ac
  | _ => rfl

theorem archObjSize_eq (cap : Arch_Structs_A.arch_cap) :
    Fl4Spec.archObjSize (embArchCap cap) = Arch_Structs_A.arch_obj_size cap := by
  cases cap with
  | PageCap dev ptr rights mapType size mapping => exact pageBitsForSize_eq size
  | _ => rfl

theorem objSize_eq_nonNtfn (c : Structures_A.cap)
    (h1 : ∀ r b rs, c ≠ .NotificationCap r b rs)
    (h2 : c ≠ .DomainCap ∧ c ≠ .SchedControlCap ∧ c ≠ .IRQControlCap ∧ ∀ i, c ≠ .IRQHandlerCap i) :
    Fl4Spec.objSize (embCap c) = Structures_A.obj_size c := by
  cases c with
  | NotificationCap r b rs => exact (h1 r b rs rfl).elim
  | DomainCap => exact (h2.1 rfl).elim
  | SchedControlCap => exact (h2.2.1 rfl).elim
  | IRQControlCap => exact (h2.2.2.1 rfl).elim
  | IRQHandlerCap i => exact (h2.2.2.2 i rfl).elim
  | NullCap => rfl
  | UntypedCap d r b fi => rfl
  | EndpointCap _ _ _ => rfl
  | CNodeCap _ b _ => rfl
  | ThreadCap _ => rfl
  | SchedContextCap _ b => rfl
  | ReplyCap _ _ => rfl
  | Zombie _ zb _ => cases zb <;> rfl
  | ArchObjectCap a =>
    simp [Fl4Spec.objSize, Structures_A.obj_size, embCap, archObjSize_eq]; rfl

/-- **Exact Delta Theorem #1c (`objSize` on NotificationCap):** `64` (`1 <<< 6`) vs `32` (`1 <<< 5`). -/
theorem objSize_ntfn_delta (r b rs) :
    Fl4Spec.objSize (embCap (.NotificationCap r b rs)) = 64 ∧
    Structures_A.obj_size (.NotificationCap r b rs) = 32 :=
  ⟨rfl, rfl⟩

theorem isThreadCap_eq (c : Structures_A.cap) :
    Fl4Spec.isThreadCap (embCap c) = Structures_A.is_thread_cap c := by cases c <;> rfl

theorem isSchedContextCap_eq (c : Structures_A.cap) :
    Fl4Spec.isSchedContextCap (embCap c) = Structures_A.is_sched_context_cap c := by cases c <;> rfl

theorem sameRegionAs_iff_nonNtfn (c c' : Structures_A.cap)
    (hntfn : Structures_A.is_untyped_cap c = true → Structures_A.is_ntfn_cap c' = false) :
    CSpace_A.same_region_as c c' = true ↔ Fl4Spec.sameRegionAs (embCap c) (embCap c') := by
  cases c with
  | NullCap => simp [CSpace_A.same_region_as, Fl4Spec.sameRegionAs, embCap]
  | UntypedCap dev r bits free =>
    have hnot : ∀ r' b' rs', c' ≠ .NotificationCap r' b' rs' := by
      intro r' b' rs' h
      have := hntfn rfl
      rw [h] at this; simp [Structures_A.is_ntfn_cap] at this
    change CSpace_A.same_region_as (.UntypedCap dev r bits free) c' = true ↔
      Fl4Spec.sameRegionAs (.untypedCap dev r bits free) (embCap c')
    unfold CSpace_A.same_region_as Fl4Spec.sameRegionAs
    simp only [holConj_eq_true, holLe_eq_true, HolOrd.leVal, HolSub.subVal, HolAdd.addVal,
      HolOne.oneVal, holWordShiftl, isPhysical_eq, objRefOf_eq]
    refine and_congr_right fun hphys => ?_
    have h2 : c' ≠ .DomainCap ∧ c' ≠ .SchedControlCap ∧ c' ≠ .IRQControlCap ∧
        ∀ i, c' ≠ .IRQHandlerCap i := by
      cases c' <;> simp [CSpace_A.is_physical, Structures_A.case_cap] at hphys ⊢
    rw [objSize_eq_nonNtfn c' hnot h2]; rfl
  | EndpointCap r b rs =>
    change CSpace_A.same_region_as (.EndpointCap r b rs) c' = true ↔
      Fl4Spec.sameRegionAs (.endpointCap r b (embRightsSet rs)) (embCap c')
    simp [CSpace_A.same_region_as, Fl4Spec.sameRegionAs,
      holConj_eq_true, holEq_eq_true, isEpCap_eq, objRefOf_eq]
  | NotificationCap r b rs =>
    change CSpace_A.same_region_as (.NotificationCap r b rs) c' = true ↔
      Fl4Spec.sameRegionAs (.notificationCap r b (embRightsSet rs)) (embCap c')
    simp [CSpace_A.same_region_as, Fl4Spec.sameRegionAs,
      holConj_eq_true, holEq_eq_true, isNtfnCap_eq, objRefOf_eq]
  | CNodeCap r bits g =>
    change CSpace_A.same_region_as (.CNodeCap r bits g) c' = true ↔
      Fl4Spec.sameRegionAs (.cnodeCap r bits g) (embCap c')
    unfold CSpace_A.same_region_as Fl4Spec.sameRegionAs
    simp only [holConj_eq_true, holEq_eq_true, isCnodeCap_eq, objRefOf_eq]
    cases c' <;> simp [embCap, Structures_A.is_cnode_cap, Structures_A.bits_of,
      Structures_A.case_cap, Fl4Spec.bitsOf]
  | ReplyCap n cr =>
    unfold CSpace_A.same_region_as Fl4Spec.sameRegionAs
    simp only [embCap, holEx_eq_true, holEq_eq_true]
    cases c' with
    | ReplyCap n' cr' =>
      simp only [Cap.replyCap.injEq, Structures_A.cap.ReplyCap.injEq]
      constructor
      · rintro ⟨_, rfl, _⟩; exact ⟨_, rfl, rfl⟩
      · rintro ⟨_, rfl, _⟩; exact ⟨cr', rfl, rfl⟩
    | _ => simp
  | ThreadCap r =>
    change CSpace_A.same_region_as (.ThreadCap r) c' = true ↔
      Fl4Spec.sameRegionAs (.threadCap r) (embCap c')
    simp [CSpace_A.same_region_as, Fl4Spec.sameRegionAs,
      holConj_eq_true, holEq_eq_true, isThreadCap_eq, objRefOf_eq]
  | SchedContextCap sc n =>
    change CSpace_A.same_region_as (.SchedContextCap sc n) c' = true ↔
      Fl4Spec.sameRegionAs (.schedContextCap sc n) (embCap c')
    unfold CSpace_A.same_region_as Fl4Spec.sameRegionAs
    simp only [holConj_eq_true, holEq_eq_true, isSchedContextCap_eq, objRefOf_eq]
    cases c' <;> simp [embCap, Structures_A.is_sched_context_cap, Structures_A.bits_of,
      Structures_A.case_cap, Fl4Spec.bitsOf]
  | SchedControlCap =>
    cases c' <;> simp [CSpace_A.same_region_as, Fl4Spec.sameRegionAs, embCap, holEq]
  | Zombie r b n => simp [CSpace_A.same_region_as, Fl4Spec.sameRegionAs, embCap]
  | IRQControlCap =>
    unfold CSpace_A.same_region_as Fl4Spec.sameRegionAs
    simp only [embCap, holDisj_eq_true, holEx_eq_true, holConj_eq_true, holEq_eq_true]
    cases c' with
    | IRQControlCap => simp
    | IRQHandlerCap irq => simp
    | ArchObjectCap ac =>
      simp [Structures_A.cap.is_ArchObjectCap, Fl4Spec.isArchCap,
        ArchCSpace_A.is_irq_control_descendant, Fl4Spec.isIrqControlDescendant]
    | _ => simp [Structures_A.cap.is_ArchObjectCap, Fl4Spec.isArchCap]
  | DomainCap =>
    cases c' <;> simp [CSpace_A.same_region_as, Fl4Spec.sameRegionAs, embCap, holEq]
  | IRQHandlerCap n =>
    unfold CSpace_A.same_region_as Fl4Spec.sameRegionAs
    cases c' with
    | IRQHandlerCap n' =>
      simp [embCap, holEq_eq_true]
    | _ => simp [embCap, holEq]
  | ArchObjectCap ac =>
    unfold CSpace_A.same_region_as Fl4Spec.sameRegionAs
    cases c' with
    | ArchObjectCap ac' =>
      simpa [embCap, Structures_A.case_cap] using archSameRegionAs_iff ac ac'
    | _ => simp [embCap, Structures_A.case_cap]

/-- Patched `obj_size` (Delta #1: `NotificationCap` has size `2^6 = 64`). -/
def obj_size_p (c : Structures_A.cap) : BitVec 64 :=
  match c with
  | .NotificationCap _ _ _ => 64
  | _ => Structures_A.obj_size c

theorem patched_objSize_eq (c : Structures_A.cap) (hphys : CSpace_A.is_physical c = true) :
    Fl4Spec.objSize (embCap c) = obj_size_p c := by
  cases c with
  | NotificationCap r b rs => exact (objSize_ntfn_delta r b rs).1
  | DomainCap | SchedControlCap | IRQControlCap | IRQHandlerCap _ =>
    simp [CSpace_A.is_physical, Structures_A.case_cap] at hphys
  | Zombie _ bits _ => cases bits <;> rfl
  | ArchObjectCap a =>
    change Fl4Spec.objSize (embCap (.ArchObjectCap a)) = Structures_A.obj_size (.ArchObjectCap a)
    exact objSize_eq_nonNtfn (.ArchObjectCap a) (by intro _ _ _ h; cases h)
      ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro _ h; cases h)⟩
  | _ => rfl

/-- Patched `same_region_as` using `obj_size_p` (Delta #1). -/
def same_region_as_p : Structures_A.cap → Structures_A.cap → Bool
  | .UntypedCap _ r bits _, c' =>
    holConj (CSpace_A.is_physical c')
      (holConj (holLe r (Structures_A.obj_ref_of c'))
        (holConj (holLe (Structures_A.obj_ref_of c') (HolSub.subVal (HolAdd.addVal (Structures_A.obj_ref_of c') (obj_size_p c')) (HolOne.oneVal (α := BitVec 64))))
          (holLe (HolSub.subVal (HolAdd.addVal (Structures_A.obj_ref_of c') (obj_size_p c')) (HolOne.oneVal (α := BitVec 64)))
            (HolSub.subVal (HolAdd.addVal r (holWordShiftl (HolOne.oneVal (α := BitVec 64)) bits)) (HolOne.oneVal (α := BitVec 64))))))
  | c, c' => CSpace_A.same_region_as c c'

theorem patched_sameRegionAs_iff (c c' : Structures_A.cap) :
    same_region_as_p c c' = true ↔ Fl4Spec.sameRegionAs (embCap c) (embCap c') := by
  by_cases hu : Structures_A.is_untyped_cap c = true
  · cases c with
    | UntypedCap dev r bits free =>
      change same_region_as_p (.UntypedCap dev r bits free) c' = true ↔
        Fl4Spec.sameRegionAs (.untypedCap dev r bits free) (embCap c')
      unfold same_region_as_p Fl4Spec.sameRegionAs
      simp only [holConj_eq_true, holLe_eq_true, HolOrd.leVal, HolSub.subVal, HolAdd.addVal,
        HolOne.oneVal, holWordShiftl, isPhysical_eq, objRefOf_eq]
      refine and_congr_right fun hphys => ?_
      rw [patched_objSize_eq c' hphys]; rfl
    | _ => simp [Structures_A.is_untyped_cap] at hu
  · have hsame : same_region_as_p c c' = CSpace_A.same_region_as c c' := by
      cases c <;> simp [same_region_as_p, Structures_A.is_untyped_cap] at hu ⊢
    rw [hsame]
    exact sameRegionAs_iff_nonNtfn c c' (fun h => absurd h hu)

/-- `sameObjectAs` agrees unconditionally with unmodified `CSpace_A.same_object_as` (its
`UntypedCap` arm is `False` on both sides, so Delta #1 does not affect `sameObjectAs`!). -/
theorem sameObjectAs_iff (cp cp' : Structures_A.cap) :
    CSpace_A.same_object_as cp cp' = true ↔ Fl4Spec.sameObjectAs (embCap cp) (embCap cp') := by
  cases cp with
  | UntypedCap _ _ _ _ =>
    simp [CSpace_A.same_object_as, Fl4Spec.sameObjectAs, embCap, holCaseProd_eq, Structures_A.case_cap]
  | IRQControlCap =>
    simp [CSpace_A.same_object_as, Fl4Spec.sameObjectAs, embCap, holCaseProd_eq, Structures_A.case_cap]
  | ArchObjectCap ac =>
    cases cp' with
    | ArchObjectCap ac' =>
      simpa [CSpace_A.same_object_as, Fl4Spec.sameObjectAs, embCap, holCaseProd_eq,
        Structures_A.case_cap] using sameAobjectAs_iff ac ac'
    | _ =>
      unfold CSpace_A.same_object_as Fl4Spec.sameObjectAs
      simp only [embCap, holCaseProd_eq, Structures_A.case_cap]
      exact sameRegionAs_iff_nonNtfn (.ArchObjectCap ac) _ (by intro h; simp [Structures_A.is_untyped_cap] at h)
  | _ =>
    unfold CSpace_A.same_object_as Fl4Spec.sameObjectAs
    simp only [embCap, holCaseProd_eq, Structures_A.case_cap]
    exact sameRegionAs_iff_nonNtfn _ cp' (by intro h; simp [Structures_A.is_untyped_cap] at h)

theorem shouldBeParentOf_iff_nonNtfn (c : Structures_A.cap) (orig : Bool)
    (c' : Structures_A.cap) (orig' : Bool)
    (hntfn : Structures_A.is_untyped_cap c = true → Structures_A.is_ntfn_cap c' = false) :
    CSpace_A.should_be_parent_of c orig c' orig' = true ↔
      Fl4Spec.shouldBeParentOf (embCap c) orig (embCap c') orig' := by
  unfold CSpace_A.should_be_parent_of Fl4Spec.shouldBeParentOf
  simp only [holConj_eq_true, sameRegionAs_iff_nonNtfn c c' hntfn]
  refine and_congr_right fun _ => and_congr_right fun hsr => ?_
  cases c with
  | EndpointCap ref badge rs =>
    cases c' with
    | EndpointCap ref' badge' rs' =>
      simp [embCap, Structures_A.case_cap, holImp_eq_true, holNot_eq_true, ne_eq, holEq_eq_true,
        holConj_eq_true, HolZero.zeroVal, Structures_A.cap_ep_badge, Fl4Spec.capEpBadge]
    | _ => simp [Fl4Spec.sameRegionAs, embCap, Fl4Spec.isEpCap] at hsr
  | NotificationCap ref badge rs =>
    cases c' with
    | NotificationCap ref' badge' rs' =>
      simp [embCap, Structures_A.case_cap, holImp_eq_true, holNot_eq_true, ne_eq, holEq_eq_true,
        holConj_eq_true, HolZero.zeroVal, Structures_A.cap_ep_badge, Fl4Spec.capEpBadge]
    | _ => simp [Fl4Spec.sameRegionAs, embCap, Fl4Spec.isNtfnCap] at hsr
  | ArchObjectCap ac =>
    cases c' with
    | ArchObjectCap ac' =>
      simp [embCap, Structures_A.case_cap,
        ArchCSpace_A.should_be_arch_parent_of, Fl4Spec.shouldBeArchParentOf]
    | _ => simp [Fl4Spec.sameRegionAs, embCap] at hsr
  | _ => simp [embCap, Structures_A.case_cap]

/-- Patched `should_be_parent_of` using `same_region_as_p` (Delta #1). -/
def should_be_parent_of_p (c : Structures_A.cap) (orig : Bool)
    (c' : Structures_A.cap) (orig' : Bool) : Bool :=
  holConj orig (holConj (same_region_as_p c c')
    (match c with
     | .EndpointCap _ badge _ => holImp (holNot (holEq badge 0#64)) (holConj (holEq (Structures_A.cap_ep_badge c') badge) (holNot orig'))
     | .NotificationCap _ badge _ => holImp (holNot (holEq badge 0#64)) (holConj (holEq (Structures_A.cap_ep_badge c') badge) (holNot orig'))
     | .ArchObjectCap ac => ArchCSpace_A.should_be_arch_parent_of ac c'.the_arch_cap orig'
     | _ => true))

theorem patched_shouldBeParentOf_iff (c : Structures_A.cap) (orig : Bool)
    (c' : Structures_A.cap) (orig' : Bool) :
    should_be_parent_of_p c orig c' orig' = true ↔
      Fl4Spec.shouldBeParentOf (embCap c) orig (embCap c') orig' := by
  by_cases hu : Structures_A.is_untyped_cap c = true
  · cases c with
    | UntypedCap dev r bits free =>
      unfold should_be_parent_of_p Fl4Spec.shouldBeParentOf
      simp [holConj_eq_true, patched_sameRegionAs_iff, embCap]
    | _ => simp [Structures_A.is_untyped_cap] at hu
  · have hEq : should_be_parent_of_p c orig c' orig' = CSpace_A.should_be_parent_of c orig c' orig' := by
      cases c with
      | UntypedCap _ _ _ _ => simp [Structures_A.is_untyped_cap] at hu
      | _ => rfl
    rw [hEq]
    exact shouldBeParentOf_iff_nonNtfn c orig c' orig' (fun h => absurd h hu)

/-- Side condition for `is_cap_revocable newCap srcCap`: when `newCap` is an Endpoint,
or Notification cap, `srcCap` has a badge-bearing constructor. -/
def DeriveSrcValid (newCap srcCap : Structures_A.cap) : Prop :=
  ((∃ r b rs, newCap = .EndpointCap r b rs) →
    (∃ r b rs, srcCap = .EndpointCap r b rs) ∨ (∃ r b rs, srcCap = .NotificationCap r b rs)) ∧
  ((∃ r b rs, newCap = .NotificationCap r b rs) →
    (∃ r b rs, srcCap = .EndpointCap r b rs) ∨ (∃ r b rs, srcCap = .NotificationCap r b rs))

theorem isCapRevocable_iff (newCap srcCap : Structures_A.cap)
    (hsrc : DeriveSrcValid newCap srcCap) :
    CSpace_A.is_cap_revocable newCap srcCap = true ↔
      Fl4Spec.isCapRevocable (embCap newCap) (embCap srcCap) := by
  cases newCap with
  | UntypedCap dev r bits f =>
    simp [CSpace_A.is_cap_revocable, Fl4Spec.isCapRevocable, embCap, Structures_A.case_cap]
  | EndpointCap r b rs =>
    rcases hsrc.1 ⟨r, b, rs, rfl⟩ with ⟨r', b', rs', rfl⟩ | ⟨r', b', rs', rfl⟩ <;>
      simp [CSpace_A.is_cap_revocable, Fl4Spec.isCapRevocable, embCap, Structures_A.case_cap,
        holNot_eq_true, ne_eq, holEq_eq_true, Structures_A.cap_ep_badge, Fl4Spec.capEpBadge]
  | NotificationCap r b rs =>
    rcases hsrc.2 ⟨r, b, rs, rfl⟩ with ⟨r', b', rs', rfl⟩ | ⟨r', b', rs', rfl⟩ <;>
      simp [CSpace_A.is_cap_revocable, Fl4Spec.isCapRevocable, embCap, Structures_A.case_cap,
        holNot_eq_true, ne_eq, holEq_eq_true, Structures_A.cap_ep_badge, Fl4Spec.capEpBadge]
  | IRQHandlerCap irq =>
    cases srcCap <;> simp [CSpace_A.is_cap_revocable, Fl4Spec.isCapRevocable, embCap,
      Structures_A.case_cap, holEq]
  | ArchObjectCap ac =>
    unfold CSpace_A.is_cap_revocable Fl4Spec.isCapRevocable
    simpa [embCap, Structures_A.case_cap] using archIsCapRevocable_iff (.ArchObjectCap ac) srcCap
  | _ =>
    simp [CSpace_A.is_cap_revocable, Fl4Spec.isCapRevocable, embCap, Structures_A.case_cap]

theorem hasCancelSendRights_iff (c : Structures_A.cap) :
    CSpace_A.has_cancel_send_rights c = true ↔ Fl4Spec.hasCancelSendRights (embCap c) := by
  cases c with
  | EndpointCap r b rs =>
    unfold CSpace_A.has_cancel_send_rights Fl4Spec.hasCancelSendRights
    simp only [embCap, Structures_A.case_cap, holEq_eq_true, Fl4Spec.allRights, CapRights_A.all_rights,
      HolCompleteLattice.holTop]
    rw [← embRightsSet_univ, embRightsSet_eq_iff]
  | _ =>
    simp [CSpace_A.has_cancel_send_rights, Fl4Spec.hasCancelSendRights, embCap, Structures_A.case_cap]

private theorem aobjRef_eq (a : Arch_Structs_A.arch_cap) :
    Fl4Spec.aobjRef (embArchCap a) = Arch_Structs_A.aobj_ref a := by
  cases a <;> rfl

theorem objRefs_eq (c : Structures_A.cap) :
    Fl4Spec.objRefs (embCap c) = Structures_A.obj_refs c := by
  cases c with
  | ArchObjectCap a =>
    ext r; simp only [Fl4Spec.objRefs, Structures_A.obj_refs, embCap, aobjRef_eq]
    cases Arch_Structs_A.aobj_ref a <;> simp [holSetOption]
  | _ =>
    ext r; simp [Fl4Spec.objRefs, Structures_A.obj_refs, embCap, holInsert_eq, HolCompleteLattice.holBot]


def embGenObjRef : IpcCancel_A.gen_obj_ref → GenObjRef
  | .ObjRef ref => .objRef ref
  | .IRQRef irq => .iRQRef irq
  | .ArchRef ref => .archRef (embArchGenObjRef ref)

theorem embGenObjRef_injective : Function.Injective embGenObjRef := by
  intro a b h
  cases a <;> cases b <;> simp [embGenObjRef] at h
  · exact congrArg _ h
  · exact congrArg _ h
  · rename_i x y
    cases x
    cases y
    exact congrArg IpcCancel_A.gen_obj_ref.ArchRef (by simpa [embArchGenObjRef] using h)

theorem archCapSetMap_eq {αH αL : Type} [Nonempty αH]
    (e : αH → αL) (fH : Arch_Structs_A.arch_cap → Set αH) (fL : ArchCap → Set αL)
    (hf : ∀ ac, fL (embArchCap ac) = e '' fH ac) (c : Structures_A.cap) :
    Fl4Spec.archCapSetMap fL (embCap c) = e '' IpcCancel_A.arch_cap_set_map fH c := by
  cases c with
  | ArchObjectCap ac => exact hf ac
  | _ => simp [Fl4Spec.archCapSetMap, IpcCancel_A.arch_cap_set_map, HolCompleteLattice.holBot,
      embCap, Structures_A.case_cap]

theorem genObjRefs_eq (c : Structures_A.cap) :
    Fl4Spec.genObjRefs (embCap c) = embGenObjRef '' IpcCancel_A.gen_obj_refs c := by
  unfold Fl4Spec.genObjRefs IpcCancel_A.gen_obj_refs Fl4Spec.archGenRefs
  have harch : ∀ ac, Fl4Spec.archGenObjRefs (embArchCap ac) =
      embArchGenObjRef '' ArchIpcCancel_A.arch_gen_obj_refs ac := archGenObjRefs_eq
  simp only [HolCompleteLattice.holSup, holImage, Set.image_union, Set.image_image]
  rw [objRefs_eq, capIrqs_eq,
    archCapSetMap_eq embArchGenObjRef ArchIpcCancel_A.arch_gen_obj_refs
      Fl4Spec.archGenObjRefs harch]
  simp only [Set.image_image, embGenObjRef]

theorem genObjRefs_nullCap : Fl4Spec.genObjRefs Cap.nullCap = ∅ := by
  simp [Fl4Spec.genObjRefs, Fl4Spec.objRefs, Fl4Spec.capIrqs, Fl4Spec.capIrqOpt,
    Fl4Spec.archGenRefs, Fl4Spec.archCapSetMap]

section CSpaceMonad
variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem ensureNoChildren_equiv (slot : CslotPtr) :
    MRelE SR (FunRel embSyscallError) Eq
      (CSpace_A.ensure_no_children slot) (Fl4Spec.ensureNoChildren slot) := by
  unfold CSpace_A.ensure_no_children Fl4Spec.ensureNoChildren
  refine mrele_bindE (mrele_liftE (mrel_gets fun _ _ hs => hs.cdt_eq.symm)) fun cdtH cdtL hcdt => ?_
  subst hcdt
  exact mrele_whenE (by simp [holEx_eq_true, holEq_eq_true]) (fun _ => mrele_throwError rfl)

theorem setUntypedCapAsFull_equiv_nonExt (srcCap newCap : Structures_A.cap) (srcSlot : CslotPtr)
    (hslot : NonExtTcbSlot srcSlot.2) :
    MRel SR Eq
      (CSpace_A.set_untyped_cap_as_full srcCap newCap srcSlot)
      (Fl4Spec.setUntypedCapAsFull (embCap srcCap) (embCap newCap) srcSlot) := by
  unfold CSpace_A.set_untyped_cap_as_full Fl4Spec.setUntypedCapAsFull
  refine mrel_if ?_ (fun h => ?_) (fun _ => mrel_return rfl)
  · simp only [holConj_eq_true, holEq_eq_true, isUntypedCap_eq, objRefOf_eq]
    refine and_congr_right fun hu1 => and_congr_right fun hu2 => and_congr_right fun _ => ?_
    cases srcCap <;> try simp [Structures_A.is_untyped_cap] at hu1
    cases newCap <;> try simp [Structures_A.is_untyped_cap] at hu2
    rfl
  · have hmfu := maxFreeIndexUpdate_eq srcCap
    rw [hmfu]
    exact setCap_equiv_nonExt (CSpace_A.max_free_index_update srcCap) srcSlot hslot

theorem deriveCap_equiv (slot : CslotPtr) (cap : Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embCap)
      (CSpace_A.derive_cap slot cap) (Fl4Spec.deriveCap slot (embCap cap)) := by
  cases cap with
  | ArchObjectCap c => exact archDeriveCap_equiv c
  | UntypedCap dev ptr sz f =>
    unfold CSpace_A.derive_cap Fl4Spec.deriveCap
    exact mrele_kbindE (ensureNoChildren_equiv slot) (mrele_returnOk rfl)
  | Zombie ptr n sz => exact mrele_returnOk rfl
  | IRQControlCap => exact mrele_returnOk rfl
  | _ => exact mrele_returnOk rfl

/-- Patched `get_cap` using `Patched.tcb_cnode_map` (Delta #4). -/
def get_cap_p (slot : CslotPtr) : HolNonDet (Structures_A.state ZH) Structures_A.cap :=
  holBind (KHeap_A.get_object slot.1) fun obj =>
    holBind (match obj with
      | .CNode sz cnode => holBind (holAssert (Structures_A.well_formed_cnode_n sz cnode)) (holKBind (holReturn cnode))
      | .TCB tcb => holReturn (Patched.tcb_cnode_map tcb)
      | _ => holFail) fun caps =>
      holAssertOpt (caps slot.2)

theorem patched_getCap_equiv (slot : CslotPtr) :
    MRel SR (FunRel embCap) (get_cap_p slot) (Fl4Spec.getCap slot) := by
  rcases slot with ⟨oref, cref⟩
  unfold get_cap_p Fl4Spec.getCap
  refine mrel_bind (getObject_equiv oref) fun koH koL hko => ?_
  subst hko
  cases koH with
  | CNode sz cn =>
    simp only [embKernelObject]
    rw [L4vRefX64.Equiv.KHeap.holBind_assoc]
    refine mrel_bind (mrel_assert (wellFormedCnodeN_iff sz cn)) fun _ _ _ => ?_
    simp only [holKBind_eq]
    refine mrel_bind (Ra := fun (fH : List Bool → Option Structures_A.cap) (fL : CnodeIndex → Option Cap) =>
        OptRel (FunRel embCap) (fH cref) (fL cref))
      (mrel_return (by rw [optRel_funRel]; rfl))
      fun _ _ hf => mrel_assertOpt hf
  | TCB tcb =>
    simp only [embKernelObject]
    refine mrel_bind (Ra := fun (fH : List Bool → Option Structures_A.cap) (fL : CnodeIndex → Option Cap) =>
        OptRel (FunRel embCap) (fH cref) (fL cref))
      (mrel_return ((optRel_funRel embCap _ _).mpr (Patched.patched_tcbCnodeMap_eq tcb cref)))
      fun _ _ hf => mrel_assertOpt hf
  | Endpoint _ | Notification _ | SchedContext _ _ | Reply _ | ArchObj _ =>
    simp only [embKernelObject]
    exact mrel_bind mrel_fail fun _ _ h => False.elim h


/-- The extra base TCB slot admits writes of NullCap. Ordinary CNodes still
interpret the same bit string according to their own radix. -/
def set_cap_p (cap : Structures_A.cap) (slot : CslotPtr) : HolNonDet (Structures_A.state ZH) Unit :=
  if NonExtTcbSlot slot.2 then CSpaceAcc_A.set_cap cap slot
  else holBind (KHeap_A.get_object slot.1) fun
    | .TCB tcb => if cap = .NullCap then KHeap_A.set_object slot.1 (.TCB tcb) else holFail
    | _ => CSpaceAcc_A.set_cap cap slot

def NonExtCapSlot (slot : CslotPtr) (s : Structures_A.state ZH) : Prop :=
  NonExtTcbSlot slot.2 ∨ ∀ tcb, s.kheap slot.1 ≠ some (.TCB tcb)

def SetCapSafe (cap : Structures_A.cap) (slot : CslotPtr) (s : Structures_A.state ZH) : Prop :=
  NonExtCapSlot slot s ∨ cap = .NullCap

theorem patched_setCap_equiv_at (cap : Structures_A.cap) (slot : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : SetCapSafe cap slot sH) :
    MRelStep SR Eq (set_cap_p cap slot sH) (Fl4Spec.setCap (embCap cap) slot sL) := by
  rcases slot with ⟨ptr, cref⟩
  unfold set_cap_p
  by_cases hslot : NonExtTcbSlot cref
  · simp only [hslot, ↓reduceIte]
    exact setCap_equiv_nonExt cap (ptr, cref) hslot sH sL hs
  have hept : cref = Fl4Spec.tcbCnodeIndex 5 := Classical.not_not.mp hslot
  subst cref
  simp only [hslot, ↓reduceIte]
  unfold Fl4Spec.setCap
  refine mrelStep_bind_mem (getObject_equiv ptr sH sL hs) fun objH objL hobj s1H s1L hs1 hm => ?_
  subst hobj
  have ⟨hheap, hstate⟩ := getObject_member hm
  subst s1H
  have hget : KHeap_A.get_object ptr sH = ({(objH, sH)}, false) := by
    change holAssertOpt (sH.kheap ptr) sH = _
    rw [hheap]
    rfl
  cases objH with
  | TCB tcb =>
    have hcap : cap = .NullCap := by
      rcases hsafe with ⟨hc | ht⟩ | hk
      · exact False.elim (hslot hc)
      · exact False.elim (ht tcb hheap)
      · exact hk
    subst cap
    have hupdate :
        (do
          let o ← (pure (.tcb { embTcb tcb with tcbEpt := Cap.nullCap }) :
            SMonad ZL KernelObject)
          Fl4Spec.setObject ptr o) =
        Fl4Spec.setObject (Z := ZL) ptr (embKernelObject (.TCB tcb)) := by
      funext s
      exact nonDet_bind_singleton_at _ (show NonDet.pure _ s = _ from rfl)
    simp only [↓reduceIte, embKernelObject, embCap]
    simp [tcbCnodeIndex, toBl, hupdate]
    exact setObject_equiv ptr (.TCB tcb) sH s1L hs1
  | CNode sz cn =>
    unfold CSpaceAcc_A.set_cap
    simp only [holCaseProd_eq]
    rw [hol_bind_singleton_at _ hget]
    simp only [Structures_A.case_kernel_object, embKernelObject]
    have hcond : holConj (holMember (Fl4Spec.tcbCnodeIndex 5) (holDom cn)) (Structures_A.well_formed_cnode_n sz cn) = true ↔
        (Fl4Spec.tcbCnodeIndex 5) ∈ Fl4Spec.dom (embCnodeContents cn) ∧ Fl4Spec.wellFormedCnodeN sz (embCnodeContents cn) := by
      simp [holConj_eq_true, holMember_eq_true, Fl4Spec.dom, holDom, embCnodeContents, wellFormedCnodeN_iff]
    have hcn : Function.update (embCnodeContents cn) (Fl4Spec.tcbCnodeIndex 5) (some (embCap cap)) =
        embCnodeContents (holFunUpd cn (Fl4Spec.tcbCnodeIndex 5) (some cap)) := by
      funext k
      unfold embCnodeContents holFunUpd Function.update
      split_ifs <;> first | (subst ‹k = _›; rfl) | rfl
    by_cases hL : (Fl4Spec.tcbCnodeIndex 5) ∈ Fl4Spec.dom (embCnodeContents cn) ∧
        Fl4Spec.wellFormedCnodeN sz (embCnodeContents cn)
    · have hH := hcond.mpr hL
      simp only [hH, holIf_true, holFunApp]
      rw [ite_eq_left hL]
      exact (mrel_bind (Ra := FunRel embKernelObject)
        (mrel_return (by simp [FunRel, embKernelObject, hcn])) fun oH oL ho => by
          subst ho
          exact setObject_equiv ptr oH) sH s1L hs1
    · have hH := Bool.eq_false_iff.mpr (mt hcond.mp hL)
      simp only [hH, holIf_false]
      rw [ite_eq_right hL]
      exact (mrel_bind mrel_fail fun _ _ h => False.elim h) sH s1L hs1
  | Endpoint _ | Notification _ | SchedContext _ _ | Reply _ | ArchObj _ =>
    unfold CSpaceAcc_A.set_cap
    simp only [holCaseProd_eq]
    rw [hol_bind_singleton_at _ hget]
    exact (mrel_bind mrel_fail fun _ _ h => False.elim h) sH s1L hs1

theorem holTheDefault_of_existsUnique {α : Type} {d : α} {P : α → Bool} {Q : α → Prop}
    (hu : ∃! x, P x = true) (hQ : ∀ x, P x = true → Q x) : Q (holTheDefault d P) := by
  unfold holTheDefault
  simp only [hu, ↓reduceDIte]
  exact hQ _ (Classical.choose_spec hu).1

theorem holTheDefault_eq_of_iff {α : Type} {d a : α} {P : α → Bool}
    (h : ∀ x, P x = true ↔ x = a) : holTheDefault d P = a :=
  holTheDefault_of_existsUnique ⟨a, (h a).mpr rfl, fun y hy => (h y).mp hy⟩ (fun _ hx => (h _).mp hx)

theorem holBindE_returnOk_left {σ ε α β : Type} (a : α)
    (f : α → HolNonDet σ (Sum ε β)) :
    holBindE (holReturnOk a) f = f a := by
  funext s
  apply Prod.ext
  · ext p; simp [holBindE, holBind, holReturnOk, holReturn]
  · simp [holBindE, holBind, holReturnOk, holReturn]

theorem holBindE_congr_at {σ ε α β : Type}
    {m : HolNonDet σ (Sum ε α)} {f g : α → HolNonDet σ (Sum ε β)} {s : σ}
    (hfg : ∀ a st, (Sum.inr a, st) ∈ (m s).1 → f a st = g a st) :
    holBindE m f s = holBindE m g s := by
  apply Prod.ext
  · ext p
    simp only [holBindE, holBind, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨⟨r, st⟩, hmem, hp⟩ <;> refine ⟨(r, st), hmem, ?_⟩
    · cases r with
      | inl e => exact hp
      | inr a => dsimp only at hp ⊢; rwa [← hfg a st hmem]
    · cases r with
      | inl e => exact hp
      | inr a => dsimp only at hp ⊢; rwa [hfg a st hmem]
  · simp only [holBindE, holBind, decide_eq_decide]
    constructor <;> rintro (h | ⟨⟨r, st⟩, hmem, hf⟩)
    · exact Or.inl h
    · right; refine ⟨(r, st), hmem, ?_⟩
      cases r with
      | inl e => exact hf
      | inr a => dsimp only at hf ⊢; rwa [← hfg a st hmem]
    · exact Or.inl h
    · right; refine ⟨(r, st), hmem, ?_⟩
      cases r with
      | inl e => exact hf
      | inr a => dsimp only at hf ⊢; rwa [hfg a st hmem]

/-- Well-founded recursive `resolve_address_bits'` parameterized by the `getCap` monadic op. -/
def holResolveAddrBits
    (gc : CslotPtr → HolNonDet (Structures_A.state ZH) Structures_A.cap)
    (p : Structures_A.cap × CapRef) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure (CslotPtr × CapRef)) :=
  match p.1 with
  | .CNodeCap oref radix_bits guard =>
    if _h0 : radix_bits + guard.length = 0 then holFail
    else
      holBindE (holWhenE (holNot (holLe guard p.2))
          (holThrowError (.GuardMismatch p.2.length guard)))
        (holKBind (holBindE (holWhenE (holLt p.2.length (radix_bits + guard.length))
            (holThrowError (.DepthMismatch p.2.length (radix_bits + guard.length))))
          (holKBind (holBindE (holReturnOk ((p.2.drop guard.length).take radix_bits)) fun offset =>
            let rest := p.2.drop (radix_bits + guard.length)
            if _hr : rest = [] then holReturnOk ((oref, offset), [])
            else holBindE (holLiftE (gc (oref, offset))) fun next_cap =>
              if Structures_A.is_cnode_cap next_cap then holResolveAddrBits gc (next_cap, rest)
              else holReturnOk ((oref, offset), rest)))))
  | _ => holThrowError .InvalidRoot
termination_by p.2.length
decreasing_by
  simp only [List.length_drop]
  have : p.2.length ≠ 0 := by
    intro h; apply _hr; simp [rest, List.drop_eq_nil_of_le, h]
  omega

theorem getCap_state_eq {slot : CslotPtr}
    {sH sH' : Structures_A.state ZH} {c : Structures_A.cap}
    (hm : (c, sH') ∈ (CSpaceAcc_A.get_cap slot sH).1) : sH' = sH := by
  unfold CSpaceAcc_A.get_cap KHeap_A.get_object KHeap_A.read_object holSwp at hm
  simp only [holCaseProd_eq] at hm
  cases hk : sH.kheap slot.1 with
  | none => simp [hk, holFunApp, holBind, holGetsThe, holAssertOpt, holFail] at hm
  | some ko =>
    rcases hm with ⟨⟨o, s1⟩, hm1, ⟨cs, s2⟩, hm2, hm3⟩
    simp only [hk, holFunApp, holGetsThe, holAssertOpt, holReturn, Set.mem_singleton_iff,
      Prod.mk.injEq] at hm1
    rcases hm1 with ⟨ho, hs1⟩
    rw [ho, hs1] at hm2
    cases ko with
    | CNode sz cn =>
      simp only [Structures_A.case_kernel_object, holBind, holAssert, holKBind, holReturn,
        Set.mem_singleton_iff] at hm2
      rcases hm2 with ⟨⟨_, s1'⟩, ⟨_, hs1'⟩, hm2'⟩
      simp only [Prod.mk.injEq] at hm2'
      rcases hm2' with ⟨hcs, hs2⟩
      dsimp only at hm3
      rw [hcs, hs2] at hm3
      cases h : cn slot.2 with
      | none => simp [h, holAssertOpt, holFail] at hm3
      | some c' =>
        simp only [h, holAssertOpt, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm3
        exact hm3.2.trans (congrArg Prod.snd hs1')
    | TCB tcb =>
      simp only [Structures_A.case_kernel_object, holReturn, Set.mem_singleton_iff,
        Prod.mk.injEq] at hm2
      rcases hm2 with ⟨hcs, hs2⟩
      dsimp only at hm3
      rw [hcs, hs2] at hm3
      cases h : Structures_A.tcb_cnode_map tcb slot.2 with
      | none => simp [h, holAssertOpt, holFail] at hm3
      | some c' => simp [h, holAssertOpt, holReturn] at hm3; exact hm3.2
    | _ => simp [Structures_A.case_kernel_object, holFail] at hm2

/-- Single-step equality of `resolve_address_bits'` body with `holResolveAddrBits`
whenever recursive calls agree on strictly shorter `rest`. -/
private theorem resolveAddrBits_body_eq
    (f : HolItself ZH × (Structures_A.cap × CapRef) →
      HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure (CslotPtr × CapRef)))
    (z : HolItself ZH) (cap : Structures_A.cap) (cref : CapRef)
    (hrec : ∀ oref rbits guard s offset rest next_cap,
      cap = .CNodeCap oref rbits guard →
      rbits + guard.length ≠ 0 →
      (Sum.inr (), s) ∈ (holWhenE (holNot (holLe guard cref))
        (holThrowError (ExceptionTypes_A.lookup_failure.GuardMismatch cref.length guard)) s).1 →
      (Sum.inr (), s) ∈ (holWhenE (holLt cref.length (rbits + guard.length))
        (holThrowError (ExceptionTypes_A.lookup_failure.DepthMismatch cref.length (rbits + guard.length))) s).1 →
      offset = (cref.drop guard.length).take rbits →
      rest = cref.drop (rbits + guard.length) →
      rest ≠ [] →
      (Sum.inr next_cap, s) ∈ (holLiftE (ε := ExceptionTypes_A.lookup_failure) (CSpaceAcc_A.get_cap (tv_z := ZH) (oref, offset)) s).1 →
      Structures_A.is_cnode_cap next_cap = true →
      f (z, next_cap, rest) = holResolveAddrBits CSpaceAcc_A.get_cap (next_cap, rest)) :
    (Structures_A.case_cap
      (holThrowError (α := CslotPtr × CapRef) .InvalidRoot)
      (fun _ _ _ _ => holThrowError (α := CslotPtr × CapRef) .InvalidRoot)
      (fun _ _ _ => holThrowError (α := CslotPtr × CapRef) .InvalidRoot)
      (fun _ _ _ => holThrowError (α := CslotPtr × CapRef) .InvalidRoot)
      (fun _ _ => holThrowError (α := CslotPtr × CapRef) .InvalidRoot)
      (fun oref radix_bits guard =>
        holIf (holEq (HolAdd.addVal radix_bits (holSize guard)) (HolZero.zeroVal (α := Nat)))
          (holFail : HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure (CslotPtr × CapRef)))
          (holBindE (holWhenE (holNot (holLe guard cref))
              (holFunApp (holThrowError (α := Unit)) (.GuardMismatch (holSize cref) guard)))
            (holKBind (holBindE (holWhenE (holLt (holSize cref) (HolAdd.addVal radix_bits (holSize guard)))
                (holFunApp (holThrowError (α := Unit)) (.DepthMismatch (holSize cref) (HolAdd.addVal radix_bits (holSize guard)))))
              (holKBind (holBindE (holFunApp (holReturnOk (ε := ExceptionTypes_A.lookup_failure)) (holListTake radix_bits (holListDrop (holSize guard) cref))) fun offset =>
                holBindE (holFunApp (holReturnOk (ε := ExceptionTypes_A.lookup_failure)) (holListDrop (HolAdd.addVal radix_bits (holSize guard)) cref)) fun rest =>
                  holIf (holEq rest [])
                    (holReturnOk (ε := ExceptionTypes_A.lookup_failure) ((oref, offset), []))
                    (holBindE (holFunApp (holLiftE (ε := ExceptionTypes_A.lookup_failure)) (CSpaceAcc_A.get_cap (tv_z := ZH) (oref, offset))) fun next_cap =>
                      holIf (Structures_A.is_cnode_cap next_cap)
                        (f (z, next_cap, rest))
                        (holReturnOk (ε := ExceptionTypes_A.lookup_failure) ((oref, offset), rest)))))))))
      (fun _ => holThrowError (α := CslotPtr × CapRef) .InvalidRoot)
      (holThrowError (α := CslotPtr × CapRef) .InvalidRoot)
      (fun _ _ => holThrowError (α := CslotPtr × CapRef) .InvalidRoot)
      (holThrowError (α := CslotPtr × CapRef) .InvalidRoot)
      (holThrowError (α := CslotPtr × CapRef) .InvalidRoot)
      (fun _ => holThrowError (α := CslotPtr × CapRef) .InvalidRoot)
      (fun _ _ _ => holThrowError (α := CslotPtr × CapRef) .InvalidRoot)
      (fun _ => holThrowError (α := CslotPtr × CapRef) .InvalidRoot) cap) =
    holResolveAddrBits CSpaceAcc_A.get_cap (cap, cref) := by
  rw [holResolveAddrBits.eq_1]
  cases cap with
  | CNodeCap oref rbits guard =>
    simp only [Structures_A.case_cap, holIf_eq, holEq_eq_true, HolAdd.addVal, Nat.add_eq,
      HolZero.zeroVal, holSize_list, holFunApp, holListTake, holListDrop]
    by_cases h0 : rbits + guard.length = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      funext s
      refine holBindE_congr_at fun _ s1 hm1 => ?_
      have hs1 : s1 = s := by
        cases hgd : holNot (holLe guard cref) with
        | true => simp [holWhenE, hgd, holThrowError, holReturn] at hm1
        | false => simp [holWhenE, hgd, holReturnOk, holReturn] at hm1; exact hm1
      rw [hs1] at hm1 ⊢
      refine holBindE_congr_at fun _ s2 hm2 => ?_
      have hs2 : s2 = s := by
        cases hdp : holLt cref.length (rbits + guard.length) with
        | true => simp [holWhenE, hdp, holThrowError, holReturn] at hm2
        | false => simp [holWhenE, hdp, holReturnOk, holReturn] at hm2; exact hm2
      rw [hs2] at hm2 ⊢
      refine holBindE_congr_at fun offset s3 hm3 => ?_
      simp only [holReturnOk, holReturn, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hm3
      rcases hm3 with ⟨hoff, hs3⟩
      rw [hoff, hs3]
      rw [holBindE_returnOk_left]
      by_cases hrest : cref.drop (rbits + guard.length) = []
      · simp [hrest]
      · simp only [hrest, ↓reduceIte]
        refine holBindE_congr_at fun next_cap s4 hm4 => ?_
        have hs4 : s4 = s := by
          unfold holLiftE holLiftM at hm4
          simp only [holBind, holReturn, Set.mem_singleton_iff] at hm4
          rcases hm4 with ⟨⟨c, s'⟩, hgc, hm_eq⟩
          cases hm_eq
          exact getCap_state_eq hgc
        rw [hs4] at hm4 ⊢
        by_cases hcn : Structures_A.is_cnode_cap next_cap = true
        · simp only [hcn, ↓reduceIte]
          rw [hrec oref rbits guard s ((cref.drop guard.length).take rbits)
            (cref.drop (rbits + guard.length)) next_cap rfl h0 hm1 hm2 rfl rfl hrest hm4 hcn]
        · simp [hcn]
  | _ => rfl

/-- Exact graph characterization of Isabelle's `CSpace_A.resolve_address_bits'_graph`. -/
theorem resolveAddressBits'_graph_iff (x : HolItself ZH × (Structures_A.cap × CapRef))
    (y : HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure (CslotPtr × CapRef))) :
    CSpace_A.resolve_address_bits'_graph x y = true ↔
      y = holResolveAddrBits CSpaceAcc_A.get_cap x.2 := by
  constructor
  · intro h
    unfold CSpace_A.resolve_address_bits'_graph at h
    rw [holLfp_rel_eq_true] at h
    have hP : (fun a b => decide (b = holResolveAddrBits CSpaceAcc_A.get_cap a.2)) x y = true := by
      apply h
      intro a b hstep
      simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true, holAll_eq_true, holImp_eq_true,
        holMember_eq_true, holNot_eq_true, ne_eq] at hstep
      rcases hstep with ⟨f, z, cap, cref, rfl, rfl, hrec⟩
      rw [decide_eq_true_eq]
      apply resolveAddrBits_body_eq f z cap cref
      intro oref rbits guard s offset rest next_cap hcap h0 hm1 hm2 hoff hrest hne hgc hcn
      have hc := hrec oref rbits guard () s s () s offset s rest s next_cap s
        hcap h0
        (by simpa [holSize_list, holFunApp] using hm1)
        (by simpa [holSize_list, holFunApp, HolAdd.addVal] using hm2)
        (by simp [holFunApp, holReturnOk, holReturn, holListTake, holListDrop, holSize_list, hoff])
        (by simp [holFunApp, holReturnOk, holReturn, holListDrop, holSize_list, HolAdd.addVal, hrest])
        hne
        (by simpa [holFunApp] using hgc)
        hcn
      exact of_decide_eq_true hc
    exact of_decide_eq_true hP
  · intro hy
    subst hy
    suffices ∀ n (z : HolItself ZH) (cap : Structures_A.cap) (cref : CapRef),
        cref.length ≤ n →
        CSpace_A.resolve_address_bits'_graph (z, cap, cref)
          (holResolveAddrBits CSpaceAcc_A.get_cap (cap, cref)) = true by
      exact this x.2.2.length x.1 x.2.1 x.2.2 (Nat.le_refl _)
    intro n
    induction n with
    | zero =>
      intro z cap cref hlen
      have hnil : cref = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hnil
      unfold CSpace_A.resolve_address_bits'_graph
      rw [holLfp_rel_eq_true]
      intro P hP
      apply hP
      simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true, holAll_eq_true, holImp_eq_true,
        holMember_eq_true, holNot_eq_true, ne_eq]
      refine ⟨fun a => holResolveAddrBits CSpaceAcc_A.get_cap a.2, z, cap, [], rfl, ?_, ?_⟩
      · exact (resolveAddrBits_body_eq (fun a => holResolveAddrBits CSpaceAcc_A.get_cap a.2) z cap []
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)).symm
      · intro oref rbits guard _ s s1 _ s2 offset s3 rest s4 next_cap s5 _ _ _ _ _ hrest hne
        simp [holFunApp, holReturnOk, holReturn, holListDrop] at hrest
        exact absurd hrest.1 hne
    | succ k ih =>
      intro z cap cref hlen
      unfold CSpace_A.resolve_address_bits'_graph
      rw [holLfp_rel_eq_true]
      intro P hP
      apply hP
      simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true, holAll_eq_true, holImp_eq_true,
        holMember_eq_true, holNot_eq_true, ne_eq]
      refine ⟨fun a => holResolveAddrBits CSpaceAcc_A.get_cap a.2, z, cap, cref, rfl, ?_, ?_⟩
      · exact (resolveAddrBits_body_eq (fun a => holResolveAddrBits CSpaceAcc_A.get_cap a.2) z cap cref
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)).symm
      · intro oref rbits guard _ s s1 _ s2 offset s3 rest s4 next_cap s5 hcap h0 _ _ _ hrest hne _ _
        simp only [holFunApp, holReturnOk, holReturn, holListDrop, holSize_list, HolAdd.addVal,
          Nat.add_eq, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hrest
        have hrlen : rest.length ≤ k := by
          rw [hrest.1, List.length_drop]
          have h0' : rbits + guard.length ≠ 0 := by
            intro heq; apply h0; simp [HolAdd.addVal, Nat.add_eq, HolZero.zeroVal, holSize_list, heq]
          have hpos : cref.length ≠ 0 := by
            intro h0''; apply hne; rw [hrest.1, List.drop_eq_nil_of_le]; omega
          omega
        have hsub := ih z next_cap rest hrlen
        unfold CSpace_A.resolve_address_bits'_graph at hsub
        rw [holLfp_rel_eq_true] at hsub
        exact hsub P hP

theorem resolveAddressBits_eq_rec (p : Structures_A.cap × CapRef) :
    CSpace_A.resolve_address_bits (tv_z := ZH) p = holResolveAddrBits CSpaceAcc_A.get_cap p := by
  unfold CSpace_A.resolve_address_bits CSpace_A.resolve_address_bits' CSpace_A.resolve_address_bits'_sumC
  exact holTheDefault_eq_of_iff (resolveAddressBits'_graph_iff (HolItself.type, p))

theorem mrele_fail_liftE {εH εL αH αL : Type} [Nonempty αH]
    {Re : εH → εL → Prop} {Ra : αH → αL → Prop} :
    MRelE SR Re Ra holFail (NonDetE.liftE NonDet.fail) := by
  have heq : (holFail : HolNonDet (Structures_A.state ZH) (Sum εH αH)) =
      holLiftE (holFail : HolNonDet (Structures_A.state ZH) αH) := by
    funext s
    apply Prod.ext
    · ext p; simp [holLiftE, holLiftM, holBind, holFail]
    · simp [holLiftE, holLiftM, holBind, holFail]
  rw [heq]
  exact mrele_liftE mrel_fail

/-- Patched `resolve_address_bits` using `get_cap_p` (Delta #4). -/
def resolve_address_bits_p (p : Structures_A.cap × CapRef) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure (CslotPtr × CapRef)) :=
  holResolveAddrBits get_cap_p p

theorem patched_resolveAddressBits'_equiv (p : Structures_A.cap × CapRef) :
    MRelE SR (FunRel embLookupFailure) Eq
      (resolve_address_bits_p p) (Fl4Spec.resolveAddressBits' (embCap p.1, p.2)) := by
  suffices ∀ n (cap : Structures_A.cap) (cref : CapRef), cref.length ≤ n →
      MRelE SR (FunRel embLookupFailure) Eq
        (resolve_address_bits_p (cap, cref)) (Fl4Spec.resolveAddressBits' (embCap cap, cref)) by
    exact this p.2.length p.1 p.2 (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro cap cref hlen
    have hnil : cref = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    unfold resolve_address_bits_p
    rw [holResolveAddrBits.eq_1, Fl4Spec.resolveAddressBits'.eq_1]
    cases cap with
    | CNodeCap oref rbits guard =>
      simp only [embCap]
      by_cases h0 : rbits + guard.length = 0
      · simp only [h0, ↓reduceDIte]
        exact mrele_fail_liftE
      · simp only [h0, ↓reduceDIte]
        refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holLe_eq_true, HolOrd.leVal])
          fun _ => mrele_throwError rfl) ?_
        refine mrele_kbindE (mrele_whenE (by simp [holLt_eq_true, HolOrd.ltVal])
          fun _ => mrele_throwError rfl) ?_
        refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun offH offL hoff => ?_
        subst hoff
        simp only [List.drop_nil, ↓reduceDIte]
        exact mrele_returnOk rfl
    | _ => exact mrele_throwError rfl
  | succ k ih =>
    intro cap cref hlen
    unfold resolve_address_bits_p
    rw [holResolveAddrBits.eq_1, Fl4Spec.resolveAddressBits'.eq_1]
    cases cap with
    | CNodeCap oref rbits guard =>
      simp only [embCap]
      by_cases h0 : rbits + guard.length = 0
      · simp only [h0, ↓reduceDIte]
        exact mrele_fail_liftE
      · simp only [h0, ↓reduceDIte]
        refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holLe_eq_true, HolOrd.leVal])
          fun _ => mrele_throwError rfl) ?_
        refine mrele_kbindE (mrele_whenE (by simp [holLt_eq_true, HolOrd.ltVal])
          fun _ => mrele_throwError rfl) ?_
        refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun offH offL hoff => ?_
        subst hoff
        by_cases hr : cref.drop (rbits + guard.length) = []
        · simp only [hr, ↓reduceDIte]
          exact mrele_returnOk rfl
        · simp only [hr, ↓reduceDIte]
          refine mrele_bindE (mrele_liftE (patched_getCap_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) (oref, offH)))
            fun ncH ncL hnc => ?_
          subst hnc
          rw [isCnodeCap_eq]
          by_cases hcn : Structures_A.is_cnode_cap ncH = true
          · simp only [hcn, ↓reduceIte]
            have hrlen : (cref.drop (rbits + guard.length)).length ≤ k := by
              rw [List.length_drop]
              have hpos : cref.length ≠ 0 := by intro h0'; apply hr; rw [List.drop_eq_nil_of_le]; omega
              omega
            exact ih ncH (cref.drop (rbits + guard.length)) hrlen
          · simp only [hcn, Bool.false_eq_true, ↓reduceIte]
            exact mrele_returnOk rfl
    | _ => exact mrele_throwError rfl

/-- `get_cap` and `get_cap_p` coincide at any slot whose object is not a TCB. -/
theorem getCap_eq_patched_of_not_tcb {slot : CslotPtr} {sH : Structures_A.state ZH}
    (hnt : ∀ t, sH.kheap slot.1 ≠ some (.TCB t)) :
    CSpaceAcc_A.get_cap slot sH = get_cap_p slot sH := by
  unfold CSpaceAcc_A.get_cap get_cap_p KHeap_A.get_object KHeap_A.read_object holSwp
  cases hk : sH.kheap slot.1 with
  | none => simp [hk, holFunApp, holBind, holGetsThe, holAssertOpt, holFail]
  | some ko =>
    cases ko with
    | TCB t => exact absurd hk (hnt t)
    | _ => simp [hk, holFunApp, holBind, holGetsThe, holAssertOpt, holReturn, Structures_A.case_kernel_object]

/-! ## Lookup, CapTransfer, Fast Finalise, Cap Swap/Move/Insert -/

def lookup_slot_for_thread_p (thread : ObjRef) (cref : CapRef) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure (CslotPtr × CapRef)) :=
  holBindE (holLiftE (holGetsThe (KHeap_A.get_tcb thread))) fun tcb =>
    resolve_address_bits_p (tcb.tcb_ctable, cref)

theorem patched_lookupSlotForThread_equiv (thread : ObjRef) (cref : CapRef) :
    MRelE SR (FunRel embLookupFailure) Eq
      (lookup_slot_for_thread_p thread cref) (Fl4Spec.lookupSlotForThread thread cref) := by
  unfold lookup_slot_for_thread_p Fl4Spec.lookupSlotForThread
  refine mrele_bindE (mrele_liftE (mrel_getsThe (getTcb_equiv thread))) fun tH tL ht => ?_
  subst ht
  exact patched_resolveAddressBits'_equiv (tH.tcb_ctable, cref)

def lookup_cap_and_slot_p (thread : ObjRef) (cptr : CapRef) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure (Structures_A.cap × CslotPtr)) :=
  holBindE (lookup_slot_for_thread_p thread cptr) fun (slot, _) =>
    holBindE (holLiftE (get_cap_p slot)) fun cap => holReturnOk (cap, slot)

theorem patched_lookupCapAndSlot_equiv (thread : ObjRef) (cptr : CapRef) :
    MRelE SR (FunRel embLookupFailure) (ProdRel (FunRel embCap) Eq)
      (lookup_cap_and_slot_p thread cptr) (Fl4Spec.lookupCapAndSlot thread cptr) := by
  unfold lookup_cap_and_slot_p Fl4Spec.lookupCapAndSlot
  refine mrele_bindE (patched_lookupSlotForThread_equiv thread cptr) fun pH pL hp => ?_
  subst hp
  rcases pH with ⟨slot, cr⟩
  refine mrele_bindE (mrele_liftE (patched_getCap_equiv slot)) fun cH cL hc => ?_
  subst hc
  exact mrele_returnOk ⟨rfl, rfl⟩

def lookup_cap_p (thread : ObjRef) (ref : CapRef) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure Structures_A.cap) :=
  holBindE (lookup_slot_for_thread_p thread ref) fun (ref', _) =>
    holLiftE (get_cap_p ref')

theorem patched_lookupCap_equiv (thread : ObjRef) (ref : CapRef) :
    MRelE SR (FunRel embLookupFailure) (FunRel embCap)
      (lookup_cap_p thread ref) (Fl4Spec.lookupCap thread ref) := by
  unfold lookup_cap_p Fl4Spec.lookupCap
  refine mrele_bindE (patched_lookupSlotForThread_equiv thread ref) fun pH pL hp => ?_
  subst hp
  rcases pH with ⟨slot, cr⟩
  exact mrele_liftE (patched_getCap_equiv slot)

def lookup_slot_for_cnode_op_p (is_source : Bool) (croot : Structures_A.cap) (ptr : CapRef) (depth : Nat) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error CslotPtr) :=
  holIf (Structures_A.is_cnode_cap croot)
    (holBindE (holWhenE (holDisj (holLt depth 1) (holLt Machine_Word_64_Basics.word_bits depth))
        (holThrowError (.RangeError 1 (holOfNat Machine_Word_64_Basics.word_bits))))
      (holKBind (Exceptions_A.lookup_error_on_failure is_source
        (holBindE (holReturnOk (ptr.drop (ptr.length - depth))) fun ptrbits =>
          holBindE (resolve_address_bits_p (croot, ptrbits)) fun (slot, rem) =>
            match rem with
            | [] => holReturnOk slot
            | _ => holThrowError (.DepthMismatch rem.length 0)))))
    (holThrowError (.FailedLookup is_source .InvalidRoot))

theorem patched_lookupSlotForCnodeOp_equiv (isSource : Bool) (croot : Structures_A.cap)
    (ptr : CapRef) (depth : Nat) :
    MRelE SR (FunRel embSyscallError) Eq
      (lookup_slot_for_cnode_op_p isSource croot ptr depth)
      (Fl4Spec.lookupSlotForCnodeOp isSource (embCap croot) ptr depth) := by
  unfold lookup_slot_for_cnode_op_p Fl4Spec.lookupSlotForCnodeOp
  rw [isCnodeCap_eq]
  refine mrele_if Iff.rfl (fun _ => ?_) (fun _ => mrele_throwError rfl)
  refine mrele_kbindE (mrele_whenE (by simp [holDisj_eq_true, holLt_eq_true, HolOrd.ltVal, wordBits_eq, gt_iff_lt])
    fun _ => mrele_throwError (by rfl)) ?_
  refine lookupErrorOnFailure_equiv isSource ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pbH pbL hpb => ?_
  subst hpb
  refine mrele_bindE (patched_resolveAddressBits'_equiv (croot, pbH)) fun pH pL hp => ?_
  subst hp
  rcases pH with ⟨slot, rem⟩
  cases rem with
  | nil => exact mrele_returnOk rfl
  | cons b bs => exact mrele_throwError rfl

def lookup_source_slot_p := lookup_slot_for_cnode_op_p (ZH := ZH) true
def lookup_target_slot_p := lookup_slot_for_cnode_op_p (ZH := ZH) false
def lookup_pivot_slot_p := lookup_slot_for_cnode_op_p (ZH := ZH) true

theorem captransferFromWords_equiv (ptr : Word) :
    MRel SR (FunRel embCapTransfer)
      (CSpace_A.captransfer_from_words ptr) (Fl4Spec.captransferFromWords ptr) := by
  unfold CSpace_A.captransfer_from_words Fl4Spec.captransferFromWords
  refine mrel_bind (mrel_doMachineOp (loadWord_equiv ptr)) fun w0H w0L hw0 => ?_
  subst hw0
  refine mrel_bind (mrel_doMachineOp (loadWord_equiv _)) fun w1H w1L hw1 => ?_
  subst hw1
  refine mrel_bind (mrel_doMachineOp (loadWord_equiv _)) fun w2H w2L hw2 => ?_
  subst hw2
  exact mrel_return (by
    unfold FunRel embCapTransfer; simp only [dataToCptr_eq])

theorem loadCapTransfer_equiv (buffer : ObjRef) :
    MRel SR (FunRel embCapTransfer)
      (CSpace_A.load_cap_transfer buffer) (Fl4Spec.loadCapTransfer buffer) := by
  unfold CSpace_A.load_cap_transfer Fl4Spec.loadCapTransfer
  refine mrel_bind (mrel_return (Ra := Eq) rfl) fun offH offL hoff => ?_
  subst hoff
  exact captransferFromWords_equiv _

def get_receive_slots_p : ObjRef → Option ObjRef → HolNonDet (Structures_A.state ZH) (List CslotPtr)
  | thread, some buffer =>
    holBind (CSpace_A.load_cap_transfer buffer) fun ct =>
      Exceptions_A.empty_on_failure
        (holBindE (Exceptions_A.unify_failure (lookup_cap_p thread ct.ct_receive_root)) fun cnode =>
          holBindE (Exceptions_A.unify_failure (lookup_target_slot_p cnode ct.ct_receive_index (holUnsigned ct.ct_receive_depth))) fun slot =>
            holBindE (holLiftE (get_cap_p slot)) fun cap =>
              holBindE (holWhenE (holNot (holEq cap .NullCap)) (holThrowError ()))
                (holKBind (holReturnOk [slot])))
  | _, none => holReturn []

theorem patched_getReceiveSlots_equiv (thread : ObjRef) (buf : Option ObjRef) :
    MRel SR Eq (get_receive_slots_p thread buf) (Fl4Spec.getReceiveSlots thread buf) := by
  cases buf with
  | none => exact mrel_return rfl
  | some buffer =>
    unfold get_receive_slots_p Fl4Spec.getReceiveSlots
    refine mrel_bind (loadCapTransfer_equiv buffer) fun ctH ctL hct => ?_
    subst hct
    have : Nonempty ExceptionTypes_A.lookup_failure := ⟨.InvalidRoot⟩
    have : Nonempty ExceptionTypes_A.syscall_error := ⟨.IllegalOperation⟩
    have hEOF : MRel SR (ListRel Eq)
        (Exceptions_A.empty_on_failure
          (holBindE (Exceptions_A.unify_failure (lookup_cap_p thread ctH.ct_receive_root)) fun cnode =>
            holBindE (Exceptions_A.unify_failure
              (lookup_target_slot_p cnode ctH.ct_receive_index (holUnsigned ctH.ct_receive_depth))) fun slot =>
              holBindE (holLiftE (get_cap_p slot)) fun cap =>
                holBindE (holWhenE (holNot (holEq cap .NullCap)) (holThrowError ()))
                  (holKBind (holReturnOk [slot]))))
        (Fl4Spec.emptyOnFailure (do
          let cnode ← Fl4Spec.unifyFailure (Fl4Spec.lookupCap thread ctH.ct_receive_root)
          let slot ← Fl4Spec.unifyFailure
            (Fl4Spec.lookupTargetSlot cnode ctH.ct_receive_index (Fl4Spec.unat ctH.ct_receive_depth))
          let cap ← NonDetE.liftE (Fl4Spec.getCap slot)
          NonDetE.whenE (cap ≠ Cap.nullCap) (NonDetE.throwError ())
          NonDetE.returnOk [slot])) := by
      refine emptyOnFailure_equiv (FH := Unit) (FL := Unit) (αH := CslotPtr) (αL := CslotPtr)
        (Rf := Eq) (Ra := Eq) ?_
      refine mrele_bindE (unifyFailure_equiv (FH := ExceptionTypes_A.lookup_failure) (FL := LookupFailure)
        (patched_lookupCap_equiv thread ctH.ct_receive_root)) fun cnH cnL hcn => ?_
      subst hcn
      refine mrele_bindE (unifyFailure_equiv (FH := ExceptionTypes_A.syscall_error) (FL := SyscallError)
        (patched_lookupSlotForCnodeOp_equiv false cnH ctH.ct_receive_index ctH.ct_receive_depth.toNat))
        fun slH slL hsl => ?_
      subst hsl
      refine mrele_bindE (mrele_liftE (patched_getCap_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) slH)) fun cH cL hc => ?_
      subst hc
      refine mrele_kbindE (mrele_whenE (by cases cH <;> simp [holNot_eq_true, holEq_eq_true, embCap])
        fun _ => mrele_throwError rfl) ?_
      exact mrele_returnOk (ListRel.cons rfl ListRel.nil)
    intro sH sL hs
    have h := hEOF sH sL hs
    have hlr : ∀ {xs ys : List CslotPtr}, ListRel Eq xs ys → xs = ys := by
      intro xs ys hl
      induction hl with
      | nil => rfl
      | cons h1 _ ih => subst h1; exact congrArg _ ih
    exact ⟨h.1,
      fun aH sH' hm => let ⟨aL, sL', hm', ha, hs'⟩ := h.2.1 aH sH' hm; ⟨aL, sL', hm', hlr ha, hs'⟩,
      fun aL sL' hm => let ⟨aH, sH', hm', ha, hs'⟩ := h.2.2 aL sL' hm; ⟨aH, sH', hm', hlr ha, hs'⟩⟩

def set_untyped_cap_as_full_p (src_cap new_cap : Structures_A.cap) (src_slot : CslotPtr) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holIf (holConj (Structures_A.is_untyped_cap src_cap)
    (holConj (Structures_A.is_untyped_cap new_cap)
      (holConj (holEq (Structures_A.obj_ref_of src_cap) (Structures_A.obj_ref_of new_cap))
        (holEq (Structures_A.cap_bits_untyped src_cap) (Structures_A.cap_bits_untyped new_cap)))))
    (set_cap_p (CSpace_A.max_free_index_update src_cap) src_slot) (holReturn ())

theorem patched_setUntypedCapAsFull_equiv (srcCap newCap : Structures_A.cap) (srcSlot : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hslot : NonExtCapSlot srcSlot sH) :
    MRelStep SR Eq
      (set_untyped_cap_as_full_p srcCap newCap srcSlot sH)
      (Fl4Spec.setUntypedCapAsFull (embCap srcCap) (embCap newCap) srcSlot sL) := by
  unfold set_untyped_cap_as_full_p Fl4Spec.setUntypedCapAsFull
  have hcond : holConj (Structures_A.is_untyped_cap srcCap)
      (holConj (Structures_A.is_untyped_cap newCap)
        (holConj (holEq (Structures_A.obj_ref_of srcCap) (Structures_A.obj_ref_of newCap))
          (holEq (Structures_A.cap_bits_untyped srcCap) (Structures_A.cap_bits_untyped newCap)))) = true ↔
      Fl4Spec.isUntypedCap (embCap srcCap) = true ∧ Fl4Spec.isUntypedCap (embCap newCap) = true ∧
      Fl4Spec.objRefOf (embCap srcCap) = Fl4Spec.objRefOf (embCap newCap) ∧
      Fl4Spec.capBitsUntyped (embCap srcCap) = Fl4Spec.capBitsUntyped (embCap newCap) := by
    simp only [holConj_eq_true, holEq_eq_true, isUntypedCap_eq, objRefOf_eq]
    refine and_congr_right fun hu1 => and_congr_right fun hu2 => and_congr_right fun _ => ?_
    cases srcCap <;> try simp [Structures_A.is_untyped_cap] at hu1
    cases newCap <;> try simp [Structures_A.is_untyped_cap] at hu2
    rfl
  by_cases hL : Fl4Spec.isUntypedCap (embCap srcCap) = true ∧ Fl4Spec.isUntypedCap (embCap newCap) = true ∧
      Fl4Spec.objRefOf (embCap srcCap) = Fl4Spec.objRefOf (embCap newCap) ∧
      Fl4Spec.capBitsUntyped (embCap srcCap) = Fl4Spec.capBitsUntyped (embCap newCap)
  · simp only [hcond.mpr hL, holIf_true, hL]
    have hmfu := maxFreeIndexUpdate_eq srcCap
    rw [hmfu]
    exact patched_setCap_equiv_at (CSpace_A.max_free_index_update srcCap) srcSlot hs (Or.inl hslot)
  · simp only [Bool.eq_false_iff.mpr (mt hcond.mp hL), holIf_false, hL, ↓reduceIte]
    exact mrel_return rfl sH sL hs

def cap_insert_p (new_cap : Structures_A.cap) (src_slot dest_slot : CslotPtr) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (get_cap_p src_slot) fun src_cap =>
    holBind (holReturn (CSpace_A.is_cap_revocable new_cap src_cap)) fun dest_orig =>
      holBind (get_cap_p dest_slot) fun old_cap =>
        holBind (holAssert (holEq old_cap .NullCap)) (holKBind
          (holBind (set_untyped_cap_as_full_p src_cap new_cap src_slot) (holKBind
            (holBind (set_cap_p new_cap dest_slot) (holKBind
              (holBind (holGets fun s => s.is_original_cap) fun is_orig =>
                holBind (holReturn (should_be_parent_of_p src_cap (is_orig src_slot) new_cap dest_orig)) fun src_parent =>
                  holBind (holGets fun s => s.cdt src_slot) fun src_p =>
                    holBind (holGets fun s => s.cdt dest_slot) fun dest_p =>
                      holBind (CSpaceAcc_A.update_cdt fun cdt =>
                        holFunUpd cdt dest_slot (holIf src_parent (some src_slot) (cdt src_slot)))
                        (holKBind (holBind (Deterministic_A.do_extended_op
                            (Deterministic_A.cap_insert_ext src_parent src_slot dest_slot src_p dest_p))
                          (holKBind (CSpaceAcc_A.set_original dest_slot dest_orig))))))))))

/-- Cap insertion reads a valid source and checks slot admissibility at the actual writes. -/
def CapInsertSafe (newCap : Structures_A.cap) (srcSlot destSlot : CslotPtr)
    (s : Structures_A.state ZH) : Prop :=
  ∀ src s₁, (src, s₁) ∈ (get_cap_p srcSlot s).1 →
    DeriveSrcValid newCap src ∧
    ∀ old s₂, (old, s₂) ∈ (get_cap_p destSlot s₁).1 → old = .NullCap →
      NonExtCapSlot srcSlot s₂ ∧
      ∀ u s₃, (u, s₃) ∈ (set_untyped_cap_as_full_p src newCap srcSlot s₂).1 →
        SetCapSafe newCap destSlot s₃

theorem patched_capInsert_equiv (newCap : Structures_A.cap) (srcSlot destSlot : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : CapInsertSafe newCap srcSlot destSlot sH) :
    MRelStep SR Eq
      (cap_insert_p newCap srcSlot destSlot sH)
      (Fl4Spec.capInsert (embCap newCap) srcSlot destSlot sL) := by
  unfold cap_insert_p Fl4Spec.capInsert
  refine mrelStep_bind_mem (patched_getCap_equiv srcSlot sH sL hs)
    fun scH scL hsc s1H s1L hs1 hm1 => ?_
  subst hsc
  obtain ⟨hvalid, hwrites⟩ := hsafe scH s1H hm1
  refine mrelStep_bind_mem (mrel_return (Ra := Eq) (by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact isCapRevocable_iff newCap scH hvalid) s1H s1L hs1)
    fun doH doL hdo s2H s2L hs2 hm2 => ?_
  subst hdo
  have hs2eq : s2H = s1H := congrArg Prod.snd (Set.mem_singleton_iff.mp hm2)
  subst s2H
  refine mrelStep_bind_mem (patched_getCap_equiv destSlot s1H s2L hs2)
    fun oldH oldL hold s3H s3L hs3 hm3 => ?_
  subst hold
  refine mrelStep_bind_mem (mrel_assert (by cases oldH <;> simp [holEq_eq_true, embCap]) s3H s3L hs3)
    fun _ _ _ s4H s4L hs4 hm4 => ?_
  have ⟨hnull, hs4eq⟩ : oldH = .NullCap ∧ s4H = s3H := by
    simpa [holAssert, holEq_eq_true] using hm4
  subst s4H
  obtain ⟨hsrc, hdest⟩ := hwrites oldH s3H hm3 hnull
  refine mrelStep_bind_mem (patched_setUntypedCapAsFull_equiv scH newCap srcSlot hs4 hsrc)
    fun u _ _ s5H s5L hs5 hm5 => ?_
  refine mrelStep_bind_mem (patched_setCap_equiv_at newCap destSlot hs5 (hdest u s5H hm5))
    fun _ _ _ s6H s6L hs6 _ => ?_
  refine (mrel_bind (mrel_gets fun _ _ h => h.isOriginalCap_eq.symm) fun origH origL horig => ?_) s6H s6L hs6
  subst horig
  refine mrel_bind (mrel_return (Ra := Eq) (by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact patched_shouldBeParentOf_iff scH (origH srcSlot) newCap doH)) fun spH spL hsp => ?_
  subst hsp
  refine mrel_bind (mrel_gets fun _ _ h => congrFun h.cdt_eq.symm srcSlot) fun p1H p1L hp1 => ?_
  subst hp1
  refine mrel_bind (mrel_gets fun _ _ h => congrFun h.cdt_eq.symm destSlot) fun p2H p2L hp2 => ?_
  subst hp2
  refine mrel_kbind (by
    have hfun : (fun cdt => Function.update cdt destSlot (if spH = true then some srcSlot else cdt srcSlot)) =
        (fun cdt => holFunUpd cdt destSlot (holIf spH (some srcSlot) (cdt srcSlot))) := by
      funext cdt k; simp only [holFunUpd, Function.update, holIf_eq]
    rw [hfun]; exact updateCdt_equiv _) ?_
  refine mrel_kbind (doExtendedOp_equiv (capInsertExt_equiv spH srcSlot destSlot p1H p2H)) ?_
  exact setOriginal_equiv destSlot doH


omit [StateExt ZL] in
private theorem leanGetCap_state_eq {sL : State ZL} {slot : CslotPtr} {a : Cap} {st : State ZL}
    (h : (a, st) ∈ (Fl4Spec.getCap slot sL).1) : st = sL := by
  rcases slot with ⟨oref, cref⟩
  unfold Fl4Spec.getCap Fl4Spec.getObject Fl4Spec.readObject at h
  cases hk : sL.kheap oref with
  | none => simp [hk, Bind.bind, Pure.pure, NonDet.bind, NonDet.getsThe, NonDet.assertOpt, NonDet.fail] at h
  | some ko =>
    cases ko with
    | cnode sz cn =>
      by_cases hw : Fl4Spec.wellFormedCnodeN sz cn
      · cases hc : cn cref with
        | none =>
          simp [hk, hw, hc, Bind.bind, Pure.pure, NonDet.bind, NonDet.getsThe, NonDet.assertOpt,
            NonDet.assert, NonDet.pure, NonDet.fail] at h
        | some cap =>
          simp [hk, hw, hc, Bind.bind, Pure.pure, NonDet.bind, NonDet.getsThe, NonDet.assertOpt,
            NonDet.assert, NonDet.pure] at h
          exact h.2
      · simp [hk, hw, Bind.bind, Pure.pure, NonDet.bind, NonDet.getsThe, NonDet.assertOpt,
          NonDet.assert, NonDet.pure] at h
    | tcb tcb =>
      cases hc : Fl4Spec.tcbCnodeMap tcb cref with
      | none =>
        simp [hk, hc, Bind.bind, Pure.pure, NonDet.bind, NonDet.getsThe, NonDet.assertOpt,
          NonDet.pure, NonDet.fail] at h
      | some cap =>
        simp [hk, hc, Bind.bind, Pure.pure, NonDet.bind, NonDet.getsThe, NonDet.assertOpt,
          NonDet.pure] at h
        exact h.2
    | _ =>
      simp [hk, Bind.bind, Pure.pure, NonDet.bind, NonDet.getsThe, NonDet.assertOpt,
        NonDet.pure, NonDet.fail] at h


private theorem refIntersection_ne_empty (cap other : Structures_A.cap) :
    IpcCancel_A.gen_obj_refs cap ∩ IpcCancel_A.gen_obj_refs other ≠ ∅ ↔
      Fl4Spec.genObjRefs (embCap cap) ∩ Fl4Spec.genObjRefs (embCap other) ≠ ∅ := by
  rw [genObjRefs_eq, genObjRefs_eq, ← Set.image_inter embGenObjRef_injective]
  exact not_congr Set.image_eq_empty.symm

private theorem capReferenceAt_iff {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (cap : Structures_A.cap) (slot : CslotPtr) :
    (∃ other, (CSpaceAcc_A.get_cap slot sH).1 = {(other, sH)} ∧
      IpcCancel_A.gen_obj_refs cap ∩ IpcCancel_A.gen_obj_refs other ≠ ∅) ↔
    (∃ other, (Fl4Spec.getCap slot sL).1 = {(other, sL)} ∧
      Fl4Spec.genObjRefs (embCap cap) ∩ Fl4Spec.genObjRefs other ≠ ∅) := by
  have transfer (hrel : MRelStep SR (FunRel embCap) (CSpaceAcc_A.get_cap slot sH)
      (Fl4Spec.getCap slot sL)) :
      (∃ other, (CSpaceAcc_A.get_cap slot sH).1 = {(other, sH)} ∧
        IpcCancel_A.gen_obj_refs cap ∩ IpcCancel_A.gen_obj_refs other ≠ ∅) ↔
      (∃ other, (Fl4Spec.getCap slot sL).1 = {(other, sL)} ∧
        Fl4Spec.genObjRefs (embCap cap) ∩ Fl4Spec.genObjRefs other ≠ ∅) := by
    constructor
    · rintro ⟨other, result, refs⟩
      have hmem : (other, sH) ∈ (CSpaceAcc_A.get_cap slot sH).1 := by rw [result]; rfl
      obtain ⟨otherL, stateL, memL, related, _⟩ := hrel.2.1 _ _ hmem
      have hst := leanGetCap_state_eq memL
      subst stateL
      subst related
      refine ⟨embCap other, ?_, (refIntersection_ne_empty cap other).mp refs⟩
      ext ⟨c, st⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro hm
        obtain ⟨ch, sh, hmH, hcap, _⟩ := hrel.2.2 _ _ hm
        rw [result] at hmH
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmH
        exact ⟨hcap.trans (congrArg embCap hmH.1), leanGetCap_state_eq hm⟩
      · rintro ⟨rfl, rfl⟩
        exact memL
    · rintro ⟨otherL, result, refs⟩
      have hmem : (otherL, sL) ∈ (Fl4Spec.getCap slot sL).1 := by rw [result]; rfl
      obtain ⟨otherH, stateH, memH, related, _⟩ := hrel.2.2 _ _ hmem
      have hst := getCap_state_eq memH
      subst stateH
      subst related
      refine ⟨otherH, ?_, (refIntersection_ne_empty cap otherH).mpr refs⟩
      ext ⟨c, st⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro hm
        obtain ⟨cl, sl, hmL, hcap, _⟩ := hrel.2.1 _ _ hm
        rw [result] at hmL
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmL
        exact ⟨embCap_injective (hcap.symm.trans hmL.1), getCap_state_eq hm⟩
      · rintro ⟨rfl, rfl⟩
        exact memH
  by_cases hidx : NonExtTcbSlot slot.2
  · exact transfer (getCap_equiv_nonExt slot hidx sH sL hs)
  by_cases htcb : ∃ t, sH.kheap slot.1 = some (.TCB t)
  · obtain ⟨t, ht⟩ := htcb
    have htL : sL.kheap slot.1 = some (.tcb (embTcb t)) := by rw [hs.kheap_eq, ht]; rfl
    have hslot : slot.2 = tcbCnodeIndex 5 := by
      simpa [NonExtTcbSlot] using hidx
    have hmapH : Structures_A.tcb_cnode_map t slot.2 = none := by
      rw [hslot, tcbCnodeIndex_eq]
      exact (Patched.tcbEptSlot_delta t).1
    have hmapL : Fl4Spec.tcbCnodeMap (embTcb t) slot.2 = some .nullCap := by
      rw [hslot]
      exact (Patched.tcbEptSlot_delta t).2
    have hH : (CSpaceAcc_A.get_cap slot sH).1 = ∅ := by
      unfold CSpaceAcc_A.get_cap KHeap_A.get_object KHeap_A.read_object holSwp
      simp [ht, hmapH, Structures_A.case_kernel_object, holBind, holGetsThe, holAssertOpt,
        holReturn, holFail]
    have hL : (Fl4Spec.getCap slot sL).1 = {(.nullCap, sL)} := by
      unfold Fl4Spec.getCap Fl4Spec.getObject Fl4Spec.readObject
      simp [htL, hmapL, Bind.bind, Pure.pure, NonDet.bind, NonDet.getsThe,
        NonDet.assertOpt, NonDet.pure]
    rw [hH, hL]
    simp [genObjRefs_nullCap]
  · apply transfer
    have hnt : ∀ t, sH.kheap slot.1 ≠ some (.TCB t) := fun t h => htcb ⟨t, h⟩
    have heq := getCap_eq_patched_of_not_tcb hnt
    have hrel := patched_getCap_equiv slot sH sL hs
    rw [heq]
    exact hrel

private theorem insert_empty_singleton {α : Type} (a : α) : insert a (∅ : Set α) = {a} := by
  ext x
  simp

theorem isFinalCap'_iff {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (cap : Structures_A.cap) :
    IpcCancel_A.is_final_cap' cap sH = true ↔ Fl4Spec.isFinalCap' (embCap cap) sL := by
  unfold IpcCancel_A.is_final_cap' Fl4Spec.isFinalCap'
  simp only [holEx_eq_true, holEq_eq_true, holCollect_eq, holConj_eq_true,
    holNot_eq_true, holInsert_eq, HolCompleteLattice.holBot, HolCompleteLattice.holInf,
    insert_empty_singleton, ne_eq, holEq_eq_true]
  have hset : {slot | ∃ other, (CSpaceAcc_A.get_cap slot sH).1 = {(other, sH)} ∧
      IpcCancel_A.gen_obj_refs cap ∩ IpcCancel_A.gen_obj_refs other ≠ ∅} =
    {slot | ∃ other, (Fl4Spec.getCap slot sL).1 = {(other, sL)} ∧
      Fl4Spec.genObjRefs (embCap cap) ∩ Fl4Spec.genObjRefs other ≠ ∅} := by
    ext slot
    exact capReferenceAt_iff hs cap slot
  rw [hset]

theorem isFinalCap_equiv (cap : Structures_A.cap) :
    MRel SR Eq (IpcCancel_A.is_final_cap cap) (Fl4Spec.isFinalCap (embCap cap)) := by
  unfold IpcCancel_A.is_final_cap Fl4Spec.isFinalCap
  refine mrel_gets fun _ _ hs => ?_
  apply Bool.eq_iff_iff.mpr
  rw [isFinalCap'_iff hs cap, decide_eq_true_eq]

def slot_cap_long_running_delete_p (slot : CslotPtr) : HolNonDet (Structures_A.state ZH) Bool :=
  holBind (get_cap_p slot) fun cap =>
    match cap with
    | .NullCap => holReturn false
    | _ => holBind (IpcCancel_A.is_final_cap cap) fun final =>
        holReturn (holConj final (CSpace_A.long_running_delete cap))

theorem patched_slotCapLongRunningDelete_equiv (slot : CslotPtr) :
    MRel SR Eq
      (slot_cap_long_running_delete_p slot) (Fl4Spec.slotCapLongRunningDelete slot) := by
  unfold slot_cap_long_running_delete_p Fl4Spec.slotCapLongRunningDelete
  refine mrel_bind (patched_getCap_equiv slot) fun cH cL hc => ?_
  subst hc
  cases cH with
  | NullCap => exact mrel_return rfl
  | _ =>
    refine mrel_bind (isFinalCap_equiv (RestRel := RestRel) _) fun fH fL hf => ?_
    subst hf
    exact mrel_return (by rw [longRunningDelete_eq]; rfl)

/-- l4v: CSpace_A.cap_swap with X64 base-slot writes. -/
def cap_swap_p (cap1 : Structures_A.cap) (slot1 : CslotPtr)
    (cap2 : Structures_A.cap) (slot2 : CslotPtr) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (set_cap_p cap2 slot1) (holKBind (holBind (set_cap_p cap1 slot2) (holKBind
    (holBind (holGets fun s => s.cdt slot1) fun p1 =>
      holBind (holGets fun s => s.cdt slot2) fun p2 =>
        holBind (holGets fun s => s.cdt) fun cdt =>
          holBind (holReturn fun n => holIf (holEq (cdt n) (some slot1)) (some slot2)
            (holIf (holEq (cdt n) (some slot2)) (some slot1) (cdt n))) fun cdt' =>
              holBind (CSpaceAcc_A.set_cdt (holFunUpd (holFunUpd cdt' slot1 (cdt' slot2)) slot2 (cdt' slot1)))
                (holKBind (holBind (Deterministic_A.do_extended_op (Deterministic_A.cap_swap_ext slot1 slot2 p1 p2))
                  (holKBind (holBind (holGets fun s => s.is_original_cap) fun is_orig =>
                    holBind (CSpaceAcc_A.set_original slot1 (is_orig slot2))
                      (holKBind (CSpaceAcc_A.set_original slot2 (is_orig slot1)))))))))))

/-- [P] The two actual writes must admit their destination slots. -/
theorem patched_capSwap_equiv (cap1 : Structures_A.cap) (slot1 : CslotPtr)
    (cap2 : Structures_A.cap) (slot2 : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (h1 : SetCapSafe cap2 slot1 sH)
    (h2 : ∀ t, ((), t) ∈ (set_cap_p cap2 slot1 sH).1 → SetCapSafe cap1 slot2 t) :
    MRelStep SR Eq
      (cap_swap_p cap1 slot1 cap2 slot2 sH)
      (Fl4Spec.capSwap (embCap cap1) slot1 (embCap cap2) slot2 sL) := by
  unfold cap_swap_p Fl4Spec.capSwap
  refine mrelStep_bind_mem (patched_setCap_equiv_at cap2 slot1 hs h1)
    fun a _ _ s1H s1L hs1 hm1 => ?_
  cases a
  refine mrelStep_bind_mem (patched_setCap_equiv_at cap1 slot2 hs1 (h2 s1H hm1))
    fun _ _ _ s2H s2L hs2 _ => ?_
  refine (mrel_bind (mrel_gets fun _ _ h => congrFun h.cdt_eq.symm slot1) fun p1H p1L hp1 => ?_) s2H s2L hs2
  subst hp1
  refine mrel_bind (mrel_gets fun _ _ h => congrFun h.cdt_eq.symm slot2) fun p2H p2L hp2 => ?_
  subst hp2
  refine mrel_bind (mrel_gets fun _ _ h => h.cdt_eq.symm) fun cdtH cdtL hcdt => ?_
  subst hcdt
  refine mrel_bind (mrel_return (Ra := Eq) (by funext n; simp only [holIf_eq, holEq_eq_true])) fun cdt'H cdt'L hcdt' => ?_
  subst hcdt'
  refine mrel_kbind (by
    have hfun : Function.update (Function.update cdt'H slot1 (cdt'H slot2)) slot2 (cdt'H slot1) =
        holFunUpd (holFunUpd cdt'H slot1 (cdt'H slot2)) slot2 (cdt'H slot1) := by
      funext k; simp only [holFunUpd, Function.update]; split_ifs <;> rfl
    rw [hfun]; exact setCdt_equiv _) ?_
  refine mrel_kbind (doExtendedOp_equiv (capSwapExt_equiv slot1 slot2 p1H p2H)) ?_
  refine mrel_bind (mrel_gets fun _ _ h => h.isOriginalCap_eq.symm) fun origH origL horig => ?_
  subst horig
  refine mrel_kbind (setOriginal_equiv slot1 (origH slot2)) ?_
  exact setOriginal_equiv slot2 (origH slot1)

/-- l4v: CSpace_A.cap_move with X64 base-slot writes. -/
def cap_move_p (newCap : Structures_A.cap) (srcSlot destSlot : CslotPtr) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (set_cap_p newCap destSlot) (holKBind (holBind (set_cap_p .NullCap srcSlot) (holKBind
    (holBind (holGets fun s => s.cdt srcSlot) fun src_p =>
      holBind (holGets fun s => s.cdt destSlot) fun dest_p =>
        holBind (holGets fun s => s.cdt) fun cdt =>
          holBind (holReturn (cdt srcSlot)) fun parent =>
            holBind (holReturn (holFunUpd (holFunUpd cdt destSlot parent) srcSlot none)) fun cdt' =>
              holBind (CSpaceAcc_A.set_cdt fun r => holIf (holEq (cdt' r) (some srcSlot)) (some destSlot) (cdt' r))
                (holKBind (holBind (Deterministic_A.do_extended_op (Deterministic_A.cap_move_ext srcSlot destSlot src_p dest_p))
                  (holKBind (holBind (holGets fun s => s.is_original_cap) fun is_orig =>
                    holBind (CSpaceAcc_A.set_original destSlot (is_orig srcSlot))
                      (holKBind (CSpaceAcc_A.set_original srcSlot false))))))))))

/-- [P] The moved capability must admit its destination slot. -/
theorem patched_capMove_equiv (newCap : Structures_A.cap) (srcSlot destSlot : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hd : SetCapSafe newCap destSlot sH) :
    MRelStep SR Eq
      (cap_move_p newCap srcSlot destSlot sH)
      (Fl4Spec.capMove (embCap newCap) srcSlot destSlot sL) := by
  unfold cap_move_p Fl4Spec.capMove
  refine mrelStep_bind_mem (patched_setCap_equiv_at newCap destSlot hs hd)
    fun _ _ _ s1H s1L hs1 _ => ?_
  refine mrelStep_bind_mem (patched_setCap_equiv_at .NullCap srcSlot hs1 (Or.inr rfl))
    fun _ _ _ s2H s2L hs2 _ => ?_
  refine (mrel_bind (mrel_gets fun _ _ h => congrFun h.cdt_eq.symm srcSlot)
    fun p1H p1L hp1 => ?_) s2H s2L hs2
  subst hp1
  refine mrel_bind (mrel_gets fun _ _ h => congrFun h.cdt_eq.symm destSlot) fun p2H p2L hp2 => ?_
  subst hp2
  refine mrel_bind (mrel_gets fun _ _ h => h.cdt_eq.symm) fun cdtH cdtL hcdt => ?_
  subst hcdt
  refine mrel_bind (mrel_return (Ra := Eq) rfl) fun parH parL hpar => ?_
  subst hpar
  refine mrel_bind (mrel_return (Ra := Eq) (by
    funext k; simp only [holFunUpd, Function.update]; split_ifs <;> rfl)) fun cdt'H cdt'L hcdt' => ?_
  subst hcdt'
  refine mrel_kbind (by
    have hfun : (fun r => if cdt'H r = some srcSlot then some destSlot else cdt'H r) =
        (fun r => holIf (holEq (cdt'H r) (some srcSlot)) (some destSlot) (cdt'H r)) := by
      funext r; simp only [holIf_eq, holEq_eq_true]
    rw [hfun]; exact setCdt_equiv _) ?_
  refine mrel_kbind (doExtendedOp_equiv (capMoveExt_equiv srcSlot destSlot p1H p2H)) ?_
  refine mrel_bind (mrel_gets fun _ _ h => h.isOriginalCap_eq.symm) fun origH origL horig => ?_
  subst horig
  refine mrel_kbind (setOriginal_equiv destSlot (origH srcSlot)) ?_
  exact setOriginal_equiv srcSlot false


theorem postCapDeletion_equiv (cap : Structures_A.cap) :
    MRel SR Eq (IpcCancel_A.post_cap_deletion cap) (Fl4Spec.postCapDeletion (embCap cap)) := by
  cases cap with
  | IRQHandlerCap irq => exact setIrqState_equiv .IRQInactive irq
  | ArchObjectCap arch => exact archPostCapDeletion_equiv arch
  | _ => exact mrel_return rfl

/-- l4v: IpcCancel_A.empty_slot with X64 capability-slot access. -/
def empty_slot_p (slot : CslotPtr) (cleanup_info : Structures_A.cap) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (get_cap_p slot) fun cap =>
    holIf (holEq cap .NullCap) (holReturn ())
      (holBind (holGets fun s => s.cdt slot) fun slot_p =>
        holBind (holGets fun s => s.cdt) fun cdt =>
          holBind (holReturn (cdt slot)) fun parent =>
            holBind (CSpaceAcc_A.set_cdt (holFunUpd (fun p => holIf (holEq (cdt p) (some slot)) parent (cdt p)) slot none))
              (holKBind (holBind (Deterministic_A.do_extended_op (Deterministic_A.empty_slot_ext slot slot_p))
                (holKBind (holBind (CSpaceAcc_A.set_original slot false)
                  (holKBind (holBind (set_cap_p .NullCap slot)
                    (holKBind (IpcCancel_A.post_cap_deletion cleanup_info)))))))))

theorem patched_setCap_equiv_null (slot : CslotPtr) :
    MRel SR Eq (set_cap_p .NullCap slot) (Fl4Spec.setCap .nullCap slot) :=
  fun _ _ hs => patched_setCap_equiv_at .NullCap slot hs (Or.inr rfl)

theorem patched_emptySlot_equiv (slot : CslotPtr) (cleanupInfo : Structures_A.cap) :
    MRel SR Eq (empty_slot_p slot cleanupInfo) (Fl4Spec.emptySlot slot (embCap cleanupInfo)) := by
  unfold empty_slot_p Fl4Spec.emptySlot
  refine mrel_bind (patched_getCap_equiv slot) fun cH cL hc => ?_
  subst hc
  refine mrel_if (by cases cH <;> simp [holEq, embCap]) (fun _ => mrel_return rfl) (fun _ => ?_)
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => congrFun hs.cdt_eq.symm slot) fun spH spL hsp => ?_
  subst hsp
  refine mrel_bind (mrel_gets fun _ _ hs => hs.cdt_eq.symm) fun cdtH cdtL hcdt => ?_
  subst hcdt
  refine mrel_bind (mrel_return (aH := cdtH slot) rfl) fun pH pL hp => ?_
  subst hp
  have hcdt' : Function.update (fun p => if cdtH p = some slot then pH else cdtH p) slot none =
      holFunUpd (fun p => holIf (holEq (cdtH p) (some slot)) pH (cdtH p)) slot none := by
    funext p
    by_cases h1 : p = slot
    · subst h1; simp [holFunUpd]
    · simp [holFunUpd, h1, holIf_eq, holEq_eq_true]
  refine mrel_kbind (by rw [hcdt']; exact setCdt_equiv _) ?_
  refine mrel_kbind (doExtendedOp_equiv (emptySlotExt_equiv slot spH)) ?_
  refine mrel_kbind (setOriginal_equiv slot false) ?_
  refine mrel_kbind (patched_setCap_equiv_null slot) ?_
  exact postCapDeletion_equiv cleanupInfo

theorem fastFinalise_equiv (hop : OpaqueRel RestRel) (cap : Structures_A.cap) (final : Bool) :
    MRel SR Eq
      (CSpace_A.fast_finalise cap final) (Fl4Spec.fastFinalise (embCap cap) final) := by
  cases cap with
  | NullCap => exact mrel_return rfl
  | ReplyCap r rs =>
    unfold CSpace_A.fast_finalise Fl4Spec.fastFinalise
    refine mrel_when Iff.rfl fun _ => ?_
    refine mrel_bind (getReplyTcb_equiv r) fun tpH tpL htp => ?_
    subst htp
    cases tpH with
    | none => exact mrel_return rfl
    | some tp =>
      refine mrel_bind (getThreadState_equiv tp) fun tsH tsL hts => ?_
      subst hts
      cases tsH with
      | BlockedOnReply r' => exact replyRemove_equiv hop tp r'
      | _ => exact cancelIpc_equiv tp
  | EndpointCap r b rs =>
    unfold CSpace_A.fast_finalise Fl4Spec.fastFinalise
    exact mrel_when Iff.rfl fun _ => cancelAllIpc_equiv hop r
  | NotificationCap r b rs =>
    unfold CSpace_A.fast_finalise Fl4Spec.fastFinalise
    refine mrel_when Iff.rfl fun _ => ?_
    refine mrel_kbind (schedContextMaybeUnbindNtfn_equiv r) ?_
    refine mrel_kbind (unbindMaybeNotification_equiv r) ?_
    exact cancelAllSignals_equiv hop r
  | _ => exact mrel_fail

/-- l4v: CSpace_A.cap_delete_one with X64 capability-slot access. -/
def cap_delete_one_p (slot : CslotPtr) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (get_cap_p slot) fun cap =>
    holUnless (holEq cap .NullCap)
      (holBind (IpcCancel_A.is_final_cap cap) fun final =>
        holBind (CSpace_A.fast_finalise cap final) (holKBind (empty_slot_p slot .NullCap)))

theorem patched_capDeleteOne_equiv (hop : OpaqueRel RestRel) (slot : CslotPtr) :
    MRel SR Eq (cap_delete_one_p slot) (Fl4Spec.capDeleteOne slot) := by
  unfold cap_delete_one_p Fl4Spec.capDeleteOne
  refine mrel_bind (patched_getCap_equiv slot) fun cH cL hc => ?_
  subst hc
  refine mrel_unless (by cases cH <;> simp [holEq_eq_true, embCap]) fun _ => ?_
  refine mrel_bind (isFinalCap_equiv cH) fun fH fL hf => ?_
  subst hf
  refine mrel_kbind (fastFinalise_equiv hop cH fH) ?_
  exact patched_emptySlot_equiv slot .NullCap

/-- l4v: CSpace_A.deleting_irq_handler with the related slot deletion. -/
def deleting_irq_handler_p (irq : BitVec 8) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (KHeap_A.get_irq_slot irq) cap_delete_one_p

theorem patched_deletingIrqHandler_equiv (hop : OpaqueRel RestRel) (irq : BitVec 8) :
    MRel SR Eq (deleting_irq_handler_p irq) (Fl4Spec.deletingIrqHandler (embIrq irq)) := by
  unfold deleting_irq_handler_p Fl4Spec.deletingIrqHandler
  refine mrel_bind (getIrqSlot_equiv irq) fun slotH slotL hslot => ?_
  subst hslot
  exact patched_capDeleteOne_equiv hop slotH



/-- [P] Finalization that reaches an ASID or a native mapping admits the base address carrier. -/
def ArchFinaliseSafe (a : Arch_Structs_A.arch_cap) (final : Bool) (s : Structures_A.state ZH) : Prop :=
  match a, final with
  | .ASIDPoolCap ptr base, true => DeleteAsidPoolSafe base ptr s
  | .PML4Cap ptr (some asid), true => DeleteAsidSafe asid ptr s
  | .PDPointerTableCap _ (some (asid, _)), true
  | .PageDirectoryCap _ (some (asid, _)), true
  | .PageTableCap _ (some (asid, _)), true
  | .PageCap _ _ _ _ _ (some (asid, _)), _ => BaseAsid asid
  | _, _ => True

private theorem archFinaliseReturn_equiv {mH : HolNonDet (Structures_A.state ZH) Unit}
    {mL : SMonad ZL Unit} {sH : Structures_A.state ZH} {sL : State ZL}
    (hm : MRelStep SR Eq (mH sH) (mL sL)) :
    MRelStep SR (ProdRel (FunRel embCap) (FunRel embCap))
      (holBind mH (fun _ => holReturn (.NullCap, .NullCap)) sH)
      ((do
        mL
        pure (Cap.nullCap, Cap.nullCap)) sL) :=
  mrelStep_bind_mem hm fun _ _ _ tH tL ht _ => mrel_return ⟨rfl, rfl⟩ tH tL ht

private theorem nullFinalise_equiv :
    MRel SR (ProdRel (FunRel embCap) (FunRel embCap)) (holReturn (.NullCap, .NullCap))
      (NonDet.pure (Cap.nullCap, Cap.nullCap)) :=
  mrel_return ⟨rfl, rfl⟩

private theorem ioportFinalise_equiv (first last : BitVec 16) :
    MRel SR (ProdRel (FunRel embCap) (FunRel embCap))
      (holReturn (.NullCap, .ArchObjectCap (.IOPortCap first last)))
      (NonDet.pure (Cap.nullCap, Cap.archObjectCap (.ioPortCap first last none))) :=
  mrel_return ⟨rfl, rfl⟩

theorem archFinaliseCap_equiv (hop : OpaqueRel RestRel) (a : Arch_Structs_A.arch_cap) (final : Bool)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hb : BaseCarriers sL) (ha : ArchFinaliseSafe a final sH) :
    MRelStep SR (ProdRel (FunRel embCap) (FunRel embCap))
      (ArchVSpace_A.arch_finalise_cap a final sH) (Fl4Spec.archFinaliseCap (embArchCap a) final sL) := by
  cases a with
  | ASIDPoolCap ptr base =>
    cases final
    · exact nullFinalise_equiv sH sL hs
    · exact archFinaliseReturn_equiv (deleteAsidPool_equiv hop base ptr hs hb ha)
  | PML4Cap ptr mapping =>
    cases final
    · cases mapping <;> exact nullFinalise_equiv sH sL hs
    · cases mapping with
      | none => exact nullFinalise_equiv sH sL hs
      | some asid => exact archFinaliseReturn_equiv (deleteAsid_equiv hop asid ptr hs hb ha)
  | PageCap dev ptr rights mt size mapping =>
    cases mapping with
    | none => cases final <;> exact nullFinalise_equiv sH sL hs
    | some pair =>
      obtain ⟨asid, addr⟩ := pair
      cases final <;> exact archFinaliseReturn_equiv (unmapPage_equiv hop size asid addr ptr ha hs hb)
  | PageTableCap ptr mapping =>
    cases final
    · cases mapping <;> exact nullFinalise_equiv sH sL hs
    · cases mapping with
      | none => exact nullFinalise_equiv sH sL hs
      | some pair =>
        obtain ⟨asid, addr⟩ := pair
        exact archFinaliseReturn_equiv (unmapPageTable_equiv hop asid addr ptr ha hs hb)
  | PageDirectoryCap ptr mapping =>
    cases final
    · cases mapping <;> exact nullFinalise_equiv sH sL hs
    · cases mapping with
      | none => exact nullFinalise_equiv sH sL hs
      | some pair =>
        obtain ⟨asid, addr⟩ := pair
        exact archFinaliseReturn_equiv (unmapPd_equiv hop asid addr ptr ha hs hb)
  | PDPointerTableCap ptr mapping =>
    cases final
    · cases mapping <;> exact nullFinalise_equiv sH sL hs
    · cases mapping with
      | none => exact nullFinalise_equiv sH sL hs
      | some pair =>
        obtain ⟨asid, addr⟩ := pair
        exact archFinaliseReturn_equiv (unmapPdpt_equiv hop asid addr ptr ha hs hb)
  | IOPortCap first last =>
    cases final
    · exact nullFinalise_equiv sH sL hs
    · exact ioportFinalise_equiv first last sH sL hs
  | _ => cases final <;> exact nullFinalise_equiv sH sL hs

/-- [P] The finalization of a base capability reaches only supported ASIDs or mappings. -/
def FinaliseSafe (cap : Structures_A.cap) (final : Bool) (s : Structures_A.state ZH) : Prop :=
  match cap with
  | .ArchObjectCap a => ArchFinaliseSafe a final s
  | _ => True

/-- l4v: CSpace_A.finalise_cap with guarded scheduler operations, IRQ slot access, and six TCB slots. -/
def finalise_cap_p : Structures_A.cap → Bool →
    HolNonDet (Structures_A.state ZH) (Structures_A.cap × Structures_A.cap)
  | .ThreadCap r, final =>
    holBind (holWhen final (IpcCancel_A.unbind_notification r)) (holKBind
      (holBind (holWhen final (unbind_from_sc_p r)) (holKBind
        (holBind (holWhen final (SchedContext_A.suspend r)) (holKBind
          (holBind (holWhen final (ArchVSpace_A.prepare_thread_delete r)) (holKBind
            (holReturn (holIf final (.Zombie r none 6) .NullCap, .NullCap)))))))))
  | .SchedContextCap sc _, final =>
    holBind (holWhen final (IpcCancel_A.sched_context_unbind_all_tcbs sc)) (holKBind
      (holBind (holWhen final (IpcCancel_A.sched_context_unbind_ntfn sc)) (holKBind
        (holBind (holWhen final (IpcCancel_A.sched_context_unbind_reply sc)) (holKBind
          (holBind (holWhen final (sched_context_unbind_yield_from_p sc)) (holKBind
            (holBind (holWhen final (SchedContext_A.sched_context_set_inactive sc)) (holKBind
              (holReturn (.NullCap, .NullCap)))))))))))
  | .IRQHandlerCap irq, final =>
    holIf final
      (holBind (deleting_irq_handler_p irq) fun _ => holReturn (.NullCap, .IRQHandlerCap irq))
      (holReturn (.NullCap, .NullCap))
  | c, final => CSpace_A.finalise_cap c final


theorem patched_finaliseCap_equiv (hop : OpaqueRel RestRel) (cap : Structures_A.cap) (final : Bool)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hb : BaseCarriers sL)
    (hf : FinaliseSafe cap final sH) :
    MRelStep SR (ProdRel (FunRel embCap) (FunRel embCap))
      (finalise_cap_p cap final sH) (Fl4Spec.finaliseCap (embCap cap) final sL) := by
  cases cap with
  | ThreadCap r =>
    refine (show MRel SR (ProdRel (FunRel embCap) (FunRel embCap)) _ _ from ?_) sH sL hs
    unfold finalise_cap_p Fl4Spec.finaliseCap
    refine mrel_kbind (mrel_when Iff.rfl fun _ => unbindNotification_equiv r) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => patched_unbindFromSc_equiv hop r) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => suspend_equiv r) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => fpuRelease_equiv hop r) ?_
    exact mrel_return ⟨by cases final <;> rfl, rfl⟩
  | SchedContextCap sc bits =>
    refine (show MRel SR (ProdRel (FunRel embCap) (FunRel embCap)) _ _ from ?_) sH sL hs
    unfold finalise_cap_p Fl4Spec.finaliseCap
    refine mrel_kbind (mrel_when Iff.rfl fun _ => schedContextUnbindAllTcbs_equiv hop sc) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => schedContextUnbindNtfn_equiv sc) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => schedContextUnbindReply_equiv sc) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => patched_schedContextUnbindYieldFrom_equiv hop sc) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => schedContextSetInactive_equiv sc) ?_
    exact mrel_return ⟨rfl, rfl⟩
  | ReplyCap r rs =>
    refine (show MRel SR (ProdRel (FunRel embCap) (FunRel embCap)) _ _ from ?_) sH sL hs
    unfold finalise_cap_p CSpace_A.finalise_cap Fl4Spec.finaliseCap
    refine mrel_liftM (fun _ _ _ => ⟨rfl, rfl⟩) (mrel_when Iff.rfl fun _ => ?_)
    refine mrel_bind (getReplyTcb_equiv r) fun tpH tpL htp => ?_
    subst htp
    cases tpH with
    | none => exact mrel_return rfl
    | some tp =>
      refine mrel_bind (getThreadState_equiv tp) fun tsH tsL hts => ?_
      subst hts
      cases tsH with
      | BlockedOnReply r' => exact replyRemove_equiv hop tp r'
      | _ => exact cancelIpc_equiv tp
  | EndpointCap r b rs =>
    refine (show MRel SR (ProdRel (FunRel embCap) (FunRel embCap)) _ _ from ?_) sH sL hs
    unfold finalise_cap_p CSpace_A.finalise_cap Fl4Spec.finaliseCap
    exact mrel_liftM (fun _ _ _ => ⟨rfl, rfl⟩) (mrel_when Iff.rfl fun _ => cancelAllIpc_equiv hop r)
  | NotificationCap r b rs =>
    refine (show MRel SR (ProdRel (FunRel embCap) (FunRel embCap)) _ _ from ?_) sH sL hs
    unfold finalise_cap_p CSpace_A.finalise_cap Fl4Spec.finaliseCap
    refine mrel_liftM (fun _ _ _ => ⟨rfl, rfl⟩) (mrel_when Iff.rfl fun _ => ?_)
    refine mrel_kbind (schedContextMaybeUnbindNtfn_equiv r) ?_
    refine mrel_kbind (unbindMaybeNotification_equiv r) ?_
    exact cancelAllSignals_equiv hop r
  | ArchObjectCap a => exact archFinaliseCap_equiv hop a final hs hb hf
  | IRQHandlerCap irq =>
    cases final
    · exact mrel_return (Ra := ProdRel (FunRel embCap) (FunRel embCap)) ⟨rfl, rfl⟩ sH sL hs
    · simp only [finalise_cap_p, holIf_true, Fl4Spec.finaliseCap, embCap, ↓reduceIte]
      refine mrelStep_bind_mem (patched_deletingIrqHandler_equiv hop irq sH sL hs)
        fun _ _ _ tH tL ht _ => ?_
      exact mrel_return ⟨rfl, rfl⟩ tH tL ht
  | Zombie ptr bits count =>
    exact mrel_kbind (mrel_assert Iff.rfl) (mrel_return ⟨rfl, rfl⟩) sH sL hs
  | _ => cases final <;> exact mrel_return (Ra := ProdRel (FunRel embCap) (FunRel embCap)) ⟨rfl, rfl⟩ sH sL hs

def cap_swap_for_delete_p (slot1 slot2 : CslotPtr) : HolNonDet (Structures_A.state ZH) Unit :=
  holWhen (holNot (holEq slot1 slot2))
    (holBind (get_cap_p slot1) fun cap1 =>
      holBind (get_cap_p slot2) fun cap2 => cap_swap_p cap1 slot1 cap2 slot2)

/-- [P] Both reached writes of a deletion swap have admissible slots. -/
def CapSwapForDeleteSafe (slot1 slot2 : CslotPtr) (s : Structures_A.state ZH) : Prop :=
  slot1 ≠ slot2 →
    ∀ c1 t, (c1, t) ∈ (get_cap_p slot1 s).1 →
      ∀ c2 u, (c2, u) ∈ (get_cap_p slot2 t).1 →
        SetCapSafe c2 slot1 u ∧
        ∀ v, ((), v) ∈ (set_cap_p c2 slot1 u).1 → SetCapSafe c1 slot2 v

theorem patched_capSwapForDelete_equiv (slot1 slot2 : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hw : CapSwapForDeleteSafe slot1 slot2 sH) :
    MRelStep SR Eq (cap_swap_for_delete_p slot1 slot2 sH) (Fl4Spec.capSwapForDelete slot1 slot2 sL) := by
  unfold cap_swap_for_delete_p Fl4Spec.capSwapForDelete
  by_cases hslots : slot1 = slot2
  · subst slot2
    simp only [holNot, holEq, decide_true, Bool.not_true, holWhen, Bool.false_eq_true, ↓reduceIte, NonDet.when]
    rw [ite_eq_right (not_not_intro rfl)]
    exact mrel_return rfl sH sL hs
  · have hh : holNot (holEq slot1 slot2) = true := by simp [holNot_eq_true, holEq_eq_true, hslots]
    simp only [hh, holWhen, ↓reduceIte, NonDet.when]
    rw [ite_eq_left hslots]
    refine mrelStep_bind_mem (patched_getCap_equiv slot1 sH sL hs) fun c1H c1L hc1 tH tL ht hread1 => ?_
    subst hc1
    refine mrelStep_bind_mem (patched_getCap_equiv slot2 tH tL ht) fun c2H c2L hc2 uH uL hu hread2 => ?_
    subst hc2
    obtain ⟨hfirst, hsecond⟩ := hw hslots c1H tH hread1 c2H uH hread2
    exact patched_capSwap_equiv c1H slot1 c2H slot2 hu hfirst hsecond

private theorem withoutPreemption_step_equiv {αH αL : Type} [Nonempty αH]
    {Ra : αH → αL → Prop}
    {mH : HolNonDet (Structures_A.state ZH) αH} {mL : SMonad ZL αL}
    {sH : Structures_A.state ZH} {sL : State ZL} (hm : MRelStep SR Ra (mH sH) (mL sL)) :
    MRelStep SR (SumExceptRel Eq Ra)
      (Exceptions_A.without_preemption mH sH) ((Fl4Spec.withoutPreemption mL).run sL) :=
  mrelStep_liftE hm

private theorem natToCref_eq (len n : Nat) :
    Machine_A.nat_to_cref len n = Fl4Spec.natToCref len n := rfl

private theorem isZombie_eq (c : Structures_A.cap) : Fl4Spec.isZombie (embCap c) = Structures_A.is_zombie c := by
  cases c <;> rfl

private theorem finaliseCap_p_rem_null_or_zombie (cap : Structures_A.cap) (final : Bool)
    {sH sH' : Structures_A.state ZH} {rem info : Structures_A.cap}
    (hm : ((rem, info), sH') ∈ (finalise_cap_p cap final sH).1) :
    rem = .NullCap ∨ ∃ p b n, rem = .Zombie p b n := by
  cases cap with
  | NullCap => simp [finalise_cap_p, CSpace_A.finalise_cap, holReturn] at hm; exact Or.inl hm.1.1
  | UntypedCap _ _ _ _ => simp [finalise_cap_p, CSpace_A.finalise_cap, holReturn] at hm; exact Or.inl hm.1.1
  | ReplyCap _ _ =>
    unfold finalise_cap_p CSpace_A.finalise_cap at hm
    simp only [holFunApp, holLiftM, holK, holBind, holReturn, Set.mem_singleton_iff] at hm
    rcases hm with ⟨_, _, hm'⟩; cases hm'; exact Or.inl rfl
  | EndpointCap _ _ _ =>
    unfold finalise_cap_p CSpace_A.finalise_cap at hm
    simp only [holFunApp, holLiftM, holK, holBind, holReturn, Set.mem_singleton_iff] at hm
    rcases hm with ⟨_, _, hm'⟩; cases hm'; exact Or.inl rfl
  | NotificationCap _ _ _ =>
    unfold finalise_cap_p CSpace_A.finalise_cap at hm
    simp only [holFunApp, holLiftM, holK, holBind, holReturn, Set.mem_singleton_iff] at hm
    rcases hm with ⟨_, _, hm'⟩; cases hm'; exact Or.inl rfl
  | CNodeCap r bits g =>
    simp [finalise_cap_p, CSpace_A.finalise_cap, holReturn] at hm
    cases final <;> simp [hm.1.1]
  | ThreadCap r =>
    unfold finalise_cap_p at hm
    simp only [holBind, holKBind, holReturn, Set.mem_singleton_iff] at hm
    rcases hm with ⟨_, _, _, _, _, _, _, _, hm'⟩; cases hm'
    cases final <;> simp
  | DomainCap => simp [finalise_cap_p, CSpace_A.finalise_cap, holReturn] at hm; exact Or.inl hm.1.1
  | SchedContextCap sc _ =>
    unfold finalise_cap_p at hm
    simp only [holBind, holKBind, holReturn, Set.mem_singleton_iff] at hm
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, hm'⟩; cases hm'; exact Or.inl rfl
  | SchedControlCap => simp [finalise_cap_p, CSpace_A.finalise_cap, holReturn] at hm; exact Or.inl hm.1.1
  | Zombie r b n =>
    unfold finalise_cap_p CSpace_A.finalise_cap at hm
    simp only [holBind, holKBind, holReturn, Set.mem_singleton_iff] at hm
    rcases hm with ⟨_, _, hm'⟩; cases hm'; exact Or.inr ⟨r, b, n, rfl⟩
  | IRQControlCap => simp [finalise_cap_p, CSpace_A.finalise_cap, holReturn] at hm; exact Or.inl hm.1.1
  | IRQHandlerCap irq =>
    unfold finalise_cap_p CSpace_A.finalise_cap at hm
    cases final with
    | true =>
      simp only [holIf_true, holBind, holReturn, Set.mem_singleton_iff] at hm
      rcases hm with ⟨_, _, hm'⟩; cases hm'; exact Or.inl rfl
    | false =>
      simp [holIf_false, holReturn] at hm; exact Or.inl hm.1.1
  | ArchObjectCap ac =>
    unfold finalise_cap_p CSpace_A.finalise_cap ArchVSpace_A.arch_finalise_cap at hm
    cases ac <;> cases final
    all_goals try (rename_i mapping; cases mapping)
    all_goals
      try simp only [holCaseProd_eq, Arch_Structs_A.case_arch_cap, holCaseOption_none, holCaseOption_some] at hm
      try rename_i pair
      first
      | exact Or.inl (Prod.mk.inj (Prod.mk.inj (Set.mem_singleton_iff.mp hm)).1).1
      | rcases hm with ⟨_, _, hret⟩
        cases hret
        exact Or.inl rfl

/-- General Knaster–Tarski fixed-point equation for `Fl4Spec.NonDet.lfp`. -/
theorem nonDet_lfp_unfold {ι σ α : Type}
    (F : (ι → NonDet σ α) → ι → NonDet σ α)
    (hmono : ∀ f g, (∀ i s, f i s ≤ g i s) → ∀ i s, F f i s ≤ F g i s)
    (i : ι) (s : σ) :
    NonDet.lfp F i s = F (NonDet.lfp F) i s := by
  let S : Set (ι → σ → Set (α × σ) × Prop) := {f | ∀ j t, F f j t ≤ f j t}
  have hlfp_le : ∀ f ∈ S, ∀ j t, NonDet.lfp F j t ≤ f j t := by
    intro f hf j t
    exact (sInf_le (s := S) hf) j t
  have hFlfp_le : ∀ j t, F (NonDet.lfp F) j t ≤ NonDet.lfp F j t := by
    intro j t
    exact (le_sInf (s := S) (fun f hf j' t' =>
      le_trans (hmono (NonDet.lfp F) f (hlfp_le f hf) j' t') (hf j' t'))) j t
  have hFlfp_mem : F (NonDet.lfp F) ∈ S := fun j t => hmono _ _ hFlfp_le j t
  exact le_antisymm (hlfp_le _ hFlfp_mem i s) (hFlfp_le i s)

private theorem nonDet_bind_mono {σ α β : Type}
    {m₁ m₂ : NonDet σ α} {f₁ f₂ : α → NonDet σ β}
    (hm : ∀ s, m₁ s ≤ m₂ s) (hf : ∀ a s, f₁ a s ≤ f₂ a s) (s : σ) :
    NonDet.bind m₁ f₁ s ≤ NonDet.bind m₂ f₂ s := by
  constructor
  · rintro p ⟨x, hx, hp⟩
    exact ⟨x, (hm s).1 hx, (hf x.1 x.2).1 hp⟩
  · rintro (h | ⟨x, hx, hf'⟩)
    · exact Or.inl ((hm s).2 h)
    · exact Or.inr ⟨x, (hm s).1 hx, (hf x.1 x.2).2 hf'⟩

private theorem nonDetE_bind_mono {σ ε α β : Type}
    {m₁ m₂ : NonDetE σ ε α} {f₁ f₂ : α → NonDetE σ ε β}
    (hm : ∀ s, m₁ s ≤ m₂ s) (hf : ∀ a s, f₁ a s ≤ f₂ a s) (s : σ) :
    (m₁ >>= f₁) s ≤ (m₂ >>= f₂) s := by
  refine nonDet_bind_mono hm (fun r s' => ?_) s
  cases r with
  | error e => exact le_refl _
  | ok a => exact hf a s'

theorem recDelF_mono :
    ∀ (f g : RecDelCall → PMonad ZL (Bool × Cap)),
      (∀ c s, f c s ≤ g c s) → ∀ c s, Fl4Spec.recDelF f c s ≤ Fl4Spec.recDelF g c s := by
  intro f g hfg c s
  cases c with
  | cTEDeleteCall slot exposed =>
    unfold Fl4Spec.recDelF
    exact nonDetE_bind_mono (hfg _) (fun _ _ => le_refl _) s
  | finaliseSlotCall slot exposed =>
    unfold Fl4Spec.recDelF
    refine nonDetE_bind_mono (fun _ => le_refl _) (fun cap s1 => ?_) s
    by_cases hnull : cap = .nullCap
    · simp only [hnull, ↓reduceIte]; exact le_refl _
    · simp only [hnull, ↓reduceIte]
      refine nonDetE_bind_mono (fun _ => le_refl _) (fun isFinal s2 => ?_) s1
      refine nonDetE_bind_mono (fun _ => le_refl _) (fun p s3 => ?_) s2
      rcases p with ⟨rem, info⟩
      by_cases hrem : Fl4Spec.capRemoveable rem slot
      · simp only [hrem, ↓reduceIte]; exact le_refl _
      · simp only [hrem, ↓reduceIte]
        by_cases hcyc : Fl4Spec.capCyclicZombie rem slot ∧ ¬exposed = true
        · simp only [hcyc]; exact le_refl _
        · simp only [hcyc, ↓reduceIte]
          refine nonDetE_bind_mono (fun _ => le_refl _) (fun _ s4 => ?_) s3
          refine nonDetE_bind_mono (hfg _) (fun _ s5 => ?_) s4
          exact nonDetE_bind_mono (fun _ => le_refl _) (fun _ s6 => hfg _ s6) s5
  | reduceZombieCall cap slot exposed =>
    cases cap with
    | zombie ptr bits n =>
      cases n with
      | zero => exact le_refl _
      | succ k =>
        cases exposed with
        | false => exact le_refl _
        | true =>
          unfold Fl4Spec.recDelF
          refine nonDetE_bind_mono (fun _ => le_refl _) (fun endSlot s1 => ?_) s
          exact nonDetE_bind_mono (hfg _) (fun _ _ => le_refl _) s1
    | _ => exact le_refl _

theorem recDel_unfold (c : RecDelCall) (s : State ZL) :
    Fl4Spec.recDel c s = Fl4Spec.recDelF Fl4Spec.recDel c s :=
  nonDet_lfp_unfold (fun r c => Fl4Spec.recDelF r c) recDelF_mono c s

theorem capRevokeF_mono :
    ∀ (f g : CslotPtr → PMonad ZL Unit),
      (∀ slot s, f slot s ≤ g slot s) → ∀ slot s, Fl4Spec.capRevokeF f slot s ≤ Fl4Spec.capRevokeF g slot s := by
  intro f g hfg slot s
  unfold Fl4Spec.capRevokeF
  refine nonDetE_bind_mono (fun _ => le_refl _) (fun cap s1 => ?_) s
  refine nonDetE_bind_mono (fun _ => le_refl _) (fun cdt s2 => ?_) s1
  refine nonDetE_bind_mono (fun _ => le_refl _) (fun desc s3 => ?_) s2
  unfold NonDetE.whenE
  split_ifs
  · refine nonDetE_bind_mono (fun _ => le_refl _) (fun child s4 => ?_) s3
    refine nonDetE_bind_mono (fun _ => le_refl _) (fun cap1 s5 => ?_) s4
    refine nonDetE_bind_mono (fun _ => le_refl _) (fun _ s6 => ?_) s5
    refine nonDetE_bind_mono (fun _ => le_refl _) (fun _ s7 => ?_) s6
    exact nonDetE_bind_mono (fun _ => le_refl _) (fun _ s8 => hfg slot s8) s7
  · exact le_refl _

theorem capRevoke_unfold (slot : CslotPtr) (s : State ZL) :
    Fl4Spec.capRevoke slot s = Fl4Spec.capRevokeF Fl4Spec.capRevoke slot s :=
  nonDet_lfp_unfold (fun r c => Fl4Spec.capRevokeF r c) capRevokeF_mono slot s

/-- Call-indexed return relation for `recDel`: exact on `FinaliseSlotCall` (where the returned
`(success, cleanupInfo)` is used), and `True` on `CTEDeleteCall`/`ReduceZombieCall` (where both
specs return their type-specific `undefined : Bool × Cap` and every caller discards it). -/
def RecDelRetRel : CSpace_A.rec_del_call → (Bool × Structures_A.cap) → (Bool × Cap) → Prop
  | .FinaliseSlotCall _ _, rH, rL => rL = (rH.1, embCap rH.2)
  | .CTEDeleteCall _ _, _, _ => True
  | .ReduceZombieCall _ _ _, _, _ => True

/-- Single-step functional of patched `rec_del` (using `get_cap_p`, `set_cap_p`, `empty_slot_p`,
`finalise_cap_p`, `cap_swap_for_delete_p`), mirroring `CSpace_A.rec_del_graph` verbatim. -/
def rec_del_step_p
    (r : CSpace_A.rec_del_call × Structures_A.state ZH →
      Set (Sum Unit (Bool × Structures_A.cap) × Structures_A.state ZH) × Bool) :
    CSpace_A.rec_del_call → HolNonDet (Structures_A.state ZH) (Sum Unit (Bool × Structures_A.cap))
  | .CTEDeleteCall slot exposed =>
    holBindE (fun s => r (.FinaliseSlotCall slot exposed, s)) fun (success, cleanup_info) =>
      holBindE (Exceptions_A.without_preemption (holWhen (holDisj exposed success) (empty_slot_p slot cleanup_info)))
        (holKBind (holReturnOk holUndefined))
  | .FinaliseSlotCall slot exposed =>
    holBindE (Exceptions_A.without_preemption (get_cap_p slot)) fun cap =>
      holIf (holEq cap .NullCap)
        (holReturnOk (true, .NullCap))
        (holBindE (Exceptions_A.without_preemption (IpcCancel_A.is_final_cap cap)) fun is_final =>
          holBindE (Exceptions_A.without_preemption (finalise_cap_p cap is_final)) fun (rem, info) =>
            holIf (CSpace_A.cap_removeable rem slot)
              (holReturnOk (true, info))
              (holIf (holConj (CSpace_A.cap_cyclic_zombie rem slot) (holNot exposed))
                (holBindE (Exceptions_A.without_preemption (set_cap_p rem slot))
                  (holKBind (holReturnOk (false, .NullCap))))
                (holBindE (Exceptions_A.without_preemption (set_cap_p rem slot))
                  (holKBind (holBindE (fun s => r (.ReduceZombieCall rem slot exposed, s))
                    (holKBind (holBindE KHeap_A.preemption_point
                      (holKBind (fun s => r (.FinaliseSlotCall slot exposed, s))))))))))
  | .ReduceZombieCall (.Zombie ptr bits (n + 1)) slot false =>
    holBindE (holReturnOk (Structures_A.first_cslot_of (.Zombie ptr bits (n + 1)))) fun cn =>
      holBindE (holAssertE (holNot (holEq cn slot)))
        (holKBind (holBindE (Exceptions_A.without_preemption (cap_swap_for_delete_p cn slot))
          (holKBind (holReturnOk holUndefined))))
  | .ReduceZombieCall (.Zombie ptr bits (n + 1)) slot true =>
    holBindE (holReturnOk (ptr, Machine_A.nat_to_cref (Structures_A.zombie_cte_bits bits) n)) fun end_slot =>
      holBindE (fun s => r (.CTEDeleteCall end_slot false, s))
        (holKBind (holBindE (Exceptions_A.without_preemption (get_cap_p slot)) fun new_cap =>
          holBindE (holIf (holEq new_cap (.Zombie ptr bits (n + 1)))
              (Exceptions_A.without_preemption (set_cap_p (.Zombie ptr bits n) slot))
              (holAssertE (holDisj (holEq new_cap .NullCap)
                (holConj (Structures_A.is_zombie new_cap)
                  (holConj (holEq (Structures_A.first_cslot_of new_cap) slot)
                    (holNot (holEq (Structures_A.first_cslot_of (.Zombie ptr bits (n + 1))) slot)))))))
            (holKBind (holReturnOk holUndefined))))
  | .ReduceZombieCall _ _ _ => holFail

/-- [P] The recursive deletion graph admits finalization and slot updates at their reached states. -/
inductive RecDelPGraph :
    (CSpace_A.rec_del_call × Structures_A.state ZH) →
    (Set (Sum Unit (Bool × Structures_A.cap) × Structures_A.state ZH) × Bool) → Prop
  | cteDelete {r slot exposed s} :
      RecDelPGraph (.FinaliseSlotCall slot exposed, s) (r (.FinaliseSlotCall slot exposed, s)) →
      RecDelPGraph (.CTEDeleteCall slot exposed, s) (rec_del_step_p r (.CTEDeleteCall slot exposed) s)
  | finaliseSlot {r slot exposed s} :
      (∀ cap st is_final sta,
        (Sum.inr cap, st) ∈ (Exceptions_A.without_preemption (get_cap_p slot) s).1 →
        cap ≠ .NullCap →
        (Sum.inr is_final, sta) ∈ (Exceptions_A.without_preemption (IpcCancel_A.is_final_cap cap) st).1 →
        ReferenceBaseCarriers sta ∧ FinaliseSafe cap is_final sta) →
      (∀ cap st is_final sta rem info stb,
        (Sum.inr cap, st) ∈ (Exceptions_A.without_preemption (get_cap_p slot) s).1 →
        cap ≠ .NullCap →
        (Sum.inr is_final, sta) ∈ (Exceptions_A.without_preemption (IpcCancel_A.is_final_cap cap) st).1 →
        (Sum.inr (rem, info), stb) ∈ (Exceptions_A.without_preemption (finalise_cap_p cap is_final) sta).1 →
        CSpace_A.cap_removeable rem slot = false →
        NonExtCapSlot slot stb) →
      (∀ cap st is_final sta rem info stb u stc,
        (Sum.inr cap, st) ∈ (Exceptions_A.without_preemption (get_cap_p slot) s).1 →
        cap ≠ .NullCap →
        (Sum.inr is_final, sta) ∈ (Exceptions_A.without_preemption (IpcCancel_A.is_final_cap cap) st).1 →
        (Sum.inr (rem, info), stb) ∈ (Exceptions_A.without_preemption (finalise_cap_p cap is_final) sta).1 →
        CSpace_A.cap_removeable rem slot = false →
        ¬(CSpace_A.cap_cyclic_zombie rem slot = true ∧ exposed = false) →
        (Sum.inr u, stc) ∈ (Exceptions_A.without_preemption (set_cap_p rem slot) stb).1 →
        RecDelPGraph (.ReduceZombieCall rem slot exposed, stc) (r (.ReduceZombieCall rem slot exposed, stc))) →
      (∀ cap st is_final sta rem info stb u stc rvd std rve ste,
        (Sum.inr cap, st) ∈ (Exceptions_A.without_preemption (get_cap_p slot) s).1 →
        cap ≠ .NullCap →
        (Sum.inr is_final, sta) ∈ (Exceptions_A.without_preemption (IpcCancel_A.is_final_cap cap) st).1 →
        (Sum.inr (rem, info), stb) ∈ (Exceptions_A.without_preemption (finalise_cap_p cap is_final) sta).1 →
        CSpace_A.cap_removeable rem slot = false →
        ¬(CSpace_A.cap_cyclic_zombie rem slot = true ∧ exposed = false) →
        (Sum.inr u, stc) ∈ (Exceptions_A.without_preemption (set_cap_p rem slot) stb).1 →
        (Sum.inr rvd, std) ∈ (r (.ReduceZombieCall rem slot exposed, stc)).1 →
        (Sum.inr rve, ste) ∈ (KHeap_A.preemption_point std).1 →
        RecDelPGraph (.FinaliseSlotCall slot exposed, ste) (r (.FinaliseSlotCall slot exposed, ste))) →
      RecDelPGraph (.FinaliseSlotCall slot exposed, s) (rec_del_step_p r (.FinaliseSlotCall slot exposed) s)
  | reduceZombieFalse {r ptr bits n slot s} :
      CapSwapForDeleteSafe (Structures_A.first_cslot_of (.Zombie ptr bits (n + 1))) slot s →
      RecDelPGraph (.ReduceZombieCall (.Zombie ptr bits (n + 1)) slot false, s)
        (rec_del_step_p r (.ReduceZombieCall (.Zombie ptr bits (n + 1)) slot false) s)
  | reduceZombieTrue {r ptr bits n slot s} :
      RecDelPGraph (.CTEDeleteCall (ptr, Machine_A.nat_to_cref (Structures_A.zombie_cte_bits bits) n) false, s)
        (r (.CTEDeleteCall (ptr, Machine_A.nat_to_cref (Structures_A.zombie_cte_bits bits) n) false, s)) →
      (∀ res t, (Sum.inr res, t) ∈ (r (.CTEDeleteCall
        (ptr, Machine_A.nat_to_cref (Structures_A.zombie_cte_bits bits) n) false, s)).1 →
        ∀ u, (Sum.inr (.Zombie ptr bits (n + 1)), u) ∈
          (Exceptions_A.without_preemption (get_cap_p slot) t).1 →
          SetCapSafe (.Zombie ptr bits n) slot u) →
      RecDelPGraph (.ReduceZombieCall (.Zombie ptr bits (n + 1)) slot true, s)
        (rec_del_step_p r (.ReduceZombieCall (.Zombie ptr bits (n + 1)) slot true) s)
  | reduceZombieFail {cap slot exposed s} :
      (∀ ptr bits n, cap ≠ .Zombie ptr bits (n + 1)) →
      RecDelPGraph (.ReduceZombieCall cap slot exposed, s) (holFail s)

def rec_del_p (c : CSpace_A.rec_del_call) (s : Structures_A.state ZH) :
    Set (Sum Unit (Bool × Structures_A.cap) × Structures_A.state ZH) × Bool :=
  holTheDefault holUndefined (fun y => decide (RecDelPGraph (c, s) y))

def cap_delete_p (slot : CslotPtr) : HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  holBindE (rec_del_p (.CTEDeleteCall slot true)) (holKBind (holReturnOk ()))

def finalise_slot_p (p : CslotPtr) (e : Bool) :
    HolNonDet (Structures_A.state ZH) (Sum Unit (Bool × Structures_A.cap)) :=
  rec_del_p (.FinaliseSlotCall p e)

/-- Helper: `first_cslot_of` equivalence. -/
theorem firstCslotOf_eq (c : Structures_A.cap)
    (hz : ∃ p b n, c = .Zombie p b n) :
    Fl4Spec.firstCslotOf (embCap c) = Structures_A.first_cslot_of c := by
  rcases hz with ⟨p, b, n, rfl⟩
  simp [Fl4Spec.firstCslotOf, Structures_A.first_cslot_of, embCap,
    holListReplicate, zombieCteBits_eq]

/-- Main graph-to-`NonDet.lfp` induction theorem for `RecDelPGraph`:
every `(call, sH, y)` in `RecDelPGraph` is bisimilar to `Fl4Spec.recDel (embRecDelCall call) sL`. -/
theorem recDelPGraph_mrelStep (hop : OpaqueRel RestRel) (hc : ConfigRel)
    {x : CSpace_A.rec_del_call × Structures_A.state ZH}
    {y : Set (Sum Unit (Bool × Structures_A.cap) × Structures_A.state ZH) × Bool}
    (hg : RecDelPGraph x y) :
    ∀ sL, SR x.2 sL →
      MRelStep SR (SumExceptRel Eq (RecDelRetRel x.1)) y
        (Fl4Spec.recDel (embRecDelCall x.1) sL) := by
  induction hg with
  | @cteDelete r slot exposed s hsub ih =>
    intro sL hs
    rw [recDel_unfold]
    unfold rec_del_step_p Fl4Spec.recDelF embRecDelCall
    refine mrelStep_bindE_mem (ih sL hs) fun pH pL hp s1H s1L hs1 _ => ?_
    rcases pH with ⟨sucH, ciH⟩
    simp only [RecDelRetRel] at hp
    subst hp
    refine mrelStep_bindE_mem
      (withoutPreemption_equiv (mrel_when (by simp [holDisj_eq_true]) fun _ =>
        patched_emptySlot_equiv slot ciH) s1H s1L hs1)
      fun _ _ _ s2H s2L hs2 _ => ?_
    exact mrele_returnOk (Ra := RecDelRetRel (.CTEDeleteCall slot exposed)) trivial s2H s2L hs2
  | @finaliseSlot r slot exposed s hfinalise hneSlot hred hfin ihred ihfin =>
    intro sL hs
    rw [recDel_unfold]
    unfold rec_del_step_p Fl4Spec.recDelF embRecDelCall
    refine mrelStep_bindE_mem (withoutPreemption_equiv (patched_getCap_equiv slot) s sL hs)
      fun capH capL hcap s1H s1L hs1 hm1 => ?_
    subst hcap
    by_cases hnull : capH = .NullCap
    · subst hnull
      simp only [holEq, ↓reduceIte, embCap]
      exact mrele_returnOk (Ra := RecDelRetRel (.FinaliseSlotCall slot exposed)) rfl s1H s1L hs1
    · have hneH : holEq capH .NullCap = false := by
        cases h : holEq capH .NullCap
        · rfl
        · rw [holEq_eq_true] at h; exact absurd h hnull
      have hneL : embCap capH ≠ .nullCap := by cases capH <;> simp [embCap] at hnull ⊢
      simp only [hneH, holIf_false, hneL, ↓reduceIte]
      refine mrelStep_bindE_mem (withoutPreemption_equiv (isFinalCap_equiv capH) s1H s1L hs1)
        fun finH finL hfin s2H s2L hs2 hm2 => ?_
      subst hfin
      obtain ⟨hb, hf⟩ := hfinalise capH s1H finH s2H hm1 hnull hm2
      refine mrelStep_bindE_mem (withoutPreemption_step_equiv
        (patched_finaliseCap_equiv hop capH finH hs2 (hs2.baseCarriers_iff.mpr hb) hf))
        fun pH pL hp s3H s3L hs3 hm3 => ?_
      rcases pH with ⟨remH, infoH⟩
      rcases pL with ⟨remL, infoL⟩
      rcases hp with ⟨hrem_eq, hinfo_eq⟩
      subst hrem_eq; subst hinfo_eq
      have hremNZ : remH = .NullCap ∨ ∃ p b n, remH = .Zombie p b n := by
        unfold Exceptions_A.without_preemption holLiftE holLiftM at hm3
        simp only [holBind, holReturn, Set.mem_singleton_iff] at hm3
        rcases hm3 with ⟨⟨⟨r', i'⟩, s'⟩, hf, hm_eq⟩
        cases hm_eq
        exact finaliseCap_p_rem_null_or_zombie capH finH hf
      have hremIff := capRemoveable_iff_nullOrZombie remH slot hremNZ
      by_cases hrem : CSpace_A.cap_removeable remH slot = true
      · simp only [hrem, holIf_true, hremIff.mp hrem, ↓reduceIte]
        exact mrele_returnOk (Ra := RecDelRetRel (.FinaliseSlotCall slot exposed)) rfl s3H s3L hs3
      · have hremF : CSpace_A.cap_removeable remH slot = false := Bool.eq_false_iff.mpr hrem
        have hremLF : ¬Fl4Spec.capRemoveable (embCap remH) slot := mt hremIff.mpr hrem
        have hslot3 : NonExtCapSlot slot s3H := hneSlot capH s1H finH s2H remH infoH s3H hm1 hnull hm2 hm3 hremF
        simp only [hremF, holIf_false, hremLF, ↓reduceIte]
        have hcycIff : holConj (CSpace_A.cap_cyclic_zombie remH slot) (holNot exposed) = true ↔
            Fl4Spec.capCyclicZombie (embCap remH) slot ∧ ¬exposed = true := by
          simp [holConj_eq_true, holNot_eq_true, capCyclicZombie_iff]
        by_cases hcyc : holConj (CSpace_A.cap_cyclic_zombie remH slot) (holNot exposed) = true
        · rw [hcyc, holIf_true, ite_eq_left (hcycIff.mp hcyc)]
          refine mrelStep_bindE_mem (withoutPreemption_step_equiv (patched_setCap_equiv_at remH slot hs3 (Or.inl hslot3)))
            fun _ _ _ s4H s4L hs4 _ => ?_
          exact mrele_returnOk (Ra := RecDelRetRel (.FinaliseSlotCall slot exposed)) rfl s4H s4L hs4
        · have hcycF : holConj (CSpace_A.cap_cyclic_zombie remH slot) (holNot exposed) = false :=
            Bool.eq_false_iff.mpr hcyc
          have hcycLF : ¬(Fl4Spec.capCyclicZombie (embCap remH) slot ∧ ¬exposed = true) :=
            mt hcycIff.mpr hcyc
          have hcycNeg : ¬(CSpace_A.cap_cyclic_zombie remH slot = true ∧ exposed = false) := by
            rintro ⟨hc1, hc2⟩
            apply hcyc
            simp [holConj_eq_true, holNot_eq_true, hc1, hc2]
          rw [hcycF, holIf_false, ite_eq_right hcycLF]
          refine mrelStep_bindE_mem (withoutPreemption_step_equiv (patched_setCap_equiv_at remH slot hs3 (Or.inl hslot3)))
            fun uH uL _ s4H s4L hs4 hm4 => ?_
          refine mrelStep_bindE_mem
            (ihred capH s1H finH s2H remH infoH s3H uH s4H hm1 hnull hm2 hm3 hremF hcycNeg hm4 s4L hs4)
            fun rvdH rvdL _ s5H s5L hs5 hm5 => ?_
          refine mrelStep_bindE_mem (preemptionPoint_equiv hc hop s5H s5L hs5)
            fun rveH rveL _ s6H s6L hs6 hm6 => ?_
          exact ihfin capH s1H finH s2H remH infoH s3H uH s4H rvdH s5H rveH s6H
            hm1 hnull hm2 hm3 hremF hcycNeg hm4 hm5 hm6 s6L hs6
  | @reduceZombieFalse r ptr bits n slot s hslot =>
    intro sL hs
    rw [recDel_unfold]
    unfold rec_del_step_p Fl4Spec.recDelF embRecDelCall
    simp only [embCap]
    refine mrelStep_bindE_mem (mrele_returnOk (Ra := Eq)
      (firstCslotOf_eq (.Zombie ptr bits (n + 1)) ⟨ptr, bits, n + 1, rfl⟩).symm s sL hs)
      fun cnH cnL hcn s1H s1L hs1 hm1 => ?_
    subst hcn
    simp only [holReturnOk, holReturn, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hm1
    obtain ⟨hcn_eq, hs1eq⟩ := hm1
    rw [hs1eq] at hs1 ⊢
    refine mrelStep_bindE_mem (mrele_assertE (by simp [holNot_eq_true, holEq_eq_true]) s s1L hs1)
      fun _ _ _ s2H s2L hs2 hm2 => ?_
    have hs2eq : s2H = s := by
      unfold holAssertE holLiftE holLiftM at hm2
      simp [holBind, holAssert, holReturn] at hm2
      exact hm2.2
    rw [hs2eq] at hs2 ⊢
    refine mrelStep_bindE_mem (withoutPreemption_step_equiv
        (patched_capSwapForDelete_equiv cnH slot hs2 (hcn_eq ▸ hslot)))
      fun _ _ _ s3H s3L hs3 _ => ?_
    exact mrele_returnOk (Ra := RecDelRetRel (.ReduceZombieCall (.Zombie ptr bits (n + 1)) slot false))
      trivial s3H s3L hs3
  | @reduceZombieTrue r ptr bits n slot s hsub hwrite ih =>
    intro sL hs
    rw [recDel_unfold]
    unfold rec_del_step_p Fl4Spec.recDelF embRecDelCall
    simp only [embCap]
    refine mrelStep_bindE_mem (mrele_returnOk (Ra := Eq) (by
      rw [zombieCteBits_eq, natToCref_eq]) s sL hs)
      fun esH esL hes s1H s1L hs1 hm1 => ?_
    subst hes
    simp only [holReturnOk, holReturn, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hm1
    obtain ⟨hes_eq, hs1_eq⟩ := hm1
    subst hes_eq
    rw [hs1_eq] at hs1 ⊢
    refine mrelStep_bindE_mem (ih s1L hs1) fun res _ _ s2H s2L hs2 hres => ?_
    refine mrelStep_bindE_mem (withoutPreemption_equiv (patched_getCap_equiv slot) s2H s2L hs2)
      fun ncH ncL hnc s3H s3L hs3 hm3 => ?_
    subst hnc
    by_cases hzeq : ncH = .Zombie ptr bits (n + 1)
    · subst hzeq
      have hslot3 := hwrite res s2H hres s3H hm3
      simp only [holEq, ↓reduceIte, embCap]
      refine mrelStep_bindE_mem
        (withoutPreemption_step_equiv (patched_setCap_equiv_at (.Zombie ptr bits n) slot hs3 hslot3))
        (fun _ _ _ s4H s4L hs4 _ =>
          mrele_returnOk (Ra := RecDelRetRel (.ReduceZombieCall (.Zombie ptr bits (n + 1)) slot true))
            trivial s4H s4L hs4)
    · have hzeqH : holEq ncH (.Zombie ptr bits (n + 1)) = false := by
        cases h : holEq ncH (.Zombie ptr bits (n + 1))
        · rfl
        · rw [holEq_eq_true] at h; exact absurd h hzeq
      have hzeqL : embCap ncH ≠ .zombie ptr bits (n + 1) := by
        intro h; apply hzeq; exact embCap_injective h
      simp only [hzeqH, holIf_false, hzeqL, ↓reduceIte]
      refine mrelStep_bindE_mem (mrele_assertE (by
        simp only [holDisj_eq_true, holConj_eq_true, holEq_eq_true, holNot_eq_true, ne_eq, isZombie_eq]
        refine or_congr (by cases ncH <;> simp [embCap]) (and_congr_right fun hz => ?_)
        cases ncH with
        | Zombie p' b' n' =>
          have h1 := firstCslotOf_eq (.Zombie p' b' n') ⟨p', b', n', rfl⟩
          have h2 := firstCslotOf_eq (.Zombie ptr bits (n + 1)) ⟨ptr, bits, n + 1, rfl⟩
          simp only [embCap] at h1 h2 ⊢
          rw [h1, h2]
        | _ => simp [Structures_A.is_zombie, Structures_A.case_cap] at hz) s3H s3L hs3)
        (fun _ _ _ s4H s4L hs4 _ =>
          mrele_returnOk (Ra := RecDelRetRel (.ReduceZombieCall (.Zombie ptr bits (n + 1)) slot true))
            trivial s4H s4L hs4)
  | @reduceZombieFail cap slot exposed s hnot =>
    intro sL hs
    rw [recDel_unfold]
    unfold Fl4Spec.recDelF embRecDelCall
    cases cap with
    | Zombie ptr bits n =>
      cases n with
      | zero => exact mrele_fail_liftE s sL hs
      | succ k => exact absurd rfl (hnot ptr bits k)
    | _ => exact mrele_fail_liftE s sL hs

/-- Domain predicate for `rec_del_p`: Isabelle's termination domain (`∃! y, RecDelPGraph (c, s) y`). -/
def RecDelDom (c : CSpace_A.rec_del_call) (sH : Structures_A.state ZH) : Prop :=
  ∃! y, RecDelPGraph (c, sH) y

theorem patched_recDel_equiv_on_dom (hop : OpaqueRel RestRel) (hc : ConfigRel)
    {c : CSpace_A.rec_del_call} {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (hdom : RecDelDom c sH) :
    MRelStep SR (SumExceptRel Eq (RecDelRetRel c))
      (rec_del_p c sH) (Fl4Spec.recDel (embRecDelCall c) sL) := by
  unfold rec_del_p
  refine holTheDefault_of_existsUnique
    (Q := fun y => MRelStep SR (SumExceptRel Eq (RecDelRetRel c)) y (Fl4Spec.recDel (embRecDelCall c) sL))
    ?_ (fun y hy => recDelPGraph_mrelStep hop hc (x := (c, sH)) (of_decide_eq_true hy) sL hs)
  rcases hdom with ⟨y0, hy0, huniq⟩
  exact ⟨y0, decide_eq_true hy0, fun y hy => huniq y (of_decide_eq_true hy)⟩

theorem patched_capDelete_equiv_on_dom (hop : OpaqueRel RestRel) (hc : ConfigRel)
    {slot : CslotPtr} {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (hdom : RecDelDom (.CTEDeleteCall slot true) sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (cap_delete_p slot sH) (Fl4Spec.capDelete slot sL) := by
  unfold cap_delete_p Fl4Spec.capDelete
  refine mrelStep_bindE_mem (patched_recDel_equiv_on_dom hop hc hs hdom)
    fun _ _ _ s1H s1L hs1 _ => mrele_returnOk rfl s1H s1L hs1

theorem patched_finaliseSlot_equiv_on_dom (hop : OpaqueRel RestRel) (hc : ConfigRel)
    {slot : CslotPtr} {exposed : Bool} {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (hdom : RecDelDom (.FinaliseSlotCall slot exposed) sH) :
    MRelStep SR (SumExceptRel Eq (ProdRel Eq (FunRel embCap)))
      (finalise_slot_p slot exposed sH) (Fl4Spec.finaliseSlot slot exposed sL) := by
  have h := patched_recDel_equiv_on_dom hop hc hs hdom
  refine ⟨h.1, ?_, ?_⟩
  · intro rH sH' hm
    obtain ⟨rL, sL', hmL, hr, hs'⟩ := h.2.1 rH sH' hm
    refine ⟨rL, sL', hmL, ?_, hs'⟩
    cases rH <;> cases rL <;> simp_all [SumExceptRel, RecDelRetRel, ProdRel]
  · intro rL sL' hm
    obtain ⟨rH, sH', hmH, hr, hs'⟩ := h.2.2 rL sL' hm
    refine ⟨rH, sH', hmH, ?_, hs'⟩
    cases rH <;> cases rL <;> simp_all [SumExceptRel, RecDelRetRel, ProdRel]


def cap_revoke_step_p
    (r : CslotPtr × Structures_A.state ZH →
      Set (Sum Unit Unit × Structures_A.state ZH) × Bool)
    (slot : CslotPtr) : HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  holBindE (Exceptions_A.without_preemption (get_cap_p slot)) fun cap =>
    holBindE (Exceptions_A.without_preemption (holGets fun s => s.cdt)) fun cdt =>
      holBindE (holReturnOk (CSpaceAcc_A.descendants_of slot cdt)) fun desc =>
        holWhenE (holConj (holNot (holEq cap .NullCap)) (holNot (holEq desc ∅)))
          (holBindE (Exceptions_A.without_preemption (Deterministic_A.select_ext (Deterministic_A.next_revoke_cap slot) desc)) fun child =>
            holBindE (Exceptions_A.without_preemption (get_cap_p child)) fun cap1 =>
              holBindE (holAssertE (holNot (holEq cap1 .NullCap)))
                (holKBind (holBindE (cap_delete_p child)
                  (holKBind (holBindE KHeap_A.preemption_point
                    (holKBind (fun s => r (slot, s))))))))

/-- [P] Deterministic revocation selection has a next child when the selector is enabled. -/
def NextRevokeSafe (slot : CslotPtr) (sH : Structures_A.state ZH) : Prop :=
  Deterministic_A.state_ext_class.select_switch sH.more.exst = true →
    Deterministic_A.next_child slot
      (Deterministic_A.cdt_list (Deterministic_A.state_ext_class.unwrap_ext sH)) ≠ none

private theorem selectExt_nextRevokeCap_equiv (slot : CslotPtr) (d : Set CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : NextRevokeSafe slot sH) :
    MRelStep SR Eq
      (Deterministic_A.select_ext (Deterministic_A.next_revoke_cap slot) d sH)
      (Fl4Spec.selectExt (Fl4Spec.nextRevokeCap slot) d sL) := by
  unfold Deterministic_A.select_ext Fl4Spec.selectExt
  refine mrelStep_bind_mem (mrel_get (Rs := SR) sH sL hs) fun s1H s1L hs1 s2H s2L hs2 hm1 => ?_
  have hs1eq : s1H = sH ∧ s2H = sH := by
    simp only [holGet, Set.mem_singleton_iff, Prod.mk.injEq] at hm1; exact hm1
  obtain ⟨hs1_eq, hs2_eq⟩ := hs1eq
  rw [hs1_eq] at hs1 ⊢
  rw [hs2_eq] at hs2 ⊢
  have hsw := ser.selectSwitch_eq sH.more.exst s1L.exst hs1.exst_rel
  change MRelStep SR Eq
    (holBind (holIf (Deterministic_A.state_ext_class.select_switch sH.more.exst) _ _) _ sH) _
  by_cases htrue : StateExt.selectSwitch s1L.exst = true
  · have hH : Deterministic_A.state_ext_class.select_switch sH.more.exst = true := by rw [hsw, htrue]
    rw [hH]
    simp only [htrue, holIf_true, ↓reduceIte]
    have hnr : Deterministic_A.next_revoke_cap slot (Deterministic_A.state_ext_class.unwrap_ext sH) =
        Fl4Spec.nextRevokeCap slot (StateExt.unwrapExt s1L) :=
      (nextRevokeCap_eq_on_some slot (ser.unwrapExt_rel sH s1L hs1 htrue) (hsafe hH)).symm
    refine mrelStep_bind_mem (mrel_return (Ra := Eq) hnr sH s2L hs2) fun xH xL hx s3H s3L hs3 _ => ?_
    subst hx
    exact (mrel_kbind (mrel_assert (by simp [holMember_eq_true])) (mrel_return rfl)) s3H s3L hs3
  · have hH : Deterministic_A.state_ext_class.select_switch sH.more.exst = false := by
      rw [hsw]; cases hb : StateExt.selectSwitch s1L.exst <;> simp_all
    rw [hH]
    simp only [htrue, holIf_false, Bool.false_eq_true, ↓reduceIte]
    have hS : SetRel Eq d d := ⟨fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨x, hx, rfl⟩⟩
    refine mrelStep_bind_mem (mrel_select hS sH s2L hs2) fun xH xL hx s3H s3L hs3 _ => ?_
    subst hx
    exact (mrel_kbind (mrel_assert (by simp [holMember_eq_true])) (mrel_return rfl)) s3H s3L hs3

inductive CapRevokePGraph :
    (CslotPtr × Structures_A.state ZH) →
    (Set (Sum Unit Unit × Structures_A.state ZH) × Bool) → Prop
  | step {r slot s} :
      (∀ cap st cdt sta desc stb,
        (Sum.inr cap, st) ∈ (Exceptions_A.without_preemption (get_cap_p slot) s).1 →
        (Sum.inr cdt, sta) ∈ (Exceptions_A.without_preemption (holGets fun s => s.cdt) st).1 →
        (Sum.inr desc, stb) ∈ (holReturnOk (ε := Unit) (CSpaceAcc_A.descendants_of slot cdt) sta).1 →
        cap ≠ .NullCap → desc ≠ ∅ →
        NextRevokeSafe slot stb) →
      (∀ cap st cdt sta desc stb child stc cap1 std u ste,
        (Sum.inr cap, st) ∈ (Exceptions_A.without_preemption (get_cap_p slot) s).1 →
        (Sum.inr cdt, sta) ∈ (Exceptions_A.without_preemption (holGets fun s => s.cdt) st).1 →
        (Sum.inr desc, stb) ∈ (holReturnOk (ε := Unit) (CSpaceAcc_A.descendants_of slot cdt) sta).1 →
        cap ≠ .NullCap → desc ≠ ∅ →
        (Sum.inr child, stc) ∈ (Exceptions_A.without_preemption (Deterministic_A.select_ext (Deterministic_A.next_revoke_cap slot) desc) stb).1 →
        (Sum.inr cap1, std) ∈ (Exceptions_A.without_preemption (get_cap_p child) stc).1 →
        (Sum.inr u, ste) ∈ (holAssertE (ε := Unit) (holNot (holEq cap1 .NullCap)) std).1 →
        RecDelDom (.CTEDeleteCall child true) ste) →
      (∀ cap st cdt sta desc stb child stc cap1 std u ste v stf w stg,
        (Sum.inr cap, st) ∈ (Exceptions_A.without_preemption (get_cap_p slot) s).1 →
        (Sum.inr cdt, sta) ∈ (Exceptions_A.without_preemption (holGets fun s => s.cdt) st).1 →
        (Sum.inr desc, stb) ∈ (holReturnOk (ε := Unit) (CSpaceAcc_A.descendants_of slot cdt) sta).1 →
        cap ≠ .NullCap → desc ≠ ∅ →
        (Sum.inr child, stc) ∈ (Exceptions_A.without_preemption (Deterministic_A.select_ext (Deterministic_A.next_revoke_cap slot) desc) stb).1 →
        (Sum.inr cap1, std) ∈ (Exceptions_A.without_preemption (get_cap_p child) stc).1 →
        (Sum.inr u, ste) ∈ (holAssertE (ε := Unit) (holNot (holEq cap1 .NullCap)) std).1 →
        (Sum.inr v, stf) ∈ (cap_delete_p child ste).1 →
        (Sum.inr w, stg) ∈ (KHeap_A.preemption_point stf).1 →
        CapRevokePGraph (slot, stg) (r (slot, stg))) →
      CapRevokePGraph (slot, s) (cap_revoke_step_p r slot s)

def cap_revoke_p (slot : CslotPtr) (s : Structures_A.state ZH) :
    Set (Sum Unit Unit × Structures_A.state ZH) × Bool :=
  holTheDefault holUndefined (fun y => decide (CapRevokePGraph (slot, s) y))

def CapRevokeDom (slot : CslotPtr) (sH : Structures_A.state ZH) : Prop :=
  ∃! y, CapRevokePGraph (slot, sH) y

theorem capRevokePGraph_mrelStep (hop : OpaqueRel RestRel) (hc : ConfigRel)
    {x : CslotPtr × Structures_A.state ZH}
    {y : Set (Sum Unit Unit × Structures_A.state ZH) × Bool}
    (hg : CapRevokePGraph x y) :
    ∀ sL, SR x.2 sL →
      MRelStep SR (SumExceptRel Eq Eq) y (Fl4Spec.capRevoke x.1 sL) := by
  induction hg with
  | @step r slot s hnr hdel hrev ih =>
    intro sL hs
    rw [capRevoke_unfold]
    unfold cap_revoke_step_p Fl4Spec.capRevokeF
    refine mrelStep_bindE_mem (withoutPreemption_equiv (patched_getCap_equiv slot) s sL hs)
      fun capH capL hcap s1H s1L hs1 hm1 => ?_
    subst hcap
    refine mrelStep_bindE_mem (withoutPreemption_equiv (mrel_gets fun _ _ h => h.cdt_eq.symm) s1H s1L hs1)
      fun cdtH cdtL hcdt s2H s2L hs2 hm2 => ?_
    subst hcdt
    refine mrelStep_bindE_mem (mrele_returnOk (Ra := Eq) (descendantsOf_eq slot cdtH).symm s2H s2L hs2)
      fun dH dL hd s3H s3L hs3 hm3 => ?_
    subst hd
    have hcondIff : holConj (holNot (holEq capH .NullCap)) (holNot (holEq dH ∅)) = true ↔
        embCap capH ≠ .nullCap ∧ dH ≠ ∅ := by
      simp only [holConj_eq_true, holNot_eq_true, ne_eq, holEq_eq_true]
      exact and_congr_left fun _ => by cases capH <;> simp [embCap]
    unfold holWhenE NonDetE.whenE
    by_cases hcond : holConj (holNot (holEq capH .NullCap)) (holNot (holEq dH ∅)) = true
    · rw [ite_eq_left hcond, ite_eq_left (hcondIff.mp hcond)]
      have ⟨hcapNe, hdNe⟩ : capH ≠ .NullCap ∧ dH ≠ ∅ := by
        simpa [holConj_eq_true, holNot_eq_true, ne_eq, holEq_eq_true] using hcond
      have hnr3 := hnr capH s1H cdtH s2H dH s3H hm1 hm2 hm3 hcapNe hdNe
      refine mrelStep_bindE_mem (withoutPreemption_step_equiv (selectExt_nextRevokeCap_equiv slot dH hs3 hnr3))
        fun chH chL hch s4H s4L hs4 hm4 => ?_
      subst hch
      refine mrelStep_bindE_mem (withoutPreemption_equiv (patched_getCap_equiv chH) s4H s4L hs4)
        fun c1H c1L hc1 s5H s5L hs5 hm5 => ?_
      subst hc1
      refine mrelStep_bindE_mem (mrele_assertE (by cases c1H <;> simp [holNot_eq_true, holEq_eq_true, embCap]) s5H s5L hs5)
        fun uH uL _ s6H s6L hs6 hm6 => ?_
      have hdomDel := hdel capH s1H cdtH s2H dH s3H chH s4H c1H s5H uH s6H
        hm1 hm2 hm3 hcapNe hdNe hm4 hm5 hm6
      refine mrelStep_bindE_mem (patched_capDelete_equiv_on_dom hop hc hs6 hdomDel)
        fun vH vL _ s7H s7L hs7 hm7 => ?_
      refine mrelStep_bindE_mem (preemptionPoint_equiv hc hop s7H s7L hs7)
        fun wH wL _ s8H s8L hs8 hm8 => ?_
      exact ih capH s1H cdtH s2H dH s3H chH s4H c1H s5H uH s6H vH s7H wH s8H
        hm1 hm2 hm3 hcapNe hdNe hm4 hm5 hm6 hm7 hm8 s8L hs8
    · rw [ite_eq_right hcond, ite_eq_right (mt hcondIff.mpr hcond)]
      exact mrele_returnOk rfl s3H s3L hs3

theorem patched_capRevoke_equiv_on_dom (hop : OpaqueRel RestRel) (hc : ConfigRel)
    {slot : CslotPtr} {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (hdom : CapRevokeDom slot sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (cap_revoke_p slot sH) (Fl4Spec.capRevoke slot sL) := by
  unfold cap_revoke_p
  refine holTheDefault_of_existsUnique
    (Q := fun y => MRelStep SR (SumExceptRel Eq Eq) y (Fl4Spec.capRevoke slot sL))
    ?_ (fun y hy => capRevokePGraph_mrelStep hop hc (x := (slot, sH)) (of_decide_eq_true hy) sL hs)
  rcases hdom with ⟨y0, hy0, huniq⟩
  exact ⟨y0, decide_eq_true hy0, fun y hy => huniq y (of_decide_eq_true hy)⟩

/-! ### `invokeCnode` -/

/-- l4v: CSpace_A.invoke_cnode using the checked recursive deletion and slot operations. -/
def invoke_cnode_p : Invocations_A.cnode_invocation → HolNonDet (Structures_A.state ZH) (Sum Unit Unit)
  | .InsertCall cap src dest => Exceptions_A.without_preemption (cap_insert_p cap src dest)
  | .MoveCall cap src dest => Exceptions_A.without_preemption (cap_move_p cap src dest)
  | .RevokeCall dest => cap_revoke_p dest
  | .DeleteCall dest => cap_delete_p dest
  | .RotateCall c1 c2 s1 s2 s3 =>
    Exceptions_A.without_preemption (holIf (holEq s1 s3) (cap_swap_p c1 s1 c2 s2)
      (holBind (cap_move_p c2 s2 s3) (holKBind (cap_move_p c1 s1 s2))))
  | .CancelBadgedSendsCall (.EndpointCap ep b _) =>
    Exceptions_A.without_preemption (holWhen (holNot (holEq b 0#64)) (IpcCancel_A.cancel_badged_sends ep b))
  | .CancelBadgedSendsCall _ => holFail

/-- [P] The selected invocation admits its recursive domain and writes. -/
def InvokeCnodeSafe (i : Invocations_A.cnode_invocation) (sH : Structures_A.state ZH) : Prop :=
  match i with
  | .InsertCall cap src dest => CapInsertSafe cap src dest sH
  | .MoveCall cap _ dest => SetCapSafe cap dest sH
  | .RevokeCall dest => CapRevokeDom dest sH
  | .DeleteCall dest => RecDelDom (.CTEDeleteCall dest true) sH
  | .RotateCall c1 c2 s1 s2 s3 =>
    (s1 = s3 → SetCapSafe c2 s1 sH ∧
      ∀ t, ((), t) ∈ (set_cap_p c2 s1 sH).1 → SetCapSafe c1 s2 t) ∧
    (s1 ≠ s3 → SetCapSafe c2 s3 sH ∧
      ∀ t, ((), t) ∈ (cap_move_p c2 s2 s3 sH).1 → SetCapSafe c1 s2 t)
  | _ => True

theorem patched_invokeCnode_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (i : Invocations_A.cnode_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : InvokeCnodeSafe i sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (invoke_cnode_p i sH) (Fl4Spec.invokeCnode (embCnodeInv i) sL) := by
  cases i with
  | InsertCall cap src dest =>
    unfold invoke_cnode_p Fl4Spec.invokeCnode embCnodeInv
    exact withoutPreemption_step_equiv (patched_capInsert_equiv cap src dest hs hsafe)
  | MoveCall cap src dest =>
    exact withoutPreemption_step_equiv (patched_capMove_equiv cap src dest hs hsafe)
  | RevokeCall dest =>
    exact patched_capRevoke_equiv_on_dom hop hc hs hsafe
  | DeleteCall dest =>
    exact patched_capDelete_equiv_on_dom hop hc hs hsafe
  | RotateCall c1 c2 s1 s2 s3 =>
    unfold invoke_cnode_p Fl4Spec.invokeCnode embCnodeInv
    refine withoutPreemption_step_equiv ?_
    by_cases heq : s1 = s3
    · have ⟨hfirst, hsecond⟩ := hsafe.1 heq
      rw [holIf_eq, ite_eq_left ((holEq_eq_true _ _).mpr heq), ite_eq_left heq]
      exact patched_capSwap_equiv c1 s1 c2 s2 hs hfirst hsecond
    · have hf : holEq s1 s3 = false := by simp [holEq, heq]
      simp only [hf, holIf_false, heq, ↓reduceIte]
      obtain ⟨hfirst, hsecond⟩ := hsafe.2 heq
      refine mrelStep_bind_mem (patched_capMove_equiv c2 s2 s3 hs hfirst)
        fun a _ _ s1H s1L hs1 hm1 => ?_
      cases a
      exact patched_capMove_equiv c1 s1 s2 hs1 (hsecond s1H hm1)
  | CancelBadgedSendsCall cap =>
    cases cap with
    | EndpointCap ep b rs =>
      unfold invoke_cnode_p Fl4Spec.invokeCnode embCnodeInv embCap
      exact withoutPreemption_equiv
        (mrel_when (by simp [holNot_eq_true, holEq_eq_true]) fun _ => cancelBadgedSends_equiv hop ep b) sH sL hs
    | _ => exact mrele_fail_liftE sH sL hs


end CSpaceMonad

end

end L4vRefX64.Equiv.CSpace
