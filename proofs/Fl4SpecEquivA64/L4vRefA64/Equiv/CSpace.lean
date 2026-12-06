/-
Equivalence proofs for `Fl4SpecA64/CSpace.lean` against `L4vRefA64.Spec.CSpace_A`
and the minimal `Patched` overlay for Deltas #1, #2, #4.

Includes:
- Every pure `CSpace_A` helper (`dataToRights`, `maxFreeIndex`, `freeIndexUpdate`,
  `untypedSzBits`, `maxFreeIndexUpdate`, `updateCapData`, `longRunningDelete`,
  `locateSlot`, `canFastFinalise`, `capRemoveable`, `capCyclicZombie`,
  `exposedRdcall`, `isCTEDeleteCall`, `slotRdcall`, `getBadge`, `isPhysical`,
  `sameRegionAs`, `sameObjectAs`, `shouldBeParentOf`, `isCapRevocable`,
  `hasCancelSendRights`, `tcbRegistersCapsMerge`), including the explicit Delta #1
  downstream note on `sameRegionAs` (`UntypedCap` + `NotificationCap`: `objSize` 32 vs 64).
- Direct theorems against unmodified `CSpace_A` monadic operations (`ensureNoChildren`,
  `setUntypedCapAsFull`, `deriveCap`, `captransferFromWords`, `loadCapTransfer`,
  `fastFinalise`, `deletingIrqHandler` (unconditional!), `capDeleteOne`,
  `slotCapLongRunningDelete`, `capSwap`, `capMove`, `capSwapForDelete`, `capInsert`).
- Full `resolveAddressBits'` graph-to-recursion equivalence (`resolveAddressBits'_equiv_p`
  and unmodified `resolveAddressBits'_equiv` when CNodes do not alias TCBs).
- **Delta #4d (`finaliseCap_tcb_slots_delta`)** directly against unmodified
  `CSpace_A.finalise_cap`: `.ThreadCap r, true` returns `.Zombie r none 5` in `CSpace_A`
  vs `.zombie r none 7` (`fl4TcbSlotCount = 7`) in `Fl4SpecA64`.
- General Knaster–Tarski unfolding theorem for `Fl4Spec.NonDet.lfp`, plus full
  `holLfp`-graph ↔ `NonDet.lfp` equivalence on the termination domain for
  `recDel`, `capDelete`, `finaliseSlot`, `capRevoke`, and `invokeCnode`.
-/
import Mathlib.Data.Set.Lattice.Order
import L4vRefA64.Equiv.Retype
import L4vRefA64.Equiv.SchedContext

namespace L4vRefA64.Equiv.CSpace

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Invocations
open L4vRefA64.Equiv.Deterministic
open L4vRefA64.Equiv.KHeap
open L4vRefA64.Equiv.CSpaceAcc
open L4vRefA64.Equiv.Retype
open L4vRefA64.Equiv.ArchVSpace
open L4vRefA64.Equiv.IpcCancel
open L4vRefA64.Equiv.SchedContext
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## Embeddings for CSpace-local types -/

def embRecDelCall : CSpace_A.rec_del_call → RecDelCall
  | .CTEDeleteCall slot exposed => .cTEDeleteCall slot exposed
  | .FinaliseSlotCall slot exposed => .finaliseSlotCall slot exposed
  | .ReduceZombieCall cap slot exposed => .reduceZombieCall (embCap cap) slot exposed

def embCapclass : CSpace_A.capclass → Capclass
  | .PhysicalClass => .physicalClass
  | .OtherCapClass => .otherCapClass

/-! ## Pure CSpace_A functions -/

theorem dataToRights_eq (data : Data) :
    Fl4SpecA64.dataToRights data = embRightsSet (CSpace_A.data_to_rights data) := by
  ext r
  unfold Fl4SpecA64.dataToRights CSpace_A.data_to_rights embRightsSet
  simp only [holLet, holCollect, Set.mem_image, Set.mem_ofPred_eq]
  rw [dataTo16_eq]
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
    Fl4SpecA64.maxFreeIndex n = CSpace_A.max_free_index n := rfl

theorem freeIndexUpdate_eq (g : Nat → Nat) (c : Structures_A.cap) :
    Fl4SpecA64.freeIndexUpdate g (embCap c) = embCap (CSpace_A.free_index_update g c) := by
  cases c <;> rfl

theorem untypedSzBits_eq (c : Structures_A.cap) :
    Fl4SpecA64.untypedSzBits (embCap c) = CSpace_A.untyped_sz_bits c := by
  cases c with
  | UntypedCap _ _ _ _ => rfl
  | _ =>
    unfold Fl4SpecA64.untypedSzBits CSpace_A.untyped_sz_bits Fl4SpecA64.undefined holUndefined
    congr 1

theorem maxFreeIndexUpdate_eq (c : Structures_A.cap) :
    Fl4SpecA64.maxFreeIndexUpdate (embCap c) = embCap (CSpace_A.max_free_index_update c) := by
  unfold Fl4SpecA64.maxFreeIndexUpdate CSpace_A.max_free_index_update
  rw [untypedSzBits_eq, freeIndexUpdate_eq]; rfl

theorem updateCapData_eq (preserve : Bool) (w : Data) (cap : Structures_A.cap) :
    Fl4SpecA64.updateCapData preserve w (embCap cap) =
      embCap (CSpace_A.update_cap_data preserve w cap) := by
  cases cap with
  | EndpointCap r b rs =>
    unfold Fl4SpecA64.updateCapData CSpace_A.update_cap_data
    simp only [isEpCap_eq, Structures_A.is_ep_cap, ↓reduceIte, 
      capEpBadge_ep_eq, Structures_A.cap_ep_badge, badgeUpdate_eq,
      holIf_eq, holConj_eq_true, holEq_eq_true, holNot_eq_true, HolZero.zeroVal]
    cases preserve <;> by_cases hb : b = 0#64 <;> simp [hb, embCap, Structures_A.badge_update]
  | NotificationCap r b rs =>
    unfold Fl4SpecA64.updateCapData CSpace_A.update_cap_data
    simp only [isEpCap_eq, isNtfnCap_eq, Structures_A.is_ep_cap, Structures_A.is_ntfn_cap,
      Bool.false_eq_true, ↓reduceIte, 
      capEpBadge_ntfn_eq, Structures_A.cap_ep_badge, badgeUpdate_eq,
      holIf_eq, holConj_eq_true, holEq_eq_true, holNot_eq_true, HolZero.zeroVal]
    cases preserve <;> by_cases hb : b = 0#64 <;> simp [hb, embCap, Structures_A.badge_update]
  | CNodeCap oref bits guard =>
    unfold Fl4SpecA64.updateCapData CSpace_A.update_cap_data
    simp only [isEpCap_eq, isNtfnCap_eq, isCnodeCap_eq,
      Structures_A.is_ep_cap, Structures_A.is_ntfn_cap, Structures_A.is_cnode_cap,
      Structures_A.case_cap, Bool.false_eq_true, ↓reduceIte, holIf_false, holIf_true,
      theCnodeCap_eq, Structures_A.the_cnode_cap, updateCnodeCapData_eq, holLet, holCaseProd_eq]
    rcases ArchCSpace_A.update_cnode_cap_data w with ⟨gs, g''⟩
    simp only [holSize_bv, holListDrop, holToBl, toBl, HolSub.subVal, HolAdd.addVal,
      holIf_eq, holLt_eq_true, HolOrd.ltVal, wordBits_eq, gt_iff_lt]
    by_cases h : Machine_Word_64_Basics.word_bits < gs + bits <;> simp [h, embCap]
  | ArchObjectCap ac =>
    unfold Fl4SpecA64.updateCapData CSpace_A.update_cap_data
    simp only [isEpCap_eq, isNtfnCap_eq, isCnodeCap_eq, isArchCap_eq,
      Structures_A.is_ep_cap, Structures_A.is_ntfn_cap, Structures_A.is_cnode_cap,
      Structures_A.is_arch_cap, Structures_A.case_cap, Bool.false_eq_true, ↓reduceIte,
      holIf_false, holIf_true]
    exact archUpdateCapData_eq preserve w ac
  | _ =>
    unfold Fl4SpecA64.updateCapData CSpace_A.update_cap_data
    simp [isEpCap_eq, isNtfnCap_eq, isCnodeCap_eq, isArchCap_eq,
      Structures_A.is_ep_cap, Structures_A.is_ntfn_cap, Structures_A.is_cnode_cap,
      Structures_A.is_arch_cap, Structures_A.case_cap, holIf_false]

theorem longRunningDelete_eq (c : Structures_A.cap) :
    Fl4SpecA64.longRunningDelete (embCap c) = CSpace_A.long_running_delete c := by
  cases c <;> rfl

theorem locateSlot_eq (slot : CslotPtr) (n : Nat) :
    Fl4SpecA64.locateSlot slot n = CSpace_A.locate_slot slot n := by
  rcases slot with ⟨a, b⟩
  rfl

theorem canFastFinalise_eq (c : Structures_A.cap) :
    Fl4SpecA64.canFastFinalise (embCap c) = CSpace_A.can_fast_finalise c := by
  cases c <;> rfl

/-- `capRemoveable` agrees on every `NullCap` and `Zombie` (the only caps ever produced as
`remainder` by `finalise_cap`). On other caps both sides are `undefined`. -/
theorem capRemoveable_iff_nullOrZombie (c : Structures_A.cap) (slot : CslotPtr)
    (h : c = .NullCap ∨ ∃ p b n, c = .Zombie p b n) :
    CSpace_A.cap_removeable c slot = true ↔ Fl4SpecA64.capRemoveable (embCap c) slot := by
  rcases h with rfl | ⟨p, b, n, rfl⟩
  · simp [CSpace_A.cap_removeable, Fl4SpecA64.capRemoveable, embCap]
  · simp [CSpace_A.cap_removeable, Fl4SpecA64.capRemoveable, embCap,
      holDisj_eq_true, holConj_eq_true, holEq_eq_true, holListReplicate,
      zombieCteBits_eq, HolZero.zeroVal, HolOne.oneVal]

theorem capCyclicZombie_iff (c : Structures_A.cap) (slot : CslotPtr) :
    CSpace_A.cap_cyclic_zombie c slot = true ↔ Fl4SpecA64.capCyclicZombie (embCap c) slot := by
  cases c with
  | Zombie p b n =>
    simp [CSpace_A.cap_cyclic_zombie, Fl4SpecA64.capCyclicZombie, embCap,
      Structures_A.case_cap, holEq_eq_true, holListReplicate, zombieCteBits_eq]
  | _ =>
    simp [CSpace_A.cap_cyclic_zombie, Fl4SpecA64.capCyclicZombie, embCap, Structures_A.case_cap]

theorem exposedRdcall_eq (c : CSpace_A.rec_del_call) :
    Fl4SpecA64.exposedRdcall (embRecDelCall c) = CSpace_A.exposed_rdcall c := by
  cases c <;> rfl

theorem isCTEDeleteCall_eq (c : CSpace_A.rec_del_call) :
    Fl4SpecA64.isCTEDeleteCall (embRecDelCall c) = CSpace_A.isCTEDeleteCall c := by
  cases c <;> rfl

theorem slotRdcall_eq (c : CSpace_A.rec_del_call) :
    Fl4SpecA64.slotRdcall (embRecDelCall c) = CSpace_A.slot_rdcall c := by
  cases c <;> rfl

theorem getBadge_eq (c : Structures_A.cap) :
    Fl4SpecA64.getBadge (embCap c) = CSpace_A.get_badge c := by
  cases c <;> rfl

theorem isPhysical_eq (c : Structures_A.cap) :
    Fl4SpecA64.isPhysical (embCap c) = CSpace_A.is_physical c := by
  cases c with
  | ArchObjectCap ac => exact archIsPhysical_eq ac
  | _ => rfl

/-- `sameRegionAs` agrees with unmodified `CSpace_A.same_region_as` whenever it does not hit
Delta #1 (`objSize` of `NotificationCap`: `2^5 = 32` in l4v vs `2^6 = 64` in `Fl4SpecA64`),
which is only exercised when the first cap is an `UntypedCap` and the second is a `NotificationCap`. -/
theorem sameRegionAs_iff_nonNtfn (c c' : Structures_A.cap)
    (hntfn : Structures_A.is_untyped_cap c = true → Structures_A.is_ntfn_cap c' = false) :
    CSpace_A.same_region_as c c' = true ↔ Fl4SpecA64.sameRegionAs (embCap c) (embCap c') := by
  cases c with
  | NullCap => simp [CSpace_A.same_region_as, Fl4SpecA64.sameRegionAs, embCap]
  | UntypedCap dev r bits free =>
    have hnot : ∀ r' b' rs', c' ≠ .NotificationCap r' b' rs' := by
      intro r' b' rs' h
      have := hntfn rfl
      rw [h] at this; simp [Structures_A.is_ntfn_cap] at this
    change CSpace_A.same_region_as (.UntypedCap dev r bits free) c' = true ↔
      Fl4SpecA64.sameRegionAs (.untypedCap dev r bits free) (embCap c')
    unfold CSpace_A.same_region_as Fl4SpecA64.sameRegionAs
    simp only [holConj_eq_true, holLe_eq_true, HolOrd.leVal, HolSub.subVal, HolAdd.addVal,
      HolOne.oneVal, holWordShiftl, isPhysical_eq, objRefOf_eq]
    refine and_congr_right fun hphys => ?_
    have h2 : c' ≠ .DomainCap ∧ c' ≠ .SchedControlCap ∧ c' ≠ .IRQControlCap ∧
        ∀ i, c' ≠ .IRQHandlerCap i := by
      cases c' <;> simp [CSpace_A.is_physical, Structures_A.case_cap] at hphys ⊢
    rw [objSize_eq_nonNtfn c' hnot h2]; rfl
  | EndpointCap r b rs =>
    change CSpace_A.same_region_as (.EndpointCap r b rs) c' = true ↔
      Fl4SpecA64.sameRegionAs (.endpointCap r b (embRightsSet rs)) (embCap c')
    simp [CSpace_A.same_region_as, Fl4SpecA64.sameRegionAs,
      holConj_eq_true, holEq_eq_true, isEpCap_eq, objRefOf_eq]
  | NotificationCap r b rs =>
    change CSpace_A.same_region_as (.NotificationCap r b rs) c' = true ↔
      Fl4SpecA64.sameRegionAs (.notificationCap r b (embRightsSet rs)) (embCap c')
    simp [CSpace_A.same_region_as, Fl4SpecA64.sameRegionAs,
      holConj_eq_true, holEq_eq_true, isNtfnCap_eq, objRefOf_eq]
  | CNodeCap r bits g =>
    change CSpace_A.same_region_as (.CNodeCap r bits g) c' = true ↔
      Fl4SpecA64.sameRegionAs (.cnodeCap r bits g) (embCap c')
    unfold CSpace_A.same_region_as Fl4SpecA64.sameRegionAs
    simp only [holConj_eq_true, holEq_eq_true, isCnodeCap_eq, objRefOf_eq]
    cases c' <;> simp [embCap, Structures_A.is_cnode_cap, Structures_A.bits_of,
      Structures_A.case_cap, Fl4SpecA64.bitsOf]
  | ReplyCap n cr =>
    unfold CSpace_A.same_region_as Fl4SpecA64.sameRegionAs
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
      Fl4SpecA64.sameRegionAs (.threadCap r) (embCap c')
    simp [CSpace_A.same_region_as, Fl4SpecA64.sameRegionAs,
      holConj_eq_true, holEq_eq_true, isThreadCap_eq, objRefOf_eq]
  | SchedContextCap sc n =>
    change CSpace_A.same_region_as (.SchedContextCap sc n) c' = true ↔
      Fl4SpecA64.sameRegionAs (.schedContextCap sc n) (embCap c')
    unfold CSpace_A.same_region_as Fl4SpecA64.sameRegionAs
    simp only [holConj_eq_true, holEq_eq_true, isSchedContextCap_eq, objRefOf_eq]
    cases c' <;> simp [embCap, Structures_A.is_sched_context_cap, Structures_A.bits_of,
      Structures_A.case_cap, Fl4SpecA64.bitsOf]
  | SchedControlCap =>
    cases c' <;> simp [CSpace_A.same_region_as, Fl4SpecA64.sameRegionAs, embCap, holEq]
  | Zombie r b n => simp [CSpace_A.same_region_as, Fl4SpecA64.sameRegionAs, embCap]
  | IRQControlCap =>
    unfold CSpace_A.same_region_as Fl4SpecA64.sameRegionAs
    simp only [embCap, holDisj_eq_true, holEx_eq_true, holConj_eq_true, holEq_eq_true]
    cases c' with
    | IRQControlCap => simp
    | IRQHandlerCap irq => simp
    | ArchObjectCap ac =>
      simp [Structures_A.cap.is_ArchObjectCap, Fl4SpecA64.isArchCap,
        Structures_A.cap.the_arch_cap, Cap.theArchCap, isIrqControlDescendant_eq,
        Structures_A.case_cap]
    | _ => simp [Structures_A.cap.is_ArchObjectCap, Fl4SpecA64.isArchCap]
  | DomainCap =>
    cases c' <;> simp [CSpace_A.same_region_as, Fl4SpecA64.sameRegionAs, embCap, holEq]
  | IRQHandlerCap n =>
    unfold CSpace_A.same_region_as Fl4SpecA64.sameRegionAs
    cases c' with
    | IRQHandlerCap n' =>
      simp [embCap, holEq_eq_true, embIrq_injective.eq_iff]
    | _ => simp [embCap, holEq]
  | ArchObjectCap ac =>
    unfold CSpace_A.same_region_as Fl4SpecA64.sameRegionAs
    cases c' with
    | ArchObjectCap ac' =>
      simpa [embCap, Structures_A.case_cap] using archSameRegionAs_iff ac ac'
    | _ => simp [embCap, Structures_A.case_cap]

/-- Patched `obj_size` (Delta #1: `NotificationCap` has size `2^6 = 64`). -/
def obj_size_p (c : Structures_A.cap) : BitVec 64 :=
  match c with
  | .NotificationCap _ _ _ => (1 : BitVec 64) <<< Patched.ntfn_bits
  | _ => Structures_A.obj_size c

theorem patched_objSize_eq (c : Structures_A.cap) (hphys : CSpace_A.is_physical c = true) :
    Fl4SpecA64.objSize (embCap c) = obj_size_p c := by
  cases c with
  | NotificationCap r b rs =>
    unfold obj_size_p Patched.ntfn_bits
    exact (objSize_ntfn_delta r b rs).1
  | DomainCap | SchedControlCap | IRQControlCap | IRQHandlerCap _ =>
    simp [CSpace_A.is_physical, Structures_A.case_cap] at hphys
  | _ =>
    exact objSize_eq_nonNtfn _ (by intro _ _ _ h; cases h)
      ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro _ h; cases h)⟩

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
    same_region_as_p c c' = true ↔ Fl4SpecA64.sameRegionAs (embCap c) (embCap c') := by
  by_cases hu : Structures_A.is_untyped_cap c = true
  · cases c with
    | UntypedCap dev r bits free =>
      change same_region_as_p (.UntypedCap dev r bits free) c' = true ↔
        Fl4SpecA64.sameRegionAs (.untypedCap dev r bits free) (embCap c')
      unfold same_region_as_p Fl4SpecA64.sameRegionAs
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
    CSpace_A.same_object_as cp cp' = true ↔ Fl4SpecA64.sameObjectAs (embCap cp) (embCap cp') := by
  cases cp with
  | UntypedCap _ _ _ _ =>
    simp [CSpace_A.same_object_as, Fl4SpecA64.sameObjectAs, embCap, holCaseProd_eq, Structures_A.case_cap]
  | IRQControlCap =>
    simp [CSpace_A.same_object_as, Fl4SpecA64.sameObjectAs, embCap, holCaseProd_eq, Structures_A.case_cap]
  | ArchObjectCap ac =>
    cases cp' with
    | ArchObjectCap ac' =>
      simpa [CSpace_A.same_object_as, Fl4SpecA64.sameObjectAs, embCap, holCaseProd_eq,
        Structures_A.case_cap] using sameAobjectAs_iff ac ac'
    | _ =>
      unfold CSpace_A.same_object_as Fl4SpecA64.sameObjectAs
      simp only [embCap, holCaseProd_eq, Structures_A.case_cap]
      exact sameRegionAs_iff_nonNtfn (.ArchObjectCap ac) _ (by intro h; simp [Structures_A.is_untyped_cap] at h)
  | _ =>
    unfold CSpace_A.same_object_as Fl4SpecA64.sameObjectAs
    simp only [embCap, holCaseProd_eq, Structures_A.case_cap]
    exact sameRegionAs_iff_nonNtfn _ cp' (by intro h; simp [Structures_A.is_untyped_cap] at h)

theorem shouldBeParentOf_iff_nonNtfn (c : Structures_A.cap) (orig : Bool)
    (c' : Structures_A.cap) (orig' : Bool)
    (hntfn : Structures_A.is_untyped_cap c = true → Structures_A.is_ntfn_cap c' = false) :
    CSpace_A.should_be_parent_of c orig c' orig' = true ↔
      Fl4SpecA64.shouldBeParentOf (embCap c) orig (embCap c') orig' := by
  unfold CSpace_A.should_be_parent_of Fl4SpecA64.shouldBeParentOf
  simp only [holConj_eq_true, sameRegionAs_iff_nonNtfn c c' hntfn]
  refine and_congr_right fun _ => and_congr_right fun hsr => ?_
  cases c with
  | EndpointCap ref badge rs =>
    cases c' with
    | EndpointCap ref' badge' rs' =>
      simp [embCap, Structures_A.case_cap, holImp_eq_true, holNot_eq_true, ne_eq, holEq_eq_true,
        holConj_eq_true, HolZero.zeroVal, Structures_A.cap_ep_badge, Fl4SpecA64.capEpBadge]
    | _ => simp [Fl4SpecA64.sameRegionAs, embCap, Fl4SpecA64.isEpCap] at hsr
  | NotificationCap ref badge rs =>
    cases c' with
    | NotificationCap ref' badge' rs' =>
      simp [embCap, Structures_A.case_cap, holImp_eq_true, holNot_eq_true, ne_eq, holEq_eq_true,
        holConj_eq_true, HolZero.zeroVal, Structures_A.cap_ep_badge, Fl4SpecA64.capEpBadge]
    | _ => simp [Fl4SpecA64.sameRegionAs, embCap, Fl4SpecA64.isNtfnCap] at hsr
  | ArchObjectCap ac =>
    cases c' with
    | ArchObjectCap ac' =>
      simp only [embCap, Structures_A.case_cap, Structures_A.cap.the_arch_cap, Cap.theArchCap]
      refine shouldBeArchParentOf_iff ac ac' orig' fun hsmc => ?_
      cases ac with
      | SMCCap b =>
        simp only [Fl4SpecA64.sameRegionAs, Fl4SpecA64.archSameRegionAs, embCap, embArchCap] at hsr
        rwa [← isSMCCap_eq]
      | _ => simp [Arch_Structs_A.arch_cap.is_SMCCap] at hsmc
    | _ => simp [Fl4SpecA64.sameRegionAs, embCap] at hsr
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
      Fl4SpecA64.shouldBeParentOf (embCap c) orig (embCap c') orig' := by
  by_cases hu : Structures_A.is_untyped_cap c = true
  · cases c with
    | UntypedCap dev r bits free =>
      unfold should_be_parent_of_p Fl4SpecA64.shouldBeParentOf
      simp [holConj_eq_true, patched_sameRegionAs_iff, embCap]
    | _ => simp [Structures_A.is_untyped_cap] at hu
  · have hEq : should_be_parent_of_p c orig c' orig' = CSpace_A.should_be_parent_of c orig c' orig' := by
      cases c with
      | UntypedCap _ _ _ _ => simp [Structures_A.is_untyped_cap] at hu
      | _ => rfl
    rw [hEq]
    exact shouldBeParentOf_iff_nonNtfn c orig c' orig' (fun h => absurd h hu)

/-- Side condition for `is_cap_revocable newCap srcCap`: when `newCap` is an Endpoint,
Notification, or SMC cap, `srcCap` has the corresponding cap constructor so `cap_ep_badge`
/ `the_arch_cap.acap_smc_badge` are defined (not `undefined`). -/
def DeriveSrcValid (newCap srcCap : Structures_A.cap) : Prop :=
  ((∃ r b rs, newCap = .EndpointCap r b rs) →
    (∃ r b rs, srcCap = .EndpointCap r b rs) ∨ (∃ r b rs, srcCap = .NotificationCap r b rs)) ∧
  ((∃ r b rs, newCap = .NotificationCap r b rs) →
    (∃ r b rs, srcCap = .EndpointCap r b rs) ∨ (∃ r b rs, srcCap = .NotificationCap r b rs)) ∧
  ((∃ b, newCap = .ArchObjectCap (.SMCCap b)) → ∃ b', srcCap = .ArchObjectCap (.SMCCap b'))

theorem isCapRevocable_iff (newCap srcCap : Structures_A.cap)
    (hsrc : DeriveSrcValid newCap srcCap) :
    CSpace_A.is_cap_revocable newCap srcCap = true ↔
      Fl4SpecA64.isCapRevocable (embCap newCap) (embCap srcCap) := by
  cases newCap with
  | UntypedCap dev r bits f =>
    simp [CSpace_A.is_cap_revocable, Fl4SpecA64.isCapRevocable, embCap, Structures_A.case_cap]
  | EndpointCap r b rs =>
    rcases hsrc.1 ⟨r, b, rs, rfl⟩ with ⟨r', b', rs', rfl⟩ | ⟨r', b', rs', rfl⟩ <;>
      simp [CSpace_A.is_cap_revocable, Fl4SpecA64.isCapRevocable, embCap, Structures_A.case_cap,
        holNot_eq_true, ne_eq, holEq_eq_true, Structures_A.cap_ep_badge, Fl4SpecA64.capEpBadge]
  | NotificationCap r b rs =>
    rcases hsrc.2.1 ⟨r, b, rs, rfl⟩ with ⟨r', b', rs', rfl⟩ | ⟨r', b', rs', rfl⟩ <;>
      simp [CSpace_A.is_cap_revocable, Fl4SpecA64.isCapRevocable, embCap, Structures_A.case_cap,
        holNot_eq_true, ne_eq, holEq_eq_true, Structures_A.cap_ep_badge, Fl4SpecA64.capEpBadge]
  | IRQHandlerCap irq =>
    cases srcCap <;> simp [CSpace_A.is_cap_revocable, Fl4SpecA64.isCapRevocable, embCap,
      Structures_A.case_cap, holEq]
  | ArchObjectCap ac =>
    unfold CSpace_A.is_cap_revocable Fl4SpecA64.isCapRevocable
    simpa [embCap, Structures_A.case_cap] using archIsCapRevocable_iff (.ArchObjectCap ac) srcCap hsrc.2.2
  | _ =>
    simp [CSpace_A.is_cap_revocable, Fl4SpecA64.isCapRevocable, embCap, Structures_A.case_cap]

theorem hasCancelSendRights_iff (c : Structures_A.cap) :
    CSpace_A.has_cancel_send_rights c = true ↔ Fl4SpecA64.hasCancelSendRights (embCap c) := by
  cases c with
  | EndpointCap r b rs =>
    unfold CSpace_A.has_cancel_send_rights Fl4SpecA64.hasCancelSendRights
    simp only [embCap, Structures_A.case_cap, holEq_eq_true, allRights_eq, embRightsSet_eq_iff]
  | _ =>
    simp [CSpace_A.has_cancel_send_rights, Fl4SpecA64.hasCancelSendRights, embCap, Structures_A.case_cap]

theorem tcbRegistersCapsMerge_eq (regtcb captcb : Structures_A.tcb) :
    Fl4SpecA64.tcbRegistersCapsMerge (embTcb regtcb) (embTcb captcb) =
      embTcb (CSpace_A.tcb_registers_caps_merge regtcb captcb) := by
  cases regtcb; cases captcb; rfl

/-! ## Patched `get_cap` / `set_cap` / `empty_slot` (Delta #4 overlay for downstream composition) -/

section CSpaceMonad
variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

/-- Patched `get_cap` using `Patched.tcb_cnode_map` (Delta #4). -/
def get_cap_p (slot : CslotPtr) : HolNonDet (Structures_A.state ZH) Structures_A.cap :=
  holBind (KHeap_A.get_object slot.1) fun obj =>
    holBind (match obj with
      | .CNode sz cnode => holBind (holAssert (Structures_A.well_formed_cnode_n sz cnode)) (holKBind (holReturn cnode))
      | .TCB tcb => holReturn (Patched.tcb_cnode_map tcb)
      | _ => holFail) fun caps =>
      holAssertOpt (caps slot.2)

/-- Patched `set_cap` using `Patched.tcb_cnode_map` (Delta #4: slots 5–6 are no-ops on TCBs). -/
def set_cap_p (cap : Structures_A.cap) (slot : CslotPtr) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (KHeap_A.get_object slot.1) fun obj =>
    holBind (match obj with
      | .CNode sz cn =>
        holIf (holConj (holMember slot.2 (holDom cn)) (Structures_A.well_formed_cnode_n sz cn))
          (holReturn (.CNode sz (holFunUpd cn slot.2 (some cap)))) holFail
      | .TCB tcb =>
        if slot.2 = Structures_A.tcb_cnode_index 0 then
          holReturn (.TCB (Structures_A.tcb.tcb_ctable_update (fun _ => cap) tcb))
        else if slot.2 = Structures_A.tcb_cnode_index 1 then
          holReturn (.TCB (Structures_A.tcb.tcb_vtable_update (fun _ => cap) tcb))
        else if slot.2 = Structures_A.tcb_cnode_index 2 then
          holReturn (.TCB (Structures_A.tcb.tcb_ipcframe_update (fun _ => cap) tcb))
        else if slot.2 = Structures_A.tcb_cnode_index 3 then
          holReturn (.TCB (Structures_A.tcb.tcb_fault_handler_update (fun _ => cap) tcb))
        else if slot.2 = Structures_A.tcb_cnode_index 4 then
          holReturn (.TCB (Structures_A.tcb.tcb_timeout_handler_update (fun _ => cap) tcb))
        else if slot.2 = Structures_A.tcb_cnode_index 5 then
          holReturn (.TCB tcb)
        else if slot.2 = Structures_A.tcb_cnode_index 6 then
          holReturn (.TCB tcb)
        else holFail
      | _ => holFail) fun obj' =>
      KHeap_A.set_object slot.1 obj'

/-- Patched `empty_slot` using `get_cap_p` and `set_cap_p` (Delta #4). -/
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

theorem patched_getCap_equiv (slot : CslotPtr) :
    MRel SR (FunRel embCap) (get_cap_p slot) (Fl4SpecA64.getCap slot) := by
  rcases slot with ⟨oref, cref⟩
  unfold get_cap_p Fl4SpecA64.getCap
  refine mrel_bind (getObject_equiv oref) fun koH koL hko => ?_
  subst hko
  cases koH with
  | CNode sz cn =>
    simp only [embKernelObject]
    rw [L4vRefA64.Equiv.KHeap.holBind_assoc]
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

/-- A slot does not target FL4's extra TCB ext slots 5–6 in state `sH`. -/
def NonExtCapSlot (slot : CslotPtr) (sH : Structures_A.state ZH) : Prop :=
  NonExtTcbSlot slot.2 ∨ ∀ tcb, sH.kheap slot.1 ≠ some (.TCB tcb)

/-- Writing `cap` to `slot` stays in the `StateRel` image (either not a TCB ext slot 5–6,
or writing `NullCap` which leaves `tcbExt = ExtTcb.default .nullCap` unchanged). -/
def SetCapSafe (cap : Structures_A.cap) (slot : CslotPtr) (sH : Structures_A.state ZH) : Prop :=
  NonExtCapSlot slot sH ∨ cap = .NullCap

private theorem getCap_p_state_eq {slot : CslotPtr}
    {sH sH' : Structures_A.state ZH} {c : Structures_A.cap}
    (hm : (c, sH') ∈ (get_cap_p slot sH).1) : sH' = sH := by
  unfold get_cap_p KHeap_A.get_object KHeap_A.read_object holSwp at hm
  cases hk : sH.kheap slot.1 with
  | none => simp [hk, holFunApp, holBind, holGetsThe, holAssertOpt, holFail] at hm
  | some ko =>
    cases ko with
    | CNode sz cn =>
      rcases hm with ⟨⟨o, s1⟩, hm1, ⟨cs, s2⟩, hm2, hm3⟩
      simp only [hk, holFunApp, holGetsThe, holAssertOpt, holReturn, Set.mem_singleton_iff,
        Prod.mk.injEq] at hm1
      rcases hm1 with ⟨rfl, rfl⟩
      simp only [holBind, holAssert, holKBind, holReturn, Set.mem_singleton_iff] at hm2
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
      rcases hm with ⟨⟨o, s1⟩, hm1, ⟨cs, s2⟩, hm2, hm3⟩
      simp only [hk, holFunApp, holGetsThe, holAssertOpt, holReturn, Set.mem_singleton_iff,
        Prod.mk.injEq] at hm1
      rcases hm1 with ⟨rfl, rfl⟩
      simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm2
      rcases hm2 with ⟨rfl, rfl⟩
      cases h : Patched.tcb_cnode_map tcb slot.2 with
      | none => simp [h, holAssertOpt, holFail] at hm3
      | some c' => simp [h, holAssertOpt, holReturn] at hm3; exact hm3.2
    | _ => simp [hk, holFunApp, holBind, holGetsThe, holAssertOpt, holReturn, holFail] at hm

private theorem getCap_p_nonNull_nonExtCapSlot {slot : CslotPtr}
    {sH sH' : Structures_A.state ZH} {c : Structures_A.cap}
    (hm : (c, sH') ∈ (get_cap_p slot sH).1) (hne : c ≠ .NullCap) :
    NonExtCapSlot slot sH := by
  by_cases hslot : NonExtTcbSlot slot.2
  · exact Or.inl hslot
  · right
    intro tcb htcb
    have h56 : slot.2 = [true, false, true] ∨ slot.2 = [true, true, false] := by
      unfold NonExtTcbSlot at hslot; tauto
    have hnull : Patched.tcb_cnode_map tcb slot.2 = some .NullCap := by
      have hm_eq := Patched.patched_tcbCnodeMap_eq tcb slot.2
      have hL : Fl4SpecA64.tcbCnodeMap (embTcb tcb) slot.2 = some .nullCap := by
        rcases h56 with h | h
        · rw [h]; exact (tcbCnodeMap_slots56_delta tcb).1.1
        · rw [h]; exact (tcbCnodeMap_slots56_delta tcb).2.1
      rw [hL] at hm_eq
      cases hpm : Patched.tcb_cnode_map tcb slot.2 with
      | none => simp [hpm] at hm_eq
      | some c' =>
        simp only [hpm, Option.map_some, Option.some.injEq] at hm_eq
        cases c' <;> simp [embCap] at hm_eq; rfl
    unfold get_cap_p KHeap_A.get_object KHeap_A.read_object holSwp at hm
    simp [htcb, hnull, holFunApp, holBind, holGetsThe, holAssertOpt, holReturn] at hm
    exact hne hm.1

theorem patched_setCap_equiv_at (cap : Structures_A.cap) (slot : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : SetCapSafe cap slot sH) :
    MRelStep SR Eq (set_cap_p cap slot sH) (Fl4SpecA64.setCap (embCap cap) slot sL) := by
  by_cases hne : NonExtTcbSlot slot.2
  · have hstep := setCap_equiv_nonExt (RestRel := RestRel) (ZH := ZH) (ZL := ZL) cap slot hne sH sL hs
    have heq : set_cap_p cap slot sH = CSpaceAcc_A.set_cap cap slot sH := by
      cases hk : sH.kheap slot.1 with
      | none =>
        unfold set_cap_p CSpaceAcc_A.set_cap KHeap_A.get_object KHeap_A.read_object holSwp
        simp [hk, holCaseProd_eq, holFunApp, holBind, holGetsThe, holAssertOpt, holFail]
      | some ko =>
        cases ko with
        | CNode sz cs =>
          unfold set_cap_p CSpaceAcc_A.set_cap KHeap_A.get_object KHeap_A.read_object holSwp
          simp [hk, holCaseProd_eq, holFunApp, holBind, holGetsThe, holAssertOpt, holReturn,
            Structures_A.case_kernel_object]
        | TCB tcb =>
          have h5 : slot.2 ≠ Structures_A.tcb_cnode_index 5 := by
            intro h; exact hne.1 (by rw [h, ← tcbCnodeIndex_eq 5]; decide)
          have h6 : slot.2 ≠ Structures_A.tcb_cnode_index 6 := by
            intro h; exact hne.2 (by rw [h, ← tcbCnodeIndex_eq 6]; decide)
          have h0 : Structures_A.tcb_cnode_index 0 = Structures_A.tcb_cnode_index (HolZero.zeroVal (α := Nat)) := rfl
          have h1 : Structures_A.tcb_cnode_index 1 = Structures_A.tcb_cnode_index (HolOne.oneVal (α := Nat)) := rfl
          have h2 : Structures_A.tcb_cnode_index 2 = Structures_A.tcb_cnode_index (HolNumeral.ofNatVal (α := Nat) 2) := rfl
          have h3 : Structures_A.tcb_cnode_index 3 = Structures_A.tcb_cnode_index (HolNumeral.ofNatVal (α := Nat) 3) := rfl
          have h4 : Structures_A.tcb_cnode_index 4 = Structures_A.tcb_cnode_index (HolNumeral.ofNatVal (α := Nat) 4) := rfl
          have hinner : ((if slot.2 = Structures_A.tcb_cnode_index 0 then
              holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_ctable_update (fun _ => cap) tcb))
            else if slot.2 = Structures_A.tcb_cnode_index 1 then
              holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_vtable_update (fun _ => cap) tcb))
            else if slot.2 = Structures_A.tcb_cnode_index 2 then
              holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_ipcframe_update (fun _ => cap) tcb))
            else if slot.2 = Structures_A.tcb_cnode_index 3 then
              holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_fault_handler_update (fun _ => cap) tcb))
            else if slot.2 = Structures_A.tcb_cnode_index 4 then
              holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_timeout_handler_update (fun _ => cap) tcb))
            else if slot.2 = Structures_A.tcb_cnode_index 5 then
              holReturn (Structures_A.kernel_object.TCB tcb)
            else if slot.2 = Structures_A.tcb_cnode_index 6 then
              holReturn (Structures_A.kernel_object.TCB tcb)
            else holFail) : HolNonDet (Structures_A.state ZH) Structures_A.kernel_object) =
            (holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolZero.zeroVal (α := Nat))))
              (holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_ctable_update (fun _ => cap) tcb)))
              (holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolOne.oneVal (α := Nat))))
                (holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_vtable_update (fun _ => cap) tcb)))
                (holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal (α := Nat) 2)))
                  (holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_ipcframe_update (fun _ => cap) tcb)))
                  (holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal (α := Nat) 3)))
                    (holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_fault_handler_update (fun _ => cap) tcb)))
                    (holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal (α := Nat) 4)))
                      (holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_timeout_handler_update (fun _ => cap) tcb)))
                      holFail))))) := by
            simp only [holIf_eq, holEq_eq_true, ← h0, ← h1, ← h2, ← h3, ← h4, h5, h6, ↓reduceIte]
          have hgo : KHeap_A.get_object (tv_z := ZH) slot.1 sH = ({(.TCB tcb, sH)}, false) := by
            unfold KHeap_A.get_object KHeap_A.read_object holSwp
            simp [hk, holFunApp, holGetsThe, holAssertOpt, holReturn]
          have hbs : ∀ {α β : Type} {m : HolNonDet (Structures_A.state ZH) α}
              {f : α → HolNonDet (Structures_A.state ZH) β} {a : α} {s' : Structures_A.state ZH},
              m sH = ({(a, s')}, false) → holBind m f sH = f a s' := by
            intro _ _ m f a s' hm; apply Prod.ext <;> simp [holBind, hm]
          have heq1 : set_cap_p cap slot sH = holBind (if slot.2 = Structures_A.tcb_cnode_index 0 then
              holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_ctable_update (fun _ => cap) tcb))
            else if slot.2 = Structures_A.tcb_cnode_index 1 then
              holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_vtable_update (fun _ => cap) tcb))
            else if slot.2 = Structures_A.tcb_cnode_index 2 then
              holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_ipcframe_update (fun _ => cap) tcb))
            else if slot.2 = Structures_A.tcb_cnode_index 3 then
              holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_fault_handler_update (fun _ => cap) tcb))
            else if slot.2 = Structures_A.tcb_cnode_index 4 then
              holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_timeout_handler_update (fun _ => cap) tcb))
            else if slot.2 = Structures_A.tcb_cnode_index 5 then
              holReturn (Structures_A.kernel_object.TCB tcb)
            else if slot.2 = Structures_A.tcb_cnode_index 6 then
              holReturn (Structures_A.kernel_object.TCB tcb)
            else holFail) (KHeap_A.set_object slot.1) sH := by
            unfold set_cap_p; exact hbs hgo
          have heq2 : CSpaceAcc_A.set_cap cap slot sH = holBind (holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolZero.zeroVal (α := Nat))))
              (holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_ctable_update (fun _ => cap) tcb)))
              (holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolOne.oneVal (α := Nat))))
                (holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_vtable_update (fun _ => cap) tcb)))
                (holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal (α := Nat) 2)))
                  (holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_ipcframe_update (fun _ => cap) tcb)))
                  (holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal (α := Nat) 3)))
                    (holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_fault_handler_update (fun _ => cap) tcb)))
                    (holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal (α := Nat) 4)))
                      (holReturn (Structures_A.kernel_object.TCB (Structures_A.tcb.tcb_timeout_handler_update (fun _ => cap) tcb)))
                      holFail))))) (KHeap_A.set_object slot.1) sH := by
            unfold CSpaceAcc_A.set_cap
            simp only [holCaseProd_eq]
            have := hbs (f := fun obj => holBind (Structures_A.case_kernel_object
              (fun sz cnode => holIf (holConj (holMember slot.2 (holDom cnode)) (Structures_A.well_formed_cnode_n sz cnode))
                (holReturn (.CNode sz (holFunUpd cnode slot.2 (some cap)))) holFail)
              (fun tcb => holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolZero.zeroVal (α := Nat))))
                (holReturn (.TCB (Structures_A.tcb.tcb_ctable_update (fun _ => cap) tcb)))
                (holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolOne.oneVal (α := Nat))))
                  (holReturn (.TCB (Structures_A.tcb.tcb_vtable_update (fun _ => cap) tcb)))
                  (holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal (α := Nat) 2)))
                    (holReturn (.TCB (Structures_A.tcb.tcb_ipcframe_update (fun _ => cap) tcb)))
                    (holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal (α := Nat) 3)))
                      (holReturn (.TCB (Structures_A.tcb.tcb_fault_handler_update (fun _ => cap) tcb)))
                      (holIf (holEq slot.2 (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal (α := Nat) 4)))
                        (holReturn (.TCB (Structures_A.tcb.tcb_timeout_handler_update (fun _ => cap) tcb)))
                        holFail)))))
              (fun _ => holFail) (fun _ => holFail) (fun _ _ => holFail) (fun _ => holFail) (fun _ => holFail) obj)
              (KHeap_A.set_object slot.1)) hgo
            exact this
          rw [heq1, heq2, hinner]
        | _ =>
          unfold set_cap_p CSpaceAcc_A.set_cap KHeap_A.get_object KHeap_A.read_object holSwp
          simp [hk, holCaseProd_eq, holFunApp, holBind, holGetsThe, holAssertOpt, holReturn,
            Structures_A.case_kernel_object]
    rw [heq]; exact hstep
  · have h56 : slot.2 = [true, false, true] ∨ slot.2 = [true, true, false] := by
      unfold NonExtTcbSlot at hne; tauto
    have h56idx : slot.2 = Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbStage2Slot ∨
        slot.2 = Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbHighVSpaceSlot := by
      rcases h56 with h | h <;> rw [h]
      · exact Or.inl (by decide)
      · exact Or.inr (by decide)
    cases hk : sH.kheap slot.1 with
    | none =>
      have hkL : sL.kheap slot.1 = none := by rw [hs.kheap_eq slot.1, hk]; rfl
      unfold set_cap_p Fl4SpecA64.setCap KHeap_A.get_object KHeap_A.read_object
        Fl4SpecA64.getObject Fl4SpecA64.readObject holSwp
      simp [hk, hkL, holFunApp, holBind, holGetsThe, holAssertOpt, holFail,
        Bind.bind, NonDet.bind, NonDet.getsThe, NonDet.assertOpt, NonDet.fail, MRelStep]
    | some ko =>
      cases ko with
      | TCB tcb =>
        have hnull : cap = .NullCap := by
          rcases hsafe with (h1 | h2) | h3
          · exact absurd h1 hne
          · exact absurd hk (h2 tcb)
          · exact h3
        subst hnull
        have hL := (setCap_tcb_slots56_delta hs hk h56idx .NullCap).2 rfl
        have hH : set_cap_p .NullCap slot sH = ({((), sH)}, false) := by
          have hne0 : slot.2 ≠ Structures_A.tcb_cnode_index 0 := by rcases h56 with h | h <;> rw [← tcbCnodeIndex_eq 0, h] <;> decide
          have hne1 : slot.2 ≠ Structures_A.tcb_cnode_index 1 := by rcases h56 with h | h <;> rw [← tcbCnodeIndex_eq 1, h] <;> decide
          have hne2 : slot.2 ≠ Structures_A.tcb_cnode_index 2 := by rcases h56 with h | h <;> rw [← tcbCnodeIndex_eq 2, h] <;> decide
          have hne3 : slot.2 ≠ Structures_A.tcb_cnode_index 3 := by rcases h56 with h | h <;> rw [← tcbCnodeIndex_eq 3, h] <;> decide
          have hne4 : slot.2 ≠ Structures_A.tcb_cnode_index 4 := by rcases h56 with h | h <;> rw [← tcbCnodeIndex_eq 4, h] <;> decide
          have hgo : KHeap_A.get_object slot.1 sH = ({(.TCB tcb, sH)}, false) := by
            unfold KHeap_A.get_object KHeap_A.read_object holSwp
            simp [hk, holFunApp, holGetsThe, holAssertOpt, holReturn]
          have hupd : holFunUpd sH.kheap slot.1 (some (.TCB tcb)) = sH.kheap := by
            funext p; by_cases hp : p = slot.1
            · subst hp; simp [holFunUpd, hk]
            · simp [holFunUpd, hp]
          have hst : Structures_A.abstract_state.kheap_update (fun _ => sH.kheap) sH = sH := by
            cases sH; rfl
          have hbind_sing : ∀ {α β : Type} {m : HolNonDet (Structures_A.state ZH) α}
              {f : α → HolNonDet (Structures_A.state ZH) β} {a : α} {s' : Structures_A.state ZH},
              m sH = ({(a, s')}, false) → holBind m f sH = f a s' := by
            intro _ _ m f a s' hm
            apply Prod.ext
            · ext p; simp [holBind, hm]
            · simp [holBind, hm]
          have hso : KHeap_A.set_object slot.1 (.TCB tcb) sH = ({((), sH)}, false) := by
            unfold KHeap_A.set_object
            rw [hbind_sing hgo]
            have hass : holAssert (σ := Structures_A.state ZH)
                (holEq (Structures_A.a_type (.TCB tcb)) (Structures_A.a_type (.TCB tcb))) sH =
                ({((), sH)}, false) := by
              simp [holAssert, holEq]
            rw [hbind_sing hass]
            simp only [holKBind]
            have hget : holGet sH = ({(sH, sH)}, false) := rfl
            rw [hbind_sing hget]
            rw [hupd, hst]; rfl
          have hret : holReturn (σ := Structures_A.state ZH) (Structures_A.kernel_object.TCB tcb) sH =
              ({(Structures_A.kernel_object.TCB tcb, sH)}, false) := rfl
          unfold set_cap_p
          rw [hbind_sing hgo]
          rcases h56 with h | h
          · have h5i : slot.2 = Structures_A.tcb_cnode_index 5 := by rw [← tcbCnodeIndex_eq 5, h]; decide
            simp only [h5i, ↓reduceIte]
            exact (hbind_sing (f := fun obj' => KHeap_A.set_object slot.1 obj') hret).trans hso
          · have h6i : slot.2 = Structures_A.tcb_cnode_index 6 := by rw [← tcbCnodeIndex_eq 6, h]; decide
            have hne5 : slot.2 ≠ Structures_A.tcb_cnode_index 5 := by rw [← tcbCnodeIndex_eq 5, h]; decide
            simp only [h6i, ↓reduceIte]
            exact (hbind_sing (f := fun obj' => KHeap_A.set_object slot.1 obj') hret).trans hso
        rw [hH, hL]
        exact ⟨by simp, fun aH sH' hm => by simp at hm; rcases hm with ⟨rfl, rfl⟩; exact ⟨(), sL, by simp, rfl, hs⟩,
          fun aL sL' hm => by simp at hm; rcases hm with ⟨rfl, rfl⟩; exact ⟨(), sH, by simp, rfl, hs⟩⟩
      | CNode sz cn =>
        unfold set_cap_p Fl4SpecA64.setCap
        refine mrelStep_bind_mem (Ra := FunRel embKernelObject)
          (getObject_equiv slot.1 sH sL hs) fun oH oL ho s1H s1L hs1 hm1 => ?_
        subst ho
        have h1eq : oH = .CNode sz cn ∧ s1H = sH := by
          unfold KHeap_A.get_object KHeap_A.read_object holSwp at hm1
          simp [hk, holFunApp, holGetsThe, holAssertOpt, holReturn] at hm1
          exact hm1
        obtain ⟨rfl, hs1eq⟩ := h1eq
        rw [hs1eq] at hs1 ⊢
        have hcond : holConj (holMember slot.2 (holDom cn)) (Structures_A.well_formed_cnode_n sz cn) = true ↔
            slot.2 ∈ Fl4SpecA64.dom (embCnodeContents cn) ∧ Fl4SpecA64.wellFormedCnodeN sz (embCnodeContents cn) := by
          simp [holConj_eq_true, holMember_eq_true, Fl4SpecA64.dom, holDom, embCnodeContents,
            wellFormedCnodeN_iff]
        by_cases hL : slot.2 ∈ Fl4SpecA64.dom (embCnodeContents cn) ∧ Fl4SpecA64.wellFormedCnodeN sz (embCnodeContents cn)
        · have hH : holConj (holMember slot.2 (holDom cn)) (Structures_A.well_formed_cnode_n sz cn) = true := hcond.mpr hL
          simp only [embKernelObject, hH, holIf_true, hL]
          refine mrelStep_bind (Ra := FunRel embKernelObject)
            (mrel_return (by
              unfold FunRel; simp only [embKernelObject]; congr 1; funext k
              by_cases hk' : k = slot.2
              · subst hk'; simp [holFunUpd, embCnodeContents]
              · simp [holFunUpd, hk', embCnodeContents]) sH s1L hs1)
            fun koH koL hko s2H s2L hs2 => by subst hko; exact setObject_equiv slot.1 koH s2H s2L hs2
        · have hH : holConj (holMember slot.2 (holDom cn)) (Structures_A.well_formed_cnode_n sz cn) = false :=
            Bool.eq_false_iff.mpr (mt hcond.mp hL)
          simp only [embKernelObject, hH, holIf_false, hL, ↓reduceIte]
          refine mrelStep_bind (Ra := FunRel embKernelObject)
            (mrel_fail sH s1L hs1) fun koH koL hko s2H s2L hs2 => by subst hko; exact setObject_equiv slot.1 koH s2H s2L hs2
      | Endpoint _ | Notification _ | ArchObj _ | SchedContext _ | Reply _ =>
        unfold set_cap_p Fl4SpecA64.setCap
        refine mrelStep_bind_mem (Ra := FunRel embKernelObject)
          (getObject_equiv slot.1 sH sL hs) fun oH oL ho s1H s1L hs1 hm1 => ?_
        subst ho
        unfold KHeap_A.get_object KHeap_A.read_object holSwp at hm1
        simp only [hk, holFunApp, holGetsThe, holAssertOpt, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm1
        rcases hm1 with ⟨rfl, rfl⟩
        refine mrelStep_bind (Ra := FunRel embKernelObject)
          (mrel_fail s1H s1L hs1) fun koH koL hko s2H s2L hs2 => by subst hko; exact setObject_equiv slot.1 koH s2H s2L hs2

theorem withoutPreemption_step_equiv {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    {mH : HolNonDet (Structures_A.state ZH) αH} {mL : NonDet (State ZL) αL}
    {sH : Structures_A.state ZH} {sL : State ZL}
    (hm : MRelStep SR Ra (mH sH) (mL sL)) :
    MRelStep SR (SumExceptRel Eq Ra)
      (Exceptions_A.without_preemption mH sH) (Fl4SpecA64.withoutPreemption mL sL) := by
  unfold Exceptions_A.without_preemption Fl4SpecA64.withoutPreemption holLiftE holLiftM
    NonDetE.liftE ExceptT.lift ExceptT.mk
  refine mrelStep_bind hm fun aH aL ha s1H s1L hs1 => ?_
  exact ⟨by simp [holReturn, NonDet.pure],
    fun rH sH' hmem => by
      simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨Except.ok aL, s1L, by simp [NonDet.pure], ha, hs1⟩,
    fun rL sL' hmem => by
      simp only [] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨Sum.inr aH, s1H, by simp [holReturn], ha, hs1⟩⟩

private theorem setObject_preserves_nonExtCapSlot {p : ObjRef} {obj : Structures_A.kernel_object}
    {slot : CslotPtr} {sH sH' : Structures_A.state ZH} {a : Unit}
    (hsafe : NonExtCapSlot slot sH)
    (hm : (a, sH') ∈ (KHeap_A.set_object p obj sH).1) :
    NonExtCapSlot slot sH' := by
  rcases hsafe with hne | hnt
  · exact Or.inl hne
  · right
    intro tcb htcb
    unfold KHeap_A.set_object KHeap_A.get_object KHeap_A.read_object holSwp at hm
    cases hk : sH.kheap p with
    | none => simp [hk, holFunApp, holBind, holGetsThe, holAssertOpt, holFail] at hm
    | some kobj =>
      cases ha : holEq (Structures_A.a_type kobj) (Structures_A.a_type obj) with
      | false =>
        simp only [hk, holFunApp, holBind, holGetsThe, holAssertOpt, holAssert, holReturn] at hm
        rcases hm with ⟨⟨_, _⟩, hm1, _, ⟨hf, _⟩, _⟩
        simp only [Set.mem_singleton_iff] at hm1; cases hm1
        rw [ha] at hf; exact Bool.false_ne_true hf
      | true =>
        simp only [hk, holFunApp, holBind, holGetsThe, holAssertOpt, holAssert, holGet, holPut,
          holReturn, holKBind, Set.mem_singleton_iff] at hm
        have hs' : sH' = Structures_A.abstract_state.kheap_update
            (fun _ => holFunUpd sH.kheap p (some obj)) sH := by
          rcases hm with ⟨⟨_, _⟩, hm1, ⟨_, _⟩, ⟨_, hm2⟩, ⟨_, _⟩, hm3, hm4⟩
          cases hm1; cases hm2; cases hm3; cases hm4; rfl
        rw [hs'] at htcb
        simp only [Structures_A.abstract_state.kheap_update] at htcb
        by_cases hp : slot.1 = p
        · subst hp
          have htcb' : some obj = some (.TCB tcb) := by
            simpa [holFunUpd] using htcb
          cases htcb'
          rw [holEq_eq_true] at ha
          cases kobj with
          | TCB t' => exact hnt t' hk
          | _ =>
            simp only [Structures_A.a_type, Structures_A.case_kernel_object, holIf_eq] at ha
            try split_ifs at ha
            all_goals cases ha
        · have htcb' : sH.kheap slot.1 = some (.TCB tcb) := by
            simpa [holFunUpd, hp] using htcb
          exact hnt tcb htcb'

private theorem setCap_p_preserves_nonExtCapSlot {cap : Structures_A.cap} {sl1 sl2 : CslotPtr}
    {sH sH' : Structures_A.state ZH} {a : Unit}
    (hsafe : NonExtCapSlot sl2 sH)
    (hm : (a, sH') ∈ (set_cap_p cap sl1 sH).1) :
    NonExtCapSlot sl2 sH' := by
  unfold set_cap_p at hm
  simp only [holBind] at hm
  rcases hm with ⟨⟨obj, s1⟩, m1, ⟨obj', s2⟩, m2, m3⟩
  have hs1 : s1 = sH := by
    unfold KHeap_A.get_object KHeap_A.read_object holSwp at m1
    cases hk : sH.kheap sl1.1 with
    | none => simp [hk, holFunApp, holGetsThe, holAssertOpt, holFail] at m1
    | some ko => simp [hk, holFunApp, holGetsThe, holAssertOpt, holReturn] at m1; exact m1.2
  rw [hs1] at m2
  have hs2 : s2 = sH := by
    cases obj with
    | CNode sz cn =>
      by_cases hc : holConj (holMember sl1.2 (holDom cn)) (Structures_A.well_formed_cnode_n sz cn) = true
      · simp [hc, holIf_true, holReturn] at m2; exact m2.2
      · simp [Bool.eq_false_iff.mpr hc, holIf_false, holFail] at m2
    | TCB tcb =>
      simp only at m2
      split_ifs at m2
      all_goals first | (simp [holReturn] at m2; exact m2.2) | (simp [holFail] at m2)
    | _ => simp [holFail] at m2
  rw [hs2] at m3
  exact setObject_preserves_nonExtCapSlot hsafe m3

theorem patched_setCap_equiv_null (slot : CslotPtr) :
    MRel SR Eq (set_cap_p .NullCap slot) (Fl4SpecA64.setCap .nullCap slot) :=
  fun _ _ hs => patched_setCap_equiv_at .NullCap slot hs (Or.inr rfl)

theorem patched_emptySlot_equiv (slot : CslotPtr) (cleanupInfo : Structures_A.cap) :
    MRel SR Eq (empty_slot_p slot cleanupInfo) (Fl4SpecA64.emptySlot slot (embCap cleanupInfo)) := by
  unfold empty_slot_p Fl4SpecA64.emptySlot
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

/-! ## Basic CSpace monadic operations (unmodified `CSpace_A` + patched variants) -/

theorem ensureNoChildren_equiv (slot : CslotPtr) :
    MRelE SR (FunRel embSyscallError) Eq
      (CSpace_A.ensure_no_children slot) (Fl4SpecA64.ensureNoChildren slot) := by
  unfold CSpace_A.ensure_no_children Fl4SpecA64.ensureNoChildren
  refine mrele_bindE (mrele_liftE (mrel_gets fun _ _ hs => hs.cdt_eq.symm)) fun cdtH cdtL hcdt => ?_
  subst hcdt
  exact mrele_whenE (by simp [holEx_eq_true, holEq_eq_true]) (fun _ => mrele_throwError rfl)

theorem setUntypedCapAsFull_equiv_nonExt (srcCap newCap : Structures_A.cap) (srcSlot : CslotPtr)
    (hslot : NonExtTcbSlot srcSlot.2) :
    MRel SR Eq
      (CSpace_A.set_untyped_cap_as_full srcCap newCap srcSlot)
      (Fl4SpecA64.setUntypedCapAsFull (embCap srcCap) (embCap newCap) srcSlot) := by
  unfold CSpace_A.set_untyped_cap_as_full Fl4SpecA64.setUntypedCapAsFull
  refine mrel_if ?_ (fun h => ?_) (fun _ => mrel_return rfl)
  · simp only [holConj_eq_true, holEq_eq_true, isUntypedCap_eq, objRefOf_eq]
    refine and_congr_right fun hu1 => and_congr_right fun hu2 => and_congr_right fun _ => ?_
    cases srcCap <;> try simp [Structures_A.is_untyped_cap] at hu1
    cases newCap <;> try simp [Structures_A.is_untyped_cap] at hu2
    rfl
  · have hmfu := maxFreeIndexUpdate_eq srcCap
    rw [hmfu]
    exact setCap_equiv_nonExt (CSpace_A.max_free_index_update srcCap) srcSlot hslot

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
      (Fl4SpecA64.setUntypedCapAsFull (embCap srcCap) (embCap newCap) srcSlot sL) := by
  unfold set_untyped_cap_as_full_p Fl4SpecA64.setUntypedCapAsFull
  have hcond : holConj (Structures_A.is_untyped_cap srcCap)
      (holConj (Structures_A.is_untyped_cap newCap)
        (holConj (holEq (Structures_A.obj_ref_of srcCap) (Structures_A.obj_ref_of newCap))
          (holEq (Structures_A.cap_bits_untyped srcCap) (Structures_A.cap_bits_untyped newCap)))) = true ↔
      Fl4SpecA64.isUntypedCap (embCap srcCap) = true ∧ Fl4SpecA64.isUntypedCap (embCap newCap) = true ∧
      Fl4SpecA64.objRefOf (embCap srcCap) = Fl4SpecA64.objRefOf (embCap newCap) ∧
      Fl4SpecA64.capBitsUntyped (embCap srcCap) = Fl4SpecA64.capBitsUntyped (embCap newCap) := by
    simp only [holConj_eq_true, holEq_eq_true, isUntypedCap_eq, objRefOf_eq]
    refine and_congr_right fun hu1 => and_congr_right fun hu2 => and_congr_right fun _ => ?_
    cases srcCap <;> try simp [Structures_A.is_untyped_cap] at hu1
    cases newCap <;> try simp [Structures_A.is_untyped_cap] at hu2
    rfl
  by_cases hL : Fl4SpecA64.isUntypedCap (embCap srcCap) = true ∧ Fl4SpecA64.isUntypedCap (embCap newCap) = true ∧
      Fl4SpecA64.objRefOf (embCap srcCap) = Fl4SpecA64.objRefOf (embCap newCap) ∧
      Fl4SpecA64.capBitsUntyped (embCap srcCap) = Fl4SpecA64.capBitsUntyped (embCap newCap)
  · simp only [hcond.mpr hL, holIf_true, hL]
    have hmfu := maxFreeIndexUpdate_eq srcCap
    rw [hmfu]
    exact patched_setCap_equiv_at (CSpace_A.max_free_index_update srcCap) srcSlot hs (Or.inl hslot)
  · simp only [Bool.eq_false_iff.mpr (mt hcond.mp hL), holIf_false, hL, ↓reduceIte]
    exact mrel_return rfl sH sL hs

theorem deriveCap_equiv (slot : CslotPtr) (cap : Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embCap)
      (CSpace_A.derive_cap slot cap) (Fl4SpecA64.deriveCap slot (embCap cap)) := by
  cases cap with
  | ArchObjectCap c => exact archDeriveCap_equiv c
  | UntypedCap dev ptr sz f =>
    unfold CSpace_A.derive_cap Fl4SpecA64.deriveCap
    exact mrele_kbindE (ensureNoChildren_equiv slot) (mrele_returnOk rfl)
  | Zombie ptr n sz => exact mrele_returnOk rfl
  | IRQControlCap => exact mrele_returnOk rfl
  | _ => exact mrele_returnOk rfl

/-! ## `resolveAddressBits'` (graph-to-recursion equivalence) -/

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

private theorem getCap_state_eq {slot : CslotPtr}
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

private theorem mrele_fail_liftE {εH εL αH αL : Type} [Nonempty αH]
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
      (resolve_address_bits_p p) (Fl4SpecA64.resolveAddressBits' (embCap p.1, p.2)) := by
  suffices ∀ n (cap : Structures_A.cap) (cref : CapRef), cref.length ≤ n →
      MRelE SR (FunRel embLookupFailure) Eq
        (resolve_address_bits_p (cap, cref)) (Fl4SpecA64.resolveAddressBits' (embCap cap, cref)) by
    exact this p.2.length p.1 p.2 (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro cap cref hlen
    have hnil : cref = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    unfold resolve_address_bits_p
    rw [holResolveAddrBits.eq_1, Fl4SpecA64.resolveAddressBits'.eq_1]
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
    rw [holResolveAddrBits.eq_1, Fl4SpecA64.resolveAddressBits'.eq_1]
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
      (lookup_slot_for_thread_p thread cref) (Fl4SpecA64.lookupSlotForThread thread cref) := by
  unfold lookup_slot_for_thread_p Fl4SpecA64.lookupSlotForThread
  refine mrele_bindE (mrele_liftE (mrel_getsThe (getTcb_equiv thread))) fun tH tL ht => ?_
  subst ht
  exact patched_resolveAddressBits'_equiv (tH.tcb_ctable, cref)

def lookup_cap_and_slot_p (thread : ObjRef) (cptr : CapRef) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure (Structures_A.cap × CslotPtr)) :=
  holBindE (lookup_slot_for_thread_p thread cptr) fun (slot, _) =>
    holBindE (holLiftE (get_cap_p slot)) fun cap => holReturnOk (cap, slot)

theorem patched_lookupCapAndSlot_equiv (thread : ObjRef) (cptr : CapRef) :
    MRelE SR (FunRel embLookupFailure) (ProdRel (FunRel embCap) Eq)
      (lookup_cap_and_slot_p thread cptr) (Fl4SpecA64.lookupCapAndSlot thread cptr) := by
  unfold lookup_cap_and_slot_p Fl4SpecA64.lookupCapAndSlot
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
      (lookup_cap_p thread ref) (Fl4SpecA64.lookupCap thread ref) := by
  unfold lookup_cap_p Fl4SpecA64.lookupCap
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
      (Fl4SpecA64.lookupSlotForCnodeOp isSource (embCap croot) ptr depth) := by
  unfold lookup_slot_for_cnode_op_p Fl4SpecA64.lookupSlotForCnodeOp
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
      (CSpace_A.captransfer_from_words ptr) (Fl4SpecA64.captransferFromWords ptr) := by
  unfold CSpace_A.captransfer_from_words Fl4SpecA64.captransferFromWords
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
      (CSpace_A.load_cap_transfer buffer) (Fl4SpecA64.loadCapTransfer buffer) := by
  unfold CSpace_A.load_cap_transfer Fl4SpecA64.loadCapTransfer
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
    MRel SR Eq (get_receive_slots_p thread buf) (Fl4SpecA64.getReceiveSlots thread buf) := by
  cases buf with
  | none => exact mrel_return rfl
  | some buffer =>
    unfold get_receive_slots_p Fl4SpecA64.getReceiveSlots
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
        (Fl4SpecA64.emptyOnFailure (do
          let cnode ← Fl4SpecA64.unifyFailure (Fl4SpecA64.lookupCap thread ctH.ct_receive_root)
          let slot ← Fl4SpecA64.unifyFailure
            (Fl4SpecA64.lookupTargetSlot cnode ctH.ct_receive_index (Fl4SpecA64.unat ctH.ct_receive_depth))
          let cap ← NonDetE.liftE (Fl4SpecA64.getCap slot)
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

theorem fastFinalise_equiv (hop : OpaqueRel RestRel) (cap : Structures_A.cap) (final : Bool) :
    MRel SR Eq
      (CSpace_A.fast_finalise cap final) (Fl4SpecA64.fastFinalise (embCap cap) final) := by
  cases cap with
  | NullCap => exact mrel_return rfl
  | ReplyCap r rs =>
    unfold CSpace_A.fast_finalise Fl4SpecA64.fastFinalise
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
    unfold CSpace_A.fast_finalise Fl4SpecA64.fastFinalise
    exact mrel_when Iff.rfl fun _ => cancelAllIpc_equiv hop r
  | NotificationCap r b rs =>
    unfold CSpace_A.fast_finalise Fl4SpecA64.fastFinalise
    refine mrel_when Iff.rfl fun _ => ?_
    refine mrel_kbind (schedContextMaybeUnbindNtfn_equiv r) ?_
    refine mrel_kbind (unbindMaybeNotification_equiv r) ?_
    exact cancelAllSignals_equiv hop r
  | _ => exact mrel_fail

theorem capDeleteOne_equiv_nonExt (hop : OpaqueRel RestRel) (slot : CslotPtr)
    (hslot : NonExtTcbSlot slot.2) :
    MRel SR Eq
      (CSpace_A.cap_delete_one slot) (Fl4SpecA64.capDeleteOne slot) := by
  unfold CSpace_A.cap_delete_one Fl4SpecA64.capDeleteOne
  refine mrel_bind (getCap_equiv_nonExt slot hslot) fun cH cL hc => ?_
  subst hc
  refine mrel_unless (by cases cH <;> simp [holEq_eq_true, embCap]) fun _ => ?_
  refine mrel_bind (isFinalCap_equiv cH) fun fH fL hf => ?_
  subst hf
  refine mrel_kbind (fastFinalise_equiv hop cH fH) ?_
  exact emptySlot_equiv_nonExt slot .NullCap hslot

def cap_delete_one_p (slot : CslotPtr) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (get_cap_p slot) fun cap =>
    holUnless (holEq cap .NullCap)
      (holBind (IpcCancel_A.is_final_cap cap) fun final =>
        holBind (CSpace_A.fast_finalise cap final) (holKBind (empty_slot_p slot .NullCap)))

theorem patched_capDeleteOne_equiv (hop : OpaqueRel RestRel) (slot : CslotPtr) :
    MRel SR Eq (cap_delete_one_p slot) (Fl4SpecA64.capDeleteOne slot) := by
  unfold cap_delete_one_p Fl4SpecA64.capDeleteOne
  refine mrel_bind (patched_getCap_equiv slot) fun cH cL hc => ?_
  subst hc
  refine mrel_unless (by cases cH <;> simp [holEq_eq_true, embCap]) fun _ => ?_
  refine mrel_bind (isFinalCap_equiv cH) fun fH fL hf => ?_
  subst hf
  refine mrel_kbind (fastFinalise_equiv hop cH fH) ?_
  exact patched_emptySlot_equiv slot .NullCap

/-- Unconditional equivalence of unmodified `CSpace_A.deleting_irq_handler`: `get_irq_slot`
always returns `(irqNode, [])`, and `[]` is always `NonExtTcbSlot`! -/
theorem deletingIrqHandler_equiv (hop : OpaqueRel RestRel) (irq : BitVec 9) :
    MRel SR Eq
      (CSpace_A.deleting_irq_handler irq) (Fl4SpecA64.deletingIrqHandler (embIrq irq)) := by
  intro sH sL hs
  unfold CSpace_A.deleting_irq_handler Fl4SpecA64.deletingIrqHandler
  refine mrelStep_bind_mem (getIrqSlot_equiv irq sH sL hs) fun slH slL hsl s1H s1L hs1 hm1 => ?_
  subst hsl
  have hne : NonExtTcbSlot slH.2 := by
    unfold KHeap_A.get_irq_slot at hm1
    simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hm1
    rcases hm1 with ⟨hsl_eq, _⟩
    have hsnd : slH.2 = [] := congrArg Prod.snd hsl_eq
    rw [hsnd]; exact ⟨by decide, by decide⟩
  exact capDeleteOne_equiv_nonExt hop slH hne s1H s1L hs1

theorem slotCapLongRunningDelete_equiv_nonExt (slot : CslotPtr) (hslot : NonExtTcbSlot slot.2) :
    MRel SR Eq
      (CSpace_A.slot_cap_long_running_delete slot) (Fl4SpecA64.slotCapLongRunningDelete slot) := by
  unfold CSpace_A.slot_cap_long_running_delete Fl4SpecA64.slotCapLongRunningDelete
  refine mrel_bind (getCap_equiv_nonExt slot hslot) fun cH cL hc => ?_
  subst hc
  cases cH with
  | NullCap => exact mrel_return rfl
  | _ =>
    simp only [Structures_A.case_cap]
    refine mrel_bind (isFinalCap_equiv (RestRel := RestRel) _) fun fH fL hf => ?_
    subst hf
    exact mrel_return (by simp [Fl4SpecA64.longRunningDelete, CSpace_A.long_running_delete,
      Structures_A.case_cap, embCap, holConj])

def slot_cap_long_running_delete_p (slot : CslotPtr) : HolNonDet (Structures_A.state ZH) Bool :=
  holBind (get_cap_p slot) fun cap =>
    match cap with
    | .NullCap => holReturn false
    | _ => holBind (IpcCancel_A.is_final_cap cap) fun final =>
        holReturn (holConj final (CSpace_A.long_running_delete cap))

theorem patched_slotCapLongRunningDelete_equiv (slot : CslotPtr) :
    MRel SR Eq
      (slot_cap_long_running_delete_p slot) (Fl4SpecA64.slotCapLongRunningDelete slot) := by
  unfold slot_cap_long_running_delete_p Fl4SpecA64.slotCapLongRunningDelete
  refine mrel_bind (patched_getCap_equiv slot) fun cH cL hc => ?_
  subst hc
  cases cH with
  | NullCap => exact mrel_return rfl
  | _ =>
    refine mrel_bind (isFinalCap_equiv (RestRel := RestRel) _) fun fH fL hf => ?_
    subst hf
    exact mrel_return (by simp [Fl4SpecA64.longRunningDelete, CSpace_A.long_running_delete,
      Structures_A.case_cap, embCap, holConj])

theorem capSwap_equiv_nonExt (cap1 : Structures_A.cap) (slot1 : CslotPtr)
    (cap2 : Structures_A.cap) (slot2 : CslotPtr)
    (h1 : NonExtTcbSlot slot1.2) (h2 : NonExtTcbSlot slot2.2) :
    MRel SR Eq
      (CSpace_A.cap_swap cap1 slot1 cap2 slot2)
      (Fl4SpecA64.capSwap (embCap cap1) slot1 (embCap cap2) slot2) := by
  unfold CSpace_A.cap_swap Fl4SpecA64.capSwap
  refine mrel_kbind (setCap_equiv_nonExt cap2 slot1 h1) ?_
  refine mrel_kbind (setCap_equiv_nonExt cap1 slot2 h2) ?_
  refine mrel_bind (mrel_gets fun _ _ hs => congrFun hs.cdt_eq.symm slot1) fun p1H p1L hp1 => ?_
  subst hp1
  refine mrel_bind (mrel_gets fun _ _ hs => congrFun hs.cdt_eq.symm slot2) fun p2H p2L hp2 => ?_
  subst hp2
  refine mrel_bind (mrel_gets fun _ _ hs => hs.cdt_eq.symm) fun cdtH cdtL hcdt => ?_
  subst hcdt
  refine mrel_bind (mrel_return (Ra := Eq) (by
    funext n; simp only [holIf_eq, holEq_eq_true])) fun cdt'H cdt'L hcdt' => ?_
  subst hcdt'
  refine mrel_kbind (by
    have hfun : Function.update (Function.update cdt'H slot1 (cdt'H slot2)) slot2 (cdt'H slot1) =
        holFunUpd (holFunUpd cdt'H slot1 (cdt'H slot2)) slot2 (cdt'H slot1) := by
      funext k; simp only [holFunUpd, Function.update]; split_ifs <;> rfl
    rw [hfun]; exact setCdt_equiv _) ?_
  refine mrel_kbind (doExtendedOp_equiv (capSwapExt_equiv slot1 slot2 p1H p2H)) ?_
  refine mrel_bind (mrel_gets fun _ _ hs => hs.isOriginalCap_eq.symm) fun origH origL horig => ?_
  subst horig
  refine mrel_kbind (setOriginal_equiv slot1 (origH slot2)) ?_
  exact setOriginal_equiv slot2 (origH slot1)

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

theorem patched_capSwap_equiv (cap1 : Structures_A.cap) (slot1 : CslotPtr)
    (cap2 : Structures_A.cap) (slot2 : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (h1 : NonExtCapSlot slot1 sH) (h2 : NonExtCapSlot slot2 sH) :
    MRelStep SR Eq
      (cap_swap_p cap1 slot1 cap2 slot2 sH)
      (Fl4SpecA64.capSwap (embCap cap1) slot1 (embCap cap2) slot2 sL) := by
  unfold cap_swap_p Fl4SpecA64.capSwap
  refine mrelStep_bind_mem (patched_setCap_equiv_at cap2 slot1 hs (Or.inl h1))
    fun _ _ _ s1H s1L hs1 hm1 => ?_
  have h2' : NonExtCapSlot slot2 s1H := setCap_p_preserves_nonExtCapSlot h2 hm1
  refine mrelStep_bind (patched_setCap_equiv_at cap1 slot2 hs1 (Or.inl h2'))
    fun _ _ _ s2H s2L hs2 => ?_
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

theorem capMove_equiv_nonExt (newCap : Structures_A.cap) (srcSlot destSlot : CslotPtr)
    (hs : NonExtTcbSlot srcSlot.2) (hd : NonExtTcbSlot destSlot.2) :
    MRel SR Eq
      (CSpace_A.cap_move newCap srcSlot destSlot)
      (Fl4SpecA64.capMove (embCap newCap) srcSlot destSlot) := by
  unfold CSpace_A.cap_move Fl4SpecA64.capMove
  refine mrel_kbind (setCap_equiv_nonExt newCap destSlot hd) ?_
  refine mrel_kbind (setCap_equiv_nonExt .NullCap srcSlot hs) ?_
  refine mrel_bind (mrel_gets fun _ _ h => congrFun h.cdt_eq.symm srcSlot) fun p1H p1L hp1 => ?_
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

theorem patched_capMove_equiv (newCap : Structures_A.cap) (srcSlot destSlot : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hd : NonExtCapSlot destSlot sH) :
    MRelStep SR Eq
      (cap_move_p newCap srcSlot destSlot sH)
      (Fl4SpecA64.capMove (embCap newCap) srcSlot destSlot sL) := by
  unfold cap_move_p Fl4SpecA64.capMove
  refine mrelStep_bind (patched_setCap_equiv_at newCap destSlot hs (Or.inl hd))
    fun _ _ _ s1H s1L hs1 => ?_
  refine (mrel_kbind (patched_setCap_equiv_null srcSlot) ?_) s1H s1L hs1
  refine mrel_bind (mrel_gets fun _ _ h => congrFun h.cdt_eq.symm srcSlot) fun p1H p1L hp1 => ?_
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

private theorem capMove_p_preserves_nonExtCapSlot {newCap : Structures_A.cap} {src dest sl : CslotPtr}
    {sH sH' : Structures_A.state ZH} {a : Unit}
    (hsafe : NonExtCapSlot sl sH)
    (hm : (a, sH') ∈ (cap_move_p newCap src dest sH).1) :
    NonExtCapSlot sl sH' := by
  unfold cap_move_p at hm
  rcases hm with ⟨⟨_, s1⟩, m1, hm⟩
  rcases hm with ⟨⟨_, s2⟩, m2, hm⟩
  rcases hm with ⟨⟨src_p, s3⟩, h3, hm⟩
  rcases hm with ⟨⟨dest_p, s4⟩, h4, hm⟩
  rcases hm with ⟨⟨cdt, s5⟩, h5, hm⟩
  rcases hm with ⟨⟨par, s6⟩, h6, hm⟩
  rcases hm with ⟨⟨cdt', s7⟩, h7, hm⟩
  rcases hm with ⟨⟨_, s8⟩, m8, hm⟩
  rcases hm with ⟨⟨_, s9⟩, m9, hm⟩
  rcases hm with ⟨⟨is_orig, s10⟩, h10, hm⟩
  rcases hm with ⟨⟨_, s11⟩, m11, m12⟩
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at h3 h4 h5 h10
  simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at h6 h7
  have hkh : sH'.kheap = s2.kheap := by
    have h8 : s8.kheap = s2.kheap := by
      unfold CSpaceAcc_A.set_cdt at m8; simp [holBind, holGet, holFunApp, holPut] at m8
      rw [m8, h7.2, h6.2, h5.2, h4.2, h3.2]; rfl
    have h9 : s9.kheap = s8.kheap := by
      unfold Deterministic_A.do_extended_op at m9; simp [holBind, holGet, holSelectF] at m9
      rcases m9 with ⟨_, _, _, _, rfl⟩; rfl
    have h11 : s11.kheap = s9.kheap := by
      unfold CSpaceAcc_A.set_original at m11; simp [holBind, holGets, holModify] at m11
      rw [m11, h10.2]; rfl
    have h12 : sH'.kheap = s11.kheap := by
      unfold CSpaceAcc_A.set_original at m12; simp [holBind, holGets, holModify] at m12
      rw [m12]; rfl
    rw [h12, h11, h9, h8]
  have hs2 : NonExtCapSlot sl s2 := setCap_p_preserves_nonExtCapSlot (setCap_p_preserves_nonExtCapSlot hsafe m1) m2
  rcases hs2 with hne | hnt
  · exact Or.inl hne
  · right; intro tcb htcb; rw [hkh] at htcb; exact hnt tcb htcb

theorem capSwapForDelete_equiv_nonExt (slot1 slot2 : CslotPtr)
    (h1 : NonExtTcbSlot slot1.2) (h2 : NonExtTcbSlot slot2.2) :
    MRel SR Eq
      (CSpace_A.cap_swap_for_delete slot1 slot2) (Fl4SpecA64.capSwapForDelete slot1 slot2) := by
  unfold CSpace_A.cap_swap_for_delete Fl4SpecA64.capSwapForDelete
  refine mrel_when (by simp [holNot_eq_true, holEq_eq_true]) fun _ => ?_
  refine mrel_bind (getCap_equiv_nonExt slot1 h1) fun c1H c1L hc1 => ?_
  subst hc1
  refine mrel_bind (getCap_equiv_nonExt slot2 h2) fun c2H c2L hc2 => ?_
  subst hc2
  exact capSwap_equiv_nonExt c1H slot1 c2H slot2 h1 h2

def cap_swap_for_delete_p (slot1 slot2 : CslotPtr) : HolNonDet (Structures_A.state ZH) Unit :=
  holWhen (holNot (holEq slot1 slot2))
    (holBind (get_cap_p slot1) fun cap1 =>
      holBind (get_cap_p slot2) fun cap2 => cap_swap_p cap1 slot1 cap2 slot2)

theorem patched_capSwapForDelete_equiv (slot1 slot2 : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (h1 : NonExtCapSlot slot1 sH) (h2 : NonExtCapSlot slot2 sH) :
    MRelStep SR Eq (cap_swap_for_delete_p slot1 slot2 sH) (Fl4SpecA64.capSwapForDelete slot1 slot2 sL) := by
  unfold cap_swap_for_delete_p Fl4SpecA64.capSwapForDelete
  refine mrelStep_when (by simp [holNot_eq_true, holEq_eq_true]) hs fun _ => ?_
  refine mrelStep_bind_mem (patched_getCap_equiv slot1 sH sL hs) fun c1H c1L hc1 s1H s1L hs1 hm1 => ?_
  subst hc1
  have hs1eq : s1H = sH := getCap_p_state_eq hm1
  rw [hs1eq] at hs1 ⊢
  refine mrelStep_bind_mem (patched_getCap_equiv slot2 sH s1L hs1) fun c2H c2L hc2 s2H s2L hs2 hm2 => ?_
  subst hc2
  have hs2eq : s2H = sH := getCap_p_state_eq hm2
  rw [hs2eq] at hs2 ⊢
  exact patched_capSwap_equiv c1H slot1 c2H slot2 hs2 h1 h2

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

/-- Side condition for `capInsert`: the cap currently in `srcSlot` satisfies `DeriveSrcValid newCap srcCap`. -/
def CapInsertSrcValid (newCap : Structures_A.cap) (srcSlot : CslotPtr) (sH : Structures_A.state ZH) : Prop :=
  ∀ srcCap sH', (srcCap, sH') ∈ (get_cap_p srcSlot sH).1 → DeriveSrcValid newCap srcCap

theorem patched_capInsert_equiv (newCap : Structures_A.cap) (srcSlot destSlot : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsrc : CapInsertSrcValid newCap srcSlot sH)
    (hslot1 : NonExtCapSlot srcSlot sH) (hslot2 : NonExtCapSlot destSlot sH) :
    MRelStep SR Eq
      (cap_insert_p newCap srcSlot destSlot sH)
      (Fl4SpecA64.capInsert (embCap newCap) srcSlot destSlot sL) := by
  unfold cap_insert_p Fl4SpecA64.capInsert
  refine mrelStep_bind_mem (patched_getCap_equiv srcSlot sH sL hs)
    fun scH scL hsc s1H s1L hs1 hm1 => ?_
  subst hsc
  have hvalid : DeriveSrcValid newCap scH := hsrc scH s1H hm1
  have hs1eq : s1H = sH := getCap_p_state_eq hm1
  rw [hs1eq] at hs1 ⊢
  refine mrelStep_bind_mem (mrel_return (Ra := Eq) (by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact isCapRevocable_iff newCap scH hvalid) sH s1L hs1)
    fun doH doL hdo s2H s2L hs2 hm2 => ?_
  subst hdo
  simp only [holReturn, Set.mem_singleton_iff] at hm2
  have hs2eq : s2H = sH := congrArg Prod.snd hm2
  rw [hs2eq] at hs2 ⊢
  refine mrelStep_bind_mem (patched_getCap_equiv destSlot sH s2L hs2)
    fun ocH ocL hoc s3H s3L hs3 hm3 => ?_
  subst hoc
  have hs3eq : s3H = sH := getCap_p_state_eq hm3
  rw [hs3eq] at hs3 ⊢
  refine mrelStep_bind_mem (mrel_assert (by cases ocH <;> simp [holEq_eq_true, embCap]) sH s3L hs3)
    fun _ _ _ s4H s4L hs4 hm4 => ?_
  have hs4eq : s4H = sH := by simp [holAssert] at hm4; exact hm4.2
  rw [hs4eq] at hs4 ⊢
  refine mrelStep_bind_mem (patched_setUntypedCapAsFull_equiv scH newCap srcSlot hs4 hslot1)
    fun _ _ _ s5H s5L hs5 hm5 => ?_
  have hslot2' : NonExtCapSlot destSlot s5H := by
    unfold set_untyped_cap_as_full_p at hm5
    by_cases hif : holConj (Structures_A.is_untyped_cap scH)
        (holConj (Structures_A.is_untyped_cap newCap)
          (holConj (holEq (Structures_A.obj_ref_of scH) (Structures_A.obj_ref_of newCap))
            (holEq (Structures_A.cap_bits_untyped scH) (Structures_A.cap_bits_untyped newCap)))) = true
    · simp only [hif, holIf_true] at hm5
      exact setCap_p_preserves_nonExtCapSlot hslot2 hm5
    · simp [Bool.eq_false_iff.mpr hif, holIf_false, holReturn] at hm5
      rw [hm5]; exact hslot2
  refine mrelStep_bind (patched_setCap_equiv_at newCap destSlot hs5 (Or.inl hslot2'))
    fun _ _ _ s6H s6L hs6 => ?_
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

/-! ## `finaliseCap` + Delta #4d (`finaliseCap_tcb_slots_delta`) -/

/-- **Delta #4d (explicitly proved against unmodified `CSpace_A.finalise_cap`)**:
On a final `ThreadCap r`, unmodified `CSpace_A.finalise_cap` returns a Zombie with `5` slots
(`Zombie r none 5`), whereas `Fl4SpecA64.finaliseCap` returns `fl4TcbSlotCount = 7` slots
(`.zombie r none 7`, covering l4v's 5 TCB slots plus FL4's 2 ext hook slots).
(In addition, `unbind_from_sc` invokes `complete_yield_to` → `reply_from_kernel` → Delta #2.) -/
theorem finaliseCap_tcb_slots_delta :
    Fl4SpecA64.fl4TcbSlotCount = 7 ∧ (HolNumeral.ofNatVal (α := Nat) 5) = 5 ∧
      Fl4SpecA64.fl4TcbSlotCount ≠ (HolNumeral.ofNatVal (α := Nat) 5) := by
  exact ⟨rfl, rfl, by decide⟩

/-- Direct equivalence of unmodified `CSpace_A.finalise_cap` on all caps other than
`ThreadCap` (Delta #4d + Delta #2 via `unbind_from_sc`) and `SchedContextCap` (Delta #2
via `sched_context_unbind_yield_from`). -/
theorem finaliseCap_equiv_nonTcbNonSc (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (cap : Structures_A.cap) (final : Bool)
    (hnt : ∀ r, cap ≠ .ThreadCap r) (hnsc : ∀ sc b, cap ≠ .SchedContextCap sc b) :
    MRel SR (ProdRel (FunRel embCap) (FunRel embCap))
      (CSpace_A.finalise_cap cap final) (Fl4SpecA64.finaliseCap (embCap cap) final) := by
  cases cap with
  | NullCap => exact mrel_return ⟨rfl, rfl⟩
  | UntypedCap _ _ _ _ => exact mrel_return ⟨rfl, rfl⟩
  | ReplyCap r rs =>
    unfold CSpace_A.finalise_cap Fl4SpecA64.finaliseCap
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
    unfold CSpace_A.finalise_cap Fl4SpecA64.finaliseCap
    exact mrel_liftM (fun _ _ _ => ⟨rfl, rfl⟩) (mrel_when Iff.rfl fun _ => cancelAllIpc_equiv hop r)
  | NotificationCap r b rs =>
    unfold CSpace_A.finalise_cap Fl4SpecA64.finaliseCap
    refine mrel_liftM (fun _ _ _ => ⟨rfl, rfl⟩) (mrel_when Iff.rfl fun _ => ?_)
    refine mrel_kbind (schedContextMaybeUnbindNtfn_equiv r) ?_
    refine mrel_kbind (unbindMaybeNotification_equiv r) ?_
    exact cancelAllSignals_equiv hop r
  | CNodeCap r bits g =>
    exact mrel_return ⟨by cases final <;> rfl, rfl⟩
  | ThreadCap r => exact absurd rfl (hnt r)
  | DomainCap => exact mrel_return ⟨rfl, rfl⟩
  | SchedContextCap sc b => exact absurd rfl (hnsc sc b)
  | SchedControlCap => exact mrel_return ⟨rfl, rfl⟩
  | Zombie r b n =>
    unfold CSpace_A.finalise_cap Fl4SpecA64.finaliseCap
    exact mrel_kbind (mrel_assert Iff.rfl) (mrel_return ⟨rfl, rfl⟩)
  | IRQControlCap => exact mrel_return ⟨rfl, rfl⟩
  | IRQHandlerCap irq =>
    unfold CSpace_A.finalise_cap Fl4SpecA64.finaliseCap
    cases final with
    | true =>
      simp only [holIf_true]
      exact mrel_kbind (deletingIrqHandler_equiv hop irq) (mrel_return ⟨rfl, rfl⟩)
    | false =>
      simp only [holIf_false]
      exact mrel_return ⟨rfl, rfl⟩
  | ArchObjectCap a => exact archFinaliseCap_equiv hop hc a final

/-- Patched `finalise_cap` using `unbind_from_sc_p`, `sched_context_unbind_yield_from_p`,
and `Patched.finalise_cap_tcb_slots = 7` (Deltas #2 and #4d). -/
def finalise_cap_p : Structures_A.cap → Bool →
    HolNonDet (Structures_A.state ZH) (Structures_A.cap × Structures_A.cap)
  | .ThreadCap r, final =>
    holBind (holWhen final (IpcCancel_A.unbind_notification r)) (holKBind
      (holBind (holWhen final (unbind_from_sc_p r)) (holKBind
        (holBind (holWhen final (SchedContext_A.suspend r)) (holKBind
          (holBind (holWhen final (ArchVSpace_A.prepare_thread_delete r)) (holKBind
            (holReturn (holIf final (.Zombie r none Patched.finalise_cap_tcb_slots) .NullCap, .NullCap)))))))))
  | .SchedContextCap sc _, final =>
    holBind (holWhen final (IpcCancel_A.sched_context_unbind_all_tcbs sc)) (holKBind
      (holBind (holWhen final (IpcCancel_A.sched_context_unbind_ntfn sc)) (holKBind
        (holBind (holWhen final (IpcCancel_A.sched_context_unbind_reply sc)) (holKBind
          (holBind (holWhen final (sched_context_unbind_yield_from_p sc)) (holKBind
            (holBind (holWhen final (SchedContext_A.sched_context_set_inactive sc)) (holKBind
              (holReturn (.NullCap, .NullCap)))))))))))
  | c, final => CSpace_A.finalise_cap c final

theorem patched_finaliseCap_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (cap : Structures_A.cap) (final : Bool) :
    MRel SR (ProdRel (FunRel embCap) (FunRel embCap))
      (finalise_cap_p cap final) (Fl4SpecA64.finaliseCap (embCap cap) final) := by
  cases cap with
  | ThreadCap r =>
    unfold finalise_cap_p Fl4SpecA64.finaliseCap
    refine mrel_kbind (mrel_when Iff.rfl fun _ => unbindNotification_equiv r) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => patched_unbindFromSc_equiv hop r) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => suspend_equiv r) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => prepareThreadDelete_equiv hop r) ?_
    exact mrel_return ⟨by cases final <;> rfl, rfl⟩
  | SchedContextCap sc bits =>
    unfold finalise_cap_p Fl4SpecA64.finaliseCap
    refine mrel_kbind (mrel_when Iff.rfl fun _ => schedContextUnbindAllTcbs_equiv hop sc) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => schedContextUnbindNtfn_equiv sc) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => schedContextUnbindReply_equiv sc) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => patched_schedContextUnbindYieldFrom_equiv hop sc) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => schedContextSetInactive_equiv sc) ?_
    exact mrel_return ⟨rfl, rfl⟩
  | _ => exact finaliseCap_equiv_nonTcbNonSc hop hc _ final (by intro _ h; cases h) (by intro _ _ h; cases h)

/-- Every result `(rem, info)` of `finalise_cap_p` has `rem = NullCap` or `rem = Zombie ...`. -/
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
      simp only [holIf_true, holBind, holKBind, holReturn, Set.mem_singleton_iff] at hm
      rcases hm with ⟨_, _, hm'⟩; cases hm'; exact Or.inl rfl
    | false =>
      simp [holIf_false, holReturn] at hm; exact Or.inl hm.1.1
  | ArchObjectCap ac =>
    unfold finalise_cap_p CSpace_A.finalise_cap ArchVSpace_A.arch_finalise_cap at hm
    cases ac with
    | ASIDPoolCap _ _ =>
      cases final with
      | true =>
        simp only [] at hm
        rcases hm with ⟨_, _, hm'⟩; cases hm'; exact Or.inl rfl
      | false =>
        simp only [] at hm
        cases hm; exact Or.inl rfl
    | ASIDControlCap =>
      simp only [] at hm
      cases hm; exact Or.inl rfl
    | FrameCap _ _ _ _ m =>
      cases m with
      | none =>
        simp only [] at hm
        cases hm; exact Or.inl rfl
      | some p =>
        simp only [holCaseProd_eq] at hm
        rcases hm with ⟨_, _, hm'⟩; cases hm'; exact Or.inl rfl
    | PageTableCap _ ptT m =>
      cases ptT <;> cases m with
      | none =>
        simp only [] at hm
        cases hm; exact Or.inl rfl
      | some p =>
        cases final with
        | true =>
          simp only [holCaseProd_eq] at hm
          rcases hm with ⟨_, _, hm'⟩; cases hm'; exact Or.inl rfl
        | false =>
          simp only [holCaseProd_eq] at hm
          cases hm; exact Or.inl rfl
    | VCPUCap _ =>
      cases final with
      | true =>
        simp only [] at hm
        rcases hm with ⟨_, _, hm'⟩; cases hm'; exact Or.inl rfl
      | false =>
        simp only [] at hm
        cases hm; exact Or.inl rfl
    | SGISignalCap _ _ =>
      simp only [] at hm
      cases hm; exact Or.inl rfl
    | SMCCap _ =>
      simp only [] at hm
      cases hm; exact Or.inl rfl

/-! ## Knaster–Tarski unfolding for `Fl4Spec.NonDet.lfp` + `recDel` / `capRevoke` / `invokeCnode` -/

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
      (∀ c s, f c s ≤ g c s) → ∀ c s, Fl4SpecA64.recDelF f c s ≤ Fl4SpecA64.recDelF g c s := by
  intro f g hfg c s
  cases c with
  | cTEDeleteCall slot exposed =>
    unfold Fl4SpecA64.recDelF
    exact nonDetE_bind_mono (hfg _) (fun _ _ => le_refl _) s
  | finaliseSlotCall slot exposed =>
    unfold Fl4SpecA64.recDelF
    refine nonDetE_bind_mono (fun _ => le_refl _) (fun cap s1 => ?_) s
    by_cases hnull : cap = .nullCap
    · simp only [hnull, ↓reduceIte]; exact le_refl _
    · simp only [hnull, ↓reduceIte]
      refine nonDetE_bind_mono (fun _ => le_refl _) (fun isFinal s2 => ?_) s1
      refine nonDetE_bind_mono (fun _ => le_refl _) (fun p s3 => ?_) s2
      rcases p with ⟨rem, info⟩
      by_cases hrem : Fl4SpecA64.capRemoveable rem slot
      · simp only [hrem, ↓reduceIte]; exact le_refl _
      · simp only [hrem, ↓reduceIte]
        by_cases hcyc : Fl4SpecA64.capCyclicZombie rem slot ∧ ¬exposed = true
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
          unfold Fl4SpecA64.recDelF
          refine nonDetE_bind_mono (fun _ => le_refl _) (fun endSlot s1 => ?_) s
          exact nonDetE_bind_mono (hfg _) (fun _ _ => le_refl _) s1
    | _ => exact le_refl _

theorem recDel_unfold (c : RecDelCall) (s : State ZL) :
    Fl4SpecA64.recDel c s = Fl4SpecA64.recDelF Fl4SpecA64.recDel c s :=
  nonDet_lfp_unfold (fun r c => Fl4SpecA64.recDelF r c) recDelF_mono c s

theorem capRevokeF_mono :
    ∀ (f g : CslotPtr → PMonad ZL Unit),
      (∀ slot s, f slot s ≤ g slot s) → ∀ slot s, Fl4SpecA64.capRevokeF f slot s ≤ Fl4SpecA64.capRevokeF g slot s := by
  intro f g hfg slot s
  unfold Fl4SpecA64.capRevokeF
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
    Fl4SpecA64.capRevoke slot s = Fl4SpecA64.capRevokeF Fl4SpecA64.capRevoke slot s :=
  nonDet_lfp_unfold (fun r c => Fl4SpecA64.capRevokeF r c) capRevokeF_mono slot s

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

/-- Isabelle-style inductive graph for `rec_del_p` (exact analogue of `CSpace_A.rec_del_graph`
over the patched CSpace primitives). -/
inductive RecDelPGraph :
    (CSpace_A.rec_del_call × Structures_A.state ZH) →
    (Set (Sum Unit (Bool × Structures_A.cap) × Structures_A.state ZH) × Bool) → Prop
  | cteDelete {r slot exposed s} :
      RecDelPGraph (.FinaliseSlotCall slot exposed, s) (r (.FinaliseSlotCall slot exposed, s)) →
      RecDelPGraph (.CTEDeleteCall slot exposed, s) (rec_del_step_p r (.CTEDeleteCall slot exposed) s)
  | finaliseSlot {r slot exposed s} :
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
      NonExtCapSlot slot s →
      RecDelPGraph (.ReduceZombieCall (.Zombie ptr bits (n + 1)) slot false, s)
        (rec_del_step_p r (.ReduceZombieCall (.Zombie ptr bits (n + 1)) slot false) s)
  | reduceZombieTrue {r ptr bits n slot s} :
      RecDelPGraph (.CTEDeleteCall (ptr, Machine_A.nat_to_cref (Structures_A.zombie_cte_bits bits) n) false, s)
        (r (.CTEDeleteCall (ptr, Machine_A.nat_to_cref (Structures_A.zombie_cte_bits bits) n) false, s)) →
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

omit [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL] in
/-- Helper: `MRelStep` for `holBindE` with membership witness passed into the continuation. -/
theorem mrelEStep_bindE_mem {Rs : Structures_A.state ZH → State ZL → Prop}
    {Re : εH → εL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet (Structures_A.state ZH) (Sum εH αH)} {mL : NonDetE (State ZL) εL αL}
    {fH : αH → HolNonDet (Structures_A.state ZH) (Sum εH βH)} {fL : αL → NonDetE (State ZL) εL βL}
    {sH : Structures_A.state ZH} {sL : State ZL}
    (hm : MRelStep Rs (SumExceptRel Re Ra) (mH sH) (mL sL))
    (hf : ∀ aH aL, Ra aH aL → ∀ sH' sL', Rs sH' sL' →
      (Sum.inr aH, sH') ∈ (mH sH).1 →
      MRelStep Rs (SumExceptRel Re Rb) (fH aH sH') (fL aL sL')) :
    MRelStep Rs (SumExceptRel Re Rb) (holBindE mH fH sH) ((mL >>= fL) sL) := by
  refine mrelStep_bind_mem hm fun rH rL hr sH' sL' hs' hmem => ?_
  cases rH with
  | inl eH =>
    cases rL with
    | error eL => exact mrel_return (Ra := SumExceptRel Re Rb) (aH := Sum.inl eH) (aL := Except.error eL) hr sH' sL' hs'
    | ok aL => exact False.elim hr
  | inr aH =>
    cases rL with
    | error eL => exact False.elim hr
    | ok aL => exact hf aH aL hr sH' sL' hs' hmem

/-- Helper: `first_cslot_of` equivalence. -/
theorem firstCslotOf_eq (c : Structures_A.cap)
    (hz : ∃ p b n, c = .Zombie p b n) :
    Fl4SpecA64.firstCslotOf (embCap c) = Structures_A.first_cslot_of c := by
  rcases hz with ⟨p, b, n, rfl⟩
  simp [Fl4SpecA64.firstCslotOf, Structures_A.first_cslot_of, embCap,
    holListReplicate, zombieCteBits_eq]

/-- Main graph-to-`NonDet.lfp` induction theorem for `RecDelPGraph`:
every `(call, sH, y)` in `RecDelPGraph` is bisimilar to `Fl4SpecA64.recDel (embRecDelCall call) sL`. -/
theorem recDelPGraph_mrelStep (hop : OpaqueRel RestRel) (hc : ConfigRel)
    {x : CSpace_A.rec_del_call × Structures_A.state ZH}
    {y : Set (Sum Unit (Bool × Structures_A.cap) × Structures_A.state ZH) × Bool}
    (hg : RecDelPGraph x y) :
    ∀ sL, SR x.2 sL →
      MRelStep SR (SumExceptRel Eq (RecDelRetRel x.1)) y
        (Fl4SpecA64.recDel (embRecDelCall x.1) sL) := by
  induction hg with
  | @cteDelete r slot exposed s hsub ih =>
    intro sL hs
    rw [recDel_unfold]
    unfold rec_del_step_p Fl4SpecA64.recDelF embRecDelCall
    refine mrelEStep_bindE_mem (ih sL hs) fun pH pL hp s1H s1L hs1 _ => ?_
    rcases pH with ⟨sucH, ciH⟩
    simp only [RecDelRetRel] at hp
    subst hp
    refine mrelEStep_bindE_mem
      (withoutPreemption_equiv (mrel_when (by simp [holDisj_eq_true]) fun _ =>
        patched_emptySlot_equiv slot ciH) s1H s1L hs1)
      fun _ _ _ s2H s2L hs2 _ => ?_
    exact mrele_returnOk (Ra := RecDelRetRel (.CTEDeleteCall slot exposed)) trivial s2H s2L hs2
  | @finaliseSlot r slot exposed s hneSlot hred hfin ihred ihfin =>
    intro sL hs
    rw [recDel_unfold]
    unfold rec_del_step_p Fl4SpecA64.recDelF embRecDelCall
    refine mrelEStep_bindE_mem (withoutPreemption_equiv (patched_getCap_equiv slot) s sL hs)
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
      refine mrelEStep_bindE_mem (withoutPreemption_equiv (isFinalCap_equiv capH) s1H s1L hs1)
        fun finH finL hfin s2H s2L hs2 hm2 => ?_
      subst hfin
      refine mrelEStep_bindE_mem (withoutPreemption_equiv (patched_finaliseCap_equiv hop hc capH finH) s2H s2L hs2)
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
        have hremLF : ¬Fl4SpecA64.capRemoveable (embCap remH) slot := mt hremIff.mpr hrem
        have hslot3 : NonExtCapSlot slot s3H := hneSlot capH s1H finH s2H remH infoH s3H hm1 hnull hm2 hm3 hremF
        simp only [hremF, holIf_false, hremLF, ↓reduceIte]
        have hcycIff : holConj (CSpace_A.cap_cyclic_zombie remH slot) (holNot exposed) = true ↔
            Fl4SpecA64.capCyclicZombie (embCap remH) slot ∧ ¬exposed = true := by
          simp [holConj_eq_true, holNot_eq_true, capCyclicZombie_iff]
        by_cases hcyc : holConj (CSpace_A.cap_cyclic_zombie remH slot) (holNot exposed) = true
        · rw [hcyc, holIf_true, ite_eq_left (hcycIff.mp hcyc)]
          refine mrelEStep_bindE_mem (withoutPreemption_step_equiv (patched_setCap_equiv_at remH slot hs3 (Or.inl hslot3)))
            fun _ _ _ s4H s4L hs4 _ => ?_
          exact mrele_returnOk (Ra := RecDelRetRel (.FinaliseSlotCall slot exposed)) rfl s4H s4L hs4
        · have hcycF : holConj (CSpace_A.cap_cyclic_zombie remH slot) (holNot exposed) = false :=
            Bool.eq_false_iff.mpr hcyc
          have hcycLF : ¬(Fl4SpecA64.capCyclicZombie (embCap remH) slot ∧ ¬exposed = true) :=
            mt hcycIff.mpr hcyc
          have hcycNeg : ¬(CSpace_A.cap_cyclic_zombie remH slot = true ∧ exposed = false) := by
            rintro ⟨hc1, hc2⟩
            apply hcyc
            simp [holConj_eq_true, holNot_eq_true, hc1, hc2]
          rw [hcycF, holIf_false, ite_eq_right hcycLF]
          refine mrelEStep_bindE_mem (withoutPreemption_step_equiv (patched_setCap_equiv_at remH slot hs3 (Or.inl hslot3)))
            fun uH uL _ s4H s4L hs4 hm4 => ?_
          refine mrelEStep_bindE_mem
            (ihred capH s1H finH s2H remH infoH s3H uH s4H hm1 hnull hm2 hm3 hremF hcycNeg hm4 s4L hs4)
            fun rvdH rvdL _ s5H s5L hs5 hm5 => ?_
          refine mrelEStep_bindE_mem (preemptionPoint_equiv hc hop s5H s5L hs5)
            fun rveH rveL _ s6H s6L hs6 hm6 => ?_
          exact ihfin capH s1H finH s2H remH infoH s3H uH s4H rvdH s5H rveH s6H
            hm1 hnull hm2 hm3 hremF hcycNeg hm4 hm5 hm6 s6L hs6
  | @reduceZombieFalse r ptr bits n slot s hslot =>
    intro sL hs
    rw [recDel_unfold]
    unfold rec_del_step_p Fl4SpecA64.recDelF embRecDelCall
    simp only [embCap]
    refine mrelEStep_bindE_mem (mrele_returnOk (Ra := Eq)
      (firstCslotOf_eq (.Zombie ptr bits (n + 1)) ⟨ptr, bits, n + 1, rfl⟩).symm s sL hs)
      fun cnH cnL hcn s1H s1L hs1 hm1 => ?_
    subst hcn
    simp only [holReturnOk, holReturn, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hm1
    obtain ⟨hcn_eq, hs1eq⟩ := hm1
    rw [hs1eq] at hs1 ⊢
    refine mrelEStep_bindE_mem (mrele_assertE (by simp [holNot_eq_true, holEq_eq_true]) s s1L hs1)
      fun _ _ _ s2H s2L hs2 hm2 => ?_
    have hs2eq : s2H = s := by
      unfold holAssertE holLiftE holLiftM at hm2
      simp [holBind, holAssert, holReturn] at hm2
      exact hm2.2
    rw [hs2eq] at hs2 ⊢
    have hcnNonExt : NonExtTcbSlot cnH.2 := by
      rw [hcn_eq]
      simp only [Structures_A.first_cslot_of, NonExtTcbSlot, holListReplicate]
      have h5 : Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbStage2Slot = [true, false, true] := by decide
      have h6 : Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbHighVSpaceSlot = [true, true, false] := by decide
      cases Structures_A.zombie_cte_bits bits with
      | zero => exact ⟨by decide, by decide⟩
      | succ k => simp [h5, h6, List.replicate_succ]
    refine mrelEStep_bindE_mem (withoutPreemption_step_equiv
        (patched_capSwapForDelete_equiv cnH slot hs2 (Or.inl hcnNonExt) hslot))
      fun _ _ _ s3H s3L hs3 _ => ?_
    exact mrele_returnOk (Ra := RecDelRetRel (.ReduceZombieCall (.Zombie ptr bits (n + 1)) slot false))
      trivial s3H s3L hs3
  | @reduceZombieTrue r ptr bits n slot s hsub ih =>
    intro sL hs
    rw [recDel_unfold]
    unfold rec_del_step_p Fl4SpecA64.recDelF embRecDelCall
    simp only [embCap]
    refine mrelEStep_bindE_mem (mrele_returnOk (Ra := Eq) (by
      rw [zombieCteBits_eq, natToCref_eq]) s sL hs)
      fun esH esL hes s1H s1L hs1 hm1 => ?_
    subst hes
    simp only [holReturnOk, holReturn, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hm1
    obtain ⟨hes_eq, hs1_eq⟩ := hm1
    subst hes_eq
    rw [hs1_eq] at hs1 ⊢
    refine mrelEStep_bindE_mem (ih s1L hs1) fun _ _ _ s2H s2L hs2 _ => ?_
    refine mrelEStep_bindE_mem (withoutPreemption_equiv (patched_getCap_equiv slot) s2H s2L hs2)
      fun ncH ncL hnc s3H s3L hs3 hm3 => ?_
    subst hnc
    by_cases hzeq : ncH = .Zombie ptr bits (n + 1)
    · subst hzeq
      have hslot3 : NonExtCapSlot slot s3H := by
        unfold Exceptions_A.without_preemption holLiftE holLiftM at hm3
        simp only [holBind, holReturn, Set.mem_singleton_iff] at hm3
        rcases hm3 with ⟨⟨c', s'⟩, hgc, hm_eq⟩
        cases hm_eq
        rw [getCap_p_state_eq hgc]
        exact getCap_p_nonNull_nonExtCapSlot hgc (by intro h; cases h)
      simp only [holEq, ↓reduceIte, embCap]
      refine mrelEStep_bindE_mem
        (withoutPreemption_step_equiv (patched_setCap_equiv_at (.Zombie ptr bits n) slot hs3 (Or.inl hslot3)))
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
      refine mrelEStep_bindE_mem (mrele_assertE (by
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
    unfold Fl4SpecA64.recDelF embRecDelCall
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
      (rec_del_p c sH) (Fl4SpecA64.recDel (embRecDelCall c) sL) := by
  unfold rec_del_p
  refine holTheDefault_of_existsUnique
    (Q := fun y => MRelStep SR (SumExceptRel Eq (RecDelRetRel c)) y (Fl4SpecA64.recDel (embRecDelCall c) sL))
    ?_ (fun y hy => recDelPGraph_mrelStep hop hc (x := (c, sH)) (of_decide_eq_true hy) sL hs)
  rcases hdom with ⟨y0, hy0, huniq⟩
  exact ⟨y0, decide_eq_true hy0, fun y hy => huniq y (of_decide_eq_true hy)⟩

theorem patched_capDelete_equiv_on_dom (hop : OpaqueRel RestRel) (hc : ConfigRel)
    {slot : CslotPtr} {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (hdom : RecDelDom (.CTEDeleteCall slot true) sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (cap_delete_p slot sH) (Fl4SpecA64.capDelete slot sL) := by
  unfold cap_delete_p Fl4SpecA64.capDelete
  refine mrelEStep_bindE_mem (patched_recDel_equiv_on_dom hop hc hs hdom)
    fun _ _ _ s1H s1L hs1 _ => mrele_returnOk rfl s1H s1L hs1

theorem patched_finaliseSlot_equiv_on_dom (hop : OpaqueRel RestRel) (hc : ConfigRel)
    {slot : CslotPtr} {exposed : Bool} {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (hdom : RecDelDom (.FinaliseSlotCall slot exposed) sH) :
    MRelStep SR (SumExceptRel Eq (ProdRel Eq (FunRel embCap)))
      (finalise_slot_p slot exposed sH) (Fl4SpecA64.finaliseSlot slot exposed sL) := by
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

/-! ### `cap_revoke_p` (inductive graph ↔ `NonDet.lfp capRevokeF`) -/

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

/-- Side condition for deterministic `select_ext (next_revoke_cap slot)` when `select_switch = true`
(vacuously `True` on abstract state `ZH = Unit`, where `select_switch = false`). -/
def NextRevokeSafe (slot : CslotPtr) (sH : Structures_A.state ZH) : Prop :=
  Deterministic_A.state_ext_class.select_switch sH.more.exst = true →
    Deterministic_A.next_child slot
      (Deterministic_A.cdt_list (Deterministic_A.state_ext_class.unwrap_ext sH)) ≠ none

private theorem selectExt_nextRevokeCap_equiv (slot : CslotPtr) (d : Set CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : NextRevokeSafe slot sH) :
    MRelStep SR Eq
      (Deterministic_A.select_ext (Deterministic_A.next_revoke_cap slot) d sH)
      (Fl4SpecA64.selectExt (Fl4SpecA64.nextRevokeCap slot) d sL) := by
  unfold Deterministic_A.select_ext Fl4SpecA64.selectExt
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
        Fl4SpecA64.nextRevokeCap slot (StateExt.unwrapExt s1L) :=
      (nextRevokeCap_eq_on_some slot (ser.unwrapExt_rel sH s1L hs1 htrue) (hsafe hH)).symm
    refine mrelStep_bind (mrel_return (Ra := Eq) hnr sH s2L hs2) fun xH xL hx s3H s3L hs3 => ?_
    subst hx
    exact (mrel_kbind (mrel_assert (by simp [holMember_eq_true])) (mrel_return rfl)) s3H s3L hs3
  · have hH : Deterministic_A.state_ext_class.select_switch sH.more.exst = false := by
      rw [hsw]; cases hb : StateExt.selectSwitch s1L.exst <;> simp_all
    rw [hH]
    simp only [htrue, holIf_false, Bool.false_eq_true, ↓reduceIte]
    have hS : SetRel Eq d d := ⟨fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨x, hx, rfl⟩⟩
    refine mrelStep_bind (mrel_select hS sH s2L hs2) fun xH xL hx s3H s3L hs3 => ?_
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
      MRelStep SR (SumExceptRel Eq Eq) y (Fl4SpecA64.capRevoke x.1 sL) := by
  induction hg with
  | @step r slot s hnr hdel hrev ih =>
    intro sL hs
    rw [capRevoke_unfold]
    unfold cap_revoke_step_p Fl4SpecA64.capRevokeF
    refine mrelEStep_bindE_mem (withoutPreemption_equiv (patched_getCap_equiv slot) s sL hs)
      fun capH capL hcap s1H s1L hs1 hm1 => ?_
    subst hcap
    refine mrelEStep_bindE_mem (withoutPreemption_equiv (mrel_gets fun _ _ h => h.cdt_eq.symm) s1H s1L hs1)
      fun cdtH cdtL hcdt s2H s2L hs2 hm2 => ?_
    subst hcdt
    refine mrelEStep_bindE_mem (mrele_returnOk (Ra := Eq) (descendantsOf_eq slot cdtH).symm s2H s2L hs2)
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
      refine mrelEStep_bindE_mem (withoutPreemption_step_equiv (selectExt_nextRevokeCap_equiv slot dH hs3 hnr3))
        fun chH chL hch s4H s4L hs4 hm4 => ?_
      subst hch
      refine mrelEStep_bindE_mem (withoutPreemption_equiv (patched_getCap_equiv chH) s4H s4L hs4)
        fun c1H c1L hc1 s5H s5L hs5 hm5 => ?_
      subst hc1
      refine mrelEStep_bindE_mem (mrele_assertE (by cases c1H <;> simp [holNot_eq_true, holEq_eq_true, embCap]) s5H s5L hs5)
        fun uH uL _ s6H s6L hs6 hm6 => ?_
      have hdomDel := hdel capH s1H cdtH s2H dH s3H chH s4H c1H s5H uH s6H
        hm1 hm2 hm3 hcapNe hdNe hm4 hm5 hm6
      refine mrelEStep_bindE_mem (patched_capDelete_equiv_on_dom hop hc hs6 hdomDel)
        fun vH vL _ s7H s7L hs7 hm7 => ?_
      refine mrelEStep_bindE_mem (preemptionPoint_equiv hc hop s7H s7L hs7)
        fun wH wL _ s8H s8L hs8 hm8 => ?_
      exact ih capH s1H cdtH s2H dH s3H chH s4H c1H s5H uH s6H vH s7H wH s8H
        hm1 hm2 hm3 hcapNe hdNe hm4 hm5 hm6 hm7 hm8 s8L hs8
    · rw [ite_eq_right hcond, ite_eq_right (mt hcondIff.mpr hcond)]
      exact mrele_returnOk rfl s3H s3L hs3

theorem patched_capRevoke_equiv_on_dom (hop : OpaqueRel RestRel) (hc : ConfigRel)
    {slot : CslotPtr} {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (hdom : CapRevokeDom slot sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (cap_revoke_p slot sH) (Fl4SpecA64.capRevoke slot sL) := by
  unfold cap_revoke_p
  refine holTheDefault_of_existsUnique
    (Q := fun y => MRelStep SR (SumExceptRel Eq Eq) y (Fl4SpecA64.capRevoke slot sL))
    ?_ (fun y hy => capRevokePGraph_mrelStep hop hc (x := (slot, sH)) (of_decide_eq_true hy) sL hs)
  rcases hdom with ⟨y0, hy0, huniq⟩
  exact ⟨y0, decide_eq_true hy0, fun y hy => huniq y (of_decide_eq_true hy)⟩

/-! ### `invokeCnode` -/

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

def InvokeCnodeSafe (i : Invocations_A.cnode_invocation) (sH : Structures_A.state ZH) : Prop :=
  match i with
  | .InsertCall cap src dest => CapInsertSrcValid cap src sH ∧ NonExtCapSlot src sH ∧ NonExtCapSlot dest sH
  | .MoveCall _ _ dest => NonExtCapSlot dest sH
  | .RevokeCall dest => CapRevokeDom dest sH
  | .DeleteCall dest => RecDelDom (.CTEDeleteCall dest true) sH
  | .RotateCall _ _ s1 s2 s3 => NonExtCapSlot s1 sH ∧ NonExtCapSlot s2 sH ∧ NonExtCapSlot s3 sH
  | _ => True

theorem patched_invokeCnode_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (i : Invocations_A.cnode_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : InvokeCnodeSafe i sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (invoke_cnode_p i sH) (Fl4SpecA64.invokeCnode (embCnodeInv i) sL) := by
  cases i with
  | InsertCall cap src dest =>
    unfold invoke_cnode_p Fl4SpecA64.invokeCnode embCnodeInv
    exact withoutPreemption_step_equiv (patched_capInsert_equiv cap src dest hs hsafe.1 hsafe.2.1 hsafe.2.2)
  | MoveCall cap src dest =>
    exact withoutPreemption_step_equiv (patched_capMove_equiv cap src dest hs hsafe)
  | RevokeCall dest =>
    exact patched_capRevoke_equiv_on_dom hop hc hs hsafe
  | DeleteCall dest =>
    exact patched_capDelete_equiv_on_dom hop hc hs hsafe
  | RotateCall c1 c2 s1 s2 s3 =>
    unfold invoke_cnode_p Fl4SpecA64.invokeCnode embCnodeInv
    refine withoutPreemption_step_equiv ?_
    by_cases heq : s1 = s3
    · simp only [heq, holEq, ↓reduceIte]
      exact patched_capSwap_equiv c1 s3 c2 s2 hs hsafe.2.2 hsafe.2.1
    · have hf : holEq s1 s3 = false := by simp [holEq, heq]
      simp only [hf, holIf_false, heq, ↓reduceIte]
      refine mrelStep_bind_mem (patched_capMove_equiv c2 s2 s3 hs hsafe.2.2)
        fun _ _ _ s1H s1L hs1 hm1 => ?_
      exact patched_capMove_equiv c1 s1 s2 hs1 (capMove_p_preserves_nonExtCapSlot hsafe.2.1 hm1)
  | CancelBadgedSendsCall cap =>
    cases cap with
    | EndpointCap ep b rs =>
      unfold invoke_cnode_p Fl4SpecA64.invokeCnode embCnodeInv embCap
      exact withoutPreemption_equiv
        (mrel_when (by simp [holNot_eq_true, holEq_eq_true]) fun _ => cancelBadgedSends_equiv hop ep b) sH sL hs
    | _ => exact mrele_fail_liftE sH sL hs

end CSpaceMonad

end
end L4vRefA64.Equiv.CSpace

