/-
Equivalence proofs for `Fl4SpecA64/Retype.lean` directly against unmodified
`L4vRefA64.Spec.{ArchRetype_A, ArchIpcCancel_A, Retype_A}`.

Includes:
- Exact equivalence of all `ArchRetype_A` and `ArchIpcCancel_A` definitions.
- Exact equivalence of `defaultCap`, `emptyCnode`, `defaultObject`, `detype`,
  `deleteObjects`, `getFreeRef`, `getFreeIndex`, `isDeviceUntypedCap`, `createCap`,
  `resetUntypedCap`.
- Exact equivalence of `objBitsApi`, `retypeRegion`, and `invokeUntyped` for all
  `type ≠ .NotificationObject`.
- **Delta #1d (`objBitsApi_ntfn_delta`)** and **Delta #1e (`retypeRegion_ntfn_delta`)**:
  explicit machine-checked delta theorems against unmodified `Retype_A` for
  `NotificationObject` (`ntfn_bits` 5 → 6, object stride `32` → `64` bytes).
-/
import L4vRefA64.Equiv.CSpaceAcc
import L4vRefA64.Equiv.Invocations

namespace L4vRefA64.Equiv.Retype

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Deterministic
open L4vRefA64.Equiv.Invocations
open L4vRefA64.Equiv.KHeap
open L4vRefA64.Equiv.CSpaceAcc
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## ArchRetype_A & ArchIpcCancel_A: Pure Helpers -/

theorem vsApiobjSize_eq (ty : Structures_A.apiobject_type)
    (h : match ty with
         | .ArchObject .SmallPageObj | .ArchObject .LargePageObj | .ArchObject .HugePageObj
         | .ArchObject .PageTableObj | .ArchObject .VSpaceObj => True
         | _ => False) :
    Fl4SpecA64.vsApiobjSize (embApiObjectType ty) = ArchRetype_A.vs_apiobj_size ty := by
  cases ty with
  | ArchObject a =>
    cases a with
    | SmallPageObj => exact pageBitsForSize_eq .ARMSmallPage
    | LargePageObj => exact pageBitsForSize_eq .ARMLargePage
    | HugePageObj => exact pageBitsForSize_eq .ARMHugePage
    | PageTableObj => exact tableSize_eq .NormalPT_T
    | VSpaceObj => exact tableSize_eq .VSRootPT_T
    | ASIDPoolObj => cases h
    | VCPUObj => cases h
  | _ => cases h

theorem emptyContext_eq :
    Fl4SpecA64.emptyContext = embUserContext ArchRetype_A.empty_context := by
  rfl

theorem initArchTcb_eq :
    Fl4SpecA64.initArchTcb = embArchTcb ArchRetype_A.init_arch_tcb := by
  rfl

theorem archGenObjRefs_eq (ac : Arch_Structs_A.arch_cap) :
    Fl4SpecA64.archGenObjRefs (embArchCap ac) = ∅ ∧
    ArchIpcCancel_A.arch_gen_obj_refs ac = ∅ :=
  ⟨rfl, rfl⟩

theorem archCapCleanupOpt_eq (ac : Arch_Structs_A.arch_cap) :
    Fl4SpecA64.archCapCleanupOpt (embArchCap ac) =
      embCap (ArchIpcCancel_A.arch_cap_cleanup_opt ac) := rfl

/-! ## Retype_A: Pure Helpers -/

theorem defaultCap_eq (ty : Structures_A.apiobject_type) (oref : ObjRef) (s : Nat) (dev : Bool) :
    Fl4SpecA64.defaultCap (embApiObjectType ty) oref s dev =
      embCap (Retype_A.default_cap ty oref s dev) := by
  cases ty with
  | Untyped => rfl
  | TCBObject => rfl
  | EndpointObject =>
    simp only [Fl4SpecA64.defaultCap, Retype_A.default_cap, embApiObjectType, embCap,
      HolCompleteLattice.holTop, HolZero.zeroVal]
    rw [embRightsSet_univ]
  | NotificationObject =>
    simp only [Fl4SpecA64.defaultCap, Retype_A.default_cap, embApiObjectType, embCap,
      holInsert_eq, HolCompleteLattice.holBot, HolZero.zeroVal]
    congr 1; ext x; rw [← embRights_unemb x]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      embRightsSet_mem, or_false]
    cases unembRights x <;> simp [embRights]
  | CapTableObject => rfl
  | SchedContextObject =>
    simp [Fl4SpecA64.defaultCap, Retype_A.default_cap, embApiObjectType, embCap,
      minSchedContextBits_eq, HolSub.subVal]
  | ReplyObject =>
    simp only [Fl4SpecA64.defaultCap, Retype_A.default_cap, embApiObjectType, embCap,
      holInsert_eq, HolCompleteLattice.holBot]
    congr 1; ext x; rw [← embRights_unemb x]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      embRightsSet_mem, or_false]
    cases unembRights x <;> simp [embRights]
  | ArchObject a =>
    simp [Fl4SpecA64.defaultCap, Retype_A.default_cap, embApiObjectType, embCap,
      archDefaultCap_eq]

theorem emptyCnode_eq (bits : Nat) :
    Fl4SpecA64.emptyCnode bits = embCnodeContents (Retype_A.empty_cnode bits) := by
  funext x
  unfold Fl4SpecA64.emptyCnode embCnodeContents Retype_A.empty_cnode
  simp only [holIf_eq, holEq_eq_true, holSize_list]
  split_ifs <;> rfl

theorem defaultObject_eq (hc : ConfigRel) (api : Structures_A.apiobject_type) (dev : Bool) (n : Nat) (d : Domain)
    (h : api ≠ .Untyped) :
    Fl4SpecA64.defaultObject (embApiObjectType api) dev n d =
      embKernelObject (Retype_A.default_object api dev n d) := by
  cases api with
  | Untyped => exact absurd rfl h
  | TCBObject =>
    simp [Fl4SpecA64.defaultObject, Retype_A.default_object, Structures_A.case_apiobject_type,
      embApiObjectType, embKernelObject, defaultTcb_eq]
  | EndpointObject => rfl
  | NotificationObject => rfl
  | CapTableObject =>
    simp [Fl4SpecA64.defaultObject, Retype_A.default_object, Structures_A.case_apiobject_type,
      embApiObjectType, embKernelObject, emptyCnode_eq]
  | SchedContextObject =>
    simp [Fl4SpecA64.defaultObject, Retype_A.default_object, Structures_A.case_apiobject_type,
      embApiObjectType, embKernelObject, defaultSchedContext_eq, minSchedContextBits_eq,
      HolSub.subVal]
  | ReplyObject => rfl
  | ArchObject a =>
    simp [Fl4SpecA64.defaultObject, Retype_A.default_object, Structures_A.case_apiobject_type,
      embApiObjectType, embKernelObject, defaultArchObject_eq hc]

theorem objBitsApi_eq_nonNtfn (hc : ConfigRel) (ty : Structures_A.apiobject_type) (sz : Nat)
    (h : ty ≠ .NotificationObject) :
    Fl4SpecA64.objBitsApi (embApiObjectType ty) sz = Retype_A.obj_bits_api ty sz := by
  cases ty with
  | Untyped => rfl
  | TCBObject => rfl
  | EndpointObject => rfl
  | NotificationObject => exact absurd rfl h
  | CapTableObject =>
    simp [Fl4SpecA64.objBitsApi, Retype_A.obj_bits_api, Structures_A.case_apiobject_type,
      embApiObjectType, slotBits_eq, HolAdd.addVal]
  | SchedContextObject => rfl
  | ReplyObject =>
    simp only [Fl4SpecA64.objBitsApi, Retype_A.obj_bits_api, Structures_A.case_apiobject_type,
      embApiObjectType]
    exact objBits_eq_nonNtfn (.Reply _) (by rintro n ⟨⟩)
  | ArchObject a =>
    simp only [Fl4SpecA64.objBitsApi, Retype_A.obj_bits_api, Structures_A.case_apiobject_type,
      embApiObjectType]
    rw [defaultArchObject_eq hc]
    exact objBits_eq_nonNtfn (.ArchObj _) (by rintro n ⟨⟩)

/-- **Delta #1d (`PORTING.md` — `ntfn_bits` 5→6 in `obj_bits_api`)**:
Unmodified `Retype_A.obj_bits_api .NotificationObject sz = 5`, whereas
`Fl4SpecA64.objBitsApi .notificationObject sz = 6`. -/
theorem objBitsApi_ntfn_delta (sz : Nat) :
    Retype_A.obj_bits_api .NotificationObject sz = 5 ∧
    Fl4SpecA64.objBitsApi .notificationObject sz = 6 := by
  constructor
  · simp [Retype_A.obj_bits_api, Structures_A.case_apiobject_type, Structures_A.obj_bits,
      Arch_Structs_A.ntfn_bits, HolNumeral.ofNatVal]
  · simp [Fl4SpecA64.objBitsApi, Fl4SpecA64.objBits, Fl4SpecA64.ntfnBits]

theorem getFreeRef_eq (base : ObjRef) (idx : Nat) :
    Fl4SpecA64.getFreeRef base idx = Retype_A.get_free_ref base idx := rfl

theorem getFreeIndex_eq (base free : ObjRef) :
    Fl4SpecA64.getFreeIndex base free = Retype_A.get_free_index base free := rfl

theorem isDeviceUntypedCap_eq (c : Structures_A.cap) :
    Fl4SpecA64.isDeviceUntypedCap (embCap c) = Retype_A.is_device_untyped_cap c := by
  cases c <;> rfl

theorem bitsOf_eq (c : Structures_A.cap) :
    Fl4SpecA64.bitsOf (embCap c) = Structures_A.bits_of c := by
  cases c <;> rfl

theorem freeIndexOf_eq' (c : Structures_A.cap) :
    Fl4SpecA64.freeIndexOf (embCap c) = Structures_A.free_index_of c := by
  cases c <;> rfl

theorem objRefOf_eq (c : Structures_A.cap) :
    Fl4SpecA64.objRefOf (embCap c) = Structures_A.obj_ref_of c := by
  cases c with
  | ArchObjectCap ac =>
    simp only [Fl4SpecA64.objRefOf, Structures_A.obj_ref_of, embCap, aobjRef_eq]
    cases Arch_Structs_A.aobj_ref ac <;> rfl
  | _ => rfl

/-! ## Monadic Operations (`ArchRetype_A`, `ArchIpcCancel_A`, `Retype_A`) -/

section RetypeMonad

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem reserveRegion_equiv (ptr : ObjRef) (len : Nat) (isKernel : Bool) :
    MRel SR Eq
      (ArchRetype_A.reserve_region ptr len isKernel)
      (Fl4SpecA64.reserveRegion ptr len isKernel) :=
  mrel_return rfl

theorem archPostCapDeletion_equiv (ac : Arch_Structs_A.arch_cap) :
    MRel SR Eq
      (ArchIpcCancel_A.arch_post_cap_deletion ac)
      (Fl4SpecA64.archPostCapDeletion (embArchCap ac)) :=
  mrel_return rfl

theorem archPostResetUntyped_equiv (hop : OpaqueRel RestRel) (isDevice : Bool) (sz : Nat) :
    MRel SR Eq
      (ArchRetype_A.arch_post_reset_untyped isDevice sz)
      (Fl4SpecA64.archPostResetUntyped isDevice sz) := by
  unfold ArchRetype_A.arch_post_reset_untyped Fl4SpecA64.archPostResetUntyped
  refine mrel_when (by simp [holConj_eq_true, holNot_eq_true, holLe_eq_true, HolOrd.leVal,
      pageBits_eq]) fun _ => ?_
  exact mrel_doMachineOp <|
    mrel_kbind (dsb_equiv hop) <|
    mrel_kbind (invalidate_I_PoU_equiv hop) <|
    mrel_kbind (dsb_equiv hop) (isb_equiv hop)

theorem initArchObjects_equiv (hop : OpaqueRel RestRel)
    (newType : Structures_A.apiobject_type) (isDevice : Bool)
    (ptr : ObjRef) (numObjects objSz : Nat) (refs : List ObjRef) :
    MRel SR Eq
      (ArchRetype_A.init_arch_objects newType isDevice ptr numObjects objSz refs)
      (Fl4SpecA64.initArchObjects (embApiObjectType newType) isDevice ptr numObjects objSz refs) := by
  unfold ArchRetype_A.init_arch_objects Fl4SpecA64.initArchObjects
  have hmem1 : holMember newType
      (holInsert (.ArchObject .SmallPageObj)
        (holInsert (.ArchObject .LargePageObj)
          (holInsert (.ArchObject .HugePageObj) HolCompleteLattice.holBot))) = true ↔
      embApiObjectType newType ∈ ({.archObject .smallPageObj, .archObject .largePageObj,
        .archObject .hugePageObj} : Set ApiObjectType) := by
    cases newType with
    | ArchObject a => cases a <;> simp [embApiObjectType, embAObjectType, holInsert_eq, HolCompleteLattice.holBot]
    | _ => simp [embApiObjectType, holInsert_eq, HolCompleteLattice.holBot]
  have hmem2 : holMember newType
      (holInsert (.ArchObject .PageTableObj)
        (holInsert (.ArchObject .VSpaceObj) HolCompleteLattice.holBot)) = true ↔
      embApiObjectType newType ∈ ({.archObject .pageTableObj, .archObject .vspaceObj} : Set ApiObjectType) := by
    cases newType with
    | ArchObject a => cases a <;> simp [embApiObjectType, embAObjectType, holInsert_eq, HolCompleteLattice.holBot]
    | _ => simp [embApiObjectType, holInsert_eq, HolCompleteLattice.holBot]
  refine mrel_if (by simp only [holConj_eq_true, holNot_eq_true, hmem1]) (fun h1 => ?_) fun _ => ?_
  · have hsz : Fl4SpecA64.vsApiobjSize (embApiObjectType newType) = ArchRetype_A.vs_apiobj_size newType := by
      apply vsApiobjSize_eq newType
      have hm := hmem1.mpr h1.2
      cases newType with
      | ArchObject a => cases a <;> simp_all [holInsert_eq, HolCompleteLattice.holBot]
      | _ => simp [holInsert_eq, HolCompleteLattice.holBot] at hm
    refine mrel_mapMx (fun rH rL hr => by
      subst hr
      rw [hsz, mask_eq, addrFromPPtr_eq]
      exact mrel_doMachineOp (cleanCacheRange_RAM_equiv hop _ _ _)) (listRel_eq refs)
  · refine mrel_if hmem2 (fun h2 => ?_) (fun _ => mrel_return rfl)
    have hsz : Fl4SpecA64.vsApiobjSize (embApiObjectType newType) = ArchRetype_A.vs_apiobj_size newType := by
      apply vsApiobjSize_eq newType
      have hm := hmem2.mpr h2
      cases newType with
      | ArchObject a => cases a <;> simp_all [holInsert_eq, HolCompleteLattice.holBot]
      | _ => simp [holInsert_eq, HolCompleteLattice.holBot] at hm
    refine mrel_mapMx (fun rH rL hr => by
      subst hr
      rw [hsz, mask_eq, addrFromPPtr_eq]
      exact mrel_doMachineOp (cleanCacheRange_PoU_equiv hop _ _ _)) (listRel_eq refs)

theorem detype_rel (S : Set ObjRef) {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) :
    SR (Retype_A.detype S sH) (Fl4SpecA64.detype S sL) := by
  refine { hs with kheap_eq := fun p => ?_ }
  unfold Retype_A.detype Fl4SpecA64.detype
  simp only [Structures_A.abstract_state.kheap_update, holIf_eq, holMember_eq_true]
  by_cases hp : p ∈ S
  · simp [hp]
  · simp [hp, hs.kheap_eq p]

theorem deleteObjects_equiv (ptr : Word) (bits : Nat) :
    MRel SR Eq
      (Retype_A.delete_objects ptr bits) (Fl4SpecA64.deleteObjects ptr bits) := by
  unfold Retype_A.delete_objects Fl4SpecA64.deleteObjects
  refine mrel_kbind (mrel_doMachineOp (freeMemory_equiv ptr bits)) ?_
  have hset : holAtLeastAtMost ptr
      (HolSub.subVal (HolAdd.addVal ptr (HolPow.powVal (HolNumeral.ofNatVal (α := BitVec 64) 2) bits))
        (HolOne.oneVal (α := BitVec 64))) =
      {x : Word | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} := by
    have hpow : BitVec.ofNat 64 ((2#64).toNat ^ bits) = (2 : Word) ^ bits := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_pow]
    ext x
    simp only [holAtLeastAtMost, Set.mem_ofPred_eq, HolOrd.leVal, HolSub.subVal,
      HolAdd.addVal, HolPow.powVal, HolNumeral.ofNatVal, HolOne.oneVal, hpow]
    rfl
  rw [hset]
  exact mrel_modify fun _ _ hs => detype_rel _ hs

theorem createCap_equiv_nonExt (ty : Structures_A.apiobject_type) (bits : Nat)
    (untyped : CslotPtr) (isDevice : Bool) (p : CslotPtr × ObjRef)
    (hslot : NonExtTcbSlot p.1.2) :
    MRel SR Eq
      (Retype_A.create_cap ty bits untyped isDevice p)
      (Fl4SpecA64.createCap (embApiObjectType ty) bits untyped isDevice p) := by
  rcases p with ⟨dest, oref⟩
  unfold Retype_A.create_cap Fl4SpecA64.createCap
  simp only [holCaseProd_eq]
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.cdt_eq]) fun dpH dpL hdp => ?_
  subst hdp
  refine mrel_bind (mrel_gets fun _ _ hs => hs.cdt_eq.symm) fun cH cL hc => ?_
  subst hc
  have hupd : holFunUpd cH dest (some untyped) = Function.update cH dest (some untyped) := by
    funext x; unfold holFunUpd Function.update; split_ifs <;> rfl
  refine mrel_kbind (Ra := Eq) (by rw [hupd]; exact setCdt_equiv _) ?_
  refine mrel_kbind (doExtendedOp_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) (createCapExt_equiv untyped dest dpH)) ?_
  refine mrel_kbind (setOriginal_equiv dest true) ?_
  rw [defaultCap_eq]
  exact setCap_equiv_nonExt _ dest hslot

theorem retypeRegion_equiv_nonNtfn (hc : ConfigRel) (ptr : ObjRef) (numObjects oBits : Nat)
    (ty : Structures_A.apiobject_type) (dev : Bool) (h : ty ≠ .NotificationObject) :
    MRel SR Eq
      (Retype_A.retype_region ptr numObjects oBits ty dev)
      (Fl4SpecA64.retypeRegion ptr numObjects oBits (embApiObjectType ty) dev) := by
  unfold Retype_A.retype_region Fl4SpecA64.retypeRegion
  have hsz : 2 ^ Fl4SpecA64.objBitsApi (embApiObjectType ty) oBits =
      HolPow.powVal (HolNumeral.ofNatVal (α := Nat) 2) (Retype_A.obj_bits_api ty oBits) := by
    rw [objBitsApi_eq_nonNtfn hc ty oBits h]; rfl
  refine mrel_bind (mrel_return hsz.symm) fun osH osL hos => ?_
  subst hos
  have hptrs : (List.range numObjects).map (fun p => Fl4SpecA64.ptrAdd ptr (p * osH)) =
      holListMap (fun p => More_Word_Operations.ptr_add ptr (HolMul.mulVal p osH))
        (holListUpt (HolZero.zeroVal (α := Nat)) numObjects) := by
    simp [holListMap_eq, holListUpt, HolZero.zeroVal, List.range_eq_range', ptrAdd_eq, HolMul.mulVal]
  refine mrel_bind (mrel_return hptrs.symm) fun psH psL hps => ?_
  subst hps
  have hnotU : holNot (holEq ty .Untyped) = true ↔ embApiObjectType ty ≠ .untyped := by
    cases ty <;> simp [embApiObjectType, holNot, holEq]
  refine mrel_kbind (mrel_when hnotU fun hneL => ?_) (mrel_return rfl)
  have hneH : ty ≠ .Untyped := fun he => hneL (by rw [he]; rfl)
  refine mrel_bind (mrel_gets (Ra := fun khH khL => ∀ q, khL q = (khH q).map embKernelObject)
    fun _ _ hs => hs.kheap_eq) fun khH khL hkh => ?_
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curDomain_eq.symm) fun cdH cdL hcd => ?_
  subst hcd
  have hfold : ∀ q,
      (psH.foldr (fun p kh => Function.update kh p
        (some (Fl4SpecA64.defaultObject (embApiObjectType ty) dev oBits cdH))) khL) q =
      ((holListFoldr (fun p kh => holFunUpd kh p
        (some (Retype_A.default_object ty dev oBits cdH))) psH khH) q).map embKernelObject := by
    induction psH with
    | nil => exact hkh
    | cons p ps ih =>
      intro q
      simp only [List.foldr_cons, holListFoldr]
      by_cases hqp : q = p
      · subst hqp
        simp [Function.update, holFunUpd_eq, defaultObject_eq hc ty dev oBits cdH hneH]
      · simp only [Function.update, holFunUpd_eq, hqp]
        exact ih q
  refine mrel_bind (mrel_return (Ra := fun kH kL => ∀ q, kL q = (kH q).map embKernelObject) hfold)
    fun kH kL hk => ?_
  exact mrel_modify fun _ _ hs => { hs with kheap_eq := hk }

omit [StateExt ZL] in
/-- **Delta #1e (`PORTING.md` — `ntfn_bits` 5→6 in `retype_region`)**:
For `NotificationObject`, unmodified `Retype_A.retype_region` returns pointers spaced by
`2^5 = 32` bytes, whereas `Fl4SpecA64.retypeRegion` returns pointers spaced by `2^6 = 64` bytes. -/
theorem retypeRegion_ntfn_delta (ptr : ObjRef) (numObjects oBits : Nat) (dev : Bool)
    {sH : Structures_A.state ZH} {sL : State ZL} :
    (∀ psH sH', (psH, sH') ∈ (Retype_A.retype_region ptr numObjects oBits .NotificationObject dev sH).1 →
      psH = (List.range numObjects).map (fun p => ptr + BitVec.ofNat 64 (p * 32))) ∧
    (∀ psL sL', (psL, sL') ∈ (Fl4SpecA64.retypeRegion ptr numObjects oBits .notificationObject dev sL).1 →
      psL = (List.range numObjects).map (fun p => ptr + BitVec.ofNat 64 (p * 64))) := by
  have hd := objBitsApi_ntfn_delta oBits
  constructor
  · intro psH sH' hm
    unfold Retype_A.retype_region at hm
    simp only [hd.1, holBind, holFunApp, holReturn, holListMap_eq, holListUpt, HolZero.zeroVal,
      HolPow.powVal, HolNumeral.ofNatVal, HolMul.mulVal, More_Word_Operations.ptr_add,
      HolAdd.addVal, holOfNat, holKBind, Set.mem_singleton_iff] at hm
    rcases hm with ⟨⟨_, _⟩, ⟨rfl, rfl⟩, ⟨_, _⟩, ⟨rfl, rfl⟩, ⟨_, _⟩, _, rfl, _⟩
    simp [List.range_eq_range']
  · intro psL sL' hm
    unfold Fl4SpecA64.retypeRegion at hm
    simp only [hd.2, Bind.bind, Pure.pure, NonDet.bind, NonDet.pure,
      Fl4SpecA64.ptrAdd, Set.mem_singleton_iff] at hm
    rcases hm with ⟨⟨_, _⟩, ⟨rfl, rfl⟩, ⟨_, _⟩, ⟨rfl, rfl⟩, ⟨_, _⟩, _, rfl, _⟩
    rfl

theorem resetUntypedCap_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (srcSlot : CslotPtr) (hslot : NonExtTcbSlot srcSlot.2) :
    MRelE SR Eq Eq
      (Retype_A.reset_untyped_cap srcSlot) (Fl4SpecA64.resetUntypedCap srcSlot) := by
  unfold Retype_A.reset_untyped_cap Fl4SpecA64.resetUntypedCap
  refine mrele_bindE (mrele_liftE (getCap_equiv_nonExt srcSlot hslot)) fun cH cL hc' => ?_
  subst hc'
  refine mrele_bindE (mrele_returnOk (bitsOf_eq cH).symm) fun szH szL hsz => ?_
  subst hsz
  refine mrele_bindE (mrele_returnOk (objRefOf_eq cH).symm) fun baseH baseL hbase => ?_
  subst hbase
  refine mrele_if (by simp [holEq_eq_true, freeIndexOf_eq', HolZero.zeroVal])
    (fun _ => mrele_returnOk rfl) fun _ => ?_
  refine mrele_kbindE (mrele_liftE (deleteObjects_equiv baseH szH)) ?_
  refine mrele_bindE (mrele_returnOk (isDeviceUntypedCap_eq cH).symm) fun devH devL hdev => ?_
  subst hdev
  simp only [holFunApp]
  have hcond : holDisj devH (holLt szH Kernel_Config.resetChunkBits) = true ↔
      devH = true ∨ szH < Fl4SpecA64.resetChunkBits := by
    simp [holDisj_eq_true, holLt_eq_true, HolOrd.ltVal, hc.resetChunkBits_eq]
  by_cases hcL : devH = true ∨ szH < Fl4SpecA64.resetChunkBits
  · have hcH : holDisj devH (holLt szH Kernel_Config.resetChunkBits) = true := hcond.mpr hcL
    simp only [hcH, holIf_true, hcL, ↓reduceIte]
    refine mrele_kbindE (Ra := Eq) (mrele_liftE (Re := Eq) <|
      mrel_kbind (mrel_unless Iff.rfl fun _ =>
        mrel_doMachineOp (clearMemory_equiv baseH (2 ^ szH)))
        (setCap_equiv_nonExt (.UntypedCap devH baseH szH 0) srcSlot hslot))
      (mrele_liftE (Re := Eq) (archPostResetUntyped_equiv hop devH szH))
  · have hcH : holDisj devH (holLt szH Kernel_Config.resetChunkBits) = false := by
      cases hb : holDisj devH (holLt szH Kernel_Config.resetChunkBits)
      · rfl
      · exact absurd (hcond.mp hb) hcL
    simp only [hcH, holIf_false, hcL, ↓reduceIte]
    refine mrele_kbindE (Ra := Eq) ?_ (mrele_liftE (Re := Eq) (archPostResetUntyped_equiv hop devH szH))
    have hlist :
        ((List.range (2 ^ (szH - Fl4SpecA64.resetChunkBits))).filter
            (fun i => decide (i * 2 ^ Fl4SpecA64.resetChunkBits < Fl4SpecA64.freeIndexOf (embCap cH)))).reverse =
        holListRev (holListFilter (fun i =>
            holLt (HolMul.mulVal i (HolPow.powVal (HolNumeral.ofNatVal (α := Nat) 2) Kernel_Config.resetChunkBits))
              (Structures_A.free_index_of cH))
          (holListUpt (HolZero.zeroVal (α := Nat))
            (HolPow.powVal (HolNumeral.ofNatVal (α := Nat) 2) (HolSub.subVal szH Kernel_Config.resetChunkBits)))) := by
      simp only [holListRev, holListFilter, holListUpt, HolZero.zeroVal, HolPow.powVal,
        HolNumeral.ofNatVal, HolSub.subVal, HolMul.mulVal, List.range_eq_range',
        hc.resetChunkBits_eq, freeIndexOf_eq']
      congr 1
      apply List.filter_congr
      intro i _
      apply Bool.eq_iff_iff.mpr
      simp [holLt_eq_true, HolOrd.ltVal]
    refine mrele_mapMEx (Rb := Eq) (fun iH iL hi => ?_) (by rw [hlist]; exact listRel_eq _)
    subst hi
    refine mrele_kbindE (mrele_liftE (mrel_doMachineOp (by
      rw [hc.resetChunkBits_eq]
      exact clearMemory_equiv _ _))) ?_
    refine mrele_kbindE (mrele_liftE (by
      rw [hc.resetChunkBits_eq]
      exact setCap_equiv_nonExt (.UntypedCap devH baseH szH (iH * 2 ^ Kernel_Config.resetChunkBits))
        srcSlot hslot)) ?_
    exact preemptionPoint_equiv hc hop

theorem invokeUntyped_equiv_nonNtfn (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (ui : Invocations_A.untyped_invocation)
    (hsrc : match ui with | .Retype src _ _ _ _ _ _ _ => NonExtTcbSlot src.2)
    (hslots : match ui with | .Retype _ _ _ _ _ _ slots _ => ∀ s ∈ slots, NonExtTcbSlot s.2)
    (hntfn : match ui with | .Retype _ _ _ _ ty _ _ _ => ty ≠ .NotificationObject) :
    MRelE SR Eq Eq
      (Retype_A.invoke_untyped ui) (Fl4SpecA64.invokeUntyped (embUntypedInv ui)) := by
  cases ui with
  | Retype srcSlot reset base retypeBase newType objSz slots isDevice =>
    unfold Retype_A.invoke_untyped Fl4SpecA64.invokeUntyped
    simp only [Invocations_A.case_untyped_invocation, embUntypedInv]
    refine mrele_kbindE (mrele_whenE Iff.rfl fun _ => resetUntypedCap_equiv hop hc srcSlot hsrc) ?_
    refine mrele_liftE ?_
    refine mrel_bind (getCap_equiv_nonExt srcSlot hsrc) fun cH cL hc' => ?_
    subst hc'
    have htot : (BitVec.ofNat 64 slots.length <<< Fl4SpecA64.objBitsApi (embApiObjectType newType) objSz) =
        holWordShiftl ((holOfNat (α := BitVec 64)) (holSize slots))
          (Retype_A.obj_bits_api newType objSz) := by
      rw [objBitsApi_eq_nonNtfn hc newType objSz hntfn]
      simp [holWordShiftl, holOfNat, holSize_list, HolNumeral.ofNatVal]
    refine mrel_bind (mrel_return htot.symm) fun totH totL htot' => ?_
    subst htot'
    refine mrel_bind (mrel_return rfl) fun frH frL hfr => ?_
    subst hfr
    refine mrel_kbind (by
      rw [bitsOf_eq cH]
      exact setCap_equiv_nonExt
        (.UntypedCap isDevice base (Structures_A.bits_of cH) (holUnsigned (HolSub.subVal frH base)))
        srcSlot hsrc) ?_
    refine mrel_bind (retypeRegion_equiv_nonNtfn hc retypeBase slots.length objSz newType isDevice hntfn)
      fun orefsH orefsL horefs => ?_
    subst horefs
    refine mrel_kbind (initArchObjects_equiv hop newType isDevice retypeBase slots.length objSz orefsH) ?_
    have hzip : ListRel (fun pH pL : CslotPtr × ObjRef => pH = pL ∧ pH.1 ∈ slots)
        (holListZip slots orefsH) (slots.zip orefsH) := by
      have haux : ∀ (xs : List CslotPtr) (ys : List ObjRef),
          (∀ x ∈ xs, x ∈ slots) →
          ListRel (fun pH pL : CslotPtr × ObjRef => pH = pL ∧ pH.1 ∈ slots)
            (holListZip xs ys) (xs.zip ys) := by
        intro xs
        induction xs with
        | nil => intro ys _; cases ys <;> exact ListRel.nil
        | cons x xs ih =>
          intro ys hsub
          cases ys with
          | nil => exact ListRel.nil
          | cons y ys =>
            exact ListRel.cons ⟨rfl, hsub x List.mem_cons_self⟩
              (ih ys fun z hz => hsub z (List.mem_cons_of_mem x hz))
      exact haux slots orefsH (fun _ h => h)
    exact mrel_mapMx (fun pH pL ⟨hp, hmem⟩ => by
      subst hp
      exact createCap_equiv_nonExt newType objSz srcSlot isDevice pH (hslots pH.1 hmem)) hzip

end RetypeMonad

end
end L4vRefA64.Equiv.Retype
