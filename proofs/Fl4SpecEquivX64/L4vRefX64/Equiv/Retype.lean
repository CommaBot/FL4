import L4vRefX64.Patched
import L4vRefX64.Equiv.ArchCap
import L4vRefX64.Equiv.CSpaceAcc
import L4vRefX64.Spec.ArchRetype_A
import L4vRefX64.Equiv.VSpaceAccess

namespace L4vRefX64.Equiv.Retype

open L4vRefX64.Prim L4vRefX64.Spec L4vRefX64.Rel
open L4vRefX64.Equiv.Machine L4vRefX64.Equiv.Types L4vRefX64.Equiv.Structures
open L4vRefX64.Equiv.KHeap L4vRefX64.Equiv.Deterministic L4vRefX64.Equiv.CSpaceAcc
open L4vRefX64.Equiv.VSpaceAccess
open Fl4Spec Classical

noncomputable section

theorem archDefaultCap_eq (type : Arch_Structs_A.aobject_type) (ref : ObjRef)
    (bits : Nat) (device : Bool) :
    Fl4Spec.archDefaultCap (embAObjectType type) ref bits device =
      embArchCap (Arch_Structs_A.arch_default_cap type ref bits device) := by
  cases type <;> simp [Fl4Spec.archDefaultCap, embAObjectType, Arch_Structs_A.arch_default_cap,
    Arch_Structs_A.case_aobject_type, embArchCap, embVMPageSize, embVMMapType, vmReadWrite_eq, HolZero.zeroVal]

theorem defaultArchObject_eq (type : Arch_Structs_A.aobject_type) (device : Bool) (bits : Nat) :
    Fl4Spec.defaultArchObject (embAObjectType type) device bits =
      embArchKobj (Arch_Structs_A.default_arch_object type device bits) := by
  cases type <;> rfl

theorem emptyContext_eq :
    Fl4Spec.emptyContext = embUserContext ArchRetype_A.empty_context := by
  rfl

theorem initArchTcb_eq :
    Fl4Spec.initArchTcb = embArchTcb ArchRetype_A.init_arch_tcb := by
  rfl

theorem defaultCap_eq (ty : Structures_A.apiobject_type) (oref : ObjRef) (s : Nat) (dev : Bool) :
    Fl4Spec.defaultCap (embApiObjectType ty) oref s dev =
      embCap (Retype_A.default_cap ty oref s dev) := by
  cases ty with
  | Untyped => rfl
  | TCBObject => rfl
  | EndpointObject =>
    simp only [Fl4Spec.defaultCap, Retype_A.default_cap, embApiObjectType, embCap,
      HolCompleteLattice.holTop, HolZero.zeroVal]
    rw [embRightsSet_univ]
  | NotificationObject =>
    simp only [Fl4Spec.defaultCap, Retype_A.default_cap, embApiObjectType, embCap,
      holInsert_eq, HolCompleteLattice.holBot, HolZero.zeroVal]
    congr 1; ext x; rw [← embRights_unemb x]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      embRightsSet_mem, or_false]
    cases unembRights x <;> simp [embRights]
  | CapTableObject => rfl
  | SchedContextObject =>
    simp [Fl4Spec.defaultCap, Retype_A.default_cap, embApiObjectType, embCap,
      minSchedContextBits_eq, HolSub.subVal]
  | ReplyObject =>
    simp only [Fl4Spec.defaultCap, Retype_A.default_cap, embApiObjectType, embCap,
      holInsert_eq, HolCompleteLattice.holBot]
    congr 1; ext x; rw [← embRights_unemb x]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      embRightsSet_mem, or_false]
    cases unembRights x <;> simp [embRights]
  | ArchObject a =>
    simp [Fl4Spec.defaultCap, Retype_A.default_cap, embApiObjectType, embCap,
      archDefaultCap_eq]

theorem emptyCnode_eq (bits : Nat) :
    Fl4Spec.emptyCnode bits = embCnodeContents (Retype_A.empty_cnode bits) := by
  funext x
  unfold Fl4Spec.emptyCnode embCnodeContents Retype_A.empty_cnode
  simp only [holIf_eq, holEq_eq_true, holSize_list]
  split_ifs <;> rfl

theorem patched_defaultTcb_equiv {RestRel} (hop : OpaqueRel RestRel) (domain : BitVec 8) :
    Fl4Spec.defaultTcb domain =
      embTcb { Structures_A.default_tcb domain with tcb_arch := ⟨Patched.newContext, false, ()⟩ } := by
  simp [Fl4Spec.defaultTcb, Fl4Spec.defaultArchTcb, Structures_A.default_tcb, embTcb,
    embArchTcb, Patched.newContext_equiv hop, embTcbFlags, HolCompleteLattice.holBot,
    embThreadState, embCap, HolZero.zeroVal, Fl4Spec.defaultPriority, Structures_A.default_priority]
  rfl

theorem patched_defaultObject_eq {RestRel} (hop : OpaqueRel RestRel) (api : Structures_A.apiobject_type) (dev : Bool) (n : Nat) (d : Domain)
    (h : api ≠ .Untyped) :
    Fl4Spec.defaultObject (embApiObjectType api) dev n d =
      embKernelObject (Patched.default_object api dev n d) := by
  cases api with
  | Untyped => exact absurd rfl h
  | TCBObject =>
    exact congrArg Fl4Spec.KernelObject.tcb (patched_defaultTcb_equiv hop d)
  | EndpointObject => rfl
  | NotificationObject => rfl
  | CapTableObject =>
    simp [Fl4Spec.defaultObject, Patched.default_object, Structures_A.case_apiobject_type,
      embApiObjectType, embKernelObject, Retype_A.default_object, emptyCnode_eq]
  | SchedContextObject =>
    simp [Fl4Spec.defaultObject, Patched.default_object, Structures_A.case_apiobject_type,
      embApiObjectType, embKernelObject, Retype_A.default_object, defaultSchedContext_eq, minSchedContextBits_eq,
      HolSub.subVal]
  | ReplyObject => rfl
  | ArchObject a =>
    simp [Fl4Spec.defaultObject, Patched.default_object, Structures_A.case_apiobject_type,
      embApiObjectType, embKernelObject, Retype_A.default_object, defaultArchObject_eq]

theorem patched_objBitsApi_equiv (type : Structures_A.apiobject_type) (bits : Nat) :
    Fl4Spec.objBitsApi (embApiObjectType type) bits = Patched.obj_bits_api type bits := by
  cases type with
  | ArchObject type => cases type <;> rfl
  | _ => rfl

theorem objBitsApi_ntfn_delta (sz : Nat) :
    Retype_A.obj_bits_api .NotificationObject sz = 5 ∧
    Fl4Spec.objBitsApi .notificationObject sz = 6 := by
  constructor
  · simp [Retype_A.obj_bits_api, Structures_A.case_apiobject_type, Structures_A.obj_bits,
      Arch_Structs_A.ntfn_bits, HolNumeral.ofNatVal]
  · simp [Fl4Spec.objBitsApi, Fl4Spec.objBits, Fl4Spec.ntfnBits]

theorem getFreeRef_eq (base : ObjRef) (idx : Nat) :
    Fl4Spec.getFreeRef base idx = Retype_A.get_free_ref base idx := rfl

theorem getFreeIndex_eq (base free : ObjRef) :
    Fl4Spec.getFreeIndex base free = Retype_A.get_free_index base free := rfl

theorem isDeviceUntypedCap_eq (c : Structures_A.cap) :
    Fl4Spec.isDeviceUntypedCap (embCap c) = Retype_A.is_device_untyped_cap c := by
  cases c <;> rfl

theorem bitsOf_eq (c : Structures_A.cap) :
    Fl4Spec.bitsOf (embCap c) = Structures_A.bits_of c := by
  cases c <;> rfl

theorem freeIndexOf_eq' (c : Structures_A.cap) :
    Fl4Spec.freeIndexOf (embCap c) = Structures_A.free_index_of c := by
  cases c <;> rfl

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem objRefOf_eq (cap : Structures_A.cap) :
    Fl4Spec.objRefOf (embCap cap) = Structures_A.obj_ref_of cap := by
  cases cap with
  | ArchObjectCap arch => cases arch <;> rfl
  | _ => rfl

theorem reserveRegion_equiv (ptr : ObjRef) (len : Nat) (kernel : Bool) :
    MRel SR Eq (ArchRetype_A.reserve_region ptr len kernel) (Fl4Spec.reserveRegion ptr len kernel) :=
  mrel_return rfl

theorem archPostResetUntyped_equiv (device : Bool) (bits : Nat) :
    MRel SR Eq (ArchRetype_A.arch_post_reset_untyped device bits) (Fl4Spec.archPostResetUntyped device bits) :=
  mrel_return rfl

theorem detype_rel (S : Set ObjRef) {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) :
    SR (Retype_A.detype S sH) (Fl4Spec.detype S sL) := by
  refine { hs with kheap_eq := fun p => ?_ }
  unfold Retype_A.detype Fl4Spec.detype
  simp only [Structures_A.abstract_state.kheap_update, holIf_eq, holMember_eq_true]
  by_cases hp : p ∈ S
  · simp [hp]
  · simp [hp, hs.kheap_eq p]

theorem deleteObjects_equiv (ptr : Word) (bits : Nat) :
    MRel SR Eq
      (Retype_A.delete_objects ptr bits) (Fl4Spec.deleteObjects ptr bits) := by
  unfold Retype_A.delete_objects Fl4Spec.deleteObjects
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
      (Fl4Spec.createCap (embApiObjectType ty) bits untyped isDevice p) := by
  rcases p with ⟨dest, oref⟩
  unfold Retype_A.create_cap Fl4Spec.createCap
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

def retype_region_p (ptr : ObjRef) (numObjects o_bits : Nat)
    (v_type : Structures_A.apiobject_type) (dev : Bool) :
    HolNonDet (Structures_A.state ZH) (List ObjRef) :=
  holBind (holReturn (HolPow.powVal (HolNumeral.ofNatVal (α := Nat) 2)
    (Patched.obj_bits_api v_type o_bits))) fun obj_size =>
  holBind (holReturn (holListMap (fun p => More_Word_Operations.ptr_add ptr (HolMul.mulVal p obj_size))
    (holListUpt (HolZero.zeroVal (α := Nat)) numObjects))) fun ptrs =>
  holBind (holWhen (holNot (holEq v_type .Untyped))
    (holBind (holGets fun s => s.kheap) fun heap =>
     holBind (holGets fun s => s.cur_domain) fun domain =>
     holBind (holReturn (holListFoldr (fun p ks => holFunUpd ks p
       (some (Patched.default_object v_type dev o_bits domain))) ptrs heap)) fun heap' =>
     holModify (Structures_A.abstract_state.kheap_update (fun _ => heap'))))
    (holKBind (holReturn ptrs))

theorem patched_retypeRegion_equiv (hop : OpaqueRel RestRel) (ptr : ObjRef) (numObjects oBits : Nat)
    (ty : Structures_A.apiobject_type) (dev : Bool) :
    MRel SR Eq
      (retype_region_p ptr numObjects oBits ty dev)
      (Fl4Spec.retypeRegion ptr numObjects oBits (embApiObjectType ty) dev) := by
  unfold retype_region_p Fl4Spec.retypeRegion
  have hsz : 2 ^ Fl4Spec.objBitsApi (embApiObjectType ty) oBits =
      HolPow.powVal (HolNumeral.ofNatVal (α := Nat) 2) (Patched.obj_bits_api ty oBits) := by
    rw [patched_objBitsApi_equiv ty oBits]; rfl
  refine mrel_bind (mrel_return hsz.symm) fun osH osL hos => ?_
  subst hos
  have hptrs : (List.range numObjects).map (fun p => Fl4Spec.ptrAdd ptr (p * osH)) =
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
        (some (Fl4Spec.defaultObject (embApiObjectType ty) dev oBits cdH))) khL) q =
      ((holListFoldr (fun p kh => holFunUpd kh p
        (some (Patched.default_object ty dev oBits cdH))) psH khH) q).map embKernelObject := by
    induction psH with
    | nil => exact hkh
    | cons p ps ih =>
      intro q
      simp only [List.foldr_cons, holListFoldr]
      by_cases hqp : q = p
      · subst hqp
        simp [Function.update, holFunUpd_eq, patched_defaultObject_eq hop ty dev oBits cdH hneH]
      · simp only [Function.update, holFunUpd_eq, hqp]
        exact ih q
  refine mrel_bind (mrel_return (Ra := fun kH kL => ∀ q, kL q = (kH q).map embKernelObject) hfold)
    fun kH kL hk => ?_
  exact mrel_modify fun _ _ hs => { hs with kheap_eq := hk }

theorem resetUntypedCap_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (srcSlot : CslotPtr) (hslot : NonExtTcbSlot srcSlot.2) :
    MRelE SR Eq Eq
      (Retype_A.reset_untyped_cap srcSlot) (Fl4Spec.resetUntypedCap srcSlot) := by
  unfold Retype_A.reset_untyped_cap Fl4Spec.resetUntypedCap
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
  have hchunk : Fl4Spec.resetChunkBits = Kernel_Config.resetChunkBits := hc.resetChunkBits_eq
  have hcond : holDisj devH (holLt szH Kernel_Config.resetChunkBits) = true ↔
      devH = true ∨ szH < Fl4Spec.resetChunkBits := by
    simp [holDisj_eq_true, holLt_eq_true, HolOrd.ltVal, hchunk]
  by_cases hcL : devH = true ∨ szH < Fl4Spec.resetChunkBits
  · have hcH : holDisj devH (holLt szH Kernel_Config.resetChunkBits) = true := hcond.mpr hcL
    simp only [hcH, holIf_true, hcL, ↓reduceIte]
    refine mrele_kbindE (Ra := Eq) (mrele_liftE (Re := Eq) <|
      mrel_kbind (mrel_unless Iff.rfl fun _ =>
        mrel_doMachineOp (clearMemory_equiv baseH (2 ^ szH)))
        (setCap_equiv_nonExt (.UntypedCap devH baseH szH 0) srcSlot hslot))
      (mrele_liftE (Re := Eq) (archPostResetUntyped_equiv devH szH))
  · have hcH : holDisj devH (holLt szH Kernel_Config.resetChunkBits) = false := by
      cases hb : holDisj devH (holLt szH Kernel_Config.resetChunkBits)
      · rfl
      · exact absurd (hcond.mp hb) hcL
    simp only [hcH, holIf_false, hcL, ↓reduceIte]
    refine mrele_kbindE (Ra := Eq) ?_ (mrele_liftE (Re := Eq) (archPostResetUntyped_equiv devH szH))
    have hlist :
        ((List.range (2 ^ (szH - Fl4Spec.resetChunkBits))).filter
            (fun i => decide (i * 2 ^ Fl4Spec.resetChunkBits < Fl4Spec.freeIndexOf (embCap cH)))).reverse =
        holListRev (holListFilter (fun i =>
            holLt (HolMul.mulVal i (HolPow.powVal (HolNumeral.ofNatVal (α := Nat) 2) Kernel_Config.resetChunkBits))
              (Structures_A.free_index_of cH))
          (holListUpt (HolZero.zeroVal (α := Nat))
            (HolPow.powVal (HolNumeral.ofNatVal (α := Nat) 2) (HolSub.subVal szH Kernel_Config.resetChunkBits)))) := by
      simp only [holListRev, holListFilter, holListUpt, HolZero.zeroVal, HolPow.powVal,
        HolNumeral.ofNatVal, HolSub.subVal, HolMul.mulVal, List.range_eq_range',
        hchunk, freeIndexOf_eq', Nat.sub_zero]
      congr 1
      apply List.filter_congr
      intro i _
      apply Bool.eq_iff_iff.mpr
      simp [holLt_eq_true, HolOrd.ltVal]
    refine mrele_mapMEx (Rb := Eq) (fun iH iL hi => ?_) (by rw [hlist]; exact listRel_eq _)
    subst hi
    refine mrele_kbindE (mrele_liftE (mrel_doMachineOp (by
      rw [hchunk]
      exact clearMemory_equiv _ _))) ?_
    refine mrele_kbindE (mrele_liftE (by
      rw [hchunk]
      exact setCap_equiv_nonExt (.UntypedCap devH baseH szH (iH * 2 ^ Kernel_Config.resetChunkBits))
        srcSlot hslot)) ?_
    exact preemptionPoint_equiv hc hop

theorem initArchObjects_equiv (ty : Structures_A.apiobject_type) (device : Bool)
    (ptr : ObjRef) (count bits : Nat) (refs : List ObjRef) :
    MRel SR Eq (ArchRetype_A.init_arch_objects ty device ptr count bits refs)
      (Fl4Spec.initArchObjects (embApiObjectType ty) device ptr count bits refs) := by
  unfold ArchRetype_A.init_arch_objects Fl4Spec.initArchObjects
  refine mrel_when (by
    rw [holEq_eq_true]
    cases ty <;> simp [embApiObjectType]
    rename_i arch
    cases arch <;> simp [embAObjectType]) fun _ => ?_
  exact mrel_mapMx (Rb := Eq) (fun a _ hab => hab ▸ copyGlobalMappings_equiv a) (listRel_eq refs)

/-- l4v: Retype_A.invoke_untyped with the X64 object-size and initializer choices. -/
def invoke_untyped_p : Invocations_A.untyped_invocation →
    HolNonDet (Structures_A.state ZH) (Sum Unit Unit)
  | .Retype src reset base retypeBase ty bits slots device =>
    holBindE (holWhenE reset (Retype_A.reset_untyped_cap src)) fun _ =>
      holLiftE <| holBind (CSpaceAcc_A.get_cap src) fun cap =>
        holBind (holReturn ((BitVec.ofNat 64 slots.length) <<< Patched.obj_bits_api ty bits)) fun size =>
          holBind (holReturn (retypeBase + size)) fun free =>
            holBind (CSpaceAcc_A.set_cap (.UntypedCap device base (Structures_A.bits_of cap)
              (holUnsigned (free - base))) src) fun _ =>
              holBind (retype_region_p retypeBase slots.length bits ty device) fun refs =>
                holBind (ArchRetype_A.init_arch_objects ty device retypeBase slots.length bits refs) fun _ =>
                  holMapMx (Retype_A.create_cap ty bits src device) (holListZip slots refs)

/-- [P] The source and requested destination slots use the shared capability layout. -/
theorem patched_invokeUntyped_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (ui : Invocations_A.untyped_invocation)
    (hsrc : match ui with | .Retype src _ _ _ _ _ _ _ => NonExtTcbSlot src.2)
    (hslots : match ui with | .Retype _ _ _ _ _ _ slots _ => ∀ s ∈ slots, NonExtTcbSlot s.2)
    :
    MRelE SR Eq Eq
      (invoke_untyped_p ui) (Fl4Spec.invokeUntyped (embUntypedInv ui)) := by
  cases ui with
  | Retype srcSlot reset base retypeBase newType objSz slots isDevice =>
    unfold invoke_untyped_p Fl4Spec.invokeUntyped
    simp only [embUntypedInv]
    refine mrele_kbindE (mrele_whenE Iff.rfl fun _ => resetUntypedCap_equiv hop hc srcSlot hsrc) ?_
    refine mrele_liftE ?_
    refine mrel_bind (getCap_equiv_nonExt srcSlot hsrc) fun cH cL hc' => ?_
    subst hc'
    have htot : (BitVec.ofNat 64 slots.length <<< Fl4Spec.objBitsApi (embApiObjectType newType) objSz) =
        holWordShiftl ((holOfNat (α := BitVec 64)) (holSize slots))
          (Patched.obj_bits_api newType objSz) := by
      rw [patched_objBitsApi_equiv newType objSz]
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
    refine mrel_bind (Rb := Eq)
      (fH := fun refs => holBind (ArchRetype_A.init_arch_objects newType isDevice retypeBase slots.length objSz refs)
        fun _ => holMapMx (Retype_A.create_cap newType objSz srcSlot isDevice) (holListZip slots refs))
      (fL := fun refs => do
        Fl4Spec.initArchObjects (embApiObjectType newType) isDevice retypeBase slots.length objSz refs
        NonDet.mapMx (Fl4Spec.createCap (embApiObjectType newType) objSz srcSlot isDevice) (slots.zip refs))
      (patched_retypeRegion_equiv (ZH := ZH) (ZL := ZL) hop retypeBase slots.length objSz newType isDevice)
      fun orefsH orefsL horefs => ?_
    subst horefs
    refine mrel_kbind (initArchObjects_equiv (ZH := ZH) (ZL := ZL) newType isDevice retypeBase slots.length objSz orefsH) ?_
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

end

end L4vRefX64.Equiv.Retype
