import L4vRefX64.Equiv.Decode
import L4vRefX64.Equiv.VSpaceAccess

namespace L4vRefX64.Equiv.ArchDecode

open L4vRefX64.Prim L4vRefX64.Spec L4vRefX64.Rel
open L4vRefX64.Equiv.KHeap L4vRefX64.Equiv.Deterministic
open L4vRefX64.Equiv.CSpace L4vRefX64.Equiv.VSpaceRoot L4vRefX64.Equiv.VSpaceAccess
open L4vRefX64.Equiv.Machine L4vRefX64.Equiv.Types L4vRefX64.Equiv.Decode
open Fl4Spec Classical

noncomputable section

theorem attribsFromWord_eq (word : Data) :
    Fl4Spec.attribsFromWord word = embVMAttrs (ArchVMAttributes_A.attribs_from_word word) := by
  unfold Fl4Spec.attribsFromWord ArchVMAttributes_A.attribs_from_word embVMAttrs
  simp only [Fl4Spec.testBit, holLet_eq, holIf_eq, holWordBit, HolZero.zeroVal,
    HolOne.oneVal, HolNumeral.ofNatVal]
  split_ifs <;>
    simp [holInsert_eq, HolCompleteLattice.holBot, embVMAttribute, embTableAttr, Set.image_insert_eq]

theorem filterVmAttributes_eq (attrs : Set ArchVMAttributes_A.vm_attribute) :
    Fl4Spec.filterVmAttributes (embVMAttrs attrs) = embTableAttrs (ArchDecode_A.filter_vm_attributes attrs) := by
  ext attr
  simp only [Fl4Spec.filterVmAttributes, ArchDecode_A.filter_vm_attributes, embVMAttrs, embTableAttrs,
    holCollect_eq, Set.mem_ofPred_eq, Set.mem_image, holBex, decide_eq_true_eq, holEq_eq_true]
  constructor
  · rintro ⟨v, ⟨u, hu, rfl⟩, hv⟩
    cases u with
    | PTAttr original =>
      exact ⟨original, ⟨.PTAttr original, hu, rfl⟩, VMAttribute.ptAttr.inj hv⟩
    | _ => cases hv
  · rintro ⟨original, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨.ptAttr (embTableAttr original), ⟨.PTAttr original, hu, rfl⟩, rfl⟩

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

private theorem lookupErrorOnFailure_step {αH αL : Type} [Nonempty αH]
    {Ra : αH → αL → Prop} (source : Bool)
    {mH : HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure αH)}
    {mL : LFMonad ZL αL} {sH : Structures_A.state ZH} {sL : State ZL}
    (hm : MRelStep SR (SumExceptRel (FunRel embLookupFailure) Ra) (mH sH) (mL.run sL)) :
    MRelStep SR (SumExceptRel (FunRel embSyscallError) Ra)
      (Exceptions_A.lookup_error_on_failure source mH sH) ((Fl4Spec.lookupErrorOnFailure source mL).run sL) := by
  unfold Exceptions_A.lookup_error_on_failure Fl4Spec.lookupErrorOnFailure
  refine mrelStep_handleE_mem hm fun eH eL he tH tL ht _ => ?_
  subst he
  exact mrele_throwError (by simp [FunRel, embSyscallError]) tH tL ht


private theorem checkedUnit_state {σ ε : Type} {s next : σ} {u : Unit} (b : Bool) (err : ε)
    (hm : (Sum.inr u, next) ∈ (holWhenE b (holThrowError err) s).1) : next = s := by
  cases b <;> simp [holWhenE, holThrowError, holReturnOk, holReturn] at hm
  exact hm

private theorem returnOk_value_state {σ ε α : Type} {s next : σ} {x y : α}
    (hm : (Sum.inr (α := ε) x, next) ∈ (holReturnOk y s).1) : x = y ∧ next = s := by
  simpa only [holReturnOk, holReturn, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] using hm

private def read_root_cap (cap : Structures_A.cap) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error (ObjRef × Asid)) :=
  match cap with
  | .ArchObjectCap (.PML4Cap ptr (some asid)) => holReturnOk (ptr, asid)
  | _ => holThrowError (.InvalidCapability 1)

private theorem read_root_cap_equiv (cap : Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) Eq (read_root_cap cap)
      (match embCap cap with
      | .archObjectCap (.pml4Cap ptr (some asid)) => NonDetE.returnOk (ptr, asid)
      | _ => NonDetE.throwError (.invalidCapability 1)) := by
  cases cap with
  | ArchObjectCap arch =>
    cases arch with
    | PML4Cap _ map => cases map <;> first | exact mrele_returnOk rfl | exact mrele_throwError rfl
    | _ => exact mrele_throwError rfl
  | _ => exact mrele_throwError rfl

omit [Nonempty ZH] [Deterministic_A.state_ext_class ZH] in
private theorem read_root_cap_reached {s next : Structures_A.state ZH}
    {cap : Structures_A.cap} {root : ObjRef} {asid : Asid}
    (hm : (Sum.inr (root, asid), next) ∈ (read_root_cap cap s).1) :
    next = s ∧ cap = .ArchObjectCap (.PML4Cap root (some asid)) := by
  cases cap with
  | ArchObjectCap arch =>
    cases arch with
    | PML4Cap ptr map =>
      cases map with
      | none => simp [read_root_cap, holThrowError, holReturn] at hm
      | some mapped =>
        have hm' := returnOk_value_state (show (Sum.inr (α := ExceptionTypes_A.syscall_error)
          (root, asid), next) ∈ (holReturnOk (ptr, mapped) s).1 from hm)
        obtain ⟨eq, heq⟩ := hm'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact ⟨heq, rfl⟩
    | _ => simp [read_root_cap, holThrowError, holReturn] at hm
  | _ => simp [read_root_cap, holThrowError, holReturn] at hm

private def table_mapping_p
    (mapping : Option (Asid × VSpaceRef)) (bits : Nat) (vaddr : VSpaceRef) (rootCap : Structures_A.cap)
    (next : ObjRef → Asid → VSpaceRef →
      HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  holBindE (holWhenE (holNot (holEq mapping none)) (holThrowError (.InvalidCapability 0))) (holKBind
    (holBindE (holReturnOk (holWordAnd vaddr (holWordNot (holWordMask bits)))) fun aligned =>
      holBindE (read_root_cap rootCap) fun (root, asid) =>
        holBindE (holWhenE (holLt Machine_A.user_vtop aligned) (holThrowError (.InvalidArgument 0))) (holKBind
          (holBindE (Exceptions_A.lookup_error_on_failure false (ArchVSpace_A.find_vspace_for_asid asid)) fun found =>
            holBindE (holWhenE (holNot (holEq found root)) (holThrowError (.InvalidCapability 1)))
              (holKBind (next root asid aligned))))))

private theorem tableMapping_equiv
    (mapping : Option (Asid × VSpaceRef)) (bits : Nat) (vaddr : VSpaceRef) (rootCap : Structures_A.cap)
    {nextH : ObjRef → Asid → VSpaceRef →
      HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation)}
    {nextL : ObjRef → Asid → VSpaceRef → SEMonad ZL ArchInvocation}
    (hnext : ∀ root asid aligned,
      MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
        (nextH root asid aligned) (nextL root asid aligned))
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hb : BaseCarriers sL)
    (hroot : ∀ root asid, rootCap = .ArchObjectCap (.PML4Cap root (some asid)) → BaseAsid asid) :
    MRelStep SR (SumExceptRel (FunRel embSyscallError) (FunRel embArchInv))
      (table_mapping_p mapping bits vaddr rootCap nextH sH)
      ((do
        NonDetE.whenE (mapping ≠ none) (NonDetE.throwError (.invalidCapability 0))
        let aligned ← NonDetE.returnOk (vaddr &&& ~~~(Fl4Spec.mask bits))
        let (root, asid) ← (match embCap rootCap with
          | .archObjectCap (.pml4Cap ptr (some asid)) => NonDetE.returnOk (ptr, asid)
          | _ => NonDetE.throwError (.invalidCapability 1) : SEMonad ZL (ObjRef × Asid))
        NonDetE.whenE (Fl4Spec.userVtop < aligned) (NonDetE.throwError (.invalidArgument 0))
        let found ← Fl4Spec.lookupErrorOnFailure false (Fl4Spec.findVspaceForAsid asid)
        NonDetE.whenE (found ≠ root) (NonDetE.throwError (.invalidCapability 1))
        nextL root asid aligned : SEMonad ZL ArchInvocation).run sL) := by
  unfold table_mapping_p
  refine mrelStep_kbindE_mem
    (mrele_whenE (Re := FunRel embSyscallError) (by simp [holNot_eq_true, holEq_eq_true]) (fun _ => mrele_throwError rfl) sH sL hs)
    fun u tH tL ht hm => ?_
  have hst := checkedUnit_state _ (ExceptionTypes_A.syscall_error.InvalidCapability 0) hm
  subst tH
  have hmasks : holWordAnd vaddr (holWordNot (holWordMask bits)) =
      (vaddr &&& ~~~(Fl4Spec.mask bits)) := by rw [mask_eq]; rfl
  refine mrelStep_bindE_mem (mrele_returnOk (Re := FunRel embSyscallError) (Ra := Eq) hmasks _ _ ht)
    fun aH aL ha vH vL hv hm2 => ?_
  subst ha
  have he := (returnOk_value_state hm2).2
  subst vH
  refine mrelStep_bindE_mem (read_root_cap_equiv rootCap sH vL hv)
    fun pH pL hp wH wL hw hm3 => ?_
  subst hp
  obtain ⟨root, asid⟩ := pH
  obtain ⟨heq, hparsed⟩ := read_root_cap_reached hm3
  subst wH
  refine mrelStep_kbindE_mem (mrele_whenE (Re := FunRel embSyscallError) (by rw [holLt_eq_true]; rfl)
    (fun _ => mrele_throwError rfl) _ _ hw) fun v xH xL hx hm4 => ?_
  have hst' := checkedUnit_state _ (ExceptionTypes_A.syscall_error.InvalidArgument 0) hm4
  subst xH
  have hb' := hx.baseCarriers_iff.mpr (hs.baseCarriers_iff.mp hb)
  refine mrelStep_bindE_mem
    (lookupErrorOnFailure_step false (findVspaceForAsid_equiv asid (hroot root asid hparsed) hx hb'))
    fun fH fL hf yH yL hy _ => ?_
  subst hf
  exact mrele_kbindE (mrele_whenE (Re := FunRel embSyscallError) (by simp [holNot_eq_true, holEq_eq_true])
    (fun _ => mrele_throwError rfl)) (hnext root asid aH) yH yL hy


/-- The native PML4 caps returned by extra-capability lookup have upstream-width ASIDs. -/
def RootCapsInBaseRange (caps : List (Structures_A.cap × CslotPtr)) : Prop :=
  ∀ root asid slot, (.ArchObjectCap (.PML4Cap root (some asid)), slot) ∈ caps → BaseAsid asid

private def table_decoder_p (mapLabel unmapLabel : ArchInvocationLabels_H.arch_invocation_label)
    (label : Data) (args : List Data) (caps : List (Structures_A.cap × CslotPtr))
    (cap : Arch_Structs_A.arch_cap) (mapping : Option (Asid × VSpaceRef)) (bits : Nat)
    (map : ObjRef → Asid → VSpaceRef →
      HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation))
    (unmap : ArchInvocation_A.arch_invocation) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  holIf (holEq (Patched.invocation_type label) (.ArchInvocationLabel mapLabel))
    (holIf (holConj (holLt 1 args.length) (holLt 0 caps.length))
      (table_mapping_p mapping bits (holNth args 0) (holNth caps 0).1 map)
      (holThrowError .TruncatedMessage))
    (holIf (holEq (Patched.invocation_type label) (.ArchInvocationLabel unmapLabel))
      (holBindE (holLiftE (IpcCancel_A.is_final_cap (.ArchObjectCap cap))) fun final =>
        holBindE (holUnlessE final (holThrowError .RevokeFirst)) (holKBind (holReturnOk unmap)))
      (holThrowError .IllegalOperation))


omit [StateExt ZL] in
private theorem bindRootCap_eq {α : Type} (cap : Cap)
    (next : ObjRef × Asid → SEMonad ZL α) :
    (do
      let (root, asid) ← match cap with
        | .archObjectCap (.pml4Cap root (some asid)) => NonDetE.returnOk (root, asid)
        | _ => NonDetE.throwError (.invalidCapability 1)
      next (root, asid) : SEMonad ZL α) =
    ((match cap with
      | .archObjectCap (.pml4Cap root (some asid)) => NonDetE.returnOk (root, asid)
      | _ => NonDetE.throwError (.invalidCapability 1) : SEMonad ZL (ObjRef × Asid)) >>= next) := by
  cases cap with
  | archObjectCap arch =>
    cases arch with
    | pml4Cap _ map => cases map <;> rfl
    | _ => rfl
  | _ => rfl

private theorem tableDecoder_equiv (mapLabel unmapLabel : ArchInvocationLabels_H.arch_invocation_label)
    (label : Data) (args : List Data) (caps : List (Structures_A.cap × CslotPtr))
    (cap : Arch_Structs_A.arch_cap) (mapping : Option (Asid × VSpaceRef)) (bits : Nat)
    {mapH : ObjRef → Asid → VSpaceRef →
      HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation)}
    {mapL : ObjRef → Asid → VSpaceRef → SEMonad ZL ArchInvocation}
    (hmap : ∀ root asid aligned, MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (mapH root asid aligned) (mapL root asid aligned))
    (unmap : ArchInvocation_A.arch_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hb : BaseCarriers sL)
    (hbase : RootCapsInBaseRange caps) :
    MRelStep SR (SumExceptRel (FunRel embSyscallError) (FunRel embArchInv))
      (table_decoder_p mapLabel unmapLabel label args caps cap mapping bits mapH unmap sH)
      ((if Fl4Spec.invocationType label = embInvocationLabel (.ArchInvocationLabel mapLabel) then
        if args.length > 1 ∧ (caps.map fun (p : Structures_A.cap × CslotPtr) => match p with | (c, sl) => (embCap c, sl)).length > 0 then do
          let rootCap := (the ((caps.map fun (p : Structures_A.cap × CslotPtr) => match p with | (c, sl) => (embCap c, sl))[0]?)).1
          NonDetE.whenE (mapping ≠ none) (NonDetE.throwError (.invalidCapability 0))
          let aligned ← NonDetE.returnOk ((the args[0]?) &&& ~~~(Fl4Spec.mask bits))
          let (root, asid) ← match rootCap with
            | .archObjectCap (.pml4Cap ptr (some asid)) => NonDetE.returnOk (ptr, asid)
            | _ => NonDetE.throwError (.invalidCapability 1)
          NonDetE.whenE (Fl4Spec.userVtop < aligned) (NonDetE.throwError (.invalidArgument 0))
          let found ← Fl4Spec.lookupErrorOnFailure false (Fl4Spec.findVspaceForAsid asid)
          NonDetE.whenE (found ≠ root) (NonDetE.throwError (.invalidCapability 1))
          mapL root asid aligned
        else NonDetE.throwError .truncatedMessage
      else if Fl4Spec.invocationType label = embInvocationLabel (.ArchInvocationLabel unmapLabel) then do
        let final ← NonDetE.liftE (Fl4Spec.isFinalCap (embCap (.ArchObjectCap cap)))
        NonDetE.unlessE final (NonDetE.throwError .revokeFirst)
        NonDetE.returnOk (embArchInv unmap)
      else NonDetE.throwError .illegalOperation : SEMonad ZL ArchInvocation).run sL) := by
  unfold table_decoder_p
  by_cases hm : Fl4Spec.invocationType label = embInvocationLabel (.ArchInvocationLabel mapLabel)
  · rw [holIf_eq, ite_eq_left ((archInvocationLabel_iff label _).mpr hm), ite_eq_left hm]
    have hlen : holConj (holLt 1 args.length) (holLt 0 caps.length) = true ↔
        1 < args.length ∧ 0 < (caps.map fun (p : Structures_A.cap × CslotPtr) => match p with | (c, sl) => (embCap c, sl)).length := by
      rw [holConj_eq_true, holLt_eq_true, holLt_eq_true, List.length_map]
      rfl
    by_cases hargs : 1 < args.length ∧ 0 < caps.length
    · rw [holIf_eq, ite_eq_left (hlen.mpr (by simpa only [List.length_map] using hargs)),
        ite_eq_left (by simpa only [List.length_map] using hargs)]
      dsimp only
      have hmap0 := the_getElem_map
        (fun (p : Structures_A.cap × CslotPtr) => match p with | (c, sl) => (embCap c, sl)) caps 0 hargs.2
      rw [hmap0]
      have he : (match holNth caps 0 with | (c, sl) => (embCap c, sl)).1 =
          embCap (holNth caps 0).1 := by cases holNth caps 0; rfl
      rw [he]
      have hjoin (aligned : VSpaceRef) := bindRootCap_eq (embCap (holNth caps 0).1)
        (fun p => do
          NonDetE.whenE (Fl4Spec.userVtop < aligned) (NonDetE.throwError (.invalidArgument 0))
          let found ← Fl4Spec.lookupErrorOnFailure false (Fl4Spec.findVspaceForAsid p.2)
          NonDetE.whenE (found ≠ p.1) (NonDetE.throwError (.invalidCapability 1))
          mapL p.1 p.2 aligned)
      simp only [hjoin]
      apply tableMapping_equiv mapping bits _ _ hmap hs hb
      intro root asid hr
      have hmem : holNth caps 0 ∈ caps := by
        simp only [holNth, List.getElem?_eq_getElem hargs.2, holTheOpt]
        exact List.getElem_mem _
      have heq : holNth caps 0 = (.ArchObjectCap (.PML4Cap root (some asid)), (holNth caps 0).2) :=
        Prod.ext hr rfl
      rw [heq] at hmem
      exact hbase root asid _ hmem
    · have hnot : ¬(1 < args.length ∧ 0 < (caps.map fun (p : Structures_A.cap × CslotPtr) => match p with | (c, sl) => (embCap c, sl)).length) := by
        simpa only [List.length_map] using hargs
      rw [holIf_eq, ite_eq_right (mt hlen.mp hnot), ite_eq_right hnot]
      exact mrele_throwError (Re := FunRel embSyscallError) rfl sH sL hs
  · rw [holIf_eq, ite_eq_right (mt (archInvocationLabel_iff label _).mp hm), ite_eq_right hm]
    exact (mrele_if (Re := FunRel embSyscallError) (Ra := FunRel embArchInv)
      (archInvocationLabel_iff label (.ArchInvocationLabel unmapLabel))
      (fun _ => by
        refine mrele_bindE (mrele_liftE (isFinalCap_equiv (.ArchObjectCap cap))) fun fH fL hf => ?_
        subst hf
        exact mrele_kbindE (mrele_unlessE Iff.rfl (fun _ => mrele_throwError rfl)) (mrele_returnOk rfl))
      (fun _ => mrele_throwError rfl)) sH sL hs

/-- l4v: ArchDecode_A.decode_page_table_invocation, with the FL4 invocation ABI. -/
def decode_page_table_invocation_p (label : Data) (args : List Data) (slot : CslotPtr)
    (ptr : ObjRef) (mapping : Option (Asid × VSpaceRef)) (caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  table_decoder_p .X64PageTableMap .X64PageTableUnmap label args caps (.PageTableCap ptr mapping)
    mapping Arch_Structs_A.pd_shift_bits
    (fun root asid addr =>
      holBindE (Exceptions_A.lookup_error_on_failure false (ArchVSpaceAcc_A.lookup_pd_slot root addr)) fun target =>
        holBindE (holLiftE (ArchVSpaceAcc_A.get_pde target)) fun old =>
          holBindE (holUnlessE (holEq old .InvalidPDE) (holThrowError .DeleteFirst)) (holKBind
            (holBindE (holReturnOk (Arch_Structs_A.pde.PageTablePDE (Platform.addrFromPPtr ptr)
                (ArchDecode_A.filter_vm_attributes (ArchVMAttributes_A.attribs_from_word (holNth args 1)))
                VMRights_A.vm_read_write)) fun entry =>
              holBindE (holReturnOk (Structures_A.cap.ArchObjectCap (.PageTableCap ptr (some (asid, addr))))) fun cap =>
                holReturnOk (.InvokePageTable (.PageTableMap cap slot entry target root)))))
    (.InvokePageTable (.PageTableUnmap (.ArchObjectCap (.PageTableCap ptr mapping)) slot))

theorem patched_decodePageTableInvocation_equiv (label : Data) (args : List Data) (slot : CslotPtr)
    (ptr : ObjRef) (mapping : Option (Asid × VSpaceRef)) (caps : List (Structures_A.cap × CslotPtr))
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hb : BaseCarriers sL)
    (hbase : RootCapsInBaseRange caps) :
    MRelStep SR (SumExceptRel (FunRel embSyscallError) (FunRel embArchInv))
      (decode_page_table_invocation_p label args slot ptr mapping caps sH)
      ((Fl4Spec.decodePageTableInvocation label args slot (embArchCap (.PageTableCap ptr mapping))
        (caps.map fun (cap, slot) => (embCap cap, slot))).run sL) := by
  let mapL : ObjRef → Asid → VSpaceRef → SEMonad ZL ArchInvocation := fun root asid addr => do
    let target ← Fl4Spec.lookupErrorOnFailure false (Fl4Spec.lookupPdSlot root addr)
    let old ← NonDetE.liftE (Fl4Spec.getPde target)
    NonDetE.unlessE (old = .invalidPDE) (NonDetE.throwError .deleteFirst)
    let entry ← NonDetE.returnOk (PDE.pageTablePDE (Fl4Spec.addrFromPPtr ptr)
      (Fl4Spec.filterVmAttributes (Fl4Spec.attribsFromWord (the args[1]?))) vmReadWrite)
    let cap ← NonDetE.returnOk (Cap.archObjectCap (.pageTableCap ptr (some (asid, addr))))
    NonDetE.returnOk (.invokePageTable (.pageTableMap cap slot entry target root))
  unfold decode_page_table_invocation_p Fl4Spec.decodePageTableInvocation
  simp only [embArchCap]
  refine tableDecoder_equiv .X64PageTableMap .X64PageTableUnmap label args caps
    (.PageTableCap ptr mapping) mapping Arch_Structs_A.pd_shift_bits (mapL := mapL) ?_ _ hs hb hbase
  intro root asid addr
  unfold mapL
  refine mrele_bindE (lookupErrorOnFailure_equiv false (lookupPdSlot_equiv root addr)) fun dH dL hd => ?_
  subst hd
  refine mrele_bindE (mrele_liftE (getPde_equiv dH)) fun pH pL hp => ?_
  subst hp
  refine mrele_kbindE (mrele_unlessE (by
    rw [holEq_eq_true]
    cases pH <;> simp [embPDE]) (fun _ => mrele_throwError rfl)) ?_
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embPDE) (by
    simp only [FunRel, embPDE, addrFromPPtr_eq, attribsFromWord_eq, filterVmAttributes_eq, vmReadWrite_eq]
    rfl)) fun eH eL he => ?_
  subst he
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) rfl) fun cH cL hc => ?_
  subst hc
  exact mrele_returnOk rfl

/-- l4v: ArchDecode_A.decode_page_directory_invocation, with the FL4 invocation ABI. -/
def decode_page_directory_invocation_p (label : Data) (args : List Data) (slot : CslotPtr)
    (ptr : ObjRef) (mapping : Option (Asid × VSpaceRef)) (caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  table_decoder_p .X64PageDirectoryMap .X64PageDirectoryUnmap label args caps (.PageDirectoryCap ptr mapping)
    mapping Arch_Structs_A.pdpt_shift_bits
    (fun root asid addr =>
      holBindE (Exceptions_A.lookup_error_on_failure false (ArchVSpaceAcc_A.lookup_pdpt_slot root addr)) fun target =>
        holBindE (holLiftE (ArchVSpaceAcc_A.get_pdpte target)) fun old =>
          holBindE (holUnlessE (holEq old .InvalidPDPTE) (holThrowError .DeleteFirst)) (holKBind
            (holBindE (holReturnOk (Arch_Structs_A.pdpte.PageDirectoryPDPTE (Platform.addrFromPPtr ptr)
                (ArchDecode_A.filter_vm_attributes (ArchVMAttributes_A.attribs_from_word (holNth args 1)))
                VMRights_A.vm_read_write)) fun entry =>
              holBindE (holReturnOk (Structures_A.cap.ArchObjectCap (.PageDirectoryCap ptr (some (asid, addr))))) fun cap =>
                holReturnOk (.InvokePageDirectory (.PageDirectoryMap cap slot entry target root)))))
    (.InvokePageDirectory (.PageDirectoryUnmap (.ArchObjectCap (.PageDirectoryCap ptr mapping)) slot))

theorem patched_decodePageDirectoryInvocation_equiv (label : Data) (args : List Data) (slot : CslotPtr)
    (ptr : ObjRef) (mapping : Option (Asid × VSpaceRef)) (caps : List (Structures_A.cap × CslotPtr))
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hb : BaseCarriers sL)
    (hbase : RootCapsInBaseRange caps) :
    MRelStep SR (SumExceptRel (FunRel embSyscallError) (FunRel embArchInv))
      (decode_page_directory_invocation_p label args slot ptr mapping caps sH)
      ((Fl4Spec.decodePageDirectoryInvocation label args slot (embArchCap (.PageDirectoryCap ptr mapping))
        (caps.map fun (cap, slot) => (embCap cap, slot))).run sL) := by
  let mapL : ObjRef → Asid → VSpaceRef → SEMonad ZL ArchInvocation := fun root asid addr => do
    let target ← Fl4Spec.lookupErrorOnFailure false (Fl4Spec.lookupPdptSlot root addr)
    let old ← NonDetE.liftE (Fl4Spec.getPdpte target)
    NonDetE.unlessE (old = .invalidPDPTE) (NonDetE.throwError .deleteFirst)
    let entry ← NonDetE.returnOk (PDPTE.pageDirectoryPDPTE (Fl4Spec.addrFromPPtr ptr)
      (Fl4Spec.filterVmAttributes (Fl4Spec.attribsFromWord (the args[1]?))) vmReadWrite)
    let cap ← NonDetE.returnOk (Cap.archObjectCap (.pageDirectoryCap ptr (some (asid, addr))))
    NonDetE.returnOk (.invokePageDirectory (.pageDirectoryMap cap slot entry target root))
  unfold decode_page_directory_invocation_p Fl4Spec.decodePageDirectoryInvocation
  simp only [embArchCap]
  refine tableDecoder_equiv .X64PageDirectoryMap .X64PageDirectoryUnmap label args caps
    (.PageDirectoryCap ptr mapping) mapping Arch_Structs_A.pdpt_shift_bits (mapL := mapL) ?_ _ hs hb hbase
  intro root asid addr
  unfold mapL
  refine mrele_bindE (lookupErrorOnFailure_equiv false (lookupPdptSlot_equiv root addr)) fun dH dL hd => ?_
  subst hd
  refine mrele_bindE (mrele_liftE (getPdpte_equiv dH)) fun pH pL hp => ?_
  subst hp
  refine mrele_kbindE (mrele_unlessE (by
    rw [holEq_eq_true]
    cases pH <;> simp [embPDPTE]) (fun _ => mrele_throwError rfl)) ?_
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embPDPTE) (by
    simp only [FunRel, embPDPTE, addrFromPPtr_eq, attribsFromWord_eq, filterVmAttributes_eq, vmReadWrite_eq]
    rfl)) fun eH eL he => ?_
  subst he
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) rfl) fun cH cL hc => ?_
  subst hc
  exact mrele_returnOk rfl

/-- l4v: ArchDecode_A.decode_pdpt_invocation, with the FL4 invocation ABI. -/
def decode_pdpt_invocation_p (label : Data) (args : List Data) (slot : CslotPtr)
    (ptr : ObjRef) (mapping : Option (Asid × VSpaceRef)) (caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  table_decoder_p .X64PDPTMap .X64PDPTUnmap label args caps (.PDPointerTableCap ptr mapping)
    mapping Arch_Structs_A.pml4_shift_bits
    (fun root asid addr =>
      holBindE (holReturnOk (ArchVSpaceAcc_A.lookup_pml4_slot root addr)) fun target =>
        holBindE (holLiftE (ArchVSpaceAcc_A.get_pml4e target)) fun old =>
          holBindE (holUnlessE (holEq old .InvalidPML4E) (holThrowError .DeleteFirst)) (holKBind
            (holBindE (holReturnOk (Arch_Structs_A.pml4e.PDPointerTablePML4E (Platform.addrFromPPtr ptr)
                (ArchDecode_A.filter_vm_attributes (ArchVMAttributes_A.attribs_from_word (holNth args 1)))
                VMRights_A.vm_read_write)) fun entry =>
              holBindE (holReturnOk (Structures_A.cap.ArchObjectCap (.PDPointerTableCap ptr (some (asid, addr))))) fun cap =>
                holReturnOk (.InvokePDPT (.PDPTMap cap slot entry target root)))))
    (.InvokePDPT (.PDPTUnmap (.ArchObjectCap (.PDPointerTableCap ptr mapping)) slot))

theorem patched_decodePdptInvocation_equiv (label : Data) (args : List Data) (slot : CslotPtr)
    (ptr : ObjRef) (mapping : Option (Asid × VSpaceRef)) (caps : List (Structures_A.cap × CslotPtr))
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hb : BaseCarriers sL)
    (hbase : RootCapsInBaseRange caps) :
    MRelStep SR (SumExceptRel (FunRel embSyscallError) (FunRel embArchInv))
      (decode_pdpt_invocation_p label args slot ptr mapping caps sH)
      ((Fl4Spec.decodePdptInvocation label args slot (embArchCap (.PDPointerTableCap ptr mapping))
        (caps.map fun (cap, slot) => (embCap cap, slot))).run sL) := by
  let mapL : ObjRef → Asid → VSpaceRef → SEMonad ZL ArchInvocation := fun root asid addr => do
    let target ← NonDetE.returnOk (Fl4Spec.lookupPml4Slot root addr)
    let old ← NonDetE.liftE (Fl4Spec.getPml4e target)
    NonDetE.unlessE (old = .invalidPML4E) (NonDetE.throwError .deleteFirst)
    let entry ← NonDetE.returnOk (PML4E.pdPointerTablePML4E (Fl4Spec.addrFromPPtr ptr)
      (Fl4Spec.filterVmAttributes (Fl4Spec.attribsFromWord (the args[1]?))) vmReadWrite)
    let cap ← NonDetE.returnOk (Cap.archObjectCap (.pdPointerTableCap ptr (some (asid, addr))))
    NonDetE.returnOk (.invokePDPT (.pdptMap cap slot entry target root))
  unfold decode_pdpt_invocation_p Fl4Spec.decodePdptInvocation
  simp only [embArchCap]
  refine tableDecoder_equiv .X64PDPTMap .X64PDPTUnmap label args caps
    (.PDPointerTableCap ptr mapping) mapping Arch_Structs_A.pml4_shift_bits (mapL := mapL) ?_ _ hs hb hbase
  intro root asid addr
  unfold mapL
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (lookupPml4Slot_eq root addr).symm) fun dH dL hd => ?_
  subst hd
  refine mrele_bindE (mrele_liftE (getPml4e_equiv dH)) fun pH pL hp => ?_
  subst hp
  refine mrele_kbindE (mrele_unlessE (by
    rw [holEq_eq_true]
    cases pH <;> simp [embPML4E]) (fun _ => mrele_throwError rfl)) ?_
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embPML4E) (by
    simp only [FunRel, embPML4E, addrFromPPtr_eq, attribsFromWord_eq, filterVmAttributes_eq, vmReadWrite_eq]
    rfl)) fun eH eL he => ?_
  subst he
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) rfl) fun cH cL hc => ?_
  subst hc
  exact mrele_returnOk rfl

private theorem embVMAttribute_injective : Function.Injective embVMAttribute := by
  intro a b h
  cases a <;> cases b <;> simp [embVMAttribute] at h
  · rename_i x y
    cases x <;> cases y <;> simp_all [embTableAttr]
  all_goals rfl

private theorem vmAttrs_diff (attrs mask : Set ArchVMAttributes_A.vm_attribute) :
    embVMAttrs (attrs \ mask) = embVMAttrs attrs \ embVMAttrs mask :=
  set_image_diff embVMAttribute_injective attrs mask

theorem attrMask_eq : Fl4Spec.attrMask = embVMAttrs ArchVSpace_A.attr_mask := by
  simp [Fl4Spec.attrMask, embVMAttrs, ArchVSpace_A.attr_mask, holInsert_eq,
    HolCompleteLattice.holBot, Set.image_insert_eq, embVMAttribute, embTableAttr]

theorem attrMaskPat_eq : Fl4Spec.attrMask' = embVMAttrs ArchVSpace_A.attr_mask' := by
  unfold Fl4Spec.attrMask' ArchVSpace_A.attr_mask' embVMAttrs
  rw [attrMask_eq]
  simp [embVMAttrs, HolCompleteLattice.holSup, holInsert_eq, HolCompleteLattice.holBot,
    Set.image_insert_eq, embVMAttribute]

theorem checkVpAlignment_equiv (size : MachineTypes.vmpage_size) (addr : VSpaceRef) :
    MRelE SR (FunRel embSyscallError) Eq
      (ArchDecode_A.check_vp_alignment size addr)
      (Fl4Spec.checkVpAlignment (embVMPageSize size) addr) := by
  unfold ArchDecode_A.check_vp_alignment Fl4Spec.checkVpAlignment
  exact mrele_unlessE (by rw [pageBitsForSize_eq]; exact isAligned_iff _ _)
    (fun _ => mrele_throwError rfl)

theorem ensureSafeMapping_equiv (entry : Arch_Structs_A.vm_page_entry) (slot : ObjRef) :
    MRelE SR (FunRel embSyscallError) Eq
      (ArchVSpace_A.ensure_safe_mapping (entry, slot))
      (Fl4Spec.ensureSafeMapping (embVMPageEntry entry, slot)) := by
  cases entry with
  | VMPTE pte => cases pte <;> exact mrele_returnOk rfl
  | VMPDE pde =>
    cases pde with
    | InvalidPDE => exact mrele_returnOk rfl
    | PageTablePDE _ _ _ => exact mrele_fail_liftE
    | LargePagePDE _ _ _ =>
      refine mrele_bindE (mrele_liftE (getPde_equiv slot)) fun eH eL he => ?_
      subst he
      cases eH <;> first | exact mrele_returnOk rfl | exact mrele_throwError rfl
  | VMPDPTE pdpte =>
    cases pdpte with
    | InvalidPDPTE => exact mrele_returnOk rfl
    | PageDirectoryPDPTE _ _ _ => exact mrele_fail_liftE
    | HugePagePDPTE _ _ _ =>
      refine mrele_bindE (mrele_liftE (getPdpte_equiv slot)) fun eH eL he => ?_
      subst he
      cases eH <;> first | exact mrele_returnOk rfl | exact mrele_throwError rfl

private theorem createHugeMapping_equiv (base addr root : ObjRef) (rs : Set CapRights_A.rights)
    (attrs : Set ArchVMAttributes_A.vm_attribute) :
    MRelE SR (FunRel embSyscallError) (ProdRel (FunRel embVMPageEntry) Eq)
      (ArchVSpace_A.create_mapping_entries base addr .X64HugePage rs attrs root)
      (do
        let slot ← Fl4Spec.lookupErrorOnFailure false (Fl4Spec.lookupPdptSlot root addr)
        NonDetE.returnOk (.vmPDPTE (.hugePagePDPTE base (embVMAttrs attrs \ Fl4Spec.attrMask')
          (embRightsSet rs)), slot)) := by
  unfold ArchVSpace_A.create_mapping_entries
  refine mrele_bindE (lookupErrorOnFailure_equiv false (lookupPdptSlot_equiv root addr))
    fun tH tL ht => ?_
  subst ht
  exact mrele_returnOk ⟨by simp [FunRel, embVMPageEntry, embPDPTE, HolSub.subVal, attrMaskPat_eq, vmAttrs_diff],
    rfl⟩

omit [StateExt ZL] in
private theorem createHugeMapping_read (base addr root : ObjRef) (rs : VMRights)
    (attrs : VMAttributes) (s : State ZL) :
    (Fl4Spec.createMappingEntries base addr .x64HugePage rs attrs root).run s =
    ((do
      NonDetE.unlessE s.archState.x64Plat.hugePages (NonDetE.throwError .illegalOperation)
      let slot ← Fl4Spec.lookupErrorOnFailure false (Fl4Spec.lookupPdptSlot root addr)
      NonDetE.returnOk (.vmPDPTE (.hugePagePDPTE base (attrs \ Fl4Spec.attrMask') rs), slot) :
      SEMonad ZL (VMPageEntry × ObjRef)).run s) := by
  unfold Fl4Spec.createMappingEntries
  let next : Bool → SEMonad ZL (VMPageEntry × ObjRef) := fun huge => do
    NonDetE.unlessE huge (NonDetE.throwError .illegalOperation)
    let slot ← Fl4Spec.lookupErrorOnFailure false (Fl4Spec.lookupPdptSlot root addr)
    NonDetE.returnOk (.vmPDPTE (.hugePagePDPTE base (attrs \ Fl4Spec.attrMask') rs), slot)
  change NonDet.bind
    (NonDet.bind (NonDet.gets fun st : State ZL => st.archState.x64Plat.hugePages)
      (fun huge => NonDet.pure (.ok huge))) (ExceptT.bindCont next) s =
    (next s.archState.x64Plat.hugePages).run s
  simp [NonDet.bind, NonDet.gets, NonDet.pure, ExceptT.bindCont]
  rfl

theorem patched_createMappingEntries_equiv (size : MachineTypes.vmpage_size)
    (base addr root : ObjRef) (rs : Set CapRights_A.rights) (attrs : Set ArchVMAttributes_A.vm_attribute)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (huge : Bool) (hhuge : size = .X64HugePage → huge = sL.archState.x64Plat.hugePages) :
    MRelStep SR (SumExceptRel (FunRel embSyscallError) (ProdRel (FunRel embVMPageEntry) Eq))
      (Patched.create_mapping_entries huge base addr size rs attrs root sH)
      ((Fl4Spec.createMappingEntries base addr (embVMPageSize size) (embRightsSet rs) (embVMAttrs attrs) root).run sL) := by
  cases size with
  | X64SmallPage =>
    refine (mrele_bindE (Re := FunRel embSyscallError)
      (lookupErrorOnFailure_equiv false (lookupPtSlot_equiv root addr)) fun tH tL ht => ?_) sH sL hs
    subst ht
    exact mrele_returnOk ⟨by simp [FunRel, embVMPageEntry, embPTE, HolSub.subVal, attrMask_eq, vmAttrs_diff], rfl⟩
  | X64LargePage =>
    refine (mrele_bindE (Re := FunRel embSyscallError)
      (lookupErrorOnFailure_equiv false (lookupPdSlot_equiv root addr)) fun tH tL ht => ?_) sH sL hs
    subst ht
    exact mrele_returnOk ⟨by simp [FunRel, embVMPageEntry, embPDE, HolSub.subVal, attrMask_eq, vmAttrs_diff], rfl⟩
  | X64HugePage =>
    have hplatform := hhuge rfl
    change MRelStep SR (SumExceptRel (FunRel embSyscallError) (ProdRel (FunRel embVMPageEntry) Eq))
      _ ((Fl4Spec.createMappingEntries base addr .x64HugePage (embRightsSet rs) (embVMAttrs attrs) root).run sL)
    rw [createHugeMapping_read, ← hplatform]
    cases huge
    · change MRelStep SR (SumExceptRel (FunRel embSyscallError) (ProdRel (FunRel embVMPageEntry) Eq))
        (holThrowError .IllegalOperation sH)
        (NonDet.bind (NonDet.pure (.error .illegalOperation : Except SyscallError Unit))
          (ExceptT.bindCont _) sL)
      rw [IpcCancel.nonDet_bind_pure_left]
      exact mrele_throwError (Re := FunRel embSyscallError) rfl sH sL hs
    · change MRelStep SR (SumExceptRel (FunRel embSyscallError) (ProdRel (FunRel embVMPageEntry) Eq))
        (ArchVSpace_A.create_mapping_entries base addr .X64HugePage rs attrs root sH)
        (NonDet.bind (NonDet.pure (.ok () : Except SyscallError Unit)) (ExceptT.bindCont _) sL)
      rw [IpcCancel.nonDet_bind_pure_left]
      exact createHugeMapping_equiv base addr root rs attrs sH sL hs

private theorem freeAsidPoolSelect_eq (pool : AsidLowIndex → Option ObjRef) (base : Asid) :
    Deterministic_A.free_asid_pool_select pool base = Fl4Spec.freeAsidPoolSelect pool base := by
  let eligible : AsidLowIndex × Option ObjRef → Bool := fun (idx, entry) =>
    decide (ucast 64 idx + base ≠ 0 ∧ entry = none)
  have hfilter : holCaseProd (fun (idx : AsidLowIndex) (entry : Option ObjRef) =>
      holConj (holNot (holEq (HolAdd.addVal (holUcast (w := 64) idx) base) HolZero.zeroVal))
        (holEq entry none)) = eligible := by
    funext p
    obtain ⟨idx, entry⟩ := p
    apply Bool.eq_iff_iff.mpr
    simp only [eligible, holCaseProd_eq, holConj_eq_true, holNot_eq_true, ne_eq,
      holEq_eq_true, decide_eq_true_eq]
    rfl
  unfold Deterministic_A.free_asid_pool_select Fl4Spec.freeAsidPoolSelect
  have hassocs : holAssocs pool = Fl4Spec.assocs pool := rfl
  have hhead (xs : List (AsidLowIndex × Option ObjRef)) : holHd xs = Fl4Spec.the xs.head? := by
    cases xs <;> rfl
  rw [holListFilter, hassocs, hfilter, hhead]

private def free_pool_indices (pool : AsidLowIndex → Option ObjRef) (base : Asid) :
    Set AsidLowIndex :=
  HolCompleteLattice.holInf (HolNeg.negVal (holDom pool))
    (holCollect fun x => holNot (holEq (holUcast (w := 64) x + base) 0))

private theorem freePoolIndices_eq (pool : AsidLowIndex → Option ObjRef) (base : Asid) :
    free_pool_indices pool base = (Fl4Spec.dom pool)ᶜ ∩ {idx | Fl4Spec.ucast 64 idx + base ≠ 0} := by
  unfold free_pool_indices
  ext idx
  simp only [HolCompleteLattice.holInf, Set.mem_inter_iff, holCollect_eq, Set.mem_ofPred_eq,
    holNot_eq_true, ne_eq, holEq_eq_true]
  rfl

/-- l4v: the ASID-pool branch of ArchDecode_A.arch_decode_invocation, with the FL4 labels. -/
def decode_asid_pool_invocation_p (label : Data) (poolPtr base : ObjRef)
    (caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  holIf (holEq (Patched.invocation_type label) (.ArchInvocationLabel .X64ASIDPoolAssign))
    (holIf (holLt 0 caps.length)
      (let (pd, pdSlot) := holNth caps 0
       match pd with
       | .ArchObjectCap (.PML4Cap _ none) =>
         holBindE (holLiftE (holGets fun s => s.arch_state.x64_asid_table)) fun table =>
           holBindE (holReturnOk (table (ArchVSpaceAcc_A.asid_high_bits_of base))) fun ptr =>
             holBindE (holWhenE (holEq ptr none) (holThrowError (.FailedLookup false .InvalidRoot))) (holKBind
               (holBindE (holWhenE (holNot (holEq poolPtr (holTheOpt ptr))) (holThrowError (.InvalidCapability 0))) (holKBind
                 (holBindE (holLiftE (ArchVSpaceAcc_A.get_asid_pool poolPtr)) fun pool =>
                   holBindE (holReturnOk (free_pool_indices pool base)) fun free =>
                     holBindE (holWhenE (holEq free ∅) (holThrowError .DeleteFirst)) (holKBind
                       (holBindE (holLiftE (Deterministic_A.select_ext
                           (fun _ => Deterministic_A.free_asid_pool_select pool base) free)) fun offset =>
                         holReturnOk (.InvokeASIDPool (.Assign (holUcast (w := 64) offset + base) poolPtr pdSlot))))))))
       | _ => holThrowError (.InvalidCapability 1))
      (holThrowError .TruncatedMessage))
    (holThrowError .IllegalOperation)

theorem patched_decodeAsidPoolInvocation_equiv (label : Data) (args : List Data) (slot : CslotPtr)
    (capIndex : CapRef) (poolPtr base : ObjRef) (caps : List (Structures_A.cap × CslotPtr))
    (hbase : BaseAsid base) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (decode_asid_pool_invocation_p label poolPtr base caps)
      (Fl4Spec.archDecodeInvocation label args capIndex slot (embArchCap (.ASIDPoolCap poolPtr base))
        (caps.map fun (cap, slot) => (embCap cap, slot))) := by
  unfold decode_asid_pool_invocation_p Fl4Spec.archDecodeInvocation
  refine mrele_if (archInvocationLabel_iff label (.ArchInvocationLabel .X64ASIDPoolAssign))
    ?_ (fun _ => mrele_throwError rfl)
  intro _
  refine mrele_if (by rw [holLt_eq_true, List.length_map]; rfl) ?_ (fun _ => mrele_throwError rfl)
  intro hlen
  cases caps with
  | nil => simp at hlen
  | cons head tail =>
    obtain ⟨c, cs⟩ := head
    cases c with
    | ArchObjectCap a =>
      cases a with
      | PML4Cap p ma =>
        cases ma with
        | some _ => exact mrele_throwError rfl
        | none =>
          refine mrele_bindE (mrele_liftE (mrel_gets
            (Ra := fun tH tL => tH (ArchVSpaceAcc_A.asid_high_bits_of base) = tL (Fl4Spec.asidHighBitsOf base))
            (fun _ _ h => (asidTable_eq h base hbase).symm))) fun tH tL ht => ?_
          refine mrele_bindE (mrele_returnOk (Ra := Eq) ht) fun pH pL hp => ?_
          subst hp
          refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) (by rw [holEq_eq_true]) rfl fun _ => ?_
          have hthe : Fl4Spec.the pH = holTheOpt pH := by cases pH <;> rfl
          refine mrele_kbindE (mrele_whenE (by rw [hthe]; simp [holNot_eq_true, holEq_eq_true])
            (fun _ => mrele_throwError rfl)) ?_
          refine mrele_bindE (mrele_liftE (getAsidPool_equiv poolPtr)) fun pH pL hp => ?_
          subst hp
          refine mrele_bindE (mrele_returnOk (Ra := Eq) (freePoolIndices_eq pH base)) fun fH fL hf => ?_
          subst hf
          refine mrele_kbindE (mrele_whenE (by rw [holEq_eq_true]) (fun _ => mrele_throwError rfl)) ?_
          refine mrele_bindE (mrele_liftE (selectExt_equiv
            (fun _ _ _ => freeAsidPoolSelect_eq pH base) (setRel_eq fH)
            (fun _ _ h => by subst h; rfl))) fun oH oL ho => ?_
          subst ho
          exact mrele_returnOk rfl
      | _ => exact mrele_throwError rfl
    | _ => exact mrele_throwError rfl

private theorem freeAsidSelect_eq (table : AsidHighIndex → Option ObjRef) :
    Patched.free_asid_select_p table = Fl4Spec.freeAsidSelect table := by
  let eligible : AsidHighIndex × Option ObjRef → Bool := fun (idx, entry) =>
    decide (idx ≤ 2 ^ Fl4Spec.asidHighBits - 1 ∧ entry = none)
  have hfilter : holCaseProd (fun (idx : AsidHighIndex) (entry : Option ObjRef) =>
      holConj (holLe idx (2 ^ (11 : Nat) - 1)) (holEq entry none)) = eligible := by
    funext p
    obtain ⟨idx, entry⟩ := p
    apply Bool.eq_iff_iff.mpr
    simp only [eligible, holCaseProd_eq, holConj_eq_true, holLe_eq_true, holEq_eq_true, decide_eq_true_eq]
    rfl
  unfold Patched.free_asid_select_p Fl4Spec.freeAsidSelect
  have hassocs : holAssocs table = Fl4Spec.assocs table := rfl
  have hhead (xs : List (AsidHighIndex × Option ObjRef)) : holHd xs = Fl4Spec.the xs.head? := by
    cases xs <;> rfl
  rw [holListFilter, hassocs, hfilter, hhead]

/-- l4v: the ASID-control branch of ArchDecode_A.arch_decode_invocation,
using the widened ASID index and FL4 invocation labels. -/
def decode_asid_control_invocation_p (label : Data) (args : List Data)
    (caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  holIf (holEq (Patched.invocation_type label) (.ArchInvocationLabel .X64ASIDControlMakePool))
    (holIf (holConj (holLt 1 args.length) (holLt 1 caps.length))
      (let (untyped, parent) := holNth caps 0
       let root := (holNth caps 1).1
       holBindE (holLiftE (holGets fun s => Patched.widen_asid_table s.arch_state.x64_asid_table)) fun table =>
         holBindE (holReturnOk (HolNeg.negVal (holDom table))) fun free =>
           holBindE (holWhenE (holEq free ∅) (holThrowError .DeleteFirst)) (holKBind
             (holBindE (holLiftE (Deterministic_A.select_ext (fun _ => Patched.free_asid_select_p table) free)) fun idx =>
               holBindE (holReturnOk (holWordShiftl (holUcast (w := 64) idx) MiscMachine_A.asid_low_bits)) fun base =>
                 holBindE (match untyped with
                   | .UntypedCap false ptr bits _ => holReturnOk (ptr, bits)
                   | _ => holThrowError (.InvalidCapability 1)) fun (ptr, bits) =>
                   holBindE (holIf (holEq bits MachineTypes.pageBits)
                     (holBindE (CSpace_A.ensure_no_children parent) (holKBind (holReturnOk ptr)))
                     (holThrowError (.InvalidCapability 1))) fun frame =>
                     holBindE (lookup_target_slot_p root (holToBl (holNth args 0)) (holUnsigned (holNth args 1))) fun dst =>
                       holBindE (ensure_empty_p dst) (holKBind
                         (holReturnOk (.InvokeASIDControl (.MakePool frame dst parent base)))))))
      (holThrowError .TruncatedMessage))
    (holThrowError .IllegalOperation)

theorem patched_decodeAsidControlInvocation_equiv (label : Data) (args : List Data)
    (slot : CslotPtr) (capIndex : CapRef) (caps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (decode_asid_control_invocation_p label args caps)
      (Fl4Spec.archDecodeInvocation label args capIndex slot (embArchCap .ASIDControlCap)
        (caps.map fun (cap, slot) => (embCap cap, slot))) := by
  unfold decode_asid_control_invocation_p Fl4Spec.archDecodeInvocation
  refine mrele_if (archInvocationLabel_iff label (.ArchInvocationLabel .X64ASIDControlMakePool))
    ?_ (fun _ => mrele_throwError rfl)
  intro _
  refine mrele_if (by rw [holConj_eq_true, holLt_eq_true, holLt_eq_true, List.length_map]; rfl)
    ?_ (fun _ => mrele_throwError rfl)
  intro hlen
  cases caps with
  | nil => simp at hlen
  | cons first rest =>
    cases rest with
    | nil => simp at hlen
    | cons second rest =>
      obtain ⟨untyped, parent⟩ := first
      obtain ⟨root, rootSlot⟩ := second
      refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) (fun _ _ hs => by
        rw [hs.archState_eq]
        rfl))) fun tH tL ht => ?_
      subst ht
      refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun fH fL hf => ?_
      subst hf
      refine mrele_kbindE (mrele_whenE (by rw [holEq_eq_true]) (fun _ => mrele_throwError rfl)) ?_
      refine mrele_bindE (mrele_liftE (selectExt_equiv
        (fun _ _ _ => freeAsidSelect_eq tH) (setRel_eq fH) (fun _ _ h => by subst h; rfl)))
        fun iH iL hi => ?_
      subst hi
      refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun bH bL hb => ?_
      subst hb
      cases untyped <;>
        try exact mrele_bindE (Ra := fun _ _ => False) (mrele_throwError rfl) (fun _ _ h => h.elim)
      rename_i dev ptr bits _
      cases dev
      rotate_left
      · exact mrele_bindE (Ra := fun _ _ => False) (mrele_throwError rfl) (fun _ _ h => h.elim)
      refine mrele_bindE (mrele_returnOk (Ra := Eq) (show (ptr, bits) = (ptr, bits) from rfl))
        fun uH uL hu => ?_
      subst hu
      obtain ⟨ptr, bits⟩ := uH
      refine mrele_bindE (mrele_if (by rw [holEq_eq_true]; rfl)
        (fun _ => mrele_kbindE (ensureNoChildren_equiv parent) (mrele_returnOk rfl))
        (fun _ => mrele_throwError rfl)) fun fH fL hf => ?_
      subst hf
      refine mrele_bindE (patched_lookupTargetSlot_equiv root _ _) fun dH dL hd => ?_
      subst hd
      exact mrele_kbindE (patched_ensureEmpty_equiv dH) (mrele_returnOk rfl)

private theorem nonDetBind_assoc {σ α β γ : Type}
    (m : NonDet σ α) (f : α → NonDet σ β) (g : β → NonDet σ γ) :
    NonDet.bind (NonDet.bind m f) g = NonDet.bind m (fun a => NonDet.bind (f a) g) := by
  funext s
  apply Prod.ext
  · ext result
    simp only [NonDet.bind, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, ⟨a, ha, hb⟩, hr⟩
      exact ⟨a, ha, b, hb, hr⟩
    · rintro ⟨a, ha, b, hb, hr⟩
      exact ⟨b, ⟨a, ha, hb⟩, hr⟩
  · simp only [NonDet.bind, Set.mem_ofPred_eq, eq_iff_iff]
    aesop

private theorem exceptBind_assoc {σ ε α β γ : Type}
    (m : NonDetE σ ε α) (f : α → NonDetE σ ε β) (g : β → NonDetE σ ε γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  change NonDet.bind (NonDet.bind m.run (ExceptT.bindCont fun a => (f a).run))
    (ExceptT.bindCont fun b => (g b).run) =
    NonDet.bind m.run (ExceptT.bindCont fun a =>
      NonDet.bind (f a).run (ExceptT.bindCont fun b => (g b).run))
  rw [nonDetBind_assoc]
  congr 1
  funext result s
  cases result with
  | error e => exact congrFun (IpcCancel.nonDet_bind_pure_left _ _) s
  | ok a => rfl

private def check_page_mapping_p (mapping : Option (Asid × VSpaceRef))
    (mapType : MachineTypes.vmmap_type) (size : MachineTypes.vmpage_size)
    (asid : Asid) (vaddr : VSpaceRef) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Unit) :=
  match mapping with
  | some (oldAsid, oldAddr) =>
    holBindE (holWhenE (holNot (holEq oldAsid asid)) (holThrowError (.InvalidCapability 1)))
      (holKBind (holBindE (holWhenE (holNot (holEq mapType .VMVSpaceMap)) (holThrowError .IllegalOperation))
        (holKBind (holWhenE (holNot (holEq oldAddr vaddr)) (holThrowError (.InvalidArgument 0))))))
  | none =>
    holBindE (holReturnOk (vaddr + holWordShiftl 1 (MachineTypes.pageBitsForSize size))) fun top =>
      holWhenE (holDisj (holLt Machine_A.user_vtop vaddr) (holLt Machine_A.user_vtop top))
        (holThrowError (.InvalidArgument 0))

private def checkPageMapping (mapping : Option (Asid × VSpaceRef))
    (mapType : VMMapType) (size : VMPageSize) (asid : Asid) (vaddr : VSpaceRef) :
    SEMonad ZL Unit :=
  match mapping with
  | some (oldAsid, oldAddr) => do
    NonDetE.whenE (oldAsid ≠ asid) (NonDetE.throwError (.invalidCapability 1))
    NonDetE.whenE (mapType ≠ .vmVSpaceMap) (NonDetE.throwError .illegalOperation)
    NonDetE.whenE (oldAddr ≠ vaddr) (NonDetE.throwError (.invalidArgument 0))
  | none => do
    let top ← NonDetE.returnOk (vaddr + (1 <<< Fl4Spec.pageBitsForSize size))
    NonDetE.whenE (vaddr > Fl4Spec.userVtop ∨ top > Fl4Spec.userVtop)
      (NonDetE.throwError (.invalidArgument 0))

private theorem checkPageMapping_equiv (mapping : Option (Asid × VSpaceRef))
    (mapType : MachineTypes.vmmap_type) (size : MachineTypes.vmpage_size)
    (asid : Asid) (vaddr : VSpaceRef) :
    MRelE SR (FunRel embSyscallError) Eq
      (check_page_mapping_p mapping mapType size asid vaddr)
      (checkPageMapping mapping (embVMMapType mapType) (embVMPageSize size) asid vaddr) := by
  cases mapping with
  | some p =>
    obtain ⟨oldAsid, oldAddr⟩ := p
    unfold check_page_mapping_p checkPageMapping
    refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true])
      (fun _ => mrele_throwError rfl)) ?_
    refine mrele_kbindE (mrele_whenE (by cases mapType <;> simp [holNot_eq_true, holEq_eq_true, embVMMapType])
      (fun _ => mrele_throwError rfl)) ?_
    exact mrele_whenE (by simp [holNot_eq_true, holEq_eq_true]) (fun _ => mrele_throwError rfl)
  | none =>
    unfold check_page_mapping_p checkPageMapping
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [pageBitsForSize_eq]; rfl)) fun tH tL ht => ?_
    subst ht
    exact mrele_whenE (by rw [holDisj_eq_true, holLt_eq_true, holLt_eq_true]; rfl)
      (fun _ => mrele_throwError rfl)

omit [Nonempty ZH] [Deterministic_A.state_ext_class ZH] in
private theorem checkPageMapping_state (mapping : Option (Asid × VSpaceRef))
    (mapType : MachineTypes.vmmap_type) (size : MachineTypes.vmpage_size)
    (asid : Asid) (vaddr : VSpaceRef)
    {s next : Structures_A.state ZH} {u : Unit}
    (h : (Sum.inr u, next) ∈ (check_page_mapping_p mapping mapType size asid vaddr s).1) :
    next = s := by
  cases mapping with
  | some p =>
    obtain ⟨oldAsid, oldAddr⟩ := p
    simp only [check_page_mapping_p, holBindE, holBind, holKBind, Set.mem_ofPred_eq] at h
    obtain ⟨⟨res, t⟩, h₁, h₂⟩ := h
    cases res with
    | inl e => simp [holThrowError, holReturn] at h₂
    | inr _ =>
      rw [checkedUnit_state _ _ h₁] at h₂
      obtain ⟨⟨res, w⟩, h₂₁, h₂₂⟩ := h₂
      cases res with
      | inl e => simp [holThrowError, holReturn] at h₂₂
      | inr _ =>
        rw [checkedUnit_state _ _ h₂₁] at h₂₂
        exact checkedUnit_state _ _ h₂₂
  | none =>
    simp only [check_page_mapping_p, holBindE, holBind, Set.mem_ofPred_eq] at h
    obtain ⟨⟨res, t⟩, h₁, h₂⟩ := h
    cases res with
    | inl _ => simp [holReturnOk, holReturn] at h₁
    | inr _ =>
      rw [(returnOk_value_state h₁).2] at h₂
      exact checkedUnit_state _ _ h₂

private def finish_page_map_p (huge dev : Bool) (ptr : ObjRef)
    (rights : Set CapRights_A.rights) (size : MachineTypes.vmpage_size)
    (root : ObjRef) (asid : Asid) (vaddr mask attr : Data) (cte : CslotPtr) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  holBindE (Patched.create_mapping_entries huge (Platform.addrFromPPtr ptr) vaddr size
    (VMRights_A.mask_vm_rights rights (CSpace_A.data_to_rights mask))
    (ArchVMAttributes_A.attribs_from_word attr) root) fun entries =>
    holBindE (ArchVSpace_A.ensure_safe_mapping entries) (holKBind
      (holReturnOk (.InvokePage (.PageMap
        (.ArchObjectCap (.PageCap dev ptr rights .VMVSpaceMap size (some (asid, vaddr)))) cte entries root))))

private theorem finishPageMap_equiv (huge dev : Bool) (ptr : ObjRef)
    (rights : Set CapRights_A.rights) (size : MachineTypes.vmpage_size)
    (root : ObjRef) (asid : Asid) (vaddr mask attr : Data) (cte : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hhuge : size = .X64HugePage → huge = sL.archState.x64Plat.hugePages) :
    MRelStep SR (SumExceptRel (FunRel embSyscallError) (FunRel embArchInv))
      (finish_page_map_p huge dev ptr rights size root asid vaddr mask attr cte sH)
      ((do
        let entries ← Fl4Spec.createMappingEntries (Fl4Spec.addrFromPPtr ptr) vaddr (embVMPageSize size)
          (Fl4Spec.maskVmRights (embRightsSet rights) (Fl4Spec.dataToRights mask))
          (Fl4Spec.attribsFromWord attr) root
        Fl4Spec.ensureSafeMapping entries
        NonDetE.returnOk (.invokePage (.pageMap
          (.archObjectCap (.pageCap dev ptr (embRightsSet rights) .vmVSpaceMap (embVMPageSize size)
            (some (asid, vaddr)))) cte entries root)) : SEMonad ZL ArchInvocation).run sL) := by
  unfold finish_page_map_p
  rw [addrFromPPtr_eq, dataToRights_eq, maskVmRights_eq, attribsFromWord_eq]
  refine mrelStep_bindE_mem (patched_createMappingEntries_equiv size _ _ _ _ _ hs huge hhuge)
    fun eH eL he tH tL ht _ => ?_
  obtain ⟨entry, target⟩ := eH
  obtain ⟨entry', target'⟩ := eL
  obtain ⟨he, ht'⟩ := he
  subst he
  subst ht'
  exact mrele_kbindE (ensureSafeMapping_equiv entry target)
    (mrele_returnOk (Ra := FunRel embArchInv) rfl) tH tL ht

private def PreservesState {σ α : Type} (m : NonDet σ α) : Prop :=
  ∀ {s t a}, (a, t) ∈ (m s).1 → t = s

private theorem preservesState_bind {σ α β : Type} {m : NonDet σ α}
    {next : α → NonDet σ β} (hm : PreservesState m) (hn : ∀ a, PreservesState (next a)) :
    PreservesState (NonDet.bind m next) := by
  rintro s t b ⟨⟨a, u⟩, h₁, h₂⟩
  exact (hn a h₂).trans (hm h₁)

private theorem preservesState_pure {σ α : Type} (a : α) : PreservesState (NonDet.pure (σ := σ) a) := by
  intro s t b h
  exact (Prod.mk.inj (Set.mem_singleton_iff.mp h)).2

private theorem preservesState_fail {σ α : Type} : PreservesState (NonDet.fail (σ := σ) (α := α)) := by
  intro s t a h
  exact (Set.mem_empty_iff_false _ |>.mp h).elim

private theorem preservesState_gets {σ α : Type} (f : σ → α) :
    PreservesState (NonDet.gets f) := by
  intro s t a h
  exact preservesState_pure (f s) h

private theorem preservesState_bindE {σ ε α β : Type} {m : NonDetE σ ε α}
    {next : α → NonDetE σ ε β}
    (hm : PreservesState m.run) (hn : ∀ a, PreservesState (next a).run) :
    PreservesState (m >>= next).run := by
  change PreservesState (NonDet.bind m.run (ExceptT.bindCont fun a => (next a).run))
  apply preservesState_bind hm
  intro outcome
  cases outcome with
  | error e =>
    change PreservesState (NonDet.pure (σ := σ) (Except.error e : Except ε β))
    apply preservesState_pure
  | ok a => exact hn a

private theorem preservesState_liftE {σ ε α : Type} {m : NonDet σ α}
    (hm : PreservesState m) : PreservesState (NonDetE.liftE (ε := ε) m).run :=
by
  change PreservesState (NonDet.bind m (fun a => NonDet.pure (Except.ok a : Except ε α)))
  apply preservesState_bind hm
  intro a
  apply preservesState_pure

private theorem preservesState_returnOk {σ ε α : Type} (a : α) :
    PreservesState (NonDetE.returnOk (σ := σ) (ε := ε) a).run :=
  @preservesState_pure σ (Except ε α) (Except.ok a)

private theorem preservesState_throwError {σ ε α : Type} (e : ε) :
    PreservesState (NonDetE.throwError (σ := σ) (α := α) e).run :=
  @preservesState_pure σ (Except ε α) (Except.error e)

private theorem preservesState_whenError {σ ε : Type} (P : Prop) [Decidable P] (e : ε) :
    PreservesState (NonDetE.whenE (σ := σ) P (NonDetE.throwError e)).run := by
  unfold NonDetE.whenE
  split
  · exact @preservesState_throwError σ ε Unit e
  · exact @preservesState_returnOk σ ε Unit ()

omit [StateExt ZL] in
private theorem checkPageMapping_preservesState (mapping : Option (Asid × VSpaceRef))
    (mapType : VMMapType) (size : VMPageSize) (asid : Asid) (vaddr : VSpaceRef) :
    PreservesState (checkPageMapping (ZL := ZL) mapping mapType size asid vaddr).run := by
  cases mapping with
  | some p =>
    obtain ⟨oldAsid, oldAddr⟩ := p
    unfold checkPageMapping
    exact preservesState_bindE (preservesState_whenError _ _) fun _ =>
      preservesState_bindE (preservesState_whenError _ _) fun _ => preservesState_whenError _ _
  | none =>
    unfold checkPageMapping
    exact preservesState_bindE (preservesState_returnOk _) fun _ => preservesState_whenError _ _

omit [StateExt ZL] in
private theorem getAsidPool_preservesState (ptr : ObjRef) :
    PreservesState (Fl4Spec.getAsidPool (Z := ZL) ptr) := by
  unfold Fl4Spec.getAsidPool
  apply preservesState_bind
  · intro s t a h
    change (a, t) ∈ (NonDet.assertOpt (s.kheap ptr) s).1 at h
    cases hk : s.kheap ptr with
    | none => exact preservesState_fail (by simpa only [hk, NonDet.assertOpt] using h)
    | some obj => exact preservesState_pure obj (by simpa only [hk, NonDet.assertOpt] using h)
  · intro obj
    cases obj with
    | archObj arch => cases arch <;> first | exact preservesState_pure _ | exact preservesState_fail
    | _ => exact preservesState_fail

omit [StateExt ZL] in
private theorem lookupAsidRoot_preservesState (asid : Asid) :
    PreservesState (Fl4Spec.lookupErrorOnFailure false (Fl4Spec.findVspaceForAsid (Z := ZL) asid)).run := by
  have hlookup : PreservesState (Fl4Spec.findVspaceForAsid (Z := ZL) asid).run := by
    unfold Fl4Spec.findVspaceForAsid
    refine preservesState_bindE (preservesState_liftE (ε := LookupFailure) ?_) fun _ => ?_
    · intro s t a h
      change asid > 0 ∧ (a, t) = ((), s) at h
      exact (Prod.mk.inj h.2).2
    refine preservesState_bindE (preservesState_liftE (preservesState_gets _)) fun _ => ?_
    refine preservesState_bindE (preservesState_returnOk _) fun poolPtr => ?_
    cases poolPtr with
    | none =>
      exact preservesState_bindE (preservesState_throwError LookupFailure.invalidRoot) fun _ =>
        preservesState_bindE (preservesState_returnOk _) fun root =>
          by cases root <;> first | apply preservesState_returnOk | apply preservesState_throwError
    | some ptr =>
      refine preservesState_bindE (preservesState_liftE (getAsidPool_preservesState ptr)) fun pool => ?_
      refine preservesState_bindE (preservesState_returnOk _) fun root => ?_
      cases root <;> first | apply preservesState_returnOk | apply preservesState_throwError
  unfold Fl4Spec.lookupErrorOnFailure NonDetE.handleE ExceptT.mk ExceptT.run
  apply preservesState_bind
  · exact hlookup
  intro result
  cases result with
  | error e =>
    exact @preservesState_throwError (State ZL) SyscallError ObjRef (.failedLookup false e)
  | ok a => exact @preservesState_pure (State ZL) (Except SyscallError ObjRef) (.ok a)

omit [StateExt ZL] in
private theorem checkVpAlignment_preservesState (size : VMPageSize) (addr : Word) :
    PreservesState (Fl4Spec.checkVpAlignment (Z := ZL) size addr).run := by
  unfold Fl4Spec.checkVpAlignment NonDetE.unlessE
  split <;> first | apply preservesState_returnOk | apply preservesState_throwError

private def page_map_p (huge dev : Bool) (ptr : ObjRef) (rights : Set CapRights_A.rights)
    (mapType : MachineTypes.vmmap_type) (size : MachineTypes.vmpage_size)
    (mapping : Option (Asid × VSpaceRef)) (vaddr mask attr : Data) (cte : CslotPtr)
    (rootCap : Structures_A.cap) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  holBindE (read_root_cap rootCap) fun (root, asid) =>
    holBindE (check_page_mapping_p mapping mapType size asid vaddr) fun _ =>
      holBindE (Exceptions_A.lookup_error_on_failure false (ArchVSpace_A.find_vspace_for_asid asid)) fun found =>
        holBindE (holWhenE (holNot (holEq found root)) (holThrowError (.InvalidCapability 1))) fun _ =>
          holBindE (holReturnOk (VMRights_A.mask_vm_rights rights (CSpace_A.data_to_rights mask))) fun _ =>
            holBindE (ArchDecode_A.check_vp_alignment size vaddr) fun _ =>
              finish_page_map_p huge dev ptr rights size root asid vaddr mask attr cte

private def pageMapAfterRoot (dev : Bool) (ptr : ObjRef) (rights : VMRights)
    (mapType : VMMapType) (size : VMPageSize) (mapping : Option (Asid × VSpaceRef))
    (vaddr mask attr : Data) (cte : CslotPtr) (p : ObjRef × Asid) :
    SEMonad ZL ArchInvocation := do
  let (root, asid) := p
  checkPageMapping mapping mapType size asid vaddr
  let found ← Fl4Spec.lookupErrorOnFailure false (Fl4Spec.findVspaceForAsid asid)
  NonDetE.whenE (found ≠ root) (NonDetE.throwError (.invalidCapability 1))
  let vmRights ← NonDetE.returnOk (Fl4Spec.maskVmRights rights (Fl4Spec.dataToRights mask))
  Fl4Spec.checkVpAlignment size vaddr
  let entries ← Fl4Spec.createMappingEntries (Fl4Spec.addrFromPPtr ptr) vaddr size vmRights
    (Fl4Spec.attribsFromWord attr) root
  Fl4Spec.ensureSafeMapping entries
  NonDetE.returnOk (.invokePage (.pageMap
    (.archObjectCap (.pageCap dev ptr rights .vmVSpaceMap size (some (asid, vaddr)))) cte entries root))

private theorem pageMap_equiv (huge dev : Bool) (ptr : ObjRef) (rights : Set CapRights_A.rights)
    (mapType : MachineTypes.vmmap_type) (size : MachineTypes.vmpage_size)
    (mapping : Option (Asid × VSpaceRef)) (vaddr mask attr : Data) (cte : CslotPtr)
    (rootCap : Structures_A.cap)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hb : BaseCarriers sL)
    (hroot : ∀ root asid, rootCap = .ArchObjectCap (.PML4Cap root (some asid)) → BaseAsid asid)
    (hhuge : size = .X64HugePage → huge = sL.archState.x64Plat.hugePages) :
    MRelStep SR (SumExceptRel (FunRel embSyscallError) (FunRel embArchInv))
      (page_map_p huge dev ptr rights mapType size mapping vaddr mask attr cte rootCap sH)
      ((do
        let rootAndAsid ← (match embCap rootCap with
          | .archObjectCap (.pml4Cap root (some asid)) => NonDetE.returnOk (root, asid)
          | _ => NonDetE.throwError (.invalidCapability 1) : SEMonad ZL (ObjRef × Asid))
        pageMapAfterRoot dev ptr (embRightsSet rights) (embVMMapType mapType) (embVMPageSize size)
          mapping vaddr mask attr cte rootAndAsid : SEMonad ZL ArchInvocation).run sL) := by
  unfold page_map_p
  refine mrelStep_bindE_mem_both (read_root_cap_equiv rootCap sH sL hs)
    fun pH pL hp tH tL ht hmH hmL => ?_
  subst hp
  obtain ⟨root, asid⟩ := pH
  obtain ⟨hst, hcap⟩ := read_root_cap_reached hmH
  subst tH
  have hstL : tL = sL := by
    rw [hcap] at hmL
    exact preservesState_returnOk (ε := SyscallError) (root, asid) hmL
  subst tL
  unfold pageMapAfterRoot
  refine mrelStep_bindE_mem_both ((checkPageMapping_equiv mapping mapType size asid vaddr) sH sL ht)
    fun uH uL _ tH tL ht hcheckH hcheckL => ?_
  have hst := checkPageMapping_state _ _ _ _ _ hcheckH
  have hstL := checkPageMapping_preservesState _ _ _ _ _ hcheckL
  subst tH
  subst tL
  refine mrelStep_bindE_mem_both
    (lookupErrorOnFailure_step false (findVspaceForAsid_equiv asid (hroot root asid hcap) ht hb))
    fun fH fL hf tH tL ht _ hlookupL => ?_
  subst hf
  have hstL := lookupAsidRoot_preservesState asid hlookupL
  subst tL
  refine mrelStep_bindE_mem_both
    ((mrele_whenE (Re := FunRel embSyscallError) (by simp [holNot_eq_true, holEq_eq_true])
      (fun _ => mrele_throwError rfl)) tH sL ht)
    fun _ _ _ uH uL hu _ hguardL => ?_
  have hstL := preservesState_whenError _ (.invalidCapability 1 : SyscallError) hguardL
  subst uL
  refine mrelStep_bindE_mem_both
    ((mrele_returnOk (Re := FunRel embSyscallError) (Ra := FunRel embRightsSet)
      (by rw [FunRel, dataToRights_eq, maskVmRights_eq])) uH sL hu)
    fun rightsH rightsL hr rH rL hrState hrightsH hrightsL => ?_
  subst hr
  have heq := (returnOk_value_state hrightsH).1
  subst rightsH
  have hstL := preservesState_returnOk (ε := SyscallError) _ hrightsL
  subst rL
  refine mrelStep_bindE_mem_both ((checkVpAlignment_equiv size vaddr) rH sL hrState)
    fun _ _ _ aH aL ha _ halignL => ?_
  have hstL := checkVpAlignment_preservesState _ _ halignL
  subst aL
  have hfinish := finishPageMap_equiv huge dev ptr rights size root asid vaddr mask attr cte ha hhuge
  rw [dataToRights_eq, maskVmRights_eq] at hfinish
  exact hfinish

/-- l4v: ArchDecode_A.X64_A.decode_page_invocation with FL4 labels
and the explicit huge-page platform check. -/
def decode_page_invocation_p (huge : Bool) (label : Data) (args : List Data)
    (cte : CslotPtr) (cap : Arch_Structs_A.arch_cap) (caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  match cap with
  | .PageCap dev ptr rights mapType size mapping =>
    holIf (holEq (Patched.invocation_type label) (.ArchInvocationLabel .X64PageMap))
      (holIf (holConj (holLt 2 args.length) (holLt 0 caps.length))
        (page_map_p huge dev ptr rights mapType size mapping (holNth args 0) (holNth args 1) (holNth args 2)
          cte (holNth caps 0).1)
        (holThrowError .TruncatedMessage))
      (holIf (holEq (Patched.invocation_type label) (.ArchInvocationLabel .X64PageUnmap))
        (holReturnOk (.InvokePage (.PageUnmap cap cte)))
        (holIf (holEq (Patched.invocation_type label) (.ArchInvocationLabel .X64PageGetAddress))
          (holReturnOk (.InvokePage (.PageGetAddr ptr))) (holThrowError .IllegalOperation)))
  | _ => holFail

theorem patched_decodePageInvocation_equiv (label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (caps : List (Structures_A.cap × CslotPtr))
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hb : BaseCarriers sL)
    (hbase : RootCapsInBaseRange caps) :
    MRelStep SR (SumExceptRel (FunRel embSyscallError) (FunRel embArchInv))
      (decode_page_invocation_p sL.archState.x64Plat.hugePages label args cte cap caps sH)
      ((Fl4Spec.decodePageInvocation label args cte (embArchCap cap)
        (caps.map fun (c, slot) => (embCap c, slot))).run sL) := by
  unfold decode_page_invocation_p Fl4Spec.decodePageInvocation
  cases cap <;> try exact mrele_fail_liftE (Re := FunRel embSyscallError) (Ra := FunRel embArchInv) sH sL hs
  case PageCap dev ptr rights mapType size mapping =>
    dsimp only [embArchCap]
    by_cases hmap : Fl4Spec.invocationType label = .archInvocationLabel .x64PageMap
    · rw [holIf_eq, ite_eq_left ((archInvocationLabel_iff label (.ArchInvocationLabel .X64PageMap)).mpr hmap), ite_eq_left hmap]
      by_cases hlen : 2 < args.length ∧ 0 < caps.length
      · have hl : holConj (holLt 2 args.length) (holLt 0 caps.length) = true := by
          rwa [holConj_eq_true, holLt_eq_true, holLt_eq_true]
        simp only [List.length_map, holIf_eq, ite_eq_left hl, ite_eq_left hlen]
        obtain ⟨vaddr, mask, attr, rest, rfl⟩ :
            ∃ vaddr mask attr rest, args = vaddr :: mask :: attr :: rest := by
          cases args with
          | nil => simp at hlen
          | cons vaddr args =>
            cases args with
            | nil => simp at hlen
            | cons mask args =>
              cases args with
              | nil => simp at hlen
              | cons attr rest => exact ⟨vaddr, mask, attr, rest, rfl⟩
        let args := vaddr :: mask :: attr :: rest
        rw [the_getElem_map
          (fun (p : Structures_A.cap × CslotPtr) => (embCap p.1, p.2)) caps 0 hlen.2]
        have hcap : ∀ root asid, (holNth caps 0).1 = .ArchObjectCap (.PML4Cap root (some asid)) →
            BaseAsid asid := by
          intro root asid he
          have hfirst : holNth caps 0 ∈ caps := by
            simp only [holNth, List.getElem?_eq_getElem hlen.2, holTheOpt]
            exact List.getElem_mem _
          have heq : holNth caps 0 = (.ArchObjectCap (.PML4Cap root (some asid)), (holNth caps 0).2) :=
            Prod.ext he rfl
          rw [heq] at hfirst
          exact hbase root asid _ hfirst
        let next := pageMapAfterRoot (ZL := ZL) dev ptr (embRightsSet rights) (embVMMapType mapType)
          (embVMPageSize size) mapping (holNth args 0) (holNth args 1) (holNth args 2) cte
        have hjoin := bindRootCap_eq (embCap (holNth caps 0).1) next
        have hbody := pageMap_equiv sL.archState.x64Plat.hugePages dev ptr rights mapType size mapping
          (holNth args 0) (holNth args 1) (holNth args 2) cte (holNth caps 0).1 hs hb hcap (fun _ => rfl)
        change MRelStep SR (SumExceptRel (FunRel embSyscallError) (FunRel embArchInv)) _
          (((match embCap (holNth caps 0).1 with
            | .archObjectCap (.pml4Cap root (some asid)) => NonDetE.returnOk (root, asid)
            | _ => NonDetE.throwError (.invalidCapability 1) : SEMonad ZL (ObjRef × Asid)) >>= next).run sL)
          at hbody
        rw [← hjoin] at hbody
        generalize embCap (holNth caps 0).1 = decodedRoot at hbody ⊢
        cases mapping
        case' some p => rcases p with ⟨mapAsid, mapAddr⟩
        all_goals cases decodedRoot
        case' none.archObjectCap arch => cases arch
        case' some.archObjectCap arch => cases arch
        case' none.archObjectCap.pml4Cap ptr info => cases info
        case' some.archObjectCap.pml4Cap ptr info => cases info
        all_goals
          simp only [next, pageMapAfterRoot, checkPageMapping, exceptBind_assoc, args, holNth, Fl4Spec.the,
            holTheOpt, List.getElem?_cons_zero, List.getElem?_cons_succ] at hbody ⊢
          exact hbody
      · have hl : ¬holConj (holLt 2 args.length) (holLt 0 caps.length) = true := by
          rwa [holConj_eq_true, holLt_eq_true, holLt_eq_true]
        simp only [List.length_map, holIf_eq, ite_eq_right hl, ite_eq_right hlen]
        exact mrele_throwError (Re := FunRel embSyscallError) rfl sH sL hs
    · rw [holIf_eq, ite_eq_right (mt (archInvocationLabel_iff label (.ArchInvocationLabel .X64PageMap)).mp hmap), ite_eq_right hmap]
      exact (mrele_if (Re := FunRel embSyscallError) (Ra := FunRel embArchInv)
        (archInvocationLabel_iff label (.ArchInvocationLabel .X64PageUnmap))
        (fun _ => mrele_returnOk rfl)
        (fun _ => mrele_if (archInvocationLabel_iff label (.ArchInvocationLabel .X64PageGetAddress))
          (fun _ => mrele_returnOk rfl) (fun _ => mrele_throwError rfl))) sH sL hs

/-- l4v: ArchDecode_A.X64_A.arch_decode_invocation, using the native FL4 ABI,
ASID index width, and huge-page platform check. -/
def arch_decode_invocation_p (huge : Bool) (label : Data) (args : List Data) (slot : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  match cap with
  | .PageTableCap p info => decode_page_table_invocation_p label args slot p info caps
  | .PageDirectoryCap p info => decode_page_directory_invocation_p label args slot p info caps
  | .PDPointerTableCap p info => decode_pdpt_invocation_p label args slot p info caps
  | .PageCap .. => decode_page_invocation_p huge label args slot cap caps
  | .ASIDControlCap => decode_asid_control_invocation_p label args caps
  | .ASIDPoolCap p base => decode_asid_pool_invocation_p label p base caps
  | .IOPortCap .. => decode_port_invocation_p label args cap
  | .IOPortControlCap => decode_ioport_control_invocation_p label args slot (caps.map Prod.fst)
  | .PML4Cap .. => holThrowError .IllegalOperation

/-- [P] The state and the capability arguments admit the common native ASID carrier. -/
theorem patched_archDecodeInvocation_equiv (label : Data) (args : List Data)
    (capIndex : CapRef) (slot : CslotPtr) (cap : Arch_Structs_A.arch_cap)
    (caps : List (Structures_A.cap × CslotPtr))
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hb : BaseCarriers sL)
    (hroot : RootCapsInBaseRange caps)
    (hpool : ∀ p base, cap = .ASIDPoolCap p base → BaseAsid base) :
    MRelStep SR (SumExceptRel (FunRel embSyscallError) (FunRel embArchInv))
      (arch_decode_invocation_p sL.archState.x64Plat.hugePages label args slot cap caps sH)
      ((Fl4Spec.archDecodeInvocation label args capIndex slot (embArchCap cap)
        (caps.map fun (c, s) => (embCap c, s))).run sL) := by
  cases cap with
  | PageTableCap ptr info =>
    exact patched_decodePageTableInvocation_equiv label args slot ptr info caps hs hb hroot
  | PageDirectoryCap ptr info =>
    exact patched_decodePageDirectoryInvocation_equiv label args slot ptr info caps hs hb hroot
  | PDPointerTableCap ptr info =>
    exact patched_decodePdptInvocation_equiv label args slot ptr info caps hs hb hroot
  | PageCap dev ptr rights mapType size info =>
    exact patched_decodePageInvocation_equiv label args slot (.PageCap dev ptr rights mapType size info) caps hs hb hroot
  | ASIDControlCap =>
    exact patched_decodeAsidControlInvocation_equiv label args slot capIndex caps sH sL hs
  | ASIDPoolCap ptr base =>
    exact patched_decodeAsidPoolInvocation_equiv label args slot capIndex ptr base caps (hpool ptr base rfl) sH sL hs
  | IOPortCap first last =>
    exact patched_decodePortInvocation_equiv label args (.IOPortCap first last) sH sL hs
  | IOPortControlCap =>
    have hmap : ((caps.map Prod.fst).map embCap) =
        (caps.map fun p => (embCap p.1, p.2)).map Prod.fst := by simp [List.map_map, Function.comp_def]
    have hproof := patched_decodeIoportControlInvocation_equiv label args slot .IOPortControlCap
      (caps.map Prod.fst) sH sL hs
    rw [hmap] at hproof
    exact hproof
  | PML4Cap _ _ => exact mrele_throwError (Re := FunRel embSyscallError) rfl sH sL hs

end

end L4vRefX64.Equiv.ArchDecode
