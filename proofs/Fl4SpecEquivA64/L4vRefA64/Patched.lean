/-
Minimal, auditable behavioral overlay on top of the frozen mechanically emitted
`L4vRefA64.Spec.*` definitions, isolating **exclusively** the 6 documented
`Fl4SpecA64/PORTING.md` behavioral deltas between `l4v` (`ASpec` TX2/MCS) and
`Fl4SpecA64` (pinned at `losfair/FL4@ed6b92799`):

1. **Delta #1 (`ntfn_bits` 5 → 6):** `Patched.ntfn_bits`, `Patched.obj_bits_api`,
   `Patched.retype_region`, `Patched.invoke_untyped`.
   (Explicit delta theorems against unpatched `Spec`: `ntfnBits_delta`,
   `objBits_ntfn_delta`, `objSize_ntfn_delta`, `objBitsApi_ntfn_delta`,
   `retypeRegion_ntfn_delta`.)
2. **Delta #2 (`lookup_ipc_buffer` slot 4 → 2):** `Patched.lookup_ipc_buffer`,
   `Patched.reply_from_kernel`.
   (Explicit delta theorem against unpatched `Spec`: `lookupIpcBuffer_slot_delta`.)
3. **Delta #3 (`make_arch_fault_msg` 5–8 → 6–9):** `Patched.make_arch_fault_msg`.
   (Explicit delta theorem against unpatched `Spec`: `makeArchFaultMsg_delta`.)
4. **Delta #4 (TCB slots 5–6 / `finalise_cap` 5 → 7):** `Patched.tcb_cnode_map`,
   `Patched.get_cap`, `Patched.finalise_cap_tcb_slots`.
   (Explicit delta theorems against unpatched `Spec`: `tcbCnodeMap_slots56_delta`,
   `getCap_tcb_slots56_delta`, `setCap_tcb_slots56_delta`, `finaliseCap_tcb_slots_delta`.)
5. **Delta #5 (`end_timeslice` `.runningVM` + `CurThreadIsTcb`):** under `StateRel`
   (`NoExt`, so no thread is in `.ext .runningVM`) and `CurThreadIsTcb`, unmodified
   `Ipc_A.end_timeslice` already agrees with `Fl4SpecA64.endTimeslice` (`endTimeslice_equiv_curTcb`).
6. **Delta #6 (`user_vtop := fl4UserVtop` + `decode_vs_inv_flush`):** `Patched.user_vtop`
   (`0x0000_7fff_ffff_ffff`, vs TX2 `Platform.pptrUserTop = 0x0000_0fff_ffff_ffff`).
   (Explicit delta theorems against unpatched `Spec`: `userVtop_delta`, `decodeVsInvFlush_delta`.)

Every function in `L4vRefA64.Spec.*` remains frozen and unmodified.
-/
import L4vRefA64.Equiv.IpcCancel

namespace L4vRefA64.Patched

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
open L4vRefA64.Equiv.TcbAcc
open L4vRefA64.Equiv.IpcCancel
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## Delta #1: `ntfn_bits` 5 → 6 -/

def ntfn_bits : Nat := 6

def obj_bits_api (ty : Structures_A.apiobject_type) (sz : Nat) : Nat :=
  match ty with
  | .NotificationObject => ntfn_bits
  | _ => Retype_A.obj_bits_api ty sz

def retype_region {Z : Type} [Nonempty Z] [Deterministic_A.state_ext_class Z]
    (ptr : BitVec 64) (numObjects o_bits : Nat)
    (v_type : Structures_A.apiobject_type) (dev : Bool) :
    HolNonDet (Structures_A.state Z) (List (BitVec 64)) :=
  holBind (holFunApp holReturn (HolPow.powVal (HolNumeral.ofNatVal (α := Nat) 2) (obj_bits_api v_type o_bits)))
    fun obj_size =>
      holBind (holFunApp holReturn (holListMap (fun p => More_Word_Operations.ptr_add ptr (HolMul.mulVal p obj_size))
        (holListUpt (HolZero.zeroVal (α := Nat)) numObjects))) fun ptrs =>
        holBind (holWhen (holNot (holEq v_type Structures_A.apiobject_type.Untyped))
          (holBind (holGets Structures_A.abstract_state_ext.kheap) fun kh =>
            holBind (holGets Structures_A.abstract_state_ext.cur_domain) fun cd =>
              holBind (holFunApp holReturn (holListFoldr (fun p kh_1 =>
                holFunUpd kh_1 p (some (Retype_A.default_object v_type dev o_bits cd))) ptrs kh)) fun kh_p =>
                holFunApp holModify (Structures_A.abstract_state.kheap_update (holK kh_p))))
          (holKBind (holFunApp holReturn ptrs))

def invoke_untyped {Z : Type} [Nonempty Z] [Deterministic_A.state_ext_class Z]
    (ui : Invocations_A.untyped_invocation) :
    HolNonDet (Structures_A.state Z) (Sum Unit Unit) :=
  Invocations_A.case_untyped_invocation
    (fun src_slot reset base retype_base new_type obj_sz slots is_device =>
      holBindE (holFunApp (holWhenE reset) (Retype_A.reset_untyped_cap src_slot))
        (holKBind (holFunApp (holLiftE (ε := Unit))
          (holBind (CSpaceAcc_A.get_cap src_slot) fun cap =>
            holBind (holFunApp holReturn (holWordShiftl ((holOfNat (α := BitVec 64)) (holSize slots))
              (obj_bits_api new_type obj_sz))) fun total_object_size =>
              holBind (holFunApp holReturn (HolAdd.addVal retype_base total_object_size)) fun free_ref =>
                holBind (CSpaceAcc_A.set_cap (Structures_A.cap.UntypedCap is_device base
                  (Structures_A.bits_of cap) (holUnsigned (HolSub.subVal free_ref base))) src_slot)
                  (holKBind (holBind (retype_region retype_base (holSize slots) obj_sz new_type is_device) fun orefs =>
                    holBind (ArchRetype_A.init_arch_objects new_type is_device retype_base (holSize slots) obj_sz orefs)
                      (holKBind (holMapMx (Retype_A.create_cap new_type obj_sz src_slot is_device)
                        (holListZip slots orefs)))))))))
    ui

/-! ## Delta #2: `lookup_ipc_buffer` slot 4 → 2 -/

def lookup_ipc_buffer {Z : Type} [Nonempty Z] [Deterministic_A.state_ext_class Z]
    (is_receiver : Bool) (thread : BitVec 64) :
    HolNonDet (Structures_A.state Z) (Option (BitVec 64)) :=
  holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_ipc_buffer thread) fun buffer_ptr =>
    holBind (holReturn (thread, Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 2))) fun buffer_frame_slot =>
      holBind (CSpaceAcc_A.get_cap buffer_frame_slot) fun buffer_cap =>
        Structures_A.case_cap
          (holReturn none)
          (fun _ _ _ _ => holReturn none)
          (fun _ _ _ => holReturn none)
          (fun _ _ _ => holReturn none)
          (fun _ _ => holReturn none)
          (fun _ _ _ => holReturn none)
          (fun _ => holReturn none)
          (holReturn none)
          (fun _ _ => holReturn none)
          (holReturn none)
          (holReturn none)
          (fun _ => holReturn none)
          (fun _ _ _ => holReturn none)
          (fun arch_cap =>
            Arch_Structs_A.case_arch_cap
              (fun _ _ => holReturn none)
              (holReturn none)
              (fun p R vms dev _ =>
                holCaseBool (holReturn none)
                  (holIf (holDisj (holLe VMRights_A.vm_read_write R)
                      (holConj (holLe VMRights_A.vm_read_only R) (holNot is_receiver)))
                    (holFunApp holReturn (holFunApp Option.some
                      (HolAdd.addVal p (holWordAnd buffer_ptr
                        ((holWordMask (w := 64)) (MachineTypes.pageBitsForSize vms))))))
                    (holReturn none))
                  dev)
              (fun _ _ _ => holReturn none)
              (fun _ => holReturn none)
              (fun _ _ => holReturn none)
              (fun _ => holReturn none)
              arch_cap)
          buffer_cap

def reply_from_kernel {Z : Type} [Nonempty Z] [Deterministic_A.state_ext_class Z]
    (thread : BitVec 64) (x : BitVec 64 × List (BitVec 64)) :
    HolNonDet (Structures_A.state Z) Unit :=
  holCaseProd (fun msg_label msg =>
    holBind (lookup_ipc_buffer true thread) fun ipc_buffer =>
      holBind (KHeap_A.as_user thread (MachineOps.setRegister Machine_A.badge_register 0))
        (holKBind (holBind (TcbAcc_A.set_mrs thread ipc_buffer msg) fun len =>
          TcbAcc_A.set_message_info thread (Structures_A.message_info.MI len 0 0 msg_label)))) x

/-! ## Delta #4: TCB slots 5–6 (`tcb_cnode_map` + `finalise_cap` 5 → 7) -/

def tcb_cnode_map (tcb : Structures_A.tcb) : List Bool → Option Structures_A.cap :=
  holFunUpd
    (holFunUpd (Structures_A.tcb_cnode_map tcb)
      (Structures_A.tcb_cnode_index 5) (some .NullCap))
    (Structures_A.tcb_cnode_index 6) (some .NullCap)

def finalise_cap_tcb_slots : Nat := 7

/-! ## Delta #6: `user_vtop := fl4UserVtop` -/

def user_vtop : BitVec 64 := 0x00007fffffffffff#64

/-! ## Patched Milestone 2A Equivalence Theorems -/

section PatchedEquiv

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem patched_objBitsApi_eq (hc : ConfigRel) (ty : Structures_A.apiobject_type) (sz : Nat) :
    Fl4SpecA64.objBitsApi (embApiObjectType ty) sz = Patched.obj_bits_api ty sz := by
  cases ty with
  | NotificationObject => exact (objBitsApi_ntfn_delta sz).2
  | _ => exact objBitsApi_eq_nonNtfn hc _ sz (by simp)

theorem patched_retypeRegion_equiv (hc : ConfigRel) (ptr : ObjRef) (numObjects oBits : Nat)
    (ty : Structures_A.apiobject_type) (dev : Bool) :
    MRel SR Eq
      (Patched.retype_region ptr numObjects oBits ty dev)
      (Fl4SpecA64.retypeRegion ptr numObjects oBits (embApiObjectType ty) dev) := by
  unfold Patched.retype_region Fl4SpecA64.retypeRegion
  have hsz : 2 ^ Fl4SpecA64.objBitsApi (embApiObjectType ty) oBits =
      HolPow.powVal (HolNumeral.ofNatVal (α := Nat) 2) (Patched.obj_bits_api ty oBits) := by
    rw [patched_objBitsApi_eq hc ty oBits]; rfl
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

theorem patched_invokeUntyped_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (ui : Invocations_A.untyped_invocation)
    (hsrc : match ui with | .Retype src _ _ _ _ _ _ _ => NonExtTcbSlot src.2)
    (hslots : match ui with | .Retype _ _ _ _ _ _ slots _ => ∀ s ∈ slots, NonExtTcbSlot s.2) :
    MRelE SR Eq Eq
      (Patched.invoke_untyped ui) (Fl4SpecA64.invokeUntyped (embUntypedInv ui)) := by
  cases ui with
  | Retype srcSlot reset base retypeBase newType objSz slots isDevice =>
    unfold Patched.invoke_untyped Fl4SpecA64.invokeUntyped
    simp only [Invocations_A.case_untyped_invocation, embUntypedInv]
    refine mrele_kbindE (mrele_whenE Iff.rfl fun _ => resetUntypedCap_equiv hop hc srcSlot hsrc) ?_
    refine mrele_liftE ?_
    refine mrel_bind (getCap_equiv_nonExt srcSlot hsrc) fun cH cL hc' => ?_
    subst hc'
    have htot : (BitVec.ofNat 64 slots.length <<< Fl4SpecA64.objBitsApi (embApiObjectType newType) objSz) =
        holWordShiftl ((holOfNat (α := BitVec 64)) (holSize slots))
          (Patched.obj_bits_api newType objSz) := by
      rw [patched_objBitsApi_eq hc newType objSz]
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
    refine mrel_bind (patched_retypeRegion_equiv hc retypeBase slots.length objSz newType isDevice)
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

theorem patched_lookupIpcBuffer_equiv (isReceiver : Bool) (thread : ObjRef) :
    MRel SR Eq
      (Patched.lookup_ipc_buffer isReceiver thread)
      (Fl4SpecA64.lookupIpcBuffer isReceiver thread) := by
  unfold Patched.lookup_ipc_buffer Fl4SpecA64.lookupIpcBuffer
  refine mrel_bind (threadGet_equiv (fun _ => rfl) thread) fun bpH bpL hbp => ?_
  subst hbp
  have hslot : (thread, Fl4SpecA64.tcbCnodeIndex 2) =
      (thread, Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 2)) := by
    rw [tcbCnodeIndex_eq 2]; rfl
  refine mrel_bind (Ra := fun pH pL => pH = pL ∧ NonExtTcbSlot pH.2)
    (mrel_return ⟨hslot.symm, by simp [NonExtTcbSlot, ← tcbCnodeIndex_eq 2, HolNumeral.ofNatVal]; decide⟩)
    fun sH sL ⟨hs, hne⟩ => ?_
  subst hs
  refine mrel_bind (getCap_equiv_nonExt sH hne) fun cH cL hc => ?_
  subst hc
  cases cH with
  | ArchObjectCap a =>
    cases a with
    | FrameCap p R vms dev mp =>
      cases dev with
      | true => exact mrel_return rfl
      | false =>
        simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap, holCaseBool_false,
          holFunApp, embCap, embArchCap]
        have hsubRW : Fl4SpecA64.vmReadWrite ⊆ embRightsSet R ↔ VMRights_A.vm_read_write ⊆ R := by
          rw [vmReadWrite_eq]; exact Set.image_subset_image_iff embRights_injective
        have hsubRO : Fl4SpecA64.vmReadOnly ⊆ embRightsSet R ↔ VMRights_A.vm_read_only ⊆ R := by
          rw [vmReadOnly_eq]; exact Set.image_subset_image_iff embRights_injective
        refine mrel_if (by
          simp only [holDisj_eq_true, holConj_eq_true, holLe_eq_true, HolOrd.leVal,
            holNot_eq_true, hsubRW, hsubRO])
          (fun _ => mrel_return (by rw [pageBitsForSize_eq, mask_eq]; rfl))
          (fun _ => mrel_return rfl)
    | _ => exact mrel_return rfl
  | _ => exact mrel_return rfl

theorem patched_replyFromKernel_equiv (thread : ObjRef) (x : Data × List Data) :
    MRel SR Eq
      (Patched.reply_from_kernel thread x)
      (Fl4SpecA64.replyFromKernel thread x) := by
  rcases x with ⟨label, msg⟩
  unfold Patched.reply_from_kernel Fl4SpecA64.replyFromKernel
  simp only [holCaseProd_eq]
  change MRel SR Eq _
    (NonDet.bind (NonDet.pure (label, msg)) fun (l, m) =>
      do
        let buf ← Fl4SpecA64.lookupIpcBuffer true thread
        Fl4SpecA64.asUser thread (Fl4SpecA64.setRegister Fl4SpecA64.badge_register 0)
        let len ← Fl4SpecA64.setMrs thread buf m
        Fl4SpecA64.setMessageInfo thread ⟨len, 0, 0, l⟩)
  rw [nonDet_bind_pure_left]
  exact replyFromKernel_body_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
    (patched_lookupIpcBuffer_equiv true thread) thread label msg

theorem patched_tcbCnodeMap_eq (tcb : Structures_A.tcb) (idx : List Bool) :
    Fl4SpecA64.tcbCnodeMap (embTcb tcb) idx = (Patched.tcb_cnode_map tcb idx).map embCap := by
  by_cases h6 : idx = Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbHighVSpaceSlot
  · subst h6
    have h6' : Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbHighVSpaceSlot =
        Structures_A.tcb_cnode_index 6 := (tcbCnodeIndex_eq 6).symm
    unfold Patched.tcb_cnode_map Fl4SpecA64.tcbCnodeMap
    simp [embTcb, h6', holFunUpd_eq, Function.update, embCap, ExtTcb.default]
  · by_cases h5 : idx = Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbStage2Slot
    · subst h5
      have hL : Fl4SpecA64.tcbCnodeMap (embTcb tcb) (Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbStage2Slot) =
          some Cap.nullCap := (tcbCnodeMap_slots56_delta tcb).1.1
      have h5' : Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbStage2Slot =
          Structures_A.tcb_cnode_index 5 := (tcbCnodeIndex_eq 5).symm
      have hne56 : Structures_A.tcb_cnode_index 5 ≠ Structures_A.tcb_cnode_index 6 := by
        rw [← tcbCnodeIndex_eq 5, ← tcbCnodeIndex_eq 6]; decide
      rw [hL]
      unfold Patched.tcb_cnode_map
      rw [h5']
      simp [holFunUpd_eq, Function.update, hne56, embCap]
    · have hne5 : idx ≠ Structures_A.tcb_cnode_index 5 := by
        rw [← tcbCnodeIndex_eq 5]; exact h5
      have hne6 : idx ≠ Structures_A.tcb_cnode_index 6 := by
        rw [← tcbCnodeIndex_eq 6]; exact h6
      have hbase := tcbCnodeMap_eq_nonExt tcb idx h5 h6
      unfold Patched.tcb_cnode_map
      simp [holFunUpd_eq, Function.update, hne5, hne6, hbase]

theorem patched_userVtop_eq : Fl4SpecA64.userVtop = Patched.user_vtop := rfl

end PatchedEquiv

end
end L4vRefA64.Patched
