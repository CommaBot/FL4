import L4vRefX64.Equiv.CSpace
import L4vRefX64.Equiv.ArchVSpace
import L4vRefX64.Equiv.Schedule
import L4vRefX64.Rel.Invocation
import L4vRefX64.Spec.Decode_A

namespace L4vRefX64.Equiv.Decode

open L4vRefX64.Prim L4vRefX64.Rel L4vRefX64.Spec
open L4vRefX64.Equiv.CSpace L4vRefX64.Equiv.KHeap L4vRefX64.Equiv.Structures
open L4vRefX64.Equiv.ArchVSpace
open L4vRefX64.Equiv.Schedule L4vRefX64.Equiv.SchedContext L4vRefX64.Equiv.Machine
open L4vRefX64.Equiv.Retype L4vRefX64.Equiv.Deterministic
open Fl4Spec Classical

noncomputable section

private theorem embGenInvocationLabels_injective : Function.Injective embGenInvocationLabels :=
  Function.LeftInverse.injective unembGenInvocationLabels_emb

def gen_invocation_type (label : Data) : InvocationLabels_H.gen_invocation_labels :=
  match Patched.invocation_type label with
  | .GenInvocationLabel gen => gen
  | .ArchInvocationLabel _ => .InvalidInvocation

theorem genInvocationType_eq (label : Data) :
    Fl4Spec.genInvocationType label = embGenInvocationLabels (gen_invocation_type label) := by
  unfold Fl4Spec.genInvocationType gen_invocation_type
  rw [← Patched.invocationType_equiv]
  cases Patched.invocation_type label <;> rfl

private theorem allRights_eq :
    Fl4Spec.allRights = embRightsSet CapRights_A.all_rights :=
  embRightsSet_univ.symm

theorem the_getElem_map {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β) (xs : List α) (i : Nat) (hi : i < xs.length) :
    the ((xs.map f)[i]?) = f (holNth xs i) := by
  simp only [List.getElem?_map, holNth, holTheOpt, List.getElem?_eq_getElem hi, Option.map_some, the]

theorem genInvocationLabels_fromEnum_eq (l : InvocationLabels_H.gen_invocation_labels) :
    Fl4Spec.GenInvocationLabels.fromEnum (embGenInvocationLabels l) = holFromEnum l := by
  unfold Fl4Spec.GenInvocationLabels.fromEnum holFromEnum
  change GenInvocationLabels.enum.idxOf (embGenInvocationLabels l) =
    holTheIndex InvocationLabels_H.enum_gen_invocation_labels l
  rw [← genInvocationLabels_enum_eq]
  have hidx : ∀ (xs : List InvocationLabels_H.gen_invocation_labels)
      (y : InvocationLabels_H.gen_invocation_labels),
      y ∈ xs → (xs.map embGenInvocationLabels).idxOf (embGenInvocationLabels y) = holTheIndex xs y := by
    intro xs y hy
    induction xs with
    | nil => cases hy
    | cons x xs ih =>
      simp only [List.map_cons, List.idxOf_cons, holTheIndex]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : (embGenInvocationLabels x == embGenInvocationLabels y) = false := by
          simp [embGenInvocationLabels_injective.eq_iff, hxy]
        have hne' : x ≠ y := hxy
        simp only [hne, show (x = y) ↔ False from by simp [hne'],
          Bool.false_eq_true, ite_false]
        have hy' : y ∈ xs := by
          cases hy with
          | head => exact absurd rfl hne'
          | tail _ hm => exact hm
        rw [ih hy']
  exact hidx _ l (by cases l <;> simp [InvocationLabels_H.enum_gen_invocation_labels])

private theorem map_holNth_range'_decode {α β : Type} [Nonempty α] [Nonempty β] (f : α → β)
    (xs : List α) (s k : Nat) (h : s + k ≤ xs.length) :
    (List.range' s k).map (fun i => the ((xs.map f)[i]?)) =
      ((List.range' s k).map (fun i => holNth xs i)).map f := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [List.range', List.map_cons, List.map_cons, List.map_cons]
    congr 1
    · simp only [List.getElem?_map, holNth, holTheOpt]
      have hlt : s < xs.length := by omega
      rw [List.getElem?_eq_getElem hlt]
      rfl
    · exact ih (s + 1) (by omega)

theorem genInvocationLabels_uptoEnum_eq (a b : InvocationLabels_H.gen_invocation_labels) :
    Fl4Spec.GenInvocationLabels.uptoEnum (embGenInvocationLabels a) (embGenInvocationLabels b) =
      (holUptoEnum a b).map embGenInvocationLabels := by
  unfold Fl4Spec.GenInvocationLabels.uptoEnum Fl4Spec.GenInvocationLabels.toEnum
    holUptoEnum holListUpt holToEnum
  rw [genInvocationLabels_fromEnum_eq, genInvocationLabels_fromEnum_eq, ← genInvocationLabels_enum_eq]
  change (List.range' (holFromEnum a) (holFromEnum b + 1 - holFromEnum a)).map
      (fun i => the ((InvocationLabels_H.enum_gen_invocation_labels.map embGenInvocationLabels)[i]?)) =
    ((List.range' (holFromEnum a) (holFromEnum b + 1 - holFromEnum a)).map
      (fun i => holNth InvocationLabels_H.enum_gen_invocation_labels i)).map embGenInvocationLabels
  have hlen : InvocationLabels_H.enum_gen_invocation_labels.length = 39 := by
    simp [InvocationLabels_H.enum_gen_invocation_labels]
  have hb : holFromEnum b < 39 := by
    cases b <;>
      simp [holFromEnum, HolEnum.enumList, InvocationLabels_H.enum_gen_invocation_labels, holTheIndex]
  by_cases hle : holFromEnum a ≤ holFromEnum b + 1
  · exact map_holNth_range'_decode embGenInvocationLabels _ _ _ (by omega)
  · have hsub : holFromEnum b + 1 - holFromEnum a = 0 := by omega
    simp [hsub]

theorem mem_uptoEnum_genInvocationLabels_iff (x a b : InvocationLabels_H.gen_invocation_labels) :
    holMember x (holListSet (holUptoEnum a b)) = true ↔
      embGenInvocationLabels x ∈
        Fl4Spec.GenInvocationLabels.uptoEnum (embGenInvocationLabels a) (embGenInvocationLabels b) := by
  rw [genInvocationLabels_uptoEnum_eq, holMember_eq_true, holListSet]
  constructor
  · intro hx; exact List.mem_map.mpr ⟨x, hx, rfl⟩
  · intro hx
    rcases List.mem_map.mp hx with ⟨y, hy, heq⟩
    have := embGenInvocationLabels_injective heq
    subst this; exact hy

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

def ensure_empty_p (slot : CslotPtr) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Unit) :=
  holBindE (holLiftE (get_cap_p slot)) fun cap =>
    holWhenE (holNot (holEq cap .NullCap)) (holThrowError .DeleteFirst)

theorem patched_ensureEmpty_equiv (slot : CslotPtr) :
    MRelE SR (FunRel embSyscallError) Eq
      (ensure_empty_p slot) (Fl4Spec.ensureEmpty slot) := by
  unfold ensure_empty_p Fl4Spec.ensureEmpty
  refine mrele_bindE (mrele_liftE (patched_getCap_equiv slot)) fun cH cL hc => ?_
  subst hc
  have hneq : holNot (holEq cH .NullCap) = true ↔ embCap cH ≠ .nullCap := by
    cases cH <;> simp [embCap, holNot, holEq]
  exact mrele_whenE hneq fun _ => mrele_throwError rfl

theorem patched_lookupTargetSlot_equiv (croot : Structures_A.cap) (ptr : CapRef) (depth : Nat) :
    MRelE SR (FunRel embSyscallError) Eq
      (lookup_target_slot_p croot ptr depth)
      (Fl4Spec.lookupTargetSlot (embCap croot) ptr depth) :=
  patched_lookupSlotForCnodeOp_equiv false croot ptr depth

theorem patched_lookupSourceSlot_equiv (croot : Structures_A.cap) (ptr : CapRef) (depth : Nat) :
    MRelE SR (FunRel embSyscallError) Eq
      (lookup_source_slot_p croot ptr depth)
      (Fl4Spec.lookupSourceSlot (embCap croot) ptr depth) :=
  patched_lookupSlotForCnodeOp_equiv true croot ptr depth

theorem patched_lookupPivotSlot_equiv (croot : Structures_A.cap) (ptr : CapRef) (depth : Nat) :
    MRelE SR (FunRel embSyscallError) Eq
      (lookup_pivot_slot_p croot ptr depth)
      (Fl4Spec.lookupPivotSlot (embCap croot) ptr depth) :=
  patched_lookupSlotForCnodeOp_equiv true croot ptr depth

def decode_cnode_invocation_p (label : Data) (args : List Data) (cap : Structures_A.cap)
    (excaps : List Structures_A.cap) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.cnode_invocation) :=
  holBindE (holUnlessE (holMember (gen_invocation_type label)
      (holListSet (holUptoEnum .CNodeRevoke .CNodeRotate))) (holThrowError .IllegalOperation)) (holKBind
    (holBindE (holWhenE (holLt args.length 2) (holThrowError .TruncatedMessage)) (holKBind
      (holBindE (holReturnOk (Machine_A.data_to_cptr (holNth args 0))) fun index =>
        holBindE (holReturnOk (Machine_A.data_to_nat (holNth args 1))) fun bits =>
          holBindE (holReturnOk (args.drop 2)) fun args1 =>
            holBindE (lookup_target_slot_p cap index bits) fun dest_slot =>
              if 2 ≤ args1.length ∧ 0 < excaps.length ∧
                  holMember (gen_invocation_type label)
                    (holListSet (holUptoEnum .CNodeCopy .CNodeMutate)) = true then
                holBindE (holReturnOk (Machine_A.data_to_cptr (holNth args1 0))) fun src_index =>
                  holBindE (holReturnOk (Machine_A.data_to_nat (holNth args1 1))) fun src_depth =>
                    holBindE (holReturnOk (args1.drop 2)) fun args2 =>
                      holBindE (holReturnOk (holNth excaps 0)) fun src_root_cap =>
                        holBindE (ensure_empty_p dest_slot) (holKBind
                          (holBindE (lookup_source_slot_p src_root_cap src_index src_depth) fun src_slot =>
                            holBindE (holLiftE (get_cap_p src_slot)) fun src_cap =>
                              holBindE (holWhenE (holEq src_cap .NullCap)
                                (holThrowError (.FailedLookup true (.MissingCapability src_depth)))) (holKBind
                                (holBindE (match gen_invocation_type label, args2 with
                                  | .CNodeCopy, rw :: _ =>
                                    holBindE (holReturnOk (CSpace_A.data_to_rights rw)) fun rights =>
                                      holReturnOk (rights, none, false)
                                  | .CNodeMint, rw :: cd :: _ =>
                                    holBindE (holReturnOk (CSpace_A.data_to_rights rw)) fun rights =>
                                      holReturnOk (rights, some cd, false)
                                  | .CNodeMove, _ => holReturnOk (CapRights_A.all_rights, none, true)
                                  | .CNodeMutate, cd :: _ => holReturnOk (CapRights_A.all_rights, some cd, true)
                                  | _, _ => holThrowError .TruncatedMessage) fun (rights, cap_data, is_move) =>
                                  holBindE (holReturnOk (Structures_A.mask_cap rights src_cap)) fun src_cap1 =>
                                    holBindE ((if is_move then holReturnOk else CSpace_A.derive_cap src_slot)
                                        (match cap_data with
                                         | some w => CSpace_A.update_cap_data is_move w src_cap1
                                         | none => src_cap1)) fun new_cap =>
                                      holBindE (holWhenE (holEq new_cap .NullCap) (holThrowError .IllegalOperation)) (holKBind
                                        (holReturnOk ((if is_move then Invocations_A.cnode_invocation.MoveCall else .InsertCall)
                                          new_cap src_slot dest_slot)))))))
              else if holEq (gen_invocation_type label) .CNodeRevoke = true then
                holReturnOk (.RevokeCall dest_slot)
              else if holEq (gen_invocation_type label) .CNodeDelete = true then
                holReturnOk (.DeleteCall dest_slot)
              else if holEq (gen_invocation_type label) .CNodeCancelBadgedSends = true then
                holBindE (holLiftE (get_cap_p dest_slot)) fun cap1 =>
                  holBindE (holUnlessE (CSpace_A.has_cancel_send_rights cap1) (holThrowError .IllegalOperation)) (holKBind
                    (holReturnOk (.CancelBadgedSendsCall cap1)))
              else if holEq (gen_invocation_type label) .CNodeRotate = true ∧
                  5 < args1.length ∧ 1 < excaps.length then
                holBindE (holReturnOk (holNth args1 0)) fun pivot_new_data =>
                  holBindE (holReturnOk (Machine_A.data_to_cptr (holNth args1 1))) fun pivot_index =>
                    holBindE (holReturnOk (Machine_A.data_to_nat (holNth args1 2))) fun pivot_depth =>
                      holBindE (holReturnOk (holNth args1 3)) fun src_new_data =>
                        holBindE (holReturnOk (Machine_A.data_to_cptr (holNth args1 4))) fun src_index =>
                          holBindE (holReturnOk (Machine_A.data_to_nat (holNth args1 5))) fun src_depth =>
                            holBindE (holReturnOk (holNth excaps 0)) fun pivot_root_cap =>
                              holBindE (holReturnOk (holNth excaps 1)) fun src_root_cap =>
                                holBindE (lookup_source_slot_p src_root_cap src_index src_depth) fun src_slot =>
                                  holBindE (lookup_pivot_slot_p pivot_root_cap pivot_index pivot_depth) fun pivot_slot =>
                                    holBindE (holWhenE (holDisj (holEq pivot_slot src_slot) (holEq pivot_slot dest_slot))
                                      (holThrowError .IllegalOperation)) (holKBind
                                      (holBindE (holUnlessE (holEq src_slot dest_slot) (ensure_empty_p dest_slot)) (holKBind
                                        (holBindE (holLiftE (get_cap_p src_slot)) fun src_cap =>
                                          holBindE (holWhenE (holEq src_cap .NullCap)
                                            (holThrowError (.FailedLookup true (.MissingCapability src_depth)))) (holKBind
                                            (holBindE (holLiftE (get_cap_p pivot_slot)) fun pivot_cap =>
                                              holBindE (holWhenE (holEq pivot_cap .NullCap)
                                                (holThrowError (.FailedLookup false (.MissingCapability pivot_depth)))) (holKBind
                                                (holBindE (holReturnOk (CSpace_A.update_cap_data true src_new_data src_cap)) fun new_src_cap =>
                                                  holBindE (holReturnOk (CSpace_A.update_cap_data true pivot_new_data pivot_cap)) fun new_pivot_cap =>
                                                    holBindE (holWhenE (holEq new_src_cap .NullCap) (holThrowError .IllegalOperation)) (holKBind
                                                      (holBindE (holWhenE (holEq new_pivot_cap .NullCap) (holThrowError .IllegalOperation)) (holKBind
                                                        (holReturnOk (.RotateCall new_src_cap new_pivot_cap src_slot pivot_slot dest_slot)))))))))))))
              else holThrowError .TruncatedMessage))))

theorem patched_decodeCnodeInvocation_equiv (label : Data) (args : List Data)
    (cap : Structures_A.cap) (excaps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embCnodeInv)
      (decode_cnode_invocation_p label args cap excaps)
      (Fl4Spec.decodeCnodeInvocation label args (embCap cap) (excaps.map embCap)) := by
  unfold decode_cnode_invocation_p Fl4Spec.decodeCnodeInvocation
  refine mrele_kbindE (mrele_unlessE
    (by rw [genInvocationType_eq]; exact mem_uptoEnum_genInvocationLabels_iff _ .CNodeRevoke .CNodeRotate)
    fun _ => mrele_throwError rfl) ?_
  refine mrele_kbindE (mrele_whenE (by rw [holLt_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun idxH idxL hidx => ?_
  subst hidx
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun bitsH bitsL hbits => ?_
  subst hbits
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun a1H a1L ha1 => ?_
  subst ha1
  refine mrele_bindE (patched_lookupTargetSlot_equiv cap idxH bitsH) fun dsH dsL hds => ?_
  subst hds
  have hcond1 : (2 ≤ a1H.length ∧ 0 < excaps.length ∧
        holMember (gen_invocation_type label)
          (holListSet (holUptoEnum .CNodeCopy .CNodeMutate)) = true) ↔
      (a1H.length ≥ 2 ∧ (excaps.map embCap).length > 0 ∧
        Fl4Spec.genInvocationType label ∈
          Fl4Spec.GenInvocationLabels.uptoEnum .cnodeCopy .cnodeMutate) := by
    rw [genInvocationType_eq, mem_uptoEnum_genInvocationLabels_iff _ .CNodeCopy .CNodeMutate,
      List.length_map]
    rfl
  by_cases h1 : 2 ≤ a1H.length ∧ 0 < excaps.length ∧
      holMember (gen_invocation_type label)
        (holListSet (holUptoEnum .CNodeCopy .CNodeMutate)) = true
  · rw [ite_eq_left h1, ite_eq_left (hcond1.mp h1)]
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun siH siL hsi => ?_
    subst hsi
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun sdH sdL hsd => ?_
    subst hsd
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun a2H a2L ha2 => ?_
    subst ha2
    refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (the_getElem_map embCap excaps 0 h1.2.1))
      fun srH srL hsr => ?_
    subst hsr
    refine mrele_kbindE (patched_ensureEmpty_equiv dsH) ?_
    refine mrele_bindE (patched_lookupSourceSlot_equiv srH siH sdH) fun ssH ssL hss => ?_
    subst hss
    refine mrele_bindE (mrele_liftE (patched_getCap_equiv ssH)) fun scH scL hsc => ?_
    subst hsc
    have hnull : holEq scH .NullCap = true ↔ embCap scH = .nullCap := by
      cases scH <;> simp [embCap, holEq]
    refine mrele_kbindE (mrele_whenE hnull fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (Ra := ProdRel (FunRel embRightsSet) (ProdRel Eq Eq)) (by
      rw [genInvocationType_eq]
      cases gen_invocation_type label with
      | CNodeCopy =>
        cases a2H with
        | nil => exact mrele_throwError rfl
        | cons rw tl =>
          refine mrele_bindE (mrele_returnOk (Ra := FunRel embRightsSet) (dataToRights_eq rw)) fun rH rL hr => ?_
          subst hr
          exact mrele_returnOk ⟨rfl, rfl, rfl⟩
      | CNodeMint =>
        cases a2H with
        | nil => exact mrele_throwError rfl
        | cons rw tl =>
          cases tl with
          | nil => exact mrele_throwError rfl
          | cons cd tl2 =>
            refine mrele_bindE (mrele_returnOk (Ra := FunRel embRightsSet) (dataToRights_eq rw)) fun rH rL hr => ?_
            subst hr
            exact mrele_returnOk ⟨rfl, rfl, rfl⟩
      | CNodeMove =>
        exact mrele_returnOk ⟨allRights_eq, rfl, rfl⟩
      | CNodeMutate =>
        cases a2H with
        | nil => exact mrele_throwError rfl
        | cons cd tl => exact mrele_returnOk ⟨allRights_eq, rfl, rfl⟩
      | _ => exact mrele_throwError rfl) ?_
    rintro ⟨rH, cdH, imH⟩ ⟨rL, cdL, imL⟩ ⟨hr, hcd, him⟩
    subst hr; subst hcd; subst him
    refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (maskCap_eq rH scH)) fun sc1H sc1L hsc1 => ?_
    subst hsc1
    refine mrele_bindE (Ra := FunRel embCap) ?_ fun ncH ncL hnc => ?_
    · cases imH with
      | true =>
        cases cdH with
        | none => exact mrele_returnOk rfl
        | some w => exact mrele_returnOk (updateCapData_eq true w sc1H)
      | false =>
        cases cdH with
        | none => exact deriveCap_equiv ssH sc1H
        | some w =>
          dsimp only
          rw [updateCapData_eq false w sc1H]
          exact deriveCap_equiv ssH _
    subst hnc
    have hncNull : holEq ncH .NullCap = true ↔ embCap ncH = .nullCap := by
      cases ncH <;> simp [embCap, holEq]
    refine mrele_kbindE (mrele_whenE hncNull fun _ => mrele_throwError rfl) ?_
    cases imH <;> exact mrele_returnOk rfl
  · rw [ite_eq_right h1, ite_eq_right (mt hcond1.mpr h1)]
    have hmRev : holEq (gen_invocation_type label) .CNodeRevoke = true ↔
        Fl4Spec.genInvocationType label = .cnodeRevoke := by
      rw [genInvocationType_eq, holEq_eq_true]; exact embGenInvocationLabels_injective.eq_iff.symm
    by_cases h2 : holEq (gen_invocation_type label) .CNodeRevoke = true
    · rw [ite_eq_left h2, ite_eq_left (hmRev.mp h2)]; exact mrele_returnOk rfl
    · rw [ite_eq_right h2, ite_eq_right (mt hmRev.mpr h2)]
      have hmDel : holEq (gen_invocation_type label) .CNodeDelete = true ↔
          Fl4Spec.genInvocationType label = .cnodeDelete := by
        rw [genInvocationType_eq, holEq_eq_true]; exact embGenInvocationLabels_injective.eq_iff.symm
      by_cases h3 : holEq (gen_invocation_type label) .CNodeDelete = true
      · rw [ite_eq_left h3, ite_eq_left (hmDel.mp h3)]; exact mrele_returnOk rfl
      · rw [ite_eq_right h3, ite_eq_right (mt hmDel.mpr h3)]
        have hmCan : holEq (gen_invocation_type label) .CNodeCancelBadgedSends = true ↔
            Fl4Spec.genInvocationType label = .cnodeCancelBadgedSends := by
          rw [genInvocationType_eq, holEq_eq_true]; exact embGenInvocationLabels_injective.eq_iff.symm
        by_cases h4 : holEq (gen_invocation_type label) .CNodeCancelBadgedSends = true
        · rw [ite_eq_left h4, ite_eq_left (hmCan.mp h4)]
          refine mrele_bindE (mrele_liftE (patched_getCap_equiv dsH)) fun c1H c1L hc1 => ?_
          subst hc1
          refine mrele_kbindE (mrele_unlessE (hasCancelSendRights_iff c1H) fun _ =>
            mrele_throwError rfl) ?_
          exact mrele_returnOk rfl
        · rw [ite_eq_right h4, ite_eq_right (mt hmCan.mpr h4)]
          have hmRot : (holEq (gen_invocation_type label) .CNodeRotate = true ∧
                5 < a1H.length ∧ 1 < excaps.length) ↔
              (Fl4Spec.genInvocationType label = .cnodeRotate ∧ a1H.length > 5 ∧
                (excaps.map embCap).length > 1) := by
            rw [genInvocationType_eq, holEq_eq_true, List.length_map,
              embGenInvocationLabels_injective.eq_iff.symm]
            rfl
          by_cases h5 : holEq (gen_invocation_type label) .CNodeRotate = true ∧
              5 < a1H.length ∧ 1 < excaps.length
          · rw [ite_eq_left h5, ite_eq_left (hmRot.mp h5)]
            refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pndH pndL hpnd => ?_
            subst hpnd
            refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun piH piL hpi => ?_
            subst hpi
            refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pdH pdL hpd => ?_
            subst hpd
            refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun sndH sndL hsnd => ?_
            subst hsnd
            refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun siH siL hsi => ?_
            subst hsi
            refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun sdH sdL hsd => ?_
            subst hsd
            refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (the_getElem_map embCap excaps 0 (by omega)))
              fun prH prL hpr => ?_
            subst hpr
            refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (the_getElem_map embCap excaps 1 h5.2.2))
              fun srH srL hsr => ?_
            subst hsr
            refine mrele_bindE (patched_lookupSourceSlot_equiv srH siH sdH) fun ssH ssL hss => ?_
            subst hss
            refine mrele_bindE (patched_lookupPivotSlot_equiv prH piH pdH) fun psH psL hps => ?_
            subst hps
            refine mrele_kbindE (mrele_whenE (by simp [holDisj_eq_true, holEq_eq_true])
              fun _ => mrele_throwError rfl) ?_
            refine mrele_kbindE (mrele_unlessE (by rw [holEq_eq_true]) fun _ =>
              patched_ensureEmpty_equiv dsH) ?_
            refine mrele_bindE (mrele_liftE (patched_getCap_equiv ssH)) fun scH scL hsc => ?_
            subst hsc
            have hscNull : holEq scH .NullCap = true ↔ embCap scH = .nullCap := by
              cases scH <;> simp [embCap, holEq]
            refine mrele_kbindE (mrele_whenE hscNull fun _ => mrele_throwError rfl) ?_
            refine mrele_bindE (mrele_liftE (patched_getCap_equiv psH)) fun pcH pcL hpc => ?_
            subst hpc
            have hpcNull : holEq pcH .NullCap = true ↔ embCap pcH = .nullCap := by
              cases pcH <;> simp [embCap, holEq]
            refine mrele_kbindE (mrele_whenE hpcNull fun _ => mrele_throwError rfl) ?_
            refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (updateCapData_eq true sndH scH))
              fun nscH nscL hnsc => ?_
            subst hnsc
            refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (updateCapData_eq true pndH pcH))
              fun npcH npcL hnpc => ?_
            subst hnpc
            have hnscNull : holEq nscH .NullCap = true ↔ embCap nscH = .nullCap := by
              cases nscH <;> simp [embCap, holEq]
            have hnpcNull : holEq npcH .NullCap = true ↔ embCap npcH = .nullCap := by
              cases npcH <;> simp [embCap, holEq]
            refine mrele_kbindE (mrele_whenE hnscNull fun _ => mrele_throwError rfl) ?_
            refine mrele_kbindE (mrele_whenE hnpcNull fun _ => mrele_throwError rfl) ?_
            exact mrele_returnOk rfl
          · rw [ite_eq_right h5, ite_eq_right (mt hmRot.mpr h5)]
            exact mrele_throwError rfl

private theorem mrele_kbindE_throwError {σH σL εH εL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Rb : βH → βL → Prop}
    {eH : εH} {eL : εL} (he : Re eH eL)
    {gH : αH → HolNonDet σH (Sum εH βH)} {gL : αL → NonDetE σL εL βL} :
    MRelE Rs Re Rb (holBindE (holThrowError eH) gH)
      (NonDetE.throwError eL >>= gL) :=
  mrele_bindE (Ra := fun _ _ => False) (mrele_throwError he) (fun _ _ h => False.elim h)

theorem mrele_kbindE_whenE_throw' {σH σL εH εL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Rb : βH → βL → Prop}
    {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P)
    {eH : εH} {eL : εL} (he : Re eH eL)
    {gH : HolNonDet σH (Sum εH βH)} {gL : NonDetE σL εL βL}
    (hg : ¬P → MRelE Rs Re Rb gH gL) :
    MRelE Rs Re Rb (holBindE (holWhenE b (holThrowError eH)) (holKBind gH))
      (NonDetE.whenE P (NonDetE.throwError eL) >>= fun _ => gL) := by
  by_cases hp : P
  · have hb : b = true := h.mpr hp
    unfold holWhenE NonDetE.whenE
    simp only [hb, hp, ite_true]
    exact mrele_kbindE_throwError he
  · have hb : b = false := Bool.eq_false_iff.mpr (mt h.mp hp)
    unfold holWhenE NonDetE.whenE
    simp only [hb, hp, ite_false]
    exact mrele_kbindE (mrele_returnOk (Ra := Eq) rfl) (hg hp)

private theorem the_head_map {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β) (xs : List α) (hne : xs ≠ []) :
    the ((xs.map f).head?) = f (holHd xs) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x _ => rfl

theorem parseTimeArg_eq (i : Nat) (args : List Word) (hi : i < args.length) :
    Fl4Spec.parseTimeArg i args = Arch_Structs_B.parseTimeArg i args := by
  unfold Fl4Spec.parseTimeArg Arch_Structs_B.parseTimeArg
  simp [holUcast, holNth, holTheOpt, Fl4Spec.the, List.getElem?_eq_getElem hi]

theorem parseTimeArgA_eq (i : Nat) (args : List Word) (hi : i < args.length) :
    Fl4Spec.parseTimeArgA i args = Arch_Structs_A.parse_time_arg i args := by
  unfold Fl4Spec.parseTimeArgA Arch_Structs_A.parse_time_arg
  simp [holUcast, holNth, holTheOpt, Fl4Spec.the, List.getElem?_eq_getElem hi]

theorem decodeDomainSet_equiv (hc : ConfigRel) (args : List Data)
    (excs : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embDomainInv)
      (Decode_A.decode_domain_set args excs)
      (Fl4Spec.decodeDomainSet args (excs.map fun p => (embCap p.1, p.2))) := by
  unfold Decode_A.decode_domain_set Fl4Spec.decodeDomainSet
  dsimp only [holFunApp]
  refine mrele_bindE (Ra := Eq) ?_ fun domH domL hdom => ?_
  · cases args with
    | nil => exact mrele_throwError rfl
    | cons x xs =>
      simp only [holCaseList]
      refine mrele_kbindE (mrele_whenE (by rw [Fl4Spec.numDomains, hc.numDomains_eq, holLe_eq_true]; rfl) fun _ =>
        mrele_throwError rfl) ?_
      exact mrele_returnOk rfl
  subst hdom
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · simp [holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
  have hneE : excs ≠ [] := by intro h; simp [h] at hne
  have hhd : (the ((excs.map fun p => (embCap p.1, p.2)).head?)).1 =
      embCap (holHd excs).1 := by
    rw [the_head_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) excs hneE]
  rw [hhd]
  cases (holHd excs).1 with
  | ThreadCap ptr => exact mrele_returnOk rfl
  | _ => exact mrele_throwError rfl

theorem decodeDomainScheduleSetStart_equiv (args : List Data) :
    MRelE SR (FunRel embSyscallError) (FunRel embDomainInv)
      (Decode_A.decode_domain_schedule_set_start args)
      (Fl4Spec.decodeDomainScheduleSetStart args) := by
  unfold Decode_A.decode_domain_schedule_set_start Fl4Spec.decodeDomainScheduleSetStart
  dsimp only [holFunApp]
  refine mrele_kbindE (mrele_whenE (by simp [holEq_eq_true, holSize_list, HolZero.zeroVal]) fun _ =>
    mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun idxH idxL hidx => ?_
  subst hidx
  refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.domainList_eq.symm)) fun scH scL hsc => ?_
  subst hsc
  refine mrele_kbindE (mrele_whenE (by rw [holLe_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
  refine mrele_kbindE (mrele_whenE (by rw [domainEndMarker_eq, holEq_eq_true]; rfl) fun _ =>
    mrele_throwError rfl) ?_
  exact mrele_returnOk rfl

theorem decodeDomainScheduleConfigure_equiv (hc : ConfigRel) (args : List Data) :
    MRelE SR (FunRel embSyscallError) (FunRel embDomainInv)
      (Decode_A.decode_domain_schedule_configure args)
      (Fl4Spec.decodeDomainScheduleConfigure args) := by
  unfold Decode_A.decode_domain_schedule_configure Fl4Spec.decodeDomainScheduleConfigure
  dsimp only [holFunApp]
  have htlen : Fl4Spec.timeArgLen = Structs_B.timeArgLen := rfl
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hge => ?_
  · rw [htlen, holLt_eq_true]; rfl
  have h2lt : 2 < args.length := by
    have h1 : Fl4Spec.timeArgLen = 1 := rfl
    omega
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun idxH idxL hidx => ?_
  subst hidx
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun domH domL hdom => ?_
  subst hdom
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (parseTimeArg_eq 2 args h2lt).symm) fun durH durL hdur => ?_
  subst hdur
  refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.domainList_eq.symm)) fun scH scL hsc => ?_
  subst hsc
  refine mrele_kbindE (mrele_whenE (by rw [holLe_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
  refine mrele_kbindE (mrele_whenE (by rw [Fl4Spec.numDomains, hc.numDomains_eq, holLe_eq_true]; rfl) fun _ =>
    mrele_throwError (by rw [Fl4Spec.numDomains, hc.numDomains_eq]; rfl)) ?_
  have hmaxd : Fl4Spec.maxDomainDuration = Structures_A.max_domain_duration := by
    unfold Fl4Spec.maxDomainDuration Structures_A.max_domain_duration Fl4Spec.domainDurationLen
    rfl
  refine mrele_kbindE (mrele_whenE (by rw [hmaxd, holLt_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
  refine mrele_kbindE (mrele_whenE (by simp [holConj_eq_true, holNot_eq_true, holEq_eq_true, HolZero.zeroVal])
    fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.domainStartIndex_eq.symm)) fun stH stL hst => ?_
  subst hst
  refine mrele_kbindE (mrele_whenE (by simp [holConj_eq_true, holEq_eq_true, HolZero.zeroVal])
    fun _ => mrele_throwError rfl) ?_
  exact mrele_returnOk rfl

def decode_domain_invocation_p {tv_z : Type} [Nonempty tv_z] [Deterministic_A.state_ext_class tv_z] : ((BitVec 64) → ((List (BitVec 64)) → ((List (Structures_A.cap × ((BitVec 64) × (List Bool)))) → ((Structures_A.abstract_state_ext (Structures_A.state_ext tv_z Unit)) → ((Set ((Sum ExceptionTypes_A.syscall_error Invocations_A.domain_invocation) × (Structures_A.abstract_state_ext (Structures_A.state_ext tv_z Unit)))) × Bool))))) :=
  (fun (label : (BitVec 64)) => (fun (args : (List (BitVec 64))) => (fun (excs : (List (Structures_A.cap × ((BitVec 64) × (List Bool))))) => (InvocationLabels_H.case_gen_invocation_labels ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (Decode_A.decode_domain_set args excs) (Decode_A.decode_domain_schedule_configure args) (Decode_A.decode_domain_schedule_set_start args) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) ((holThrowError (α := Invocations_A.domain_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (gen_invocation_type label)))))

theorem decodeDomainInvocation_equiv (hc : ConfigRel) (label : Data) (args : List Data)
    (excs : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embDomainInv)
      (decode_domain_invocation_p label args excs)
      (Fl4Spec.decodeDomainInvocation label args (excs.map fun p => (embCap p.1, p.2))) := by
  unfold decode_domain_invocation_p Fl4Spec.decodeDomainInvocation
  rw [genInvocationType_eq]
  cases gen_invocation_type label
  all_goals try exact mrele_throwError rfl
  · exact decodeDomainSet_equiv hc args excs
  · exact decodeDomainScheduleConfigure_equiv hc args
  · exact decodeDomainScheduleSetStart_equiv args

/-! ### `Decode_A`: scheduling contexts & sched control -/

theorem decodeSchedContextBind_equiv (scPtr : ObjRef) (excaps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embSchedContextInv)
      (Decode_A.decode_sched_context_bind scPtr excaps)
      (Fl4Spec.decodeSchedContextBind scPtr (excaps.map embCap)) := by
  unfold Decode_A.decode_sched_context_bind Fl4Spec.decodeSchedContextBind
  dsimp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · simp [holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
  have hneE : excaps ≠ [] := by intro h; simp [h] at hne
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (the_head_map embCap excaps hneE)) fun cH cL hc => ?_
  subst hc
  refine mrele_bindE (mrele_liftE (getSchedContext_equiv scPtr)) fun scH scL hsc => ?_
  subst hsc
  cases cH with
  | ThreadCap tcbPtr =>
    simp only [Structures_A.case_cap, embCap, holBindE_assoc, holKBind]
    refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true, embSchedContext])
      fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_liftE (getTcbObjRef_equiv (fun _ => rfl) tcbPtr)) fun soH soL hso => ?_
    subst hso
    refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true])
      fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_liftE (getThreadState_equiv tcbPtr)) fun stH stL hst => ?_
    subst hst
    refine mrele_bindE (mrele_liftE (getScReleased_equiv scPtr)) fun relH relL hrel => ?_
    subst hrel
    refine mrele_kbindE (mrele_whenE (by rw [ipcQueuedThreadState_eq]; simp [holConj_eq_true, holNot_eq_true])
      fun _ => mrele_throwError rfl) ?_
    exact mrele_returnOk rfl
  | NotificationCap ntfnPtr b r =>
    simp only [Structures_A.case_cap, embCap, holBindE_assoc, holKBind]
    refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true, embSchedContext])
      fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_liftE (getNtfnObjRef_equiv (fun _ => rfl) ntfnPtr)) fun soH soL hso => ?_
    subst hso
    refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
    exact mrele_returnOk rfl
  | _ =>
    simp only [Structures_A.case_cap, embCap]
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl

theorem decodeSchedContextUnbindObject_equiv (scPtr : ObjRef) (excaps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embSchedContextInv)
      (Decode_A.decode_sched_context_unbind_object scPtr excaps)
      (Fl4Spec.decodeSchedContextUnbindObject scPtr (excaps.map embCap)) := by
  unfold Decode_A.decode_sched_context_unbind_object Fl4Spec.decodeSchedContextUnbindObject
  dsimp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · simp [holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
  have hneE : excaps ≠ [] := by intro h; simp [h] at hne
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (the_head_map embCap excaps hneE)) fun cH cL hc => ?_
  subst hc
  cases cH with
  | ThreadCap tcbPtr =>
    simp only [Structures_A.case_cap, embCap, holBindE_assoc, holKBind]
    refine mrele_bindE (mrele_liftE (getScObjRef_equiv (fun _ => rfl) scPtr)) fun stH stL hst => ?_
    subst hst
    refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true])
      fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.curThread_eq.symm)) fun ctH ctL hct => ?_
    subst hct
    refine mrele_kbindE (mrele_whenE (by rw [holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
    exact mrele_returnOk rfl
  | NotificationCap ntfnPtr b r =>
    simp only [Structures_A.case_cap, embCap, holBindE_assoc]
    refine mrele_bindE (mrele_liftE (getScObjRef_equiv (fun _ => rfl) scPtr)) fun snH snL hsn => ?_
    subst hsn
    refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
    exact mrele_returnOk rfl
  | _ =>
    simp only [Structures_A.case_cap, embCap]
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl

theorem decodeSchedContextYieldTo_equiv (scPtr : ObjRef) :
    MRelE SR (FunRel embSyscallError) (FunRel embSchedContextInv)
      (Decode_A.decode_sched_context_yield_to scPtr)
      (Fl4Spec.decodeSchedContextYieldTo scPtr) := by
  unfold Decode_A.decode_sched_context_yield_to Fl4Spec.decodeSchedContextYieldTo
  dsimp only [holFunApp]
  refine mrele_bindE (mrele_liftE (getScObjRef_equiv (fun _ => rfl) scPtr)) fun stH stL hst => ?_
  subst hst
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · rw [holEq_eq_true]
  have hthe : the stH = holTheOpt stH := by
    cases stH with
    | none => exact absurd rfl hne
    | some _ => rfl
  refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.curThread_eq.symm)) fun ctH ctL hct => ?_
  subst hct
  refine mrele_kbindE (mrele_whenE (by rw [holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_liftE (by rw [hthe]; exact threadGet_equiv (Ra := Eq) (fun _ => rfl) _))
    fun prH prL hpr => ?_
  subst hpr
  refine mrele_bindE (mrele_liftE (threadGet_equiv (Ra := Eq) (fun _ => rfl) ctH)) fun mcpH mcpL hmcp => ?_
  subst hmcp
  refine mrele_kbindE (mrele_whenE (by rw [holLt_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_liftE (threadGet_equiv (Ra := Eq) (fun _ => rfl) ctH)) fun ytH ytL hyt => ?_
  subst hyt
  refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
  exact mrele_returnOk rfl

def decode_sched_context_invocation_p {tv_z : Type} [Nonempty tv_z] [Deterministic_A.state_ext_class tv_z] : ((BitVec 64) → ((BitVec 64) → ((List Structures_A.cap) → ((Structures_A.abstract_state_ext (Structures_A.state_ext tv_z Unit)) → ((Set ((Sum ExceptionTypes_A.syscall_error Invocations_A.sched_context_invocation) × (Structures_A.abstract_state_ext (Structures_A.state_ext tv_z Unit)))) × Bool))))) :=
  (fun (label : (BitVec 64)) => (fun (sc_ptr : (BitVec 64)) => (fun (excaps : (List Structures_A.cap)) => (InvocationLabels_H.case_gen_invocation_labels (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (holFunApp (holThrowError (α := Invocations_A.sched_context_invocation)) ExceptionTypes_A.syscall_error.IllegalOperation) (Decode_A.decode_sched_context_bind sc_ptr excaps) (holBindE (holFunApp (holLiftE (ε := ExceptionTypes_A.syscall_error)) (KHeap_A.get_sched_context sc_ptr)) (fun (sc : (Structures_A.sched_context_ext Unit)) => (holBindE (holFunApp (holLiftE (ε := ExceptionTypes_A.syscall_error)) (holGets Structures_A.abstract_state_ext.cur_thread)) (fun (ct_ptr : (BitVec 64)) => (holBindE (holFunApp (holWhenE (holEq (Structures_A.sched_context_ext.sc_tcb sc) (Option.some ct_ptr))) ((holThrowError (α := Unit)) ExceptionTypes_A.syscall_error.IllegalOperation)) (holKBind (holFunApp (holReturnOk (ε := ExceptionTypes_A.syscall_error)) (Invocations_A.sched_context_invocation.InvokeSchedContextUnbind sc_ptr)))))))) (Decode_A.decode_sched_context_unbind_object sc_ptr excaps) (holFunApp (holReturnOk (ε := ExceptionTypes_A.syscall_error)) (Invocations_A.sched_context_invocation.InvokeSchedContextConsumed sc_ptr)) (Decode_A.decode_sched_context_yield_to sc_ptr) (gen_invocation_type label)))))

theorem decodeSchedContextInvocation_equiv (label : Data) (scPtr : ObjRef)
    (excaps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embSchedContextInv)
      (decode_sched_context_invocation_p label scPtr excaps)
      (Fl4Spec.decodeSchedContextInvocation label scPtr (excaps.map embCap)) := by
  unfold decode_sched_context_invocation_p Fl4Spec.decodeSchedContextInvocation
  dsimp only [holFunApp]
  rw [genInvocationType_eq]
  cases gen_invocation_type label
  all_goals try exact mrele_throwError rfl
  · exact decodeSchedContextBind_equiv scPtr excaps
  · refine mrele_bindE (mrele_liftE (getSchedContext_equiv scPtr)) fun scH scL hsc => ?_
    subst hsc
    refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.curThread_eq.symm)) fun ctH ctL hct => ?_
    subst hct
    refine mrele_kbindE (mrele_whenE (by simp [holEq_eq_true, embSchedContext]) fun _ =>
      mrele_throwError rfl) ?_
    exact mrele_returnOk rfl
  · exact decodeSchedContextUnbindObject_equiv scPtr excaps
  · exact mrele_returnOk rfl
  · exact decodeSchedContextYieldTo_equiv scPtr

def decode_sched_control_invocation_flags_p {tv_z : Type} [Nonempty tv_z] [Deterministic_A.state_ext_class tv_z] : ((BitVec 64) → ((List (BitVec 64)) → ((List Structures_A.cap) → ((Structures_A.abstract_state_ext (Structures_A.state_ext tv_z Unit)) → ((Set ((Sum ExceptionTypes_A.syscall_error Invocations_A.sched_control_invocation) × (Structures_A.abstract_state_ext (Structures_A.state_ext tv_z Unit)))) × Bool))))) :=
  (fun (label : (BitVec 64)) => (fun (args : (List (BitVec 64))) => (fun (excaps : (List Structures_A.cap)) => (holBindE (holFunApp (holUnlessE (holEq (gen_invocation_type label) InvocationLabels_H.gen_invocation_labels.SchedControlConfigureFlags)) ((holThrowError (α := Unit)) ExceptionTypes_A.syscall_error.IllegalOperation)) (holKBind (holBindE (holFunApp (holWhenE (holEq (holSize excaps) (HolZero.zeroVal (α := Nat)))) ((holThrowError (α := Unit)) ExceptionTypes_A.syscall_error.TruncatedMessage)) (holKBind (holBindE (holFunApp (holWhenE (holLt (holSize args) (HolAdd.addVal (HolMul.mulVal Structs_B.timeArgLen (HolNumeral.ofNatVal (α := Nat) 2)) (HolNumeral.ofNatVal (α := Nat) 3)))) ((holThrowError (α := Unit)) ExceptionTypes_A.syscall_error.TruncatedMessage)) (holKBind (holBindE (holFunApp (holReturnOk (ε := ExceptionTypes_A.syscall_error)) (Arch_Structs_A.parse_time_arg (HolZero.zeroVal (α := Nat)) args)) (fun (budget_us : (BitVec 64)) => (holBindE (holFunApp (holWhenE (holLt Time.MAX_PERIOD_US budget_us)) ((holThrowError (α := Unit)) (ExceptionTypes_A.syscall_error.RangeError ((holUcast (w := 64)) Structures_A.MIN_BUDGET_US) ((holUcast (w := 64)) Time.MAX_PERIOD_US)))) (holKBind (holBindE (holFunApp (holReturnOk (ε := ExceptionTypes_A.syscall_error)) (Arch_Structs_A.parse_time_arg Structs_B.timeArgLen args)) (fun (period_us : (BitVec 64)) => (holBindE (holFunApp (holWhenE (holLt Time.MAX_PERIOD_US period_us)) ((holThrowError (α := Unit)) (ExceptionTypes_A.syscall_error.RangeError ((holUcast (w := 64)) Structures_A.MIN_BUDGET_US) ((holUcast (w := 64)) Time.MAX_PERIOD_US)))) (holKBind (holBindE (holFunApp (holWhenE (holLt budget_us Structures_A.MIN_BUDGET_US)) ((holThrowError (α := Unit)) (ExceptionTypes_A.syscall_error.RangeError ((holUcast (w := 64)) Structures_A.MIN_BUDGET_US) ((holUcast (w := 64)) Time.MAX_PERIOD_US)))) (holKBind (holBindE (holFunApp (holWhenE (holLt period_us Structures_A.MIN_BUDGET_US)) ((holThrowError (α := Unit)) (ExceptionTypes_A.syscall_error.RangeError ((holUcast (w := 64)) Structures_A.MIN_BUDGET_US) ((holUcast (w := 64)) Time.MAX_PERIOD_US)))) (holKBind (holBindE (holFunApp (holWhenE (holLt period_us budget_us)) ((holThrowError (α := Unit)) (ExceptionTypes_A.syscall_error.RangeError ((holUcast (w := 64)) Structures_A.MIN_BUDGET_US) ((holUcast (w := 64)) period_us)))) (holKBind (holBindE (holFunApp (holReturnOk (ε := ExceptionTypes_A.syscall_error)) (holHd excaps)) (fun (target_cap : Structures_A.cap) => (holBindE (holFunApp (holWhenE (holNot (Structures_A.is_sched_context_cap target_cap))) ((holThrowError (α := Unit)) (ExceptionTypes_A.syscall_error.InvalidCapability (HolOne.oneVal (α := Nat))))) (holKBind (holBindE (holFunApp (holReturnOk (ε := ExceptionTypes_A.syscall_error)) (Structures_A.obj_ref_of target_cap)) (fun (sc_ptr : (BitVec 64)) => (holBindE ((holAssertE (ε := ExceptionTypes_A.syscall_error)) (holLe (Structures_A.MIN_REFILLS : Nat) (SchedContext_A.max_refills_cap target_cap))) (holKBind (holBindE (holFunApp (holReturnOk (ε := ExceptionTypes_A.syscall_error)) (holNth args (HolMul.mulVal (HolNumeral.ofNatVal (α := Nat) 2) Structs_B.timeArgLen))) (fun (extra_refills : (BitVec 64)) => (holBindE (holFunApp (holWhenE (holLt (HolSub.subVal (SchedContext_A.max_refills_cap target_cap) (Structures_A.MIN_REFILLS : Nat)) (holUnsigned extra_refills))) ((holThrowError (α := Unit)) (ExceptionTypes_A.syscall_error.RangeError (HolZero.zeroVal (α := (BitVec 64))) ((holOfNat (α := (BitVec 64))) (HolSub.subVal (SchedContext_A.max_refills_cap target_cap) (Structures_A.MIN_REFILLS : Nat)))))) (holKBind (holBindE (holFunApp (holReturnOk (ε := ExceptionTypes_A.syscall_error)) (holNth args (HolAdd.addVal (HolMul.mulVal (HolNumeral.ofNatVal (α := Nat) 2) Structs_B.timeArgLen) (HolOne.oneVal (α := Nat))))) (fun (badge : (BitVec 64)) => (holBindE (holFunApp (holReturnOk (ε := ExceptionTypes_A.syscall_error)) (holNth args (HolAdd.addVal (HolMul.mulVal (HolNumeral.ofNatVal (α := Nat) 2) Structs_B.timeArgLen) (HolNumeral.ofNatVal (α := Nat) 2)))) (fun (flags : (BitVec 64)) => (holFunApp (holReturnOk (ε := ExceptionTypes_A.syscall_error)) (Invocations_A.sched_control_invocation.InvokeSchedControlConfigureFlags sc_ptr (Time.us_to_ticks budget_us) (Time.us_to_ticks period_us) (HolAdd.addVal (holUnsigned extra_refills) (Structures_A.MIN_REFILLS : Nat)) badge flags)))))))))))))))))))))))))))))))))))))))))

theorem decodeSchedControlInvocationFlags_equiv (ho : OpaqueRel RestRel)
    (label : Data) (args : List Data) (excaps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embSchedControlInv)
      (decode_sched_control_invocation_flags_p label args excaps)
      (Fl4Spec.decodeSchedControlInvocationFlags label args (excaps.map embCap)) := by
  unfold decode_sched_control_invocation_flags_p Fl4Spec.decodeSchedControlInvocationFlags
  dsimp only [holFunApp]
  refine mrele_kbindE (mrele_unlessE
    (by rw [genInvocationType_eq, holEq_eq_true]; exact embGenInvocationLabels_injective.eq_iff.symm)
    fun _ => mrele_throwError rfl) ?_
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hneE => ?_
  · simp [holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
  have hne : excaps ≠ [] := by intro h; simp [h] at hneE
  have htlen : Fl4Spec.timeArgLen = Structs_B.timeArgLen := rfl
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hgeA => ?_
  · rw [htlen, holLt_eq_true]; rfl
  have h0lt : 0 < args.length := by have : Fl4Spec.timeArgLen = 1 := rfl; omega
  have htlt : Structs_B.timeArgLen < args.length := by
    have : Fl4Spec.timeArgLen = 1 := rfl
    have : Structs_B.timeArgLen = 1 := rfl
    omega
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (parseTimeArgA_eq 0 args h0lt).symm) fun budH budL hbud => ?_
  subst hbud
  have hminb := MIN_BUDGET_US_eq ho
  refine mrele_kbindE (mrele_whenE (by rw [ho.maxPeriodUs_eq, holLt_eq_true]; rfl) fun _ =>
    mrele_throwError (by rw [hminb, ho.maxPeriodUs_eq]; rfl)) ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [htlen]; exact (parseTimeArgA_eq _ args htlt).symm))
    fun perH perL hper => ?_
  subst hper
  refine mrele_kbindE (mrele_whenE (by rw [ho.maxPeriodUs_eq, holLt_eq_true]; rfl) fun _ =>
    mrele_throwError (by rw [hminb, ho.maxPeriodUs_eq]; rfl)) ?_
  refine mrele_kbindE (mrele_whenE (by rw [hminb, holLt_eq_true]; rfl) fun _ =>
    mrele_throwError (by rw [hminb, ho.maxPeriodUs_eq]; rfl)) ?_
  refine mrele_kbindE (mrele_whenE (by rw [hminb, holLt_eq_true]; rfl) fun _ =>
    mrele_throwError (by rw [hminb, ho.maxPeriodUs_eq]; rfl)) ?_
  refine mrele_kbindE (mrele_whenE (by rw [holLt_eq_true]; rfl) fun _ =>
    mrele_throwError (by rw [hminb]; rfl)) ?_
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (the_head_map embCap excaps hne)) fun tcH tcL htc => ?_
  subst htc
  refine mrele_kbindE (mrele_whenE (by rw [isSchedContextCap_eq, holNot_eq_true]) fun _ =>
    mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (objRefOf_eq tcH).symm) fun spH spL hsp => ?_
  subst hsp
  refine mrele_kbindE (mrele_assertE (by rw [MIN_REFILLS_eq, maxRefillsCap_eq, holLe_eq_true]; rfl)) ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [htlen]; rfl)) fun erH erL her => ?_
  subst her
  refine mrele_kbindE (mrele_whenE (by rw [MIN_REFILLS_eq, maxRefillsCap_eq, holLt_eq_true]; rfl) fun _ =>
    mrele_throwError (by rw [MIN_REFILLS_eq, maxRefillsCap_eq]; rfl)) ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [htlen]; rfl)) fun bdgH bdgL hbdg => ?_
  subst hbdg
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [htlen]; rfl)) fun flH flL hfl => ?_
  subst hfl
  exact mrele_returnOk (by rw [usToTicks_eq ho, usToTicks_eq ho, MIN_REFILLS_eq]; rfl)


theorem alignUp_eq {w : Nat} (x : BitVec w) (n : Nat) :
    Fl4Spec.alignUp x n = More_Word_Operations.alignUp x n := by
  unfold Fl4Spec.alignUp More_Word_Operations.alignUp
  simp only [holWordAnd, holWordNot, HolAdd.addVal, HolSub.subVal, HolPow.powVal,
    HolNumeral.ofNatVal, HolOne.oneVal]
  have hbv : BitVec.ofNat w ((BitVec.ofNat w 2).toNat ^ n) = BitVec.ofNat w (2 ^ n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    exact (Nat.pow_mod 2 n (2 ^ w)).symm
  rw [hbv]; rfl

private theorem bitsOf_cnode_eq (r b g) :
    Fl4Spec.bitsOf (embCap (.CNodeCap r b g)) = Structures_A.bits_of (.CNodeCap r b g) := rfl

private theorem untypedMinBits_eq :
    Fl4Spec.untypedMinBits = Arch_Structs_A.untyped_min_bits := rfl

private theorem isFrameType_eq (t : Structures_A.apiobject_type) :
    Fl4Spec.isFrameType (embApiObjectType t) = Structures_A.is_frame_type t := by
  cases t with
  | ArchObject a => cases a <;> rfl
  | _ => rfl

theorem archDataToObjType_equiv_base (n : Nat) (hbase : n < 7 ∨ 11 < n) :
    Fl4Spec.archDataToObjType n = (ArchDecode_A.arch_data_to_obj_type n).map embAObjectType := by
  rcases hbase with h | h
  · exact (Patched.decodeObjectType_common n (by omega)).1.symm
  · simp [Fl4Spec.archDataToObjType, ArchDecode_A.arch_data_to_obj_type, holIf_eq, holEq_eq_true,
      HolZero.zeroVal, HolOne.oneVal, HolNumeral.ofNatVal,
      show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega,
      show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega,
      show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega]

theorem dataToObjType_equiv (ty : Data) (hbase : ty.toNat < 14 ∨ 18 < ty.toNat) :
    MRelE SR (FunRel embSyscallError) (FunRel embApiObjectType)
      (Decode_A.data_to_obj_type ty)
      (Fl4Spec.dataToObjType ty) := by
  unfold Decode_A.data_to_obj_type Fl4Spec.dataToObjType
  refine mrele_bindE
    (mrele_returnOk (Ra := fun nH nL => nH = ty.toNat ∧ nL = ty.toNat) ⟨rfl, rfl⟩)
    fun nH nL ⟨hnH, hnL⟩ => ?_
  subst nH
  subst nL
  refine mrele_if (by simp [holEq_eq_true, HolZero.zeroVal]) (fun _ => mrele_returnOk rfl) fun _ => ?_
  refine mrele_if (by simp [holEq_eq_true, HolOne.oneVal]) (fun _ => mrele_returnOk rfl) fun _ => ?_
  refine mrele_if (by simp [holEq_eq_true, HolNumeral.ofNatVal]) (fun _ => mrele_returnOk rfl) fun _ => ?_
  refine mrele_if (by simp [holEq_eq_true, HolNumeral.ofNatVal]) (fun _ => mrele_returnOk rfl) fun _ => ?_
  refine mrele_if (by simp [holEq_eq_true, HolNumeral.ofNatVal]) (fun _ => mrele_returnOk rfl) fun _ => ?_
  refine mrele_if (by simp [holEq_eq_true, HolNumeral.ofNatVal]) (fun _ => mrele_returnOk rfl) fun _ => ?_
  refine mrele_if (by simp [holEq_eq_true, HolNumeral.ofNatVal]) (fun _ => mrele_returnOk rfl) fun _ => ?_
  have hbase' : ty.toNat - 7 < 7 ∨ 11 < ty.toNat - 7 := by omega
  rw [archDataToObjType_equiv_base _ hbase']
  cases ArchDecode_A.arch_data_to_obj_type (ty.toNat - 7) with
  | none => exact mrele_throwError rfl
  | some tp => exact mrele_returnOk rfl

def decode_untyped_invocation_p (label : Data) (args : List Data) (slot : CslotPtr)
    (cap : Structures_A.cap) (excaps : List Structures_A.cap) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.untyped_invocation) :=
  holBindE (holUnlessE (holEq (gen_invocation_type label) .UntypedRetype)
      (holThrowError .IllegalOperation)) (holKBind
    (holBindE (holWhenE (holLt args.length 6) (holThrowError .TruncatedMessage)) (holKBind
      (holBindE (holWhenE (holEq excaps.length 0) (holThrowError .TruncatedMessage)) (holKBind
        (holBindE (holReturnOk (holNth excaps 0)) fun root_cap =>
          holBindE (Decode_A.data_to_obj_type (holNth args 0)) fun new_type =>
            holBindE (holReturnOk (Machine_A.data_to_nat (holNth args 1))) fun user_obj_size =>
              holBindE (holReturnOk (Patched.obj_bits_api new_type user_obj_size)) fun object_size =>
                holBindE (holUnlessE (holConj (holLt user_obj_size Machine_Word_64_Basics.word_bits)
                    (holLe object_size Arch_Structs_A.untyped_max_bits))
                    (holThrowError (.RangeError 0 (holOfNat Arch_Structs_A.untyped_max_bits)))) (holKBind
                  (holBindE (holWhenE (holConj (holEq new_type .CapTableObject) (holEq user_obj_size 0))
                      (holThrowError (.InvalidArgument 1))) (holKBind
                    (holBindE (holWhenE (holConj (holEq new_type .Untyped) (holLt user_obj_size Arch_Structs_A.untyped_min_bits))
                        (holThrowError (.InvalidArgument 1))) (holKBind
                      (holBindE (holWhenE (holConj (holEq new_type .SchedContextObject) (holLt user_obj_size Structures_A.min_sched_context_bits))
                          (holThrowError (.InvalidArgument 1))) (holKBind
                        (holBindE (holReturnOk (Machine_A.data_to_cptr (holNth args 2))) fun node_index =>
                          holBindE (holReturnOk (Machine_A.data_to_nat (holNth args 3))) fun node_depth =>
                            holBindE (if holEq node_depth 0 = true then holReturnOk root_cap
                                else holBindE (lookup_target_slot_p root_cap node_index node_depth) fun node_slot =>
                                  holLiftE (get_cap_p node_slot)) fun node_cap =>
                              holBindE (if Structures_A.is_cnode_cap node_cap = true then holReturnOk ()
                                  else holThrowError (.FailedLookup false (.MissingCapability node_depth))) (holKBind
                                (holBindE (holReturnOk (Machine_A.data_to_nat (holNth args 4))) fun node_offset =>
                                  holBindE (holReturnOk (Machine_A.data_to_nat (holNth args 5))) fun node_window =>
                                    holBindE (holReturnOk (Structures_A.bits_of node_cap)) fun radix_bits =>
                                      holBindE (holReturnOk (2 ^ radix_bits)) fun node_size =>
                                        holBindE (holWhenE (holDisj (holLt node_offset 0) (holLt (node_size - 1) node_offset))
                                            (holThrowError (.RangeError 0 (holOfNat (node_size - 1))))) (holKBind
                                          (holBindE (holWhenE (holDisj (holLt node_window 1) (holLt (holUnsigned Kernel_Config.retypeFanOutLimit) node_window))
                                              (holThrowError (.RangeError 1 Kernel_Config.retypeFanOutLimit))) (holKBind
                                            (holBindE (holWhenE (holDisj (holLt node_window 1) (holLt (node_size - node_offset) node_window))
                                                (holThrowError (.RangeError 1 (holOfNat (node_size - node_offset))))) (holKBind
                                              (holBindE (holReturnOk (Structures_A.obj_ref_of node_cap)) fun oref =>
                                                holBindE (holReturnOk ((holListUpt node_offset (node_offset + node_window)).map (Machine_A.nat_to_cref radix_bits))) fun offsets =>
                                                  holBindE (holReturnOk (offsets.map fun cref => (oref, cref))) fun slots =>
                                                    holBindE (holMapMEx ensure_empty_p slots) (holKBind
                                                      (holBindE (holLiftE (Exceptions_A.const_on_failure false
                                                          (holBindE (CSpace_A.ensure_no_children slot) (holKBind (holReturnOk true))))) fun reset =>
                                                        holBindE (holReturnOk (if reset then 0 else Structures_A.free_index_of cap)) fun free_index =>
                                                          holBindE (holReturnOk (Retype_A.get_free_ref (Structures_A.obj_ref_of cap) free_index)) fun free_ref =>
                                                            holBindE (holReturnOk (More_Word_Operations.alignUp free_ref object_size)) fun aligned_free_ref =>
                                                              holBindE (holReturnOk (HolSub.subVal (Structures_A.obj_size cap) (holOfNat free_index))) fun untyped_free_bytes =>
                                                                holBindE (holReturnOk (holWordShiftr untyped_free_bytes object_size)) fun max_count =>
                                                                  holBindE (holWhenE (holLt (holUnsigned max_count) node_window)
                                                                      (holThrowError (.NotEnoughMemory untyped_free_bytes))) (holKBind
                                                                    (holBindE (holReturnOk (holNot (Structures_A.is_frame_type new_type))) fun not_frame =>
                                                                      holBindE (match cap with
                                                                        | .UntypedCap dev p _n _f => holReturnOk (p, dev)
                                                                        | _ => holFail) fun (ptr, is_device) =>
                                                                        holBindE (holWhenE (holConj is_device (holConj not_frame (holNot (holEq new_type .Untyped))))
                                                                            (holThrowError (.InvalidArgument 1))) (holKBind
                                                                          (holReturnOk (.Retype slot reset ptr aligned_free_ref new_type user_obj_size slots is_device)))))))))))))))))))))))))))))

theorem patched_decodeUntypedInvocation_equiv (hc : ConfigRel)
    (label : Data) (args : List Data) (slot : CslotPtr)
    (dev : Bool) (uptr : ObjRef) (usz ufi : Nat)
    (excaps : List Structures_A.cap)
    (hbase : 6 ≤ args.length → (holNth args 0 : Data).toNat < 14 ∨ 18 < (holNth args 0 : Data).toNat) :
    MRelE SR (FunRel embSyscallError) (FunRel embUntypedInv)
      (decode_untyped_invocation_p label args slot (.UntypedCap dev uptr usz ufi) excaps)
      (Fl4Spec.decodeUntypedInvocation label args slot
        (embCap (.UntypedCap dev uptr usz ufi)) (excaps.map embCap)) := by
  unfold decode_untyped_invocation_p Fl4Spec.decodeUntypedInvocation
  refine mrele_kbindE (mrele_unlessE
    (by rw [genInvocationType_eq, holEq_eq_true]; exact embGenInvocationLabels_injective.eq_iff.symm)
    fun _ => mrele_throwError rfl) ?_
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hlen => ?_
  · rw [holLt_eq_true]; rfl
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · simp [holEq_eq_true, List.length_map]
  have h0lt : 0 < excaps.length := by simp only [List.length_map] at hne; omega
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (the_getElem_map embCap excaps 0 h0lt))
    fun rcH rcL hrc => ?_
  subst hrc
  refine mrele_bindE (dataToObjType_equiv _ (hbase (by omega))) fun ntH ntL hnt => ?_
  subst hnt
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun usH usL hus => ?_
  subst hus
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (patched_objBitsApi_equiv ntH usH).symm) fun osH osL hos => ?_
  subst hos
  refine mrele_kbindE (mrele_unlessE
    (by rw [wordBits_eq, untypedMaxBits_eq, holConj_eq_true, holLt_eq_true, holLe_eq_true]; rfl)
    fun _ => mrele_throwError (by rw [untypedMaxBits_eq]; rfl)) ?_
  have hct : holConj (holEq ntH .CapTableObject) (holEq usH 0) = true ↔
      embApiObjectType ntH = .capTableObject ∧ usH = 0 := by
    rw [holConj_eq_true, holEq_eq_true, holEq_eq_true]
    cases ntH <;> simp [embApiObjectType]
  refine mrele_kbindE (mrele_whenE hct fun _ => mrele_throwError rfl) ?_
  have hunt : holConj (holEq ntH .Untyped) (holLt usH Arch_Structs_A.untyped_min_bits) = true ↔
      embApiObjectType ntH = .untyped ∧ usH < Fl4Spec.untypedMinBits := by
    rw [untypedMinBits_eq, holConj_eq_true, holEq_eq_true, holLt_eq_true]
    cases ntH <;> simp [embApiObjectType]
    rfl
  refine mrele_kbindE (mrele_whenE hunt fun _ => mrele_throwError rfl) ?_
  have hsc : holConj (holEq ntH .SchedContextObject) (holLt usH Structures_A.min_sched_context_bits) = true ↔
      embApiObjectType ntH = .schedContextObject ∧ usH < Fl4Spec.minSchedContextBits := by
    rw [minSchedContextBits_eq, holConj_eq_true, holEq_eq_true, holLt_eq_true]
    cases ntH <;> simp [embApiObjectType]
    rfl
  refine mrele_kbindE (mrele_whenE hsc fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun niH niL hni => ?_
  subst hni
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun ndH ndL hnd => ?_
  subst hnd
  refine mrele_bindE (Ra := FunRel embCap) ?_ fun ncH ncL hnc => ?_
  · by_cases h0 : ndH = 0
    · have h0H : holEq ndH 0 = true := (holEq_eq_true ndH 0).mpr h0
      rw [ite_eq_left h0, ite_eq_left h0H]
      exact mrele_returnOk rfl
    · have h0H : holEq ndH 0 ≠ true := mt (holEq_eq_true ndH 0).mp h0
      rw [ite_eq_right h0, ite_eq_right h0H]
      refine mrele_bindE (patched_lookupTargetSlot_equiv rcH niH ndH) fun nsH nsL hns => ?_
      subst hns
      exact mrele_liftE (patched_getCap_equiv nsH)
  subst hnc
  by_cases hcnode : Structures_A.is_cnode_cap ncH = true
  · have hcnodeL : Fl4Spec.isCnodeCap (embCap ncH) = true := by rw [isCnodeCap_eq]; exact hcnode
    rw [ite_eq_left hcnode, ite_eq_left hcnodeL]
    refine mrele_kbindE (mrele_returnOk (Ra := Eq) rfl) ?_
    obtain ⟨cnPtr, cnBits, cnGuard, rfl⟩ : ∃ p b g, ncH = .CNodeCap p b g := by
      cases ncH <;> simp [Structures_A.is_cnode_cap] at hcnode
      exact ⟨_, _, _, rfl⟩
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun noH noL hno => ?_
    subst hno
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun nwH nwL hnw => ?_
    subst hnw
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (bitsOf_cnode_eq cnPtr cnBits cnGuard).symm) fun rbH rbL hrb => ?_
    subst hrb
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun nszH nszL hnsz => ?_
    subst hnsz
    refine mrele_kbindE (mrele_whenE (by simp [holDisj_eq_true, holLt_eq_true, HolOrd.ltVal]) fun _ =>
      mrele_throwError rfl) ?_
    refine mrele_kbindE (mrele_whenE (by
        unfold Fl4Spec.retypeFanOutLimit
        rw [hc.retypeFanOutLimit_eq, holDisj_eq_true, holLt_eq_true, holLt_eq_true]; rfl)
      fun _ => mrele_throwError (by unfold Fl4Spec.retypeFanOutLimit; rw [hc.retypeFanOutLimit_eq]; rfl)) ?_
    refine mrele_kbindE (mrele_whenE (by simp [holDisj_eq_true, holLt_eq_true, HolOrd.ltVal]) fun _ =>
      mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (objRefOf_eq _).symm) fun orefH orefL horef => ?_
    subst horef
    have hoff : (holListUpt noH (noH + nwH)).map (Machine_A.nat_to_cref rbH) =
        (List.range' noH (noH + nwH - noH)).map (Fl4Spec.natToCref rbH) := by
      unfold holListUpt
      congr 1
    refine mrele_bindE (mrele_returnOk (Ra := Eq) hoff) fun offsH offsL hoffs => ?_
    subst hoffs
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun slsH slsL hsls => ?_
    subst hsls
    refine mrele_kbindE (mrele_mapMEx (fun sH sL hs => by subst hs; exact patched_ensureEmpty_equiv sH)
      (listRel_eq slsH)) ?_
    refine mrele_bindE (mrele_liftE (constOnFailure_equiv (Ra := Eq) rfl
      (mrele_kbindE (ensureNoChildren_equiv slot) (mrele_returnOk rfl)))) fun rstH rstL hrst => ?_
    subst hrst
    have hfi : (if rstH = true then 0 else Structures_A.free_index_of (.UntypedCap dev uptr usz ufi)) =
        (if rstH = true then 0 else Fl4Spec.freeIndexOf (embCap (.UntypedCap dev uptr usz ufi))) := by
      rw [freeIndexOf_eq']
    refine mrele_bindE (mrele_returnOk (Ra := Eq) hfi) fun fiH fiL hfi' => ?_
    subst hfi'
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [objRefOf_eq, getFreeRef_eq])) fun frH frL hfr => ?_
    subst hfr
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (alignUp_eq frH osH).symm) fun afrH afrL hafr => ?_
    subst hafr
    have hosz : Fl4Spec.objSize (embCap (.UntypedCap dev uptr usz ufi)) =
        Structures_A.obj_size (.UntypedCap dev uptr usz ufi) :=
      objSize_eq_nonNtfn (.UntypedCap dev uptr usz ufi) (by intro r b rs h; cases h)
        ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro i h; cases h)⟩
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [hosz]; rfl)) fun ufbH ufbL hufb => ?_
    subst hufb
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun mcH mcL hmc => ?_
    subst hmc
    refine mrele_kbindE (mrele_whenE (by rw [holLt_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
    have hnfIff : (holNot (Structures_A.is_frame_type ntH) = true) ↔
        ¬(Fl4Spec.isFrameType (embApiObjectType ntH) = true) := by
      rw [holNot_eq_true, isFrameType_eq]
    refine mrele_bindE (Ra := fun b p => (b = true) ↔ p) (mrele_returnOk hnfIff) fun nfH nfL hnf => ?_
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (aH := (uptr, dev)) (aL := (uptr, dev)) rfl) ?_
    rintro ⟨pH, dH⟩ ⟨pL, dL⟩ hpd
    cases hpd
    have hdev : holConj dH (holConj nfH (holNot (holEq ntH .Untyped))) = true ↔
        dH = true ∧ nfL ∧ embApiObjectType ntH ≠ .untyped := by
      simp only [holConj_eq_true, holNot_eq_true, ne_eq, holEq_eq_true, hnf]
      cases ntH <;> simp [embApiObjectType]
    refine mrele_kbindE (mrele_whenE hdev fun _ => mrele_throwError rfl) ?_
    exact mrele_returnOk rfl
  · have hcnodeL : ¬(Fl4Spec.isCnodeCap (embCap ncH) = true) := by rw [isCnodeCap_eq]; exact hcnode
    rw [ite_eq_right hcnode, ite_eq_right hcnodeL]
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl

/-- l4v: ArchDecode_A.arch_decode_irq_control_invocation, with the FL4 label ABI
and the related CSpace operations. -/
def arch_decode_irq_control_invocation_p (label : Data) (args : List Data) (slot : CslotPtr)
    (caps : List Structures_A.cap) :
    HolNonDet (Structures_A.state ZH)
      (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_irq_control_invocation) :=
  let available := holConj (holLe 7 args.length) (holLe 1 caps.length)
  let preIrq := holNth args 6
  let irq := holUcast (w := 8) preIrq + Platform.minUserIRQ
  let maximum := holUcast (w := 64) (Platform.maxUserIRQ - Platform.minUserIRQ)
  let cnode := holNth caps 0
  let index := Machine_A.data_to_cptr (holNth args 0)
  let depth := holUnsigned (holNth args 1)
  let checkBound := fun (value limit : Data) =>
    holWhenE (holLt limit value) (holThrowError (.RangeError 0 limit))
  let findSlot := fun next =>
    holBindE (checkBound preIrq maximum) (holKBind
      (holBindE (holLiftE (KHeap_A.is_irq_active irq)) fun active =>
        holBindE (holWhenE active (holThrowError .RevokeFirst)) (holKBind
          (holBindE (lookup_target_slot_p cnode index depth) fun dst =>
            holBindE (ensure_empty_p dst) (holKBind (next dst))))))
  holIf (holEq (Patched.invocation_type label) (.ArchInvocationLabel .X64IRQIssueIRQHandlerIOAPIC))
    (holIf available
      (findSlot fun dst =>
        let ioapic := holNth args 2
        let pin := holNth args 3
        let level := holNth args 4
        let polarity := holNth args 5
        let vector := holUcast (w := 64) irq + MachineOps.irqIntOffset
        holBindE (holLiftE (holGets fun s => s.arch_state.x64_num_ioapics)) fun n =>
          holBindE (holLiftE (holGets fun s => s.arch_state.x64_ioapic_nirqs)) fun nirqs =>
            holBindE (holWhenE (holEq n 0) (holThrowError .IllegalOperation)) (holKBind
              (holBindE (checkBound ioapic (n - 1)) (holKBind
                (holBindE (checkBound pin (holUcast (w := 64) (nirqs ioapic - 1))) (holKBind
                  (holBindE (checkBound level 1) (holKBind
                    (holBindE (checkBound polarity 1) (holKBind
                      (holReturnOk (.IssueIRQHandlerIOAPIC irq dst slot ioapic pin level polarity vector))))))))))))
      (holThrowError .TruncatedMessage))
    (holIf (holEq (Patched.invocation_type label) (.ArchInvocationLabel .X64IRQIssueIRQHandlerMSI))
      (holIf available
        (findSlot fun dst =>
          let bus := holNth args 2
          let dev := holNth args 3
          let fn := holNth args 4
          let handle := holNth args 5
          holBindE (checkBound bus MachineOps.maxPCIBus) (holKBind
            (holBindE (checkBound dev MachineOps.maxPCIDev) (holKBind
              (holBindE (checkBound fn MachineOps.maxPCIFunc) (holKBind
                (holReturnOk (.IssueIRQHandlerMSI irq dst slot bus dev fn handle))))))))
        (holThrowError .TruncatedMessage))
      (holThrowError .IllegalOperation))

private theorem irqArgsAvailable (n : Nat) (args : List Data) (caps : List Structures_A.cap) :
    holConj (holLe n args.length) (holLe 1 caps.length) = true ↔
      n ≤ args.length ∧ 1 ≤ (caps.map embCap).length := by
  rw [holConj_eq_true, holLe_eq_true, holLe_eq_true, List.length_map]
  rfl

theorem archInvocationLabel_iff (label : Data)
    (l : InvocationLabels_H.invocation_label) :
    holEq (Patched.invocation_type label) l = true ↔
      Fl4Spec.invocationType label = embInvocationLabel l := by
  rw [← Patched.invocationType_equiv, holEq_eq_true, embInvocationLabel_eq_iff]

private theorem irqGuard (limit v : Data) : holLt limit v = true ↔ limit < v := by
  rw [holLt_eq_true]
  rfl

theorem patched_archDecodeIrqControlInvocation_equiv (label : Data) (args : List Data)
    (slot : CslotPtr) (caps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchIrqControlInv)
      (arch_decode_irq_control_invocation_p label args slot caps)
      (Fl4Spec.archDecodeIrqControlInvocation label args slot (caps.map embCap)) := by
  unfold arch_decode_irq_control_invocation_p Fl4Spec.archDecodeIrqControlInvocation
  refine mrele_if (archInvocationLabel_iff label (.ArchInvocationLabel .X64IRQIssueIRQHandlerIOAPIC)) ?_ ?_
  · intro _
    refine mrele_if (irqArgsAvailable 7 args caps) ?_ (fun _ => mrele_throwError rfl)
    intro hlen
    have hcap := hlen.2
    rw [List.length_map] at hcap
    rw [the_getElem_map embCap caps 0 (by omega)]
    refine mrele_kbindE (mrele_whenE (irqGuard _ _) (fun _ => mrele_throwError rfl)) ?_
    refine mrele_bindE (mrele_liftE (isIrqActive_equiv _)) fun aH aL ha => ?_
    subst ha
    refine mrele_kbindE (mrele_whenE Iff.rfl (fun _ => mrele_throwError rfl)) ?_
    refine mrele_bindE (patched_lookupTargetSlot_equiv _ _ _) fun dH dL hd => ?_
    subst hd
    refine mrele_kbindE (patched_ensureEmpty_equiv dH) ?_
    refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) (fun _ _ hs => by rw [hs.archState_eq]; rfl)))
      fun nH nL hn => ?_
    subst hn
    refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) (fun _ _ hs => by rw [hs.archState_eq]; rfl)))
      fun pH pL hp => ?_
    subst hp
    refine mrele_kbindE (mrele_whenE (holEq_eq_true nH 0) (fun _ => mrele_throwError rfl)) ?_
    refine mrele_kbindE (mrele_whenE (irqGuard _ _) (fun _ => mrele_throwError rfl)) ?_
    refine mrele_kbindE (mrele_whenE (irqGuard _ _) (fun _ => mrele_throwError rfl)) ?_
    refine mrele_kbindE (mrele_whenE (irqGuard _ _) (fun _ => mrele_throwError rfl)) ?_
    refine mrele_kbindE (mrele_whenE (irqGuard _ _) (fun _ => mrele_throwError rfl)) ?_
    exact mrele_returnOk rfl
  · intro _
    refine mrele_if (archInvocationLabel_iff label (.ArchInvocationLabel .X64IRQIssueIRQHandlerMSI))
      ?_ (fun _ => mrele_throwError rfl)
    intro _
    refine mrele_if (irqArgsAvailable 7 args caps) ?_ (fun _ => mrele_throwError rfl)
    intro hlen
    have hcap := hlen.2
    rw [List.length_map] at hcap
    rw [the_getElem_map embCap caps 0 (by omega)]
    refine mrele_kbindE (mrele_whenE (irqGuard _ _) (fun _ => mrele_throwError rfl)) ?_
    refine mrele_bindE (mrele_liftE (isIrqActive_equiv _)) fun aH aL ha => ?_
    subst ha
    refine mrele_kbindE (mrele_whenE Iff.rfl (fun _ => mrele_throwError rfl)) ?_
    refine mrele_bindE (patched_lookupTargetSlot_equiv _ _ _) fun dH dL hd => ?_
    subst hd
    refine mrele_kbindE (patched_ensureEmpty_equiv dH) ?_
    refine mrele_kbindE (mrele_whenE (irqGuard _ _) (fun _ => mrele_throwError rfl)) ?_
    refine mrele_kbindE (mrele_whenE (irqGuard _ _) (fun _ => mrele_throwError rfl)) ?_
    refine mrele_kbindE (mrele_whenE (irqGuard _ _) (fun _ => mrele_throwError rfl)) ?_
    exact mrele_returnOk rfl

/-- l4v: Decode_A.decode_irq_control_invocation, with the FL4 labels and
the X64-specific patched decoder. The generic issue call fails at arch_check_irq on X64. -/
def decode_irq_control_invocation_p (label : Data) (args : List Data) (slot : CslotPtr)
    (caps : List Structures_A.cap) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.irq_control_invocation) :=
  holIf (holEq (gen_invocation_type label) .IRQIssueIRQHandler)
    (holIf (holConj (holLe 3 args.length) (holLe 1 caps.length))
      (holBindE (ArchDecode_A.arch_check_irq (holNth args 0)) (holKBind
        (let irq := holUcast (w := 8) (holNth args 0)
         holBindE (holLiftE (KHeap_A.is_irq_active irq)) fun active =>
           holBindE (holWhenE active (holThrowError .RevokeFirst)) (holKBind
             (holBindE (lookup_target_slot_p (holNth caps 0) (Machine_A.data_to_cptr (holNth args 1))
                 (holUnsigned (holNth args 2))) fun dst =>
               holBindE (ensure_empty_p dst) (holKBind (holReturnOk (.IRQControl irq dst slot))))))))
      (holThrowError .TruncatedMessage))
    (holLiftME Invocations_A.irq_control_invocation.ArchIRQControl
      (arch_decode_irq_control_invocation_p label args slot caps))

private theorem irqGenLabel_true (label : Data) (l : InvocationLabels_H.gen_invocation_labels) :
    holEq (gen_invocation_type label) l = true ↔
      Fl4Spec.genInvocationType label = embGenInvocationLabels l := by
  rw [genInvocationType_eq, holEq_eq_true]
  exact embGenInvocationLabels_injective.eq_iff.symm

theorem patched_decodeIrqControlInvocation_equiv (label : Data) (args : List Data) (slot : CslotPtr)
    (caps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embIrqControlInv)
      (decode_irq_control_invocation_p label args slot caps)
      (Fl4Spec.decodeIrqControlInvocation label args slot (caps.map embCap)) := by
  unfold decode_irq_control_invocation_p Fl4Spec.decodeIrqControlInvocation
  refine mrele_if (irqGenLabel_true label .IRQIssueIRQHandler) ?_ ?_
  · intro _
    refine mrele_if (irqArgsAvailable 3 args caps) ?_ (fun _ => mrele_throwError rfl)
    intro _
    unfold ArchDecode_A.arch_check_irq Fl4Spec.archCheckIrq
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl
  · intro _
    refine mrele_liftME (Ra := FunRel embArchIrqControlInv) ?_
      (patched_archDecodeIrqControlInvocation_equiv label args slot caps)
    intro aH aL ha
    subst ha
    rfl

/-- l4v: Decode_A.decode_irq_handler_invocation, with the FL4 label ABI. -/
def decode_irq_handler_invocation_p (label : Data) (irq : Irq)
    (caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.irq_handler_invocation) :=
  holIf (holEq (gen_invocation_type label) .IRQAckIRQ) (holReturnOk (.ACKIrq irq))
    (holIf (holEq (gen_invocation_type label) .IRQSetIRQHandler)
      (holIf (holNot (holEq caps []))
        (let (cap, slot) := holHd caps
         holIf (holConj (Structures_A.is_ntfn_cap cap) (holMember CapRights_A.AllowSend (Structures_A.cap_rights cap)))
           (holReturnOk (.SetIRQHandler irq cap slot)) (holThrowError (.InvalidCapability 0)))
        (holThrowError .TruncatedMessage))
      (holIf (holEq (gen_invocation_type label) .IRQClearIRQHandler)
        (holReturnOk (.ClearIRQHandler irq)) (holThrowError .IllegalOperation)))

theorem patched_decodeIrqHandlerInvocation_equiv (label : Data) (irq : Irq)
    (caps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embIrqHandlerInv)
      (decode_irq_handler_invocation_p label irq caps)
      (Fl4Spec.decodeIrqHandlerInvocation label irq (caps.map fun (cap, slot) => (embCap cap, slot))) := by
  unfold decode_irq_handler_invocation_p Fl4Spec.decodeIrqHandlerInvocation
  refine mrele_if (irqGenLabel_true label .IRQAckIRQ) (fun _ => mrele_returnOk rfl) ?_
  intro _
  refine mrele_if (irqGenLabel_true label .IRQSetIRQHandler) ?_ ?_
  · intro _
    cases caps with
    | nil =>
      simp only [holNot, holEq, decide_true, Bool.not_true, holIf, Bool.false_eq_true, ite_false,
        List.map_nil, ne_eq, not_true_eq_false]
      exact mrele_throwError rfl
    | cons head tail =>
      obtain ⟨cap, slot⟩ := head
      have hne : holNot (holEq ((cap, slot) :: tail) []) = true := by
        rw [holNot_eq_true]
        exact fun h => List.cons_ne_nil _ _ ((holEq_eq_true _ _).mp h)
      simp only [holIf_eq, hne, ite_true, List.map_cons]
      change MRelE SR (FunRel embSyscallError) (FunRel embIrqHandlerInv)
        (holIf (holConj (Structures_A.is_ntfn_cap cap) (holMember CapRights_A.AllowSend (Structures_A.cap_rights cap)))
          (holReturnOk (.SetIRQHandler irq cap slot)) (holThrowError (.InvalidCapability 0)))
        (if Fl4Spec.isNtfnCap (embCap cap) ∧ AllowSend ∈ Fl4Spec.capRights (embCap cap)
          then NonDetE.returnOk (.setIRQHandler irq (embCap cap) slot) else NonDetE.throwError (.invalidCapability 0))
      refine mrele_if ?_ (fun _ => mrele_returnOk rfl) (fun _ => mrele_throwError rfl)
      rw [holConj_eq_true, ← isNtfnCap_eq, holMember_eq_true]
      refine and_congr_right fun h => ?_
      cases cap <;> simp [Fl4Spec.isNtfnCap, embCap] at h
      exact (embRightsSet_mem CapRights_A.AllowSend _).symm
  · intro _
    exact mrele_if (irqGenLabel_true label .IRQClearIRQHandler)
      (fun _ => mrele_returnOk rfl) (fun _ => mrele_throwError rfl)


/-! ### TCB registers and priorities -/

theorem decodeReadRegisters_equiv (data : List Data) (ptr : ObjRef) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_read_registers data (.ThreadCap ptr))
      (Fl4Spec.decodeReadRegisters data (embCap (.ThreadCap ptr))) := by
  unfold Decode_A.decode_read_registers Fl4Spec.decodeReadRegisters
  cases data with
  | nil => exact mrele_throwError rfl
  | cons flags tl =>
    cases tl with
    | nil => exact mrele_throwError rfl
    | cons n rest =>
      simp only [holCaseList, Structures_A.case_cap, embCap]
      have hlen : (Fl4Spec.frameRegisters.length + Fl4Spec.gpRegisters.length) =
          HolAdd.addVal (holSize MachineTypes.frameRegisters) (holSize MachineTypes.gpRegisters) := by
        have hstart : holFromEnum MachineTypes.register.RAX = 0 := by
          simp [holFromEnum, HolEnum.enumList, MachineTypes.enum_register, holTheIndex]
        have hend : holFromEnum MachineTypes.register.R15 = 14 := by
          simp [holFromEnum, HolEnum.enumList, MachineTypes.enum_register, holTheIndex]
        rw [MachineTypes.frameRegisters, holUptoEnum, hstart, hend]
        rfl
      refine mrele_kbindE (by rw [hlen]; exact rangeCheck_equiv n 1 _) ?_
      refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pH pL hp => ?_
      subst hp
      refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun _ _ hs => hs.curThread_eq.symm)) fun selfH selfL hself => ?_
      subst hself
      refine mrele_kbindE (mrele_whenE (by rw [holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
      exact mrele_returnOk rfl

theorem decodeCopyRegisters_equiv (data : List Data) (ptr : ObjRef)
    (extraCaps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_copy_registers data (.ThreadCap ptr) extraCaps)
      (Fl4Spec.decodeCopyRegisters data (embCap (.ThreadCap ptr)) (extraCaps.map embCap)) := by
  unfold Decode_A.decode_copy_registers Fl4Spec.decodeCopyRegisters
  cases data with
  | nil => exact mrele_throwError rfl
  | cons flags rest =>
    simp only [holCaseList, embCap]
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun s0H s0L hs0 => ?_
    subst hs0
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun s1H s1L hs1 => ?_
    subst hs1
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun s2H s2L hs2 => ?_
    subst hs2
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun s3H s3L hs3 => ?_
    subst hs3
    have hnil : holEq extraCaps [] = true ↔ extraCaps.map embCap = [] := by
      cases extraCaps <;> simp [holEq]
    refine mrele_kbindE (mrele_whenE hnil fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (by
      cases extraCaps with
      | nil => exact mrele_throwError rfl
      | cons c cs =>
        cases c with
        | ThreadCap p => exact mrele_returnOk (Ra := Eq) rfl
        | _ => exact mrele_throwError rfl) fun stH stL hst => ?_
    subst hst
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pH pL hp => ?_
    subst hp
    exact mrele_returnOk rfl

theorem decodeWriteRegisters_equiv (data : List Data) (ptr : ObjRef) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_write_registers data (.ThreadCap ptr))
      (Fl4Spec.decodeWriteRegisters data (embCap (.ThreadCap ptr))) := by
  unfold Decode_A.decode_write_registers Fl4Spec.decodeWriteRegisters
  cases data with
  | nil => exact mrele_throwError rfl
  | cons flags tl =>
    cases tl with
    | nil => exact mrele_throwError rfl
    | cons n values =>
      simp only [holCaseList, Structures_A.case_cap, embCap]
      refine mrele_kbindE (mrele_whenE (by rw [holLt_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
      refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pH pL hp => ?_
      subst hp
      refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun _ _ hs => hs.curThread_eq.symm)) fun selfH selfL hself => ?_
      subst hself
      refine mrele_kbindE (mrele_whenE (by rw [holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
      exact mrele_returnOk rfl

theorem checkPrio_equiv (newPrio : Data) (authTcb : ObjRef) :
    MRelE SR (FunRel embSyscallError) Eq
      (Decode_A.check_prio newPrio authTcb)
      (Fl4Spec.checkPrio newPrio authTcb) := by
  unfold Decode_A.check_prio Fl4Spec.checkPrio
  refine mrele_bindE (mrele_liftE (threadGet_equiv (Ra := Eq) (fun _ => rfl) authTcb)) fun mH mL hm => ?_
  subst hm
  exact mrele_whenE (by rw [holLt_eq_true]; rfl) fun _ => mrele_throwError rfl

theorem decodeSetPriority_equiv (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_set_priority args cap slot extraCaps)
      (Fl4Spec.decodeSetPriority args (embCap cap) slot
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  unfold Decode_A.decode_set_priority Fl4Spec.decodeSetPriority
  dsimp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · simp [holDisj_eq_true, holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
  have hec0 : (the ((extraCaps.map fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2))[0]?)).1 =
      embCap (holNth extraCaps 0).1 := by
    rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 0 (by simp only [List.length_map] at hne; omega)]
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun prH prL hpr => ?_
  subst hpr
  rw [hec0]
  cases (holNth extraCaps 0).1 with
  | ThreadCap tcbPtr =>
    simp only [Structures_A.case_cap]
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun authH authL hauth => ?_
    subst hauth
    refine mrele_kbindE (checkPrio_equiv _ authH) ?_
    exact mrele_returnOk (by rw [objRefOf_eq]; rfl)
  | _ =>
    simp only [Structures_A.case_cap]
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl

theorem decodeSetMcpriority_equiv (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_set_mcpriority args cap slot extraCaps)
      (Fl4Spec.decodeSetMcpriority args (embCap cap) slot
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  unfold Decode_A.decode_set_mcpriority Fl4Spec.decodeSetMcpriority
  dsimp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · simp [holDisj_eq_true, holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
  have hec0 : (the ((extraCaps.map fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2))[0]?)).1 =
      embCap (holNth extraCaps 0).1 := by
    rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 0 (by simp only [List.length_map] at hne; omega)]
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun mH mL hm => ?_
  subst hm
  rw [hec0]
  cases (holNth extraCaps 0).1 with
  | ThreadCap tcbPtr =>
    simp only [Structures_A.case_cap]
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun authH authL hauth => ?_
    subst hauth
    refine mrele_kbindE (checkPrio_equiv _ authH) ?_
    exact mrele_returnOk (by rw [objRefOf_eq]; rfl)
  | _ =>
    simp only [Structures_A.case_cap]
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl

theorem hasHandlerRights_iff (cap : Structures_A.cap)
    (hep : Structures_A.is_ep_cap cap = true) :
    Fl4Spec.hasHandlerRights (embCap cap) ↔ Decode_A.has_handler_rights cap = true := by
  cases cap with
  | EndpointCap ptr badge R =>
    unfold Fl4Spec.hasHandlerRights Decode_A.has_handler_rights
    simp only [embCap, Fl4Spec.capRights, Structures_A.cap_rights,
      holConj_eq_true, holMember_eq_true, holNot_eq_true, ne_eq, holEq_eq_true]
    have hsend : Fl4Spec.AllowSend ∈ embRightsSet R ↔ CapRights_A.AllowSend ∈ R := by
      change embRights CapRights_A.AllowSend ∈ embRightsSet R ↔ _
      exact embRightsSet_mem CapRights_A.AllowSend R
    have hinter : ({Rights.allowGrant, Rights.allowGrantReply} ∩ embRightsSet R ≠ ∅) ↔
        (HolCompleteLattice.holInf
          (holInsert CapRights_A.rights.AllowGrant
            (holInsert CapRights_A.rights.AllowGrantReply HolCompleteLattice.holBot)) R ≠
          HolCompleteLattice.holBot) := by
      have hiff : ({Rights.allowGrant, Rights.allowGrantReply} ∩ embRightsSet R = ∅) ↔
          (HolCompleteLattice.holInf
            (holInsert CapRights_A.rights.AllowGrant
              (holInsert CapRights_A.rights.AllowGrantReply HolCompleteLattice.holBot)) R =
            HolCompleteLattice.holBot) := by
        constructor
        · intro hempty
          ext rH
          have hmem : embRights rH ∉ ({Rights.allowGrant, Rights.allowGrantReply} ∩ embRightsSet R) := by
            rw [hempty]; exact Set.notMem_empty _
          simp only [HolCompleteLattice.holInf, HolCompleteLattice.holBot, holInsert,
            Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          intro ⟨h1, h2⟩
          apply hmem
          refine ⟨?_, (embRightsSet_mem rH R).mpr h2⟩
          cases rH <;> simp [embRights, Set.insert] at h1 ⊢
        · intro hempty
          ext r
          obtain ⟨rH, rfl⟩ : ∃ rH, r = embRights rH := ⟨unembRights r, (embRights_unemb r).symm⟩
          have hmem : rH ∉ HolCompleteLattice.holInf
              (holInsert CapRights_A.rights.AllowGrant
                (holInsert CapRights_A.rights.AllowGrantReply HolCompleteLattice.holBot)) R := by
            rw [hempty]; exact Set.notMem_empty _
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          intro ⟨h1, h2⟩
          apply hmem
          refine ⟨?_, (embRightsSet_mem rH R).mp h2⟩
          cases rH <;> simp [embRights, holInsert, HolCompleteLattice.holBot, Set.insert] at h1 ⊢
      exact not_congr hiff
    simp only [ne_eq] at hinter
    rw [hsend, hinter]
  | _ => simp [Structures_A.is_ep_cap] at hep

theorem validFaultHandler_iff (cap : Structures_A.cap) :
    Fl4Spec.validFaultHandler (embCap cap) ↔ Decode_A.valid_fault_handler cap = true := by
  unfold Fl4Spec.validFaultHandler Decode_A.valid_fault_handler
  simp only [HolCompleteLattice.holSup, HolCompleteLattice.holInf, Bool.or_eq_true, Bool.and_eq_true,
    holEq_eq_true]
  rw [isEpCap_eq]
  have hnull : Cap.nullCap = embCap cap ↔ Structures_A.cap.NullCap = cap := by
    cases cap <;> simp [embCap]
  rw [hnull]
  by_cases hep : Structures_A.is_ep_cap cap = true
  · rw [hasHandlerRights_iff cap hep]
  · simp [hep]

private def IsThreadControlCaps : Invocations_A.tcb_invocation → Prop
  | .ThreadControlCaps _ _ _ _ _ _ _ => True
  | _ => False

private theorem decodeSetIpcBuffer_equiv_strong (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (excs : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (fun iH iL => iL = embTcbInv iH ∧ IsThreadControlCaps iH)
      (Decode_A.decode_set_ipc_buffer args cap slot excs)
      (Fl4Spec.decodeSetIpcBuffer args (embCap cap) slot
        (excs.map fun p => (embCap p.1, p.2))) := by
  unfold Decode_A.decode_set_ipc_buffer Fl4Spec.decodeSetIpcBuffer
  dsimp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun _ => ?_
  · simp [holEq_eq_true, holSize_list, HolZero.zeroVal]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · simp [holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
  have hec0 : the ((excs.map fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2))[0]?) =
      (embCap (holNth excs 0).1, (holNth excs 0).2) :=
    the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) excs 0
      (by simp only [List.length_map] at hne; omega)
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun bufH bufL hbuf => ?_
  subst hbuf
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq) (by rw [hec0]; exact ⟨rfl, rfl⟩)) ?_
  rintro ⟨bcH, bsH⟩ ⟨bcL, bsL⟩ ⟨hbc, hbs⟩
  subst hbc; subst hbs
  simp only [holCaseProd_eq]
  refine mrele_bindE (Ra := OptRel (ProdRel (FunRel embCap) Eq)) ?_ fun nbH nbL hnb => ?_
  · refine mrele_if (by rw [holEq_eq_true]; rfl) (fun _ => mrele_returnOk trivial) fun _ => ?_
    refine mrele_bindE (deriveCap_equiv bsH bcH) fun bcapH bcapL hbcap => ?_
    subst hbcap
    refine mrele_kbindE (checkValidIpcBuffer_equiv bufH bcapH) ?_
    exact mrele_returnOk ⟨rfl, rfl⟩
  · refine mrele_returnOk ⟨?_, trivial⟩
    rw [objRefOf_eq]
    simp only [embTcbInv]
    congr 1; congr 1; congr 1
    cases nbH <;> cases nbL <;> simp [OptRel, ProdRel, FunRel] at hnb ⊢
    exact Prod.ext hnb.1 hnb.2.symm

theorem decodeSetIpcBuffer_equiv (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (excs : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_set_ipc_buffer args cap slot excs)
      (Fl4Spec.decodeSetIpcBuffer args (embCap cap) slot
        (excs.map fun p => (embCap p.1, p.2))) :=
  mrel_conseq_res (decodeSetIpcBuffer_equiv_strong args cap slot excs) fun xH xL hx => by
    cases xH <;> cases xL <;> simp [SumExceptRel] at hx ⊢
    · exact hx
    · exact hx.1

theorem checkHandlerEp_equiv (pos : Nat) (hCap : Structures_A.cap) (hSlot : CslotPtr) :
    MRelE SR (FunRel embSyscallError) (ProdRel (FunRel embCap) Eq)
      (Decode_A.check_handler_ep pos (hCap, hSlot))
      (Fl4Spec.checkHandlerEp pos (embCap hCap, hSlot)) := by
  unfold Decode_A.check_handler_ep Fl4Spec.checkHandlerEp
  refine mrele_kbindE (mrele_unlessE (validFaultHandler_iff hCap).symm fun _ =>
    mrele_throwError rfl) ?_
  exact mrele_returnOk ⟨rfl, rfl⟩

private theorem getTcbCtablePtr_eq (p : ObjRef) :
    Fl4Spec.getTcbCtablePtr p = Tcb_A.get_tcb_ctable_ptr p := rfl

private theorem getTcbVtablePtr_eq (p : ObjRef) :
    Fl4Spec.getTcbVtablePtr p = Tcb_A.get_tcb_vtable_ptr p := rfl

private theorem isValidVtableRoot_iff (cap : Structures_A.cap) :
    ArchVSpace_A.is_valid_vtable_root cap = true ↔ Fl4Spec.isValidVtableRoot (embCap cap) := by
  unfold ArchVSpace_A.is_valid_vtable_root Fl4Spec.isValidVtableRoot
  simp only [holEx_eq_true, holEq_eq_true]
  constructor
  · rintro ⟨r, a, rfl⟩
    exact ⟨r, a, rfl⟩
  · rintro ⟨r, a, h⟩
    exact ⟨r, a, embCap_injective h⟩

private theorem AllowRecv_eq : Fl4Spec.AllowRecv = embRights CapRights_A.AllowRecv := rfl

theorem wordToTcbFlags_eq (w : Word) :
    Fl4Spec.wordToTcbFlags w = embTcbFlags (Structures_A.word_to_tcb_flags w) := by
  ext f
  cases f
  change Fl4Spec.TcbFlag.fpuDisabled ∈ Fl4Spec.wordToTcbFlags w ↔
    embTcbFlag .FpuDisabled ∈ embTcbFlags (Structures_A.word_to_tcb_flags w)
  rw [embTcbFlags_mem]
  simp only [Fl4Spec.wordToTcbFlags, Structures_A.word_to_tcb_flags, holCollect_eq,
    Set.mem_ofPred_eq, holNot_eq_true, ne_eq, holEq_eq_true, holWordAnd]
  rw [BitVec.and_assoc]
  rfl

def decode_cv_space_p (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (excaps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.tcb_invocation) :=
  holBindE (holWhenE (holDisj (holLt args.length 2) (holLt excaps.length 2)) (holThrowError .TruncatedMessage)) (holKBind
    (holBindE (holReturnOk (holNth args 0)) fun croot_data =>
      holBindE (holReturnOk (holNth args 1)) fun vroot_data =>
        holBindE (holReturnOk (holNth excaps 0)) fun croot_arg =>
          holBindE (holReturnOk (holNth excaps 1)) fun vroot_arg =>
            holBindE (holLiftE (holLiftM holNot (slot_cap_long_running_delete_p (Tcb_A.get_tcb_ctable_ptr (Structures_A.obj_ref_of cap))))) fun can_chg_cr =>
              holBindE (holLiftE (holLiftM holNot (slot_cap_long_running_delete_p (Tcb_A.get_tcb_vtable_ptr (Structures_A.obj_ref_of cap))))) fun can_chg_vr =>
                holBindE (holUnlessE (holConj can_chg_cr can_chg_vr) (holThrowError .IllegalOperation)) (holKBind
                  (holBindE (holReturnOk croot_arg.1) fun croot_cap =>
                    holBindE (holReturnOk croot_arg.2) fun croot_slot =>
                      holBindE (CSpace_A.derive_cap croot_slot
                          ((if holEq croot_data 0 = true then id else CSpace_A.update_cap_data false croot_data) croot_cap)) fun croot_cap' =>
                        holBindE (holUnlessE (Structures_A.is_cnode_cap croot_cap') (holThrowError .IllegalOperation)) (holKBind
                          (holBindE (holReturnOk (croot_cap', croot_slot)) fun croot =>
                            holBindE (holReturnOk vroot_arg.1) fun vroot_cap =>
                              holBindE (holReturnOk vroot_arg.2) fun vroot_slot =>
                                holBindE (CSpace_A.derive_cap vroot_slot
                                    ((if holEq vroot_data 0 = true then id else CSpace_A.update_cap_data false vroot_data) vroot_cap)) fun vroot_cap' =>
                                  holBindE (holUnlessE (ArchVSpace_A.is_valid_vtable_root vroot_cap') (holThrowError .IllegalOperation)) (holKBind
                                    (holBindE (holReturnOk (vroot_cap', vroot_slot)) fun vroot =>
                                      holReturnOk (.ThreadControlCaps (Structures_A.obj_ref_of cap) slot none none (some croot) (some vroot) none)))))))))

private theorem patched_decodeCvSpace_equiv_strong (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (excaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (fun iH iL => iL = embTcbInv iH ∧ IsThreadControlCaps iH)
      (decode_cv_space_p args cap slot excaps)
      (Fl4Spec.decodeCvSpace args (embCap cap) slot
        (excaps.map fun p => (embCap p.1, p.2))) := by
  unfold decode_cv_space_p Fl4Spec.decodeCvSpace
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hge => ?_
  · simp [holDisj_eq_true, holLt_eq_true, HolOrd.ltVal, List.length_map]
  have hgeE : 2 ≤ excaps.length := by simp only [List.length_map] at hge; omega
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun cdH cdL hcd => ?_
  subst hcd
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun vdH vdL hvd => ?_
  subst hvd
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) excaps 0 (by omega)]; exact ⟨rfl, rfl⟩)) fun crH crL hcr => ?_
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) excaps 1 (by omega)]; exact ⟨rfl, rfl⟩)) fun vrH vrL hvr => ?_
  have hnotL : ∀ mH mL, MRel SR Eq mH mL →
      MRel SR Eq (holLiftM holNot mH) (NonDet.liftM not mL) := by
    intro mH mL hm
    unfold holLiftM NonDet.liftM
    exact mrel_bind hm fun bH bL hb => by subst hb; exact mrel_return (by cases bH <;> rfl)
  refine mrele_bindE (mrele_liftE (hnotL _ _ (by
    rw [objRefOf_eq, getTcbCtablePtr_eq]
    exact patched_slotCapLongRunningDelete_equiv _))) fun ccrH ccrL hccr => ?_
  subst hccr
  refine mrele_bindE (mrele_liftE (hnotL _ _ (by
    rw [objRefOf_eq, getTcbVtablePtr_eq]
    exact patched_slotCapLongRunningDelete_equiv _))) fun cvrH cvrL hcvr => ?_
  subst hcvr
  refine mrele_kbindE (mrele_unlessE (by simp [holConj_eq_true]) fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) hcr.1) fun crcH crcL hcrc => ?_
  subst hcrc
  refine mrele_bindE (mrele_returnOk (Ra := Eq) hcr.2) fun crsH crsL hcrs => ?_
  subst hcrs
  have hcrUpd : (if cdH = 0 then id else Fl4Spec.updateCapData false cdH) (embCap crcH) =
      embCap ((if holEq cdH 0 = true then id else CSpace_A.update_cap_data false cdH) crcH) := by
    by_cases h0 : cdH = 0
    · have h0H : holEq cdH 0 = true := (holEq_eq_true cdH 0).mpr h0
      rw [ite_eq_left h0, ite_eq_left h0H]; rfl
    · have h0H : holEq cdH 0 ≠ true := mt (holEq_eq_true cdH 0).mp h0
      rw [ite_eq_right h0, ite_eq_right h0H]
      exact updateCapData_eq false cdH crcH
  refine mrele_bindE (by rw [hcrUpd]; exact deriveCap_equiv crsH _) fun crc'H crc'L hcrc' => ?_
  subst hcrc'
  refine mrele_kbindE (mrele_unlessE (by rw [isCnodeCap_eq]) fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq) ⟨rfl, rfl⟩) fun crootH crootL hcroot => ?_
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) hvr.1) fun vrcH vrcL hvrc => ?_
  subst hvrc
  refine mrele_bindE (mrele_returnOk (Ra := Eq) hvr.2) fun vrsH vrsL hvrs => ?_
  subst hvrs
  have hvrUpd : (if vdH = 0 then id else Fl4Spec.updateCapData false vdH) (embCap vrcH) =
      embCap ((if holEq vdH 0 = true then id else CSpace_A.update_cap_data false vdH) vrcH) := by
    by_cases h0 : vdH = 0
    · have h0H : holEq vdH 0 = true := (holEq_eq_true vdH 0).mpr h0
      rw [ite_eq_left h0, ite_eq_left h0H]; rfl
    · have h0H : holEq vdH 0 ≠ true := mt (holEq_eq_true vdH 0).mp h0
      rw [ite_eq_right h0, ite_eq_right h0H]
      exact updateCapData_eq false vdH vrcH
  refine mrele_bindE (by rw [hvrUpd]; exact deriveCap_equiv vrsH _) fun vrc'H vrc'L hvrc' => ?_
  subst hvrc'
  refine mrele_kbindE (mrele_unlessE (by rw [isValidVtableRoot_iff]) fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq) ⟨rfl, rfl⟩) fun vrootH vrootL hvroot => ?_
  refine mrele_returnOk ?_
  rw [objRefOf_eq]
  rcases crootH with ⟨c1, c2⟩; rcases crootL with ⟨c1L, c2L⟩
  rcases vrootH with ⟨v1, v2⟩; rcases vrootL with ⟨v1L, v2L⟩
  rcases hcroot with ⟨hc1, hc2⟩; rcases hvroot with ⟨hv1, hv2⟩
  subst hc1; subst hc2; subst hv1; subst hv2
  exact ⟨rfl, trivial⟩

theorem patched_decodeCvSpace_equiv (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (excaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (decode_cv_space_p args cap slot excaps)
      (Fl4Spec.decodeCvSpace args (embCap cap) slot
        (excaps.map fun p => (embCap p.1, p.2))) :=
  mrel_conseq_res (patched_decodeCvSpace_equiv_strong args cap slot excaps) fun xH xL hx => by
    cases xH <;> cases xL <;> simp [SumExceptRel] at hx ⊢
    · exact hx
    · exact hx.1

def decode_set_space_p (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (excaps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.tcb_invocation) :=
  holBindE (holWhenE (holDisj (holLt args.length 2) (holLt excaps.length 3)) (holThrowError .TruncatedMessage)) (holKBind
    (holBindE (decode_cv_space_p (args.take 2) cap slot ((excaps.drop 1).take 2)) fun space =>
      holBindE (holReturnOk (holNth excaps 0)) fun fh_arg =>
        holBindE (Decode_A.check_handler_ep 1 fh_arg) fun fault_handler =>
          holReturnOk (.ThreadControlCaps (Structures_A.obj_ref_of cap) slot (some fault_handler) none
            space.tc_new_croot space.tc_new_vroot none)))

theorem patched_decodeSetSpace_equiv (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (excaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (decode_set_space_p args cap slot excaps)
      (Fl4Spec.decodeSetSpace args (embCap cap) slot
        (excaps.map fun p => (embCap p.1, p.2))) := by
  unfold decode_set_space_p Fl4Spec.decodeSetSpace
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hge => ?_
  · simp [holDisj_eq_true, holLt_eq_true, HolOrd.ltVal, List.length_map]
  have hgeE : 3 ≤ excaps.length := by simp only [List.length_map] at hge; omega
  have hmapDT : ((excaps.map fun p => (embCap p.1, p.2)).drop 1).take 2 =
      ((excaps.drop 1).take 2).map fun p => (embCap p.1, p.2) := by
    rw [List.map_take, List.map_drop]
  refine mrele_bindE (by rw [hmapDT]; exact patched_decodeCvSpace_equiv_strong (args.take 2) cap slot ((excaps.drop 1).take 2))
    fun spH spL hsp => ?_
  rcases hsp with ⟨rfl, htc⟩
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) excaps 0 (by omega)]; exact ⟨rfl, rfl⟩)) fun fhH fhL hfh => ?_
  rcases fhH with ⟨fcH, fsH⟩; rcases fhL with ⟨fcL, fsL⟩
  rcases hfh with ⟨hfc, hfs⟩; subst hfc; subst hfs
  refine mrele_bindE (checkHandlerEp_equiv 1 fcH fsH) fun resH resL hres => ?_
  rcases resH with ⟨rcH, rsH⟩; rcases resL with ⟨rcL, rsL⟩
  rcases hres with ⟨hrc, hrs⟩; subst hrc; subst hrs
  refine mrele_returnOk ?_
  rw [objRefOf_eq]
  cases spH <;> simp [IsThreadControlCaps] at htc
  rfl

theorem decodeUpdateSc_equiv (cap : Structures_A.cap) (slot : CslotPtr) (scCap : Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) Eq
      (Decode_A.decode_update_sc cap slot scCap)
      (Fl4Spec.decodeUpdateSc (embCap cap) slot (embCap scCap)) := by
  unfold Decode_A.decode_update_sc Fl4Spec.decodeUpdateSc
  dsimp only [holFunApp]
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (objRefOf_eq cap).symm) fun tpH tpL htp => ?_
  subst htp
  refine mrele_bindE (mrele_liftE (getTcbObjRef_equiv (fun _ => rfl) tpH)) fun tscH tscL htsc => ?_
  subst htsc
  have hfin : ∀ (scoH : Option ObjRef),
      MRelE SR (FunRel embSyscallError) Eq
        (holReturnOk (holIf (holNot (holEq tscH scoH)) (some scoH) none))
        (NonDetE.returnOk (if tscH ≠ scoH then some scoH else none)) := by
    intro scoH
    refine mrele_returnOk ?_
    by_cases h : tscH ≠ scoH
    · have hH : holNot (holEq tscH scoH) = true := by simp [holNot_eq_true, holEq_eq_true, h]
      rw [ite_eq_left h, hH, holIf_true]
    · have hH : holNot (holEq tscH scoH) = false := Bool.eq_false_iff.mpr (by simp [holNot_eq_true, holEq_eq_true, h])
      rw [ite_eq_right h, hH, holIf_false]
  cases scCap with
  | NullCap =>
    simp only [Structures_A.case_cap, embCap, holBindE_assoc, holKBind]
    refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun _ _ hs => hs.curThread_eq.symm)) fun ctH ctL hct => ?_
    subst hct
    refine mrele_kbindE (mrele_whenE (by rw [holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun scoH scoL hsco => ?_
    subst hsco
    exact hfin scoH
  | SchedContextCap scPtr scSz =>
    simp only [Structures_A.case_cap, embCap, holBindE_assoc, holKBind]
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (objRefOf_eq (.SchedContextCap scPtr scSz)).symm) fun spH spL hsp => ?_
    subst hsp
    refine mrele_bindE (mrele_liftE (getScObjRef_equiv (fun _ => rfl) spH)) fun stH stL hst => ?_
    subst hst
    refine mrele_kbindE (mrele_whenE
      (by simp [holConj_eq_true, holDisj_eq_true, holNot_eq_true, holEq_eq_true])
      fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_liftE (isBlocked_equiv tpH)) fun bH bL hb => ?_
    subst hb
    refine mrele_bindE (mrele_liftE (getScReleased_equiv spH)) fun rH rL hr => ?_
    subst hr
    refine mrele_kbindE (mrele_whenE (by simp [holConj_eq_true, holNot_eq_true])
      fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun scoH scoL hsco => ?_
    subst hsco
    exact hfin scoH
  | _ =>
    simp only [Structures_A.case_cap, embCap]
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl

def decode_tcb_configure_p (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (extra_caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.tcb_invocation) :=
  holBindE (holWhenE (holLt args.length 3) (holThrowError .TruncatedMessage)) (holKBind
    (holBindE (holWhenE (holLt extra_caps.length 3) (holThrowError .TruncatedMessage)) (holKBind
      (holBindE (holReturnOk (holNth args 2)) fun buffer =>
        holBindE (holReturnOk (holNth extra_caps 2)) fun buffer_cap =>
          holBindE (Decode_A.decode_set_ipc_buffer [buffer] cap slot [buffer_cap]) fun set_params =>
            holBindE (decode_cv_space_p (args.take 2) cap slot (extra_caps.take 2)) fun set_space =>
              holReturnOk (.ThreadControlCaps (Structures_A.obj_ref_of cap) slot none none
                set_space.tc_new_croot set_space.tc_new_vroot set_params.tc_new_buffer)))))

theorem patched_decodeTcbConfigure_equiv (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (decode_tcb_configure_p args cap slot extraCaps)
      (Fl4Spec.decodeTcbConfigure args (embCap cap) slot
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  unfold decode_tcb_configure_p Fl4Spec.decodeTcbConfigure
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun _ => ?_
  · simp [holLt_eq_true, HolOrd.ltVal]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hge => ?_
  · simp [holLt_eq_true, HolOrd.ltVal, List.length_map]
  have hgeE : 3 ≤ extraCaps.length := by simp only [List.length_map] at hge; omega
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun bufH bufL hbuf => ?_
  subst hbuf
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 2 (by omega)]; exact ⟨rfl, rfl⟩)) fun bcH bcL hbc => ?_
  rcases bcH with ⟨cH, sH⟩; rcases bcL with ⟨cL, sL⟩
  rcases hbc with ⟨hc, hs⟩; subst hc; subst hs
  refine mrele_bindE (by
    have h1 := decodeSetIpcBuffer_equiv_strong (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
      [bufH] cap slot [(cH, sH)]
    simpa using h1) fun spH spL hsp => ?_
  rcases hsp with ⟨rfl, htc1⟩
  have hmapT : (extraCaps.map fun p => (embCap p.1, p.2)).take 2 =
      (extraCaps.take 2).map fun p => (embCap p.1, p.2) := by
    rw [List.map_take]
  refine mrele_bindE (by rw [hmapT]; exact patched_decodeCvSpace_equiv_strong (args.take 2) cap slot (extraCaps.take 2))
    fun ssH ssL hss => ?_
  rcases hss with ⟨rfl, htc2⟩
  refine mrele_returnOk ?_
  rw [objRefOf_eq]
  cases ssH <;> simp [IsThreadControlCaps] at htc2
  cases spH <;> simp [IsThreadControlCaps] at htc1
  rfl

theorem decodeSetTimeoutEp_equiv (cap : Structures_A.cap) (slot : CslotPtr)
    (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_set_timeout_ep cap slot extraCaps)
      (Fl4Spec.decodeSetTimeoutEp (embCap cap) slot
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  unfold Decode_A.decode_set_timeout_ep Fl4Spec.decodeSetTimeoutEp
  dsimp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hge => ?_
  · simp [holLt_eq_true, HolOrd.ltVal, holSize_list, HolOne.oneVal, List.length_map]
  have hgeE : 1 ≤ extraCaps.length := by simp only [List.length_map] at hge; omega
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 0 (by omega)]; exact ⟨rfl, rfl⟩)) fun thH thL hth => ?_
  rcases thH with ⟨cH, sH⟩; rcases thL with ⟨cL, sL⟩
  rcases hth with ⟨hc, hs⟩; subst hc; subst hs
  refine mrele_bindE (checkHandlerEp_equiv 1 cH sH) fun resH resL hres => ?_
  rcases resH with ⟨rcH, rsH⟩; rcases resL with ⟨rcL, rsL⟩
  rcases hres with ⟨hrc, hrs⟩; subst hrc; subst hrs
  exact mrele_returnOk (by rw [objRefOf_eq]; rfl)

theorem decodeBindNotification_equiv (cap : Structures_A.cap)
    (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_bind_notification cap extraCaps)
      (Fl4Spec.decodeBindNotification (embCap cap)
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  cases cap with
  | ThreadCap tcb =>
    unfold Decode_A.decode_bind_notification Fl4Spec.decodeBindNotification
    dsimp only [holFunApp, Structures_A.case_cap]
    change MRelE SR (FunRel embSyscallError) (FunRel embTcbInv) _
      (do
        NonDetE.whenE ((extraCaps.map fun p => (embCap p.1, p.2)).length = 0) (NonDetE.throwError .truncatedMessage)
        let nTFN ← NonDetE.liftE (Fl4Spec.getTcbObjRef Fl4Spec.Tcb.tcbBoundNotification tcb)
        match nTFN with
        | some _ => NonDetE.throwError .illegalOperation
        | none => NonDetE.returnOk ()
        let (ntfnptr, rights) ← match (the ((extraCaps.map fun p => (embCap p.1, p.2)).head?)).1 with
          | .notificationCap ptr _ r => NonDetE.returnOk (ptr, r)
          | _ => NonDetE.throwError .illegalOperation
        NonDetE.whenE (Fl4Spec.AllowRecv ∉ rights) (NonDetE.throwError .illegalOperation)
        let ntfn ← NonDetE.liftE (Fl4Spec.getNotification ntfnptr)
        match ntfn.ntfnObj, ntfn.ntfnBoundTcb with
        | .idleNtfn, none => NonDetE.returnOk ()
        | .activeNtfn _, none => NonDetE.returnOk ()
        | _, _ => NonDetE.throwError .illegalOperation
        NonDetE.returnOk (.notificationControl tcb (some ntfnptr)))
    refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
    · simp [holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
    have hneE : extraCaps ≠ [] := by intro h; simp [h] at hne
    refine mrele_bindE (mrele_liftE (getTcbObjRef_equiv (fun _ => rfl) tcb)) fun nH nL hn => ?_
    subst hn
    cases nH with
    | some _ =>
      simp only [holCaseOption]
      exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl
    | none =>
      simp only [holCaseOption]
      refine mrele_kbindE (mrele_returnOk (Ra := Eq) rfl) ?_
      have hhd : (the ((extraCaps.map fun p => (embCap p.1, p.2)).head?)).1 =
          embCap (holHd extraCaps).1 := by
        rw [the_head_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps hneE]
      rw [hhd]
      cases (holHd extraCaps).1 with
      | NotificationCap ptr b r =>
        refine mrele_bindE (mrele_returnOk (Ra := ProdRel Eq (FunRel embRightsSet)) ⟨rfl, rfl⟩) ?_
        rintro ⟨npH, rH⟩ ⟨npL, rL⟩ ⟨hnp, hr⟩
        subst hnp; subst hr
        simp only [holCaseProd_eq]
        have hnr : holNot (holMember CapRights_A.AllowRecv rH) = true ↔
            Fl4Spec.AllowRecv ∉ embRightsSet rH := by
          simp only [holNot_eq_true, ne_eq, holMember_eq_true, AllowRecv_eq, embRightsSet_mem]
        refine mrele_kbindE (mrele_whenE hnr fun _ => mrele_throwError rfl) ?_
        refine mrele_bindE (mrele_liftE (getNotification_equiv npH)) fun ntH ntL hnt => ?_
        subst hnt
        rcases ntH with ⟨obj, bt, sc⟩
        cases obj <;> cases bt <;>
          simp only [Structures_A.case_ntfn, embNotification, embNtfn]
        all_goals try exact mrele_kbindE (mrele_returnOk (Ra := Eq) rfl) (mrele_returnOk rfl)
        all_goals exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl
      | _ =>
        exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl
  | _ =>
    unfold Decode_A.decode_bind_notification Fl4Spec.decodeBindNotification
    simp only [Structures_A.case_cap, embCap]
    exact mrele_throwError rfl

theorem decodeUnbindNotification_equiv (cap : Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_unbind_notification cap)
      (Fl4Spec.decodeUnbindNotification (embCap cap)) := by
  cases cap with
  | ThreadCap tcb =>
    unfold Decode_A.decode_unbind_notification Fl4Spec.decodeUnbindNotification
    dsimp only [holFunApp]
    simp only [Structures_A.case_cap, embCap]
    refine mrele_bindE (mrele_liftE (getTcbObjRef_equiv (fun _ => rfl) tcb)) fun nH nL hn => ?_
    subst hn
    cases nH with
    | none =>
      simp only [holCaseOption]
      exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl
    | some _ =>
      simp only [holCaseOption]
      exact mrele_kbindE (mrele_returnOk (Ra := Eq) rfl) (mrele_returnOk rfl)
  | _ =>
    unfold Decode_A.decode_unbind_notification Fl4Spec.decodeUnbindNotification
    simp only [Structures_A.case_cap, embCap]
    exact mrele_throwError rfl

theorem decodeSetTlsBase_equiv (args : List Data) (cap : Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_set_tls_base args cap)
      (Fl4Spec.decodeSetTlsBase args (embCap cap)) := by
  unfold Decode_A.decode_set_tls_base Fl4Spec.decodeSetTlsBase
  refine mrele_kbindE (mrele_whenE (by simp [holEq_eq_true, HolZero.zeroVal]) fun _ =>
    mrele_throwError rfl) ?_
  exact mrele_returnOk (by rw [objRefOf_eq]; rfl)

theorem decodeSetFlags_equiv (args : List Data) (cap : Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_set_flags args cap)
      (Fl4Spec.decodeSetFlags args (embCap cap)) := by
  unfold Decode_A.decode_set_flags Fl4Spec.decodeSetFlags
  refine mrele_kbindE (mrele_whenE (by simp [holLt_eq_true, HolOrd.ltVal, holSize_list, HolNumeral.ofNatVal]) fun _ => mrele_throwError rfl) ?_
  exact mrele_returnOk (by rw [objRefOf_eq, wordToTcbFlags_eq, wordToTcbFlags_eq]; rfl)

theorem decodeSetSchedParams_equiv (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_set_sched_params args cap slot extraCaps)
      (Fl4Spec.decodeSetSchedParams args (embCap cap) slot
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  unfold Decode_A.decode_set_sched_params Fl4Spec.decodeSetSchedParams
  dsimp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun _ => ?_
  · simp [holLt_eq_true, HolOrd.ltVal, holSize_list, HolNumeral.ofNatVal]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hge => ?_
  · simp [holLt_eq_true, HolOrd.ltVal, holSize_list, HolNumeral.ofNatVal, List.length_map]
  have hgeE : 3 ≤ extraCaps.length := by simp only [List.length_map] at hge; omega
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun mH mL hm => ?_
  subst hm
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pH pL hp => ?_
  subst hp
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 0 (by omega)]; rfl)) fun acH acL hac => ?_
  subst hac
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 1 (by omega)]; rfl)) fun scH scL hsc => ?_
  subst hsc
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 2 (by omega)]; exact ⟨rfl, rfl⟩)) fun fhH fhL hfh => ?_
  rcases fhH with ⟨fcH, fsH⟩; rcases fhL with ⟨fcL, fsL⟩
  rcases hfh with ⟨hfc, hfs⟩; subst hfc; subst hfs
  cases acH with
  | ThreadCap tcbPtr =>
    simp only [Structures_A.case_cap]
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun authH authL hauth => ?_
    subst hauth
    refine mrele_kbindE (checkPrio_equiv _ authH) ?_
    refine mrele_kbindE (checkPrio_equiv _ authH) ?_
    refine mrele_bindE (decodeUpdateSc_equiv cap slot scH) fun scooH scooL hscoo => ?_
    subst hscoo
    refine mrele_bindE (checkHandlerEp_equiv 3 fcH fsH) fun resH resL hres => ?_
    rcases resH with ⟨rcH, rsH⟩; rcases resL with ⟨rcL, rsL⟩
    rcases hres with ⟨hrc, hrs⟩; subst hrc; subst hrs
    exact mrele_returnOk (by rw [objRefOf_eq]; rfl)
  | _ =>
    simp only [Structures_A.case_cap]
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl

def decode_tcb_invocation_p (label : Data) (args : List Data) (cap : Structures_A.cap)
    (slot : CslotPtr) (excs : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.tcb_invocation) :=
  match gen_invocation_type label with
  | .TCBReadRegisters => Decode_A.decode_read_registers args cap
  | .TCBWriteRegisters => Decode_A.decode_write_registers args cap
  | .TCBCopyRegisters => Decode_A.decode_copy_registers args cap (excs.map Prod.fst)
  | .TCBConfigure => decode_tcb_configure_p args cap slot excs
  | .TCBSetPriority => Decode_A.decode_set_priority args cap slot excs
  | .TCBSetMCPriority => Decode_A.decode_set_mcpriority args cap slot excs
  | .TCBSetSchedParams => Decode_A.decode_set_sched_params args cap slot excs
  | .TCBSetTimeoutEndpoint => Decode_A.decode_set_timeout_ep cap slot excs
  | .TCBSetIPCBuffer => Decode_A.decode_set_ipc_buffer args cap slot excs
  | .TCBSetSpace => decode_set_space_p args cap slot excs
  | .TCBSuspend => holReturnOk (.Suspend (Structures_A.obj_ref_of cap))
  | .TCBResume => holReturnOk (.Resume (Structures_A.obj_ref_of cap))
  | .TCBBindNotification => Decode_A.decode_bind_notification cap excs
  | .TCBUnbindNotification => Decode_A.decode_unbind_notification cap
  | .TCBSetTLSBase => Decode_A.decode_set_tls_base args cap
  | .TCBSetFlags => Decode_A.decode_set_flags args cap
  | _ => holThrowError .IllegalOperation

theorem patched_decodeTcbInvocation_equiv (label : Data) (args : List Data) (ptr : ObjRef)
    (slot : CslotPtr) (excs : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (decode_tcb_invocation_p label args (.ThreadCap ptr) slot excs)
      (Fl4Spec.decodeTcbInvocation label args (embCap (.ThreadCap ptr)) slot
        (excs.map fun p => (embCap p.1, p.2))) := by
  unfold decode_tcb_invocation_p Fl4Spec.decodeTcbInvocation
  rw [genInvocationType_eq]
  cases gen_invocation_type label
  all_goals try exact mrele_throwError rfl
  · exact decodeReadRegisters_equiv args ptr
  · exact decodeWriteRegisters_equiv args ptr
  · have hmap : (excs.map fun p => (embCap p.1, p.2)).map Prod.fst =
        (excs.map Prod.fst).map embCap := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact decodeCopyRegisters_equiv args ptr (excs.map Prod.fst)
  · exact patched_decodeTcbConfigure_equiv args (.ThreadCap ptr) slot excs
  · exact decodeSetPriority_equiv args (.ThreadCap ptr) slot excs
  · exact decodeSetMcpriority_equiv args (.ThreadCap ptr) slot excs
  · exact decodeSetSchedParams_equiv args (.ThreadCap ptr) slot excs
  · exact decodeSetTimeoutEp_equiv (.ThreadCap ptr) slot excs
  · exact decodeSetIpcBuffer_equiv args (.ThreadCap ptr) slot excs
  · exact patched_decodeSetSpace_equiv args (.ThreadCap ptr) slot excs
  · exact mrele_returnOk (by rw [objRefOf_eq]; rfl)
  · exact mrele_returnOk (by rw [objRefOf_eq]; rfl)
  · exact decodeBindNotification_equiv (.ThreadCap ptr) excs
  · exact decodeUnbindNotification_equiv (.ThreadCap ptr)
  · exact decodeSetTlsBase_equiv args (.ThreadCap ptr)
  · exact decodeSetFlags_equiv args (.ThreadCap ptr)

/-! ### X64 I/O port invocations -/

theorem ensurePortOperationAllowed_equiv (cap : Arch_Structs_A.arch_cap)
    (start : BitVec 32) (size : Nat) :
    MRelE SR (FunRel embSyscallError) Eq
      (ArchDecode_A.ensure_port_operation_allowed cap start size)
      (Fl4Spec.ensurePortOperationAllowed (embArchCap cap) start size) := by
  cases cap with
  | IOPortCap first last =>
    unfold ArchDecode_A.ensure_port_operation_allowed Fl4Spec.ensurePortOperationAllowed
    simp only [Arch_Structs_A.case_arch_cap, embArchCap, holFunApp]
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun eH eL he => ?_
    subst he
    refine mrele_kbindE (mrele_assertE (by rw [holLe_eq_true]; rfl)) ?_
    refine mrele_kbindE (mrele_assertE (by rw [holLe_eq_true]; rfl)) ?_
    exact mrele_whenE (by rw [holDisj_eq_true, holLt_eq_true, holLt_eq_true]; rfl)
      fun _ => mrele_throwError rfl
  | _ => exact mrele_fail_liftE

/-- l4v: ArchDecode_A.decode_port_invocation, using the FL4 label ABI. -/
def decode_port_invocation_p (label : Data) (args : List Data) (cap : Arch_Structs_A.arch_cap) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  let check := fun n => holWhenE (holLt args.length n) (holThrowError .TruncatedMessage)
  let readPort := fun size op => holBindE (check 1) (holKBind
    (holBindE (holReturnOk (holUcast (w := 16) (holNth args 0))) fun port =>
      holBindE (ArchDecode_A.ensure_port_operation_allowed cap (holUcast (w := 32) port) size) (holKBind
        (holReturnOk (.InvokeIOPort (.IOPortInvocation port op))))))
  let writePort := fun {width : Nat} size (op : BitVec width → ArchInvocation_A.io_port_invocation_data) =>
    holBindE (check 2) (holKBind
      (holBindE (holReturnOk (holUcast (w := 16) (holNth args 0))) fun port =>
        holBindE (ArchDecode_A.ensure_port_operation_allowed cap (holUcast (w := 32) port) size) (holKBind
          (holBindE (holReturnOk (holUcast (w := width) (holNth args 1))) fun value =>
            holReturnOk (.InvokeIOPort (.IOPortInvocation port (op value)))))))
  match Patched.invocation_type label with
  | .ArchInvocationLabel .X64IOPortIn8 => readPort 1 .IOPortIn8
  | .ArchInvocationLabel .X64IOPortIn16 => readPort 2 .IOPortIn16
  | .ArchInvocationLabel .X64IOPortIn32 => readPort 4 .IOPortIn32
  | .ArchInvocationLabel .X64IOPortOut8 => writePort 1 .IOPortOut8
  | .ArchInvocationLabel .X64IOPortOut16 => writePort 2 .IOPortOut16
  | .ArchInvocationLabel .X64IOPortOut32 => writePort 4 .IOPortOut32
  | _ => holThrowError .IllegalOperation

theorem patched_decodePortInvocation_equiv (label : Data) (args : List Data)
    (cap : Arch_Structs_A.arch_cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (decode_port_invocation_p label args cap)
      (Fl4Spec.decodePortInvocation label args (embArchCap cap)) := by
  unfold decode_port_invocation_p Fl4Spec.decodePortInvocation
  rw [← Patched.invocationType_equiv]
  rcases Patched.invocation_type label with _ | arch
  · exact mrele_throwError rfl
  cases arch
  all_goals try exact mrele_throwError rfl
  all_goals
    refine mrele_kbindE (mrele_whenE (by rw [holLt_eq_true]; rfl)
      (fun _ => mrele_throwError rfl)) ?_
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pH pL hp => ?_
    subst hp
    refine mrele_kbindE (ensurePortOperationAllowed_equiv cap _ _) ?_
  all_goals first
    | exact mrele_returnOk rfl
    | exact mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun _ _ h => by
        subst h
        exact mrele_returnOk rfl

theorem isIoportRangeFree_equiv (first last : IoPort) :
    MRel SR Eq (ArchDecode_A.is_ioport_range_free first last)
      (Fl4Spec.isIoportRangeFree first last) := by
  unfold ArchDecode_A.is_ioport_range_free Fl4Spec.isIoportRangeFree
  refine mrel_bind (mrel_gets (Ra := Eq) (fun _ _ hs => by rw [hs.archState_eq]; rfl))
    fun fH fL hf => ?_
  subst hf
  refine mrel_return (Bool.eq_iff_iff.mpr ?_)
  rw [holEq_eq_true, decide_eq_true_eq]
  rfl

/-- l4v: ArchDecode_A.decode_ioport_control_invocation, with the FL4 labels
and the related CSpace operations. -/
def decode_ioport_control_invocation_p (label : Data) (args : List Data) (slot : CslotPtr)
    (caps : List Structures_A.cap) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  holIf (holEq (Patched.invocation_type label) (.ArchInvocationLabel .X64IOPortControlIssue))
    (holIf (holConj (holLe 4 args.length) (holLe 1 caps.length))
      (let first := holUcast (w := 16) (holNth args 0)
       let last := holUcast (w := 16) (holNth args 1)
       holBindE (holWhenE (holLt last first) (holThrowError (.InvalidArgument 1))) (holKBind
         (holBindE (holLiftE (ArchDecode_A.is_ioport_range_free first last)) fun free =>
           holBindE (holWhenE (holNot free) (holThrowError .RevokeFirst)) (holKBind
             (holBindE (lookup_target_slot_p (holNth caps 0)
                 (Machine_A.data_to_cptr (holNth args 2)) (holUnsigned (holNth args 3))) fun dst =>
               holBindE (ensure_empty_p dst) (holKBind
                 (holReturnOk (.InvokeIOPortControl (.IOPortControlInvocation first last dst slot)))))))))
      (holThrowError .TruncatedMessage))
    (holThrowError .IllegalOperation)

theorem patched_decodeIoportControlInvocation_equiv (label : Data) (args : List Data)
    (slot : CslotPtr) (cap : Arch_Structs_A.arch_cap) (caps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (decode_ioport_control_invocation_p label args slot caps)
      (Fl4Spec.decodeIoportControlInvocation label args slot (embArchCap cap) (caps.map embCap)) := by
  unfold decode_ioport_control_invocation_p Fl4Spec.decodeIoportControlInvocation
  refine mrele_if (archInvocationLabel_iff label (.ArchInvocationLabel .X64IOPortControlIssue))
    ?_ (fun _ => mrele_throwError rfl)
  intro _
  refine mrele_if (irqArgsAvailable 4 args caps) ?_ (fun _ => mrele_throwError rfl)
  intro hlen
  have hcap := hlen.2
  rw [List.length_map] at hcap
  rw [the_getElem_map embCap caps 0 (by omega)]
  refine mrele_kbindE (mrele_whenE (by rw [holLt_eq_true]; rfl) (fun _ => mrele_throwError rfl)) ?_
  refine mrele_bindE (mrele_liftE (isIoportRangeFree_equiv _ _)) fun fH fL hf => ?_
  subst hf
  refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true]) (fun _ => mrele_throwError rfl)) ?_
  refine mrele_bindE (patched_lookupTargetSlot_equiv _ _ _) fun dH dL hd => ?_
  subst hd
  exact mrele_kbindE (patched_ensureEmpty_equiv dH) (mrele_returnOk rfl)


end
end L4vRefX64.Equiv.Decode
