/-
Equivalence proofs for `Fl4SpecA64/Structures.lean` directly against unmodified
`L4vRefA64.Spec.Structures_A`, plus exact machine-checked delta theorems for:
- `objBits` / `objSize` (Delta 1: `ntfnBits` 5 → 6);
- `tcbCnodeMap` / `capOf` (Delta 4: TCB slots 5–6 `tcbStage2`/`tcbHighVSpace`).
-/
import L4vRefA64.Equiv.ArchStructs

namespace L4vRefA64.Equiv.Structures

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open Fl4SpecA64
open Classical

noncomputable section

theorem isFrameType_eq (t : Structures_A.apiobject_type) :
    Fl4SpecA64.isFrameType (embApiObjectType t) = Structures_A.is_frame_type t := by
  cases t with
  | ArchObject a => exact archIsFrameType_eq a
  | _ => rfl

theorem theCnodeCap_eq (p b g) :
    Fl4SpecA64.theCnodeCap (embCap (.CNodeCap p b g)) = Structures_A.the_cnode_cap (.CNodeCap p b g) := rfl

theorem capEpBadge_ep_eq (p b r) :
    Fl4SpecA64.capEpBadge (embCap (.EndpointCap p b r)) = Structures_A.cap_ep_badge (.EndpointCap p b r) := rfl
theorem capEpBadge_ntfn_eq (p b r) :
    Fl4SpecA64.capEpBadge (embCap (.NotificationCap p b r)) = Structures_A.cap_ep_badge (.NotificationCap p b r) := rfl

theorem capEpPtr_ep_eq (p b r) :
    Fl4SpecA64.capEpPtr (embCap (.EndpointCap p b r)) = Structures_A.cap_ep_ptr (.EndpointCap p b r) := rfl
theorem capEpPtr_ntfn_eq (p b r) :
    Fl4SpecA64.capEpPtr (embCap (.NotificationCap p b r)) = Structures_A.cap_ep_ptr (.NotificationCap p b r) := rfl

theorem bitsOf_untyped_eq (d r b fi) :
    Fl4SpecA64.bitsOf (embCap (.UntypedCap d r b fi)) = Structures_A.bits_of (.UntypedCap d r b fi) := rfl
theorem bitsOf_sc_eq (r b) :
    Fl4SpecA64.bitsOf (embCap (.SchedContextCap r b)) = Structures_A.bits_of (.SchedContextCap r b) := rfl
theorem bitsOf_cnode_eq (r b g) :
    Fl4SpecA64.bitsOf (embCap (.CNodeCap r b g)) = Structures_A.bits_of (.CNodeCap r b g) := rfl

theorem freeIndexOf_eq (d r b fi) :
    Fl4SpecA64.freeIndexOf (embCap (.UntypedCap d r b fi)) = Structures_A.free_index_of (.UntypedCap d r b fi) := rfl

theorem isReplyCap_eq (c : Structures_A.cap) : Fl4SpecA64.isReplyCap (embCap c) = Structures_A.is_reply_cap c := by cases c <;> rfl
theorem isZombie_eq (c : Structures_A.cap) : Fl4SpecA64.isZombie (embCap c) = Structures_A.is_zombie c := by cases c <;> rfl
theorem isArchCap_eq (c : Structures_A.cap) : Fl4SpecA64.isArchCap (embCap c) = Structures_A.is_arch_cap c := by cases c <;> rfl
theorem isCnodeCap_eq (c : Structures_A.cap) : Fl4SpecA64.isCnodeCap (embCap c) = Structures_A.is_cnode_cap c := by cases c <;> rfl
theorem isThreadCap_eq (c : Structures_A.cap) : Fl4SpecA64.isThreadCap (embCap c) = Structures_A.is_thread_cap c := by cases c <;> rfl
theorem isDomainCap_eq (c : Structures_A.cap) : Fl4SpecA64.isDomainCap (embCap c) = Structures_A.is_domain_cap c := by cases c <;> rfl
theorem isUntypedCap_eq (c : Structures_A.cap) : Fl4SpecA64.isUntypedCap (embCap c) = Structures_A.is_untyped_cap c := by cases c <;> rfl
theorem isEpCap_eq (c : Structures_A.cap) : Fl4SpecA64.isEpCap (embCap c) = Structures_A.is_ep_cap c := by cases c <;> rfl
theorem isNtfnCap_eq (c : Structures_A.cap) : Fl4SpecA64.isNtfnCap (embCap c) = Structures_A.is_ntfn_cap c := by cases c <;> rfl
theorem isSchedContextCap_eq (c : Structures_A.cap) :
    Fl4SpecA64.isSchedContextCap (embCap c) = Structures_A.is_sched_context_cap c := by cases c <;> rfl

theorem capRightsUpdate_eq (R : Set CapRights_A.rights) (c : Structures_A.cap) :
    Fl4SpecA64.capRightsUpdate (embRightsSet R) (embCap c) =
      embCap (Structures_A.cap_rights_update R c) := by
  cases c with
  | EndpointCap r b _ => rfl
  | NotificationCap r b _ =>
    simp only [Fl4SpecA64.capRightsUpdate, Structures_A.cap_rights_update,
      Structures_A.case_cap, embCap, HolSub.subVal, holInsert_eq, HolCompleteLattice.holBot]
    congr 1; ext x; rw [← embRights_unemb x]
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      embRightsSet_mem, or_false]
    cases unembRights x <;> simp [embRights]
  | ReplyCap t _ =>
    simp only [Fl4SpecA64.capRightsUpdate, Structures_A.cap_rights_update,
      Structures_A.case_cap, embCap, HolCompleteLattice.holSup, HolSub.subVal,
      holInsert_eq, HolCompleteLattice.holBot]
    congr 1; ext x; rw [← embRights_unemb x]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, embRightsSet_mem, or_false]
    cases unembRights x <;> simp [embRights]
  | ArchObjectCap a =>
    simp only [Fl4SpecA64.capRightsUpdate, Structures_A.cap_rights_update,
      Structures_A.case_cap, embCap]
    rw [acapRightsUpdate_eq]
  | _ => rfl

theorem badgeUpdate_eq (d : Badge) (c : Structures_A.cap) :
    Fl4SpecA64.badgeUpdate d (embCap c) = embCap (Structures_A.badge_update d c) := by
  cases c <;> rfl

theorem maskCap_eq (R : Set CapRights_A.rights) (c : Structures_A.cap) :
    Fl4SpecA64.maskCap (embRightsSet R) (embCap c) = embCap (Structures_A.mask_cap R c) := by
  cases c with
  | EndpointCap r b rs =>
    simp [Fl4SpecA64.maskCap, Structures_A.mask_cap, Structures_A.case_cap,
      Fl4SpecA64.capRights, Structures_A.cap_rights, embCap, Fl4SpecA64.capRightsUpdate,
      Structures_A.cap_rights_update, HolCompleteLattice.holInf, embRightsSet_inter]
  | NotificationCap r b rs =>
    unfold Fl4SpecA64.maskCap Structures_A.mask_cap
    change Fl4SpecA64.capRightsUpdate (embRightsSet rs ∩ embRightsSet R) (embCap (.NotificationCap r b rs)) =
      embCap (Structures_A.cap_rights_update (rs ∩ R) (.NotificationCap r b rs))
    rw [← embRightsSet_inter, capRightsUpdate_eq]
  | ReplyCap t rs =>
    unfold Fl4SpecA64.maskCap Structures_A.mask_cap
    change Fl4SpecA64.capRightsUpdate (embRightsSet rs ∩ embRightsSet R) (embCap (.ReplyCap t rs)) =
      embCap (Structures_A.cap_rights_update (rs ∩ R) (.ReplyCap t rs))
    rw [← embRightsSet_inter, capRightsUpdate_eq]
  | ArchObjectCap a =>
    cases a with
    | FrameCap p rs sz d m =>
      unfold Fl4SpecA64.maskCap Structures_A.mask_cap
      change Fl4SpecA64.capRightsUpdate (embRightsSet rs ∩ embRightsSet R) (embCap (.ArchObjectCap (.FrameCap p rs sz d m))) =
        embCap (Structures_A.cap_rights_update (rs ∩ R) (.ArchObjectCap (.FrameCap p rs sz d m)))
      rw [← embRightsSet_inter, capRightsUpdate_eq]
    | _ => rfl
  | _ => rfl

theorem messageInfoToData_eq (mi : Structures_A.message_info) :
    Fl4SpecA64.messageInfoToData (embMessageInfo mi) = Structures_A.message_info_to_data mi := by
  cases mi
  simp [Fl4SpecA64.messageInfoToData, Structures_A.message_info_to_data,
    embMessageInfo, holWordOr, holWordShiftl, HolNumeral.ofNatVal, BitVec.or_assoc]

theorem dataToMessageInfo_eq (w : Data) :
    Fl4SpecA64.dataToMessageInfo w = embMessageInfo (Structures_A.data_to_message_info w) := by
  unfold Fl4SpecA64.dataToMessageInfo Structures_A.data_to_message_info embMessageInfo
  simp only [holLet_eq, holIf_eq, holLt_eq_true, HolOrd.ltVal]
  rfl

theorem epQueue_eq (ep : Structures_A.endpoint) :
    (embEndpoint ep).epQueue = Structures_A.endpoint.ep_queue ep := by cases ep <;> rfl

theorem ntfnQueue_eq (n : Structures_A.ntfn) :
    (embNtfn n).ntfnQueue = Structures_A.ntfn.ntfn_queue n := by cases n <;> rfl

theorem ntfnBadge_eq (b : Badge) :
    (embNtfn (.ActiveNtfn b)).ntfnBadge = Structures_A.ntfn.ntfn_badge (.ActiveNtfn b) := rfl

theorem defaultEp_eq : Fl4SpecA64.defaultEp = embEndpoint Structures_A.default_ep := rfl
theorem defaultNtfn_eq : Fl4SpecA64.defaultNtfn = embNtfn Structures_A.default_ntfn := rfl
theorem defaultNotification_eq :
    Fl4SpecA64.defaultNotification = embNotification Structures_A.default_notification := rfl

theorem replyObject_eq (ts : Structures_A.thread_state) :
    Fl4SpecA64.replyObject (embThreadState ts) = Structures_A.reply_object ts := by
  cases ts <;> rfl

theorem isBlockedOnReceive_iff (ts : Structures_A.thread_state) :
    Structures_A.is_blocked_on_receive ts = true ↔ Fl4SpecA64.isBlockedOnReceive (embThreadState ts) := by
  cases ts <;> simp [Structures_A.is_blocked_on_receive, Fl4SpecA64.isBlockedOnReceive, embThreadState]

theorem isBlockedOnSend_iff (ts : Structures_A.thread_state) :
    Structures_A.is_blocked_on_send ts = true ↔ Fl4SpecA64.isBlockedOnSend (embThreadState ts) := by
  cases ts <;> simp [Structures_A.is_blocked_on_send, Fl4SpecA64.isBlockedOnSend, embThreadState]

theorem isBlockedOnReply_iff (ts : Structures_A.thread_state) :
    Structures_A.is_blocked_on_reply ts = true ↔ Fl4SpecA64.isBlockedOnReply (embThreadState ts) := by
  cases ts <;> simp [Structures_A.is_blocked_on_reply, Fl4SpecA64.isBlockedOnReply, embThreadState]

theorem isBlockedOnNtfn_iff (ts : Structures_A.thread_state) :
    Structures_A.is_blocked_on_ntfn ts = true ↔ Fl4SpecA64.isBlockedOnNtfn (embThreadState ts) := by
  cases ts <;> simp [Structures_A.is_blocked_on_ntfn, Fl4SpecA64.isBlockedOnNtfn, embThreadState]

private theorem tcbFlagToWord_val : Fl4SpecA64.tcbFlagToWord .fpuDisabled = 1#64 := rfl
private theorem tcbFlagMask_val : Fl4SpecA64.tcbFlagMask = 1#64 := by
  simp [Fl4SpecA64.tcbFlagMask, Fl4SpecA64.config_HAVE_FPU, Fl4SpecA64.tcbFlagToWord]
private theorem tcbFlagToWordH_val : Structs_B.tcbFlagToWord .FpuDisabled = 1#64 := by
  rw [← tcbFlagToWord_eq]; exact tcbFlagToWord_val
private theorem tcbFlagMaskH_val : Structs_B.tcbFlagMask = 1#64 := by
  rw [← tcbFlagMask_eq]; exact tcbFlagMask_val

theorem wordToTcbFlags_eq (w : Word) :
    Fl4SpecA64.wordToTcbFlags w = embTcbFlags (Structures_A.word_to_tcb_flags w) := by
  ext f
  have hf : f = embTcbFlag (unembTcbFlag f) := (embTcbFlag_unemb f).symm
  rw [hf, embTcbFlags_mem]
  cases unembTcbFlag f
  simp only [Fl4SpecA64.wordToTcbFlags, Structures_A.word_to_tcb_flags, embTcbFlag,
    holCollect_eq, Set.mem_ofPred_eq, holNot_eq_true, ne_eq, holEq_eq_true, holWordAnd,
    HolZero.zeroVal, tcbFlagToWord_val, tcbFlagMask_val, tcbFlagToWordH_val, tcbFlagMaskH_val]
  have h1 : (1#64 &&& 1#64) = 1#64 := by decide
  rw [BitVec.and_assoc, h1]

theorem tcbFlagsToWord_eq (flags : Set Structs_B.tcb_flag) :
    Fl4SpecA64.tcbFlagsToWord (embTcbFlags flags) = Structures_A.tcb_flags_to_word flags := by
  let target : Word := if Structs_B.tcb_flag.FpuDisabled ∈ flags then 1#64 else 0#64
  have hw_mem : ∀ w : Word,
      Structs_B.tcb_flag.FpuDisabled ∈ Structures_A.word_to_tcb_flags w ↔ w.getLsbD 0 = true := by
    intro w
    simp only [Structures_A.word_to_tcb_flags, holCollect_eq, Set.mem_ofPred_eq,
      holNot_eq_true, ne_eq, holEq_eq_true, holWordAnd, HolZero.zeroVal, tcbFlagToWordH_val, tcbFlagMaskH_val]
    have h1 : (1#64 &&& 1#64) = 1#64 := by decide
    rw [h1]
    constructor
    · intro hne
      by_contra h0; simp at h0; apply hne
      apply BitVec.eq_of_getLsbD_eq; intro j
      by_cases hj : j = 0 <;> simp [hj, h0]
    · intro h0 heq
      have := congrArg (fun x : BitVec 64 => x.getLsbD 0) heq
      rw [BitVec.getLsbD_and, h0] at this
      simp at this
  have huniq : ∀ w : Word,
      (Fl4SpecA64.wordToTcbFlags w = embTcbFlags flags ∧ w &&& ~~~tcbFlagMask = 0) ↔ w = target := by
    intro w
    constructor
    · rintro ⟨h1, h2⟩
      rw [wordToTcbFlags_eq, embTcbFlags_eq_iff] at h1
      rw [tcbFlagMask_val] at h2
      apply BitVec.eq_of_getLsbD_eq; intro i
      by_cases hi : i = 0
      · subst hi
        by_cases hf : Structs_B.tcb_flag.FpuDisabled ∈ flags
        · have h0 := (hw_mem w).mp (h1 ▸ hf)
          simp [target, hf, h0]
        · have h0 : w.getLsbD 0 ≠ true := fun ht => hf (h1 ▸ (hw_mem w).mpr ht)
          simp [target, hf]; simpa using h0
      · have h2i := congrArg (fun x : BitVec 64 => x.getLsbD i) h2
        by_cases hlt : i < 64
        · have hnot1 : (~~~1#64).getLsbD i = true := by
            rw [BitVec.getLsbD_not, decide_eq_true hlt]; simp [hi]
          have hwi : w.getLsbD i = false := by
            rw [BitVec.getLsbD_and, hnot1, Bool.and_true] at h2i
            simpa using h2i
          by_cases hf : Structs_B.tcb_flag.FpuDisabled ∈ flags <;> simp [target, hf, hi, hwi]
        · have hge : ¬i < 64 := hlt
          by_cases hf : Structs_B.tcb_flag.FpuDisabled ∈ flags <;> simp [target, hf, hge]
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [wordToTcbFlags_eq, embTcbFlags_eq_iff]; ext x; cases x
        rw [hw_mem]; by_cases hf : Structs_B.tcb_flag.FpuDisabled ∈ flags <;> simp [target, hf]
      · rw [tcbFlagMask_val]; by_cases hf : Structs_B.tcb_flag.FpuDisabled ∈ flags <;>
          (simp only [target, hf, ↓reduceIte]; decide)
  have hiff : ∀ w : Word,
      holConj (holEq (Structures_A.word_to_tcb_flags w) flags)
        (holEq (holWordAnd w (holWordNot Structs_B.tcbFlagMask)) (HolZero.zeroVal (α := BitVec 64))) = true ↔
      w = target := fun w => by
    rw [← huniq w]
    simp [wordToTcbFlags_eq, tcbFlagMask_eq, holWordAnd, holWordNot, HolZero.zeroVal]
  have hL : Fl4SpecA64.tcbFlagsToWord (embTcbFlags flags) = target := by
    unfold Fl4SpecA64.tcbFlagsToWord Fl4SpecA64.The
    have hex : ∃! w, Fl4SpecA64.wordToTcbFlags w = embTcbFlags flags ∧ w &&& ~~~tcbFlagMask = 0 :=
      ⟨target, (huniq target).mpr rfl, fun w hw => (huniq w).mp hw⟩
    simp only [hex, ↓reduceDIte]
    exact (huniq _).mp (Classical.choose_spec hex).1
  have hH : Structures_A.tcb_flags_to_word flags = target := by
    unfold Structures_A.tcb_flags_to_word holThe
    have hex : ∃! w, holConj (holEq (Structures_A.word_to_tcb_flags w) flags)
        (holEq (holWordAnd w (holWordNot Structs_B.tcbFlagMask)) (HolZero.zeroVal (α := BitVec 64))) = true :=
      ⟨target, (hiff target).mpr rfl, fun w hw => (hiff w).mp hw⟩
    simp only [hex, ↓reduceDIte]
    exact (hiff _).mp (Classical.choose_spec hex).1
  rw [hL, hH]

theorem runnable_eq (ts : Structures_A.thread_state) :
    Fl4SpecA64.runnable (embThreadState ts) = Structures_A.runnable ts := by cases ts <;> rfl

theorem ipcQueuedThreadState_eq (ts : Structures_A.thread_state) :
    Fl4SpecA64.ipcQueuedThreadState (embThreadState ts) = Structures_A.ipc_queued_thread_state ts := by
  cases ts <;> rfl

theorem defaultTcb_eq (d : Domain) :
    Fl4SpecA64.defaultTcb d = embTcb (Structures_A.default_tcb d) := by
  have hmin : (holMinBound : BitVec 8) = 0 := by
    unfold holMinBound holHd HolEnum.enumList
    change (match ((List.range 256).map (BitVec.ofNat 8)) with | x :: _ => x | [] => holUndefined) = 0#8
    rw [List.range_eq_range', show (256 : Nat) = 1 + 255 from rfl, List.range'_succ]; rfl
  have hpri : Fl4SpecA64.defaultPriority = Structures_A.default_priority := by
    unfold Fl4SpecA64.defaultPriority Structures_A.default_priority
    exact hmin.symm
  have hbot : embTcbFlags (HolCompleteLattice.holBot : Set Structs_B.tcb_flag) = ∅ := by
    ext x; simp [embTcbFlags, HolCompleteLattice.holBot]
  unfold Fl4SpecA64.defaultTcb Structures_A.default_tcb embTcb
  simp only [defaultArchTcb_eq, embCap, embThreadState, hmin, hpri, hbot,
    HolZero.zeroVal, Option.map_none]

theorem MIN_REFILLS_eq : Fl4SpecA64.MIN_REFILLS = Structures_A.MIN_REFILLS := rfl
theorem MIN_BUDGET_US_eq {RestRel} (ho : OpaqueRel RestRel) :
    Fl4SpecA64.MIN_BUDGET_US = Structures_A.MIN_BUDGET_US := by
  unfold Fl4SpecA64.MIN_BUDGET_US Structures_A.MIN_BUDGET_US
  rw [ho.kernelWCETUs_eq]; rfl
theorem MIN_BUDGET_eq {RestRel} (ho : OpaqueRel RestRel) :
    Fl4SpecA64.MIN_BUDGET = Structures_A.MIN_BUDGET := by
  unfold Fl4SpecA64.MIN_BUDGET Structures_A.MIN_BUDGET
  rw [kernelWCETTicks_eq ho]; rfl
theorem minSchedContextBits_eq : Fl4SpecA64.minSchedContextBits = Structures_A.min_sched_context_bits := rfl
theorem sizeofSchedContextT_eq : Fl4SpecA64.sizeofSchedContextT = Structures_A.sizeof_sched_context_t := rfl
theorem refillSizeBytes_eq : Fl4SpecA64.refillSizeBytes = Structures_A.refill_size_bytes := rfl
theorem maxNumRefills_eq (sz : Nat) :
    Fl4SpecA64.maxNumRefills sz = Structures_A.max_num_refills sz := rfl
theorem scSporadicFlag_eq : Fl4SpecA64.scSporadicFlag = Structures_A.sc_sporadic_flag := rfl
theorem defaultSchedContext_eq :
    Fl4SpecA64.defaultSchedContext = embSchedContext Structures_A.default_sched_context := rfl
theorem defaultReply_eq :
    Fl4SpecA64.defaultReply = embReply Structures_A.default_reply := rfl

theorem aobjOf_eq (ko : Structures_A.kernel_object) :
    Fl4SpecA64.aobjOf (embKernelObject ko) = (Structures_A.aobj_of ko).map embArchKobj := by
  cases ko <;> rfl

theorem wellFormedCnodeN_iff (n : Nat) (cs : List Bool → Option Structures_A.cap) :
    Structures_A.well_formed_cnode_n n cs = true ↔ Fl4SpecA64.wellFormedCnodeN n (embCnodeContents cs) := by
  unfold Structures_A.well_formed_cnode_n Fl4SpecA64.wellFormedCnodeN
  simp only [holEq_eq_true, holDom, Fl4SpecA64.dom, holCollect_eq, holSize_list]
  have hdom : {a | embCnodeContents cs a ≠ none} = {a | cs a ≠ none} := by
    ext x; simp [embCnodeContents]
  rw [hdom]

theorem validSchedContextSize_iff (n : Nat) :
    Structures_A.valid_sched_context_size n = true ↔ Fl4SpecA64.validSchedContextSize n := by
  unfold Structures_A.valid_sched_context_size Fl4SpecA64.validSchedContextSize
  simp [holLe_eq_true, HolOrd.leVal, minSchedContextBits_eq, untypedMaxBits_eq]; rfl

/-- Exact agreement of `objBits` on all non-Notification objects. -/
theorem objBits_eq_nonNtfn (ko : Structures_A.kernel_object) (h : ∀ n, ko ≠ .Notification n) :
    Fl4SpecA64.objBits (embKernelObject ko) = Structures_A.obj_bits ko := by
  cases ko with
  | Notification n => exact (h n rfl).elim
  | ArchObj ao => exact archKobjSize_eq ao
  | _ => rfl

/-- **Exact Delta Theorem #1b (`objBits` on Notification):** `6` vs `5`. -/
theorem objBits_ntfn_delta (n : Structures_A.notification) :
    Fl4SpecA64.objBits (embKernelObject (.Notification n)) = 6 ∧
    Structures_A.obj_bits (.Notification n) = 5 :=
  ⟨rfl, rfl⟩

/-- Exact agreement of `objSize` on all non-NotificationCap valid caps. -/
theorem objSize_eq_nonNtfn (c : Structures_A.cap)
    (h1 : ∀ r b rs, c ≠ .NotificationCap r b rs)
    (h2 : c ≠ .DomainCap ∧ c ≠ .SchedControlCap ∧ c ≠ .IRQControlCap ∧ ∀ i, c ≠ .IRQHandlerCap i) :
    Fl4SpecA64.objSize (embCap c) = Structures_A.obj_size c := by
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
    simp [Fl4SpecA64.objSize, Structures_A.obj_size, embCap, archObjSize_eq]; rfl

/-- **Exact Delta Theorem #1c (`objSize` on NotificationCap):** `64` (`1 <<< 6`) vs `32` (`1 <<< 5`). -/
theorem objSize_ntfn_delta (r b rs) :
    Fl4SpecA64.objSize (embCap (.NotificationCap r b rs)) = 64 ∧
    Structures_A.obj_size (.NotificationCap r b rs) = 32 :=
  ⟨rfl, rfl⟩

theorem aType_eq (ko : Structures_A.kernel_object) :
    Fl4SpecA64.aType (embKernelObject ko) = embAType (Structures_A.a_type ko) := by
  cases ko with
  | CNode sz cs =>
    unfold Fl4SpecA64.aType Structures_A.a_type
    simp only [embKernelObject, Structures_A.case_kernel_object, holIf_eq]
    by_cases h : Fl4SpecA64.wellFormedCnodeN sz (embCnodeContents cs)
    · simp [h, (wellFormedCnodeN_iff sz cs).mpr h, embAType]
    · have h' : Structures_A.well_formed_cnode_n sz cs ≠ true := fun hh => h ((wellFormedCnodeN_iff sz cs).mp hh)
      simp [h, h', embAType, cteLevelBits_eq, HolAdd.addVal]
  | SchedContext sc n =>
    unfold Fl4SpecA64.aType Structures_A.a_type
    simp only [embKernelObject, Structures_A.case_kernel_object, holIf_eq]
    by_cases h : Fl4SpecA64.validSchedContextSize n
    · simp [h, (validSchedContextSize_iff n).mpr h, embAType]
    · have h' : Structures_A.valid_sched_context_size n ≠ true := fun hh => h ((validSchedContextSize_iff n).mp hh)
      simp [h, h', embAType, minSchedContextBits_eq, HolAdd.addVal]
  | ArchObj ao =>
    simp [Fl4SpecA64.aType, Structures_A.a_type, Structures_A.case_kernel_object,
      embKernelObject, embAType, aaType_eq]
  | _ => rfl

theorem tcbCnodeIndex_eq (n : Nat) :
    Fl4SpecA64.tcbCnodeIndex n = Structures_A.tcb_cnode_index n := rfl

theorem zombieCteBits_eq (n : Option Nat) :
    Fl4SpecA64.zombieCteBits n = Structures_A.zombie_cte_bits n := by cases n <;> rfl

theorem objRefs_eq (c : Structures_A.cap) :
    Fl4SpecA64.objRefs (embCap c) = Structures_A.obj_refs c := by
  cases c with
  | ArchObjectCap a =>
    ext r; simp only [Fl4SpecA64.objRefs, Structures_A.obj_refs, embCap, aobjRef_eq]
    cases Arch_Structs_A.aobj_ref a <;> simp [holSetOption]
  | _ =>
    ext r; simp [Fl4SpecA64.objRefs, Structures_A.obj_refs, embCap, holInsert_eq, HolCompleteLattice.holBot]

theorem capBadge_eq (c : Structures_A.cap) :
    Fl4SpecA64.capBadge (embCap c) = Structures_A.cap_badge c := by
  cases c with
  | ArchObjectCap a => exact archCapBadge_eq a
  | _ => rfl

/-- Exact agreement of `tcbCnodeMap` on every index other than FL4's extra TCB slots 5 and 6. -/
theorem tcbCnodeMap_eq_nonExt (t : Structures_A.tcb) (idx : CnodeIndex)
    (h5 : idx ≠ tcbCnodeIndex 5) (h6 : idx ≠ tcbCnodeIndex 6) :
    Fl4SpecA64.tcbCnodeMap (embTcb t) idx = (Structures_A.tcb_cnode_map t idx).map embCap := by
  unfold Fl4SpecA64.tcbCnodeMap Structures_A.tcb_cnode_map
  simp only [tcbStage2Slot, tcbHighVSpaceSlot, holFunUpd, HolZero.zeroVal, HolOne.oneVal,
    HolNumeral.ofNatVal, ← tcbCnodeIndex_eq, Function.update, h5, h6, ↓reduceDIte]
  by_cases h4 : idx = tcbCnodeIndex 4; · subst h4; simp [embTcb]
  simp only [h4, ↓reduceDIte]
  by_cases h3 : idx = tcbCnodeIndex 3; · subst h3; simp [embTcb]
  simp only [h3, ↓reduceDIte]
  by_cases h2 : idx = tcbCnodeIndex 2; · subst h2; simp [embTcb]
  simp only [h2, ↓reduceDIte]
  by_cases h1 : idx = tcbCnodeIndex 1; · subst h1; simp [embTcb]
  simp only [h1, ↓reduceDIte]
  by_cases h0 : idx = tcbCnodeIndex 0; · subst h0; simp [embTcb]
  simp [h0]

/-- **Exact Delta Theorem #4a (`tcbCnodeMap` on slots 5 and 6):**
`Fl4SpecA64.tcbCnodeMap (embTcb t)` returns `some .nullCap` at slots 5 and 6,
whereas unmodified `Structures_A.tcb_cnode_map t` returns `none`. -/
theorem tcbCnodeMap_slots56_delta (t : Structures_A.tcb) :
    (Fl4SpecA64.tcbCnodeMap (embTcb t) (tcbCnodeIndex 5) = some .nullCap ∧
     Structures_A.tcb_cnode_map t (Structures_A.tcb_cnode_index 5) = none) ∧
    (Fl4SpecA64.tcbCnodeMap (embTcb t) (tcbCnodeIndex 6) = some .nullCap ∧
     Structures_A.tcb_cnode_map t (Structures_A.tcb_cnode_index 6) = none) := by
  have h56 : tcbCnodeIndex 5 ≠ tcbCnodeIndex 6 := by decide
  have h54 : tcbCnodeIndex 5 ≠ tcbCnodeIndex 4 := by decide
  have h53 : tcbCnodeIndex 5 ≠ tcbCnodeIndex 3 := by decide
  have h52 : tcbCnodeIndex 5 ≠ tcbCnodeIndex 2 := by decide
  have h51 : tcbCnodeIndex 5 ≠ tcbCnodeIndex 1 := by decide
  have h50 : tcbCnodeIndex 5 ≠ tcbCnodeIndex 0 := by decide
  have h64 : tcbCnodeIndex 6 ≠ tcbCnodeIndex 4 := by decide
  have h63 : tcbCnodeIndex 6 ≠ tcbCnodeIndex 3 := by decide
  have h62 : tcbCnodeIndex 6 ≠ tcbCnodeIndex 2 := by decide
  have h61 : tcbCnodeIndex 6 ≠ tcbCnodeIndex 1 := by decide
  have h60 : tcbCnodeIndex 6 ≠ tcbCnodeIndex 0 := by decide
  unfold Fl4SpecA64.tcbCnodeMap Structures_A.tcb_cnode_map
  simp only [tcbStage2Slot, tcbHighVSpaceSlot, holFunUpd, HolZero.zeroVal, HolOne.oneVal,
    HolNumeral.ofNatVal, ← tcbCnodeIndex_eq, Function.update]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [h56, embTcb, ExtTcb.default]
  · simp [h54, h53, h52, h51, h50]
  · simp [embTcb, ExtTcb.default]
  · simp [h64, h63, h62, h61, h60]

theorem capOf_eq_nonExt (ko : Structures_A.kernel_object) (idx : CnodeIndex)
    (h : (∀ t, ko ≠ .TCB t) ∨ (idx ≠ tcbCnodeIndex 5 ∧ idx ≠ tcbCnodeIndex 6)) :
    Fl4SpecA64.capOf (embKernelObject ko) idx = (Structures_A.cap_of ko idx).map embCap := by
  cases ko with
  | CNode sz cs => rfl
  | TCB t =>
    rcases h with hno | ⟨h5, h6⟩
    · exact (hno t rfl).elim
    · exact tcbCnodeMap_eq_nonExt t idx h5 h6
  | _ => rfl

theorem capTransferDataSize_eq : Fl4SpecA64.capTransferDataSize = Structures_A.cap_transfer_data_size := rfl
theorem msgMaxLength_eq : Fl4SpecA64.msgMaxLength = Structures_A.msg_max_length := rfl
theorem msgMaxExtraCaps_eq : Fl4SpecA64.msgMaxExtraCaps = Structures_A.msg_max_extra_caps := rfl
theorem maxIpcLength_eq : Fl4SpecA64.maxIpcLength = Structures_A.max_ipc_length := rfl
theorem msgAlignBits_eq : Fl4SpecA64.msgAlignBits = Structures_A.msg_align_bits := by
  have hmax : Fl4SpecA64.maxIpcLength = 128 := by
    simp [Fl4SpecA64.maxIpcLength, Fl4SpecA64.msgMaxLength, Fl4SpecA64.msgMaxExtraCaps,
      Fl4SpecA64.capTransferDataSize]
  have hmaxH : Structures_A.max_ipc_length = 128 := by rw [← maxIpcLength_eq, hmax]
  unfold Fl4SpecA64.msgAlignBits Structures_A.msg_align_bits holLeast
  have h1 : ∀ h : ∃ n, Fl4SpecA64.maxIpcLength ≤ 2 ^ n, Nat.find h = 7 := by
    intro h; rw [Nat.find_eq_iff, hmax]
    refine ⟨by omega, fun m hm => ?_⟩
    match m with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
    | n + 7 => omega
  have hex : ∃ n : Nat, holLe Structures_A.max_ipc_length (HolPow.powVal (HolNumeral.ofNatVal (α := Nat) 2) n) = true := by
    refine ⟨7, ?_⟩
    simp [holLe_eq_true, HolOrd.leVal, HolPow.powVal, HolNumeral.ofNatVal, hmaxH]
  have h2 : Nat.find hex = 7 := by
    rw [Nat.find_eq_iff]
    simp only [holLe_eq_true, HolOrd.leVal, HolPow.powVal, HolNumeral.ofNatVal, hmaxH]
    refine ⟨by simp, fun m hm => ?_⟩
    match m with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp
    | n + 7 => omega
  simp only [hex, ↓reduceDIte, h1, h2]
  rfl

end
end L4vRefA64.Equiv.Structures
