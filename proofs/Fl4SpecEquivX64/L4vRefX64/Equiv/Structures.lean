import L4vRefX64.Equiv.Machine

namespace L4vRefX64.Equiv.Structures

open L4vRefX64.Prim
open L4vRefX64.Spec
open L4vRefX64.Rel
open Fl4Spec
open Classical

noncomputable section

theorem cteLevelBits_eq : cteLevelBits = Arch_Structs_A.cte_level_bits := rfl
theorem untypedMaxBits_eq : untypedMaxBits = Arch_Structs_A.untyped_max_bits := rfl

theorem aaType_eq (ao : Arch_Structs_A.arch_kernel_obj) :
    Fl4Spec.aaType (embArchKobj ao) = embAAType (Arch_Structs_A.aa_type ao) := by
  cases ao with
  | DataPage device size => cases device <;> rfl
  | _ => rfl

theorem runnable_eq (ts : Structures_A.thread_state) :
    Fl4Spec.runnable (embThreadState ts) = Structures_A.runnable ts := by cases ts <;> rfl

theorem ipcQueuedThreadState_eq (ts : Structures_A.thread_state) :
    Fl4Spec.ipcQueuedThreadState (embThreadState ts) = Structures_A.ipc_queued_thread_state ts := by
  cases ts <;> rfl

theorem MIN_REFILLS_eq : Fl4Spec.MIN_REFILLS = Structures_A.MIN_REFILLS := rfl
theorem MIN_BUDGET_US_eq {RestRel} (ho : OpaqueRel RestRel) :
    Fl4Spec.MIN_BUDGET_US = Structures_A.MIN_BUDGET_US := by
  unfold Fl4Spec.MIN_BUDGET_US Structures_A.MIN_BUDGET_US
  rw [ho.kernelWCETUs_eq]; rfl
theorem minSchedContextBits_eq : Fl4Spec.minSchedContextBits = Structures_A.min_sched_context_bits := rfl
theorem sizeofSchedContextT_eq : Fl4Spec.sizeofSchedContextT = Structures_A.sizeof_sched_context_t := rfl
theorem refillSizeBytes_eq : Fl4Spec.refillSizeBytes = Structures_A.refill_size_bytes := rfl
theorem maxNumRefills_eq (sz : Nat) :
    Fl4Spec.maxNumRefills sz = Structures_A.max_num_refills sz := rfl
theorem scSporadicFlag_eq : Fl4Spec.scSporadicFlag = Structures_A.sc_sporadic_flag := rfl
theorem defaultSchedContext_eq :
    Fl4Spec.defaultSchedContext = embSchedContext Structures_A.default_sched_context := rfl
theorem defaultReply_eq :
    Fl4Spec.defaultReply = embReply Structures_A.default_reply := rfl

theorem aobjOf_eq (ko : Structures_A.kernel_object) :
    Fl4Spec.aobjOf (embKernelObject ko) = (Structures_A.aobj_of ko).map embArchKobj := by
  cases ko <;> rfl

theorem wellFormedCnodeN_iff (n : Nat) (cs : List Bool → Option Structures_A.cap) :
    Structures_A.well_formed_cnode_n n cs = true ↔ Fl4Spec.wellFormedCnodeN n (embCnodeContents cs) := by
  unfold Structures_A.well_formed_cnode_n Fl4Spec.wellFormedCnodeN
  simp only [holEq_eq_true, holDom, Fl4Spec.dom, holCollect_eq, holSize_list]
  have hdom : {a | embCnodeContents cs a ≠ none} = {a | cs a ≠ none} := by
    ext x; simp [embCnodeContents]
  rw [hdom]

theorem validSchedContextSize_iff (n : Nat) :
    Structures_A.valid_sched_context_size n = true ↔ Fl4Spec.validSchedContextSize n := by
  unfold Structures_A.valid_sched_context_size Fl4Spec.validSchedContextSize
  simp [holLe_eq_true, HolOrd.leVal, minSchedContextBits_eq, untypedMaxBits_eq]; rfl

/-- Exact agreement of `objBits` on all non-Notification objects. -/
theorem aType_eq (ko : Structures_A.kernel_object) :
    Fl4Spec.aType (embKernelObject ko) = embAType (Structures_A.a_type ko) := by
  cases ko with
  | CNode sz cs =>
    unfold Fl4Spec.aType Structures_A.a_type
    simp only [embKernelObject, Structures_A.case_kernel_object, holIf_eq]
    by_cases h : Fl4Spec.wellFormedCnodeN sz (embCnodeContents cs)
    · simp [h, (wellFormedCnodeN_iff sz cs).mpr h, embAType]
    · have h' : Structures_A.well_formed_cnode_n sz cs ≠ true := fun hh => h ((wellFormedCnodeN_iff sz cs).mp hh)
      simp [h, h', embAType, cteLevelBits_eq, HolAdd.addVal]
  | SchedContext sc n =>
    unfold Fl4Spec.aType Structures_A.a_type
    simp only [embKernelObject, Structures_A.case_kernel_object, holIf_eq]
    by_cases h : Fl4Spec.validSchedContextSize n
    · simp [h, (validSchedContextSize_iff n).mpr h, embAType]
    · have h' : Structures_A.valid_sched_context_size n ≠ true := fun hh => h ((validSchedContextSize_iff n).mp hh)
      simp [h, h', embAType, minSchedContextBits_eq, HolAdd.addVal]
  | ArchObj ao =>
    simp [Fl4Spec.aType, Structures_A.a_type, Structures_A.case_kernel_object,
      embKernelObject, embAType, aaType_eq]
  | _ => rfl

theorem tcbCnodeIndex_eq (n : Nat) :
    Fl4Spec.tcbCnodeIndex n = Structures_A.tcb_cnode_index n := rfl

theorem zombieCteBits_eq (n : Option Nat) :
    Fl4Spec.zombieCteBits n = Structures_A.zombie_cte_bits n := by cases n <;> rfl

theorem archTcbContextSet_eq (uc : MachineOps.user_context) (a : Arch_Structs_A.arch_tcb) :
    Fl4Spec.archTcbContextSet (embUserContext uc) (embArchTcb a) =
      embArchTcb (Arch_Structs_A.arch_tcb_context_set uc a) := rfl

theorem archTcbContextGet_eq (a : Arch_Structs_A.arch_tcb) :
    Fl4Spec.archTcbContextGet (embArchTcb a) = embUserContext (Arch_Structs_A.arch_tcb_context_get a) := rfl


theorem tcbCnodeMap_eq_nonExt (t : Structures_A.tcb) (idx : CnodeIndex)
    (h5 : idx ≠ tcbCnodeIndex 5) :
    Fl4Spec.tcbCnodeMap (embTcb t) idx = (Structures_A.tcb_cnode_map t idx).map embCap := by
  unfold Fl4Spec.tcbCnodeMap Structures_A.tcb_cnode_map
  simp only [holFunUpd, HolZero.zeroVal, HolOne.oneVal,
    HolNumeral.ofNatVal, ← tcbCnodeIndex_eq, Function.update, h5, ↓reduceDIte]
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

theorem isCnodeCap_eq (c : Structures_A.cap) :
    Fl4Spec.isCnodeCap (embCap c) = Structures_A.is_cnode_cap c := by
  cases c <;> rfl

theorem capOf_eq_nonExt (ko : Structures_A.kernel_object) (idx : CnodeIndex)
    (h : (∀ t, ko ≠ .TCB t) ∨ idx ≠ tcbCnodeIndex 5) :
    Fl4Spec.capOf (embKernelObject ko) idx = (Structures_A.cap_of ko idx).map embCap := by
  cases ko with
  | CNode sz cs => rfl
  | TCB t =>
    rcases h with hno | h5
    · exact (hno t rfl).elim
    · exact tcbCnodeMap_eq_nonExt t idx h5
  | _ => rfl

theorem epQueue_eq (ep : Structures_A.endpoint) :
    (embEndpoint ep).epQueue = Structures_A.endpoint.ep_queue ep := by cases ep <;> rfl

theorem ntfnQueue_eq (n : Structures_A.ntfn) :
    (embNtfn n).ntfnQueue = Structures_A.ntfn.ntfn_queue n := by cases n <;> rfl

theorem ntfnBadge_eq (b : Badge) :
    (embNtfn (.ActiveNtfn b)).ntfnBadge = Structures_A.ntfn.ntfn_badge (.ActiveNtfn b) := rfl

theorem defaultEp_eq : Fl4Spec.defaultEp = embEndpoint Structures_A.default_ep := rfl
theorem defaultNtfn_eq : Fl4Spec.defaultNtfn = embNtfn Structures_A.default_ntfn := rfl
theorem defaultNotification_eq :
    Fl4Spec.defaultNotification = embNotification Structures_A.default_notification := rfl

theorem replyObject_eq (ts : Structures_A.thread_state) :
    Fl4Spec.replyObject (embThreadState ts) = Structures_A.reply_object ts := by
  cases ts <;> rfl

theorem isBlockedOnReceive_iff (ts : Structures_A.thread_state) :
    Structures_A.is_blocked_on_receive ts = true ↔ Fl4Spec.isBlockedOnReceive (embThreadState ts) := by
  cases ts <;> simp [Structures_A.is_blocked_on_receive, Fl4Spec.isBlockedOnReceive, embThreadState]

theorem isBlockedOnSend_iff (ts : Structures_A.thread_state) :
    Structures_A.is_blocked_on_send ts = true ↔ Fl4Spec.isBlockedOnSend (embThreadState ts) := by
  cases ts <;> simp [Structures_A.is_blocked_on_send, Fl4Spec.isBlockedOnSend, embThreadState]

theorem isBlockedOnReply_iff (ts : Structures_A.thread_state) :
    Structures_A.is_blocked_on_reply ts = true ↔ Fl4Spec.isBlockedOnReply (embThreadState ts) := by
  cases ts <;> simp [Structures_A.is_blocked_on_reply, Fl4Spec.isBlockedOnReply, embThreadState]

theorem isBlockedOnNtfn_iff (ts : Structures_A.thread_state) :
    Structures_A.is_blocked_on_ntfn ts = true ↔ Fl4Spec.isBlockedOnNtfn (embThreadState ts) := by
  cases ts <;> simp [Structures_A.is_blocked_on_ntfn, Fl4Spec.isBlockedOnNtfn, embThreadState]


theorem messageInfoToData_eq (mi : Structures_A.message_info) :
    Fl4Spec.messageInfoToData (embMessageInfo mi) = Structures_A.message_info_to_data mi := by
  cases mi
  simp [Fl4Spec.messageInfoToData, Structures_A.message_info_to_data,
    embMessageInfo, holWordOr, holWordShiftl, HolNumeral.ofNatVal, BitVec.or_assoc]

theorem dataToMessageInfo_eq (w : Data) :
    Fl4Spec.dataToMessageInfo w = embMessageInfo (Structures_A.data_to_message_info w) := by
  unfold Fl4Spec.dataToMessageInfo Structures_A.data_to_message_info embMessageInfo
  simp only [holLet_eq, holIf_eq, holLt_eq_true, HolOrd.ltVal]
  rfl

theorem capTransferDataSize_eq : Fl4Spec.capTransferDataSize = Structures_A.cap_transfer_data_size := rfl
theorem msgMaxLength_eq : Fl4Spec.msgMaxLength = Structures_A.msg_max_length := rfl
theorem msgMaxExtraCaps_eq : Fl4Spec.msgMaxExtraCaps = Structures_A.msg_max_extra_caps := rfl
theorem maxIpcLength_eq : Fl4Spec.maxIpcLength = Structures_A.max_ipc_length := rfl

theorem msgAlignBits_eq : Fl4Spec.msgAlignBits = Structures_A.msg_align_bits := by
  have hmax : Fl4Spec.maxIpcLength = 128 := by
    simp [Fl4Spec.maxIpcLength, Fl4Spec.msgMaxLength, Fl4Spec.msgMaxExtraCaps,
      Fl4Spec.capTransferDataSize]
  have hmaxH : Structures_A.max_ipc_length = 128 := by rw [← maxIpcLength_eq, hmax]
  unfold Fl4Spec.msgAlignBits Structures_A.msg_align_bits holLeast
  have h1 : ∀ h : ∃ n, Fl4Spec.maxIpcLength ≤ 2 ^ n, Nat.find h = 7 := by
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

end L4vRefX64.Equiv.Structures
