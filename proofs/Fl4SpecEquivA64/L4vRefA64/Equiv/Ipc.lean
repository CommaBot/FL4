/-
Machine-checked equivalence between `L4vRefA64.Spec.Ipc_A` (extracted from
`l4v` `ASpec.Ipc_A`) and `Fl4SpecA64/Ipc.lean`.

Covers all `Ipc_A` definitions, including:
- **Delta #5 (`endTimeslice_runningVM_delta` & `patched_endTimeslice_equiv`)**:
  `Fl4SpecA64.endTimeslice` skips timeout faults when `curThread` is in the
  FL4 extension state `ThreadState.ext .runningVM`. Since `embThreadState`
  never produces `.ext _`, `end_timeslice_p` agrees identically with
  `Fl4SpecA64.endTimeslice` under `StateRel ∧ CurThreadIsTcb`, while
  `endTimeslice_runningVM_delta` witnesses the exact divergence on
  `ThreadState.ext .runningVM`.
- Composition of Delta #2 (`lookup_ipc_buffer_p`), Delta #3
  (`make_arch_fault_msg_p`), and Delta #4 (`lookup_cap_and_slot_p`,
  `get_receive_slots_p`, `cap_insert_p`) through `doIpcTransfer`, `sendIpc`,
  `receiveIpc`, `sendFaultIpc`, `handleTimeout`, `handleFault`,
  `doReplyTransfer`, `chargeBudget`, `checkBudget`, `checkBudgetRestart`.
- Unconditional equivalence of `getMessageInfo`, `removeRights`,
  `bufferCptrIndex`, `getExtraCptrs`, `getExtraCptr`, `setExtraBadge`,
  `handleFaultReply`, `sendIpcBlocked`, `isActive`, `completeSignal`,
  `doNbrecvFailedTransfer`, `isTimeoutFault`, `receiveIpcBlocked`,
  `updateWaitingNtfn`, `receiveBlocked`, `sendSignal`, `receiveSignalBlocked`,
  `receiveSignal`, `isValidTimeoutHandler`, `handleNoFault`, `refillResetRr`,
  and `invokeSchedControlConfigureFlags`.
-/
import Fl4SpecA64.Ipc
import L4vRefA64.Spec.Ipc_A
import L4vRefA64.Patched
import L4vRefA64.Equiv.Tcb
import L4vRefA64.Equiv.Schedule

namespace L4vRefA64.Equiv.Ipc

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Patched
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Invocations
open L4vRefA64.Equiv.Deterministic
open L4vRefA64.Equiv.KHeap
open L4vRefA64.Equiv.CSpaceAcc
open L4vRefA64.Equiv.ArchVCPU
open L4vRefA64.Equiv.ArchVSpace
open L4vRefA64.Equiv.TcbAcc
open L4vRefA64.Equiv.IpcCancel
open L4vRefA64.Equiv.SchedContext
open L4vRefA64.Equiv.CSpace
open L4vRefA64.Equiv.Tcb
open L4vRefA64.Equiv.Schedule
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

section
variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel (ser.exstRel (RestRel := RestRel))

private theorem holGets_mem {σ α : Type} (f : σ → α) (s s' : σ) (a : α)
    (h : (a, s') ∈ (holGets f s).1) : a = f s ∧ s' = s := by
  simpa [holGets] using h

private theorem holGetsThe_state_eq {σ α : Type} (f : σ → Option α) (s s' : σ) (a : α)
    (h : (a, s') ∈ (holGetsThe f s).1) : s' = s := by
  unfold holGetsThe at h
  cases hfs : f s <;> simp [hfs, holAssertOpt, holFail, holReturn] at h
  exact h.2

private theorem getsThe_state_eq {σ α : Type} (f : σ → Option α) (s s' : σ) (a : α)
    (h : (a, s') ∈ (NonDet.getsThe f s).1) : s' = s := by
  unfold NonDet.getsThe at h
  cases hfs : f s <;> simp [hfs, NonDet.assertOpt, NonDet.fail, NonDet.pure] at h
  exact h.2

private theorem isRoundRobin_state_eq (scPtr : ObjRef) (s s' : Structures_A.state ZH) (b : Bool)
    (h : (b, s') ∈ (Sporadic_A.is_round_robin scPtr s).1) : s' = s := by
  unfold Sporadic_A.is_round_robin KHeap_A.get_sched_context KHeap_A.get_object at h
  simp only [holBind, holReturn, Set.mem_singleton_iff] at h
  rcases h with ⟨⟨sc, s1⟩, ⟨⟨ko, s2⟩, hko, hcase⟩, rfl, rfl⟩
  have hs2 := holGetsThe_state_eq _ s s2 ko hko
  subst hs2
  cases ko <;> simp [Structures_A.case_kernel_object, holFail, holReturn] at hcase
  exact hcase.2

private theorem holAssert_false {σ : Type} : holAssert (σ := σ) false = holFail := by
  funext s
  apply Prod.ext
  · ext x; simp [holAssert, holFail]
  · simp [holAssert, holFail]

private theorem assert_false {σ : Type} : NonDet.assert (σ := σ) False = NonDet.fail := by
  funext s
  apply Prod.ext
  · ext x; simp [NonDet.assert, NonDet.fail]
  · simp [NonDet.assert, NonDet.fail]

private theorem mrel_bind_fail {αH αL βH βL : Type} {Rb : βH → βL → Prop}
    {fH : αH → HolNonDet (Structures_A.state ZH) βH} {fL : αL → SMonad ZL βL} :
    MRel SR Rb (holBind holFail fH) (NonDet.bind NonDet.fail fL) := by
  intro _ _ _
  exact ⟨by simp [holBind, NonDet.bind, holFail, NonDet.fail],
    fun _ _ h => by simp [holBind, holFail] at h,
    fun _ _ h => by simp [NonDet.bind, NonDet.fail] at h⟩

/-! ## Pure helpers -/

theorem removeRights_eq (rights : Set CapRights_A.rights) (cap : Structures_A.cap) :
    Fl4SpecA64.removeRights (embRightsSet rights) (embCap cap) =
      embCap (Ipc_A.remove_rights rights cap) := by
  have hdiff : ∀ (R : Set CapRights_A.rights),
      embRightsSet R \ embRightsSet rights = embRightsSet (HolSub.subVal R rights) := by
    intro R; ext r
    obtain ⟨rH, rfl⟩ : ∃ rH, r = embRights rH := ⟨unembRights r, (embRights_unemb r).symm⟩
    simp only [Set.mem_sdiff, embRightsSet_mem, HolSub.subVal]
  unfold Fl4SpecA64.removeRights Ipc_A.remove_rights
  cases cap with
  | ArchObjectCap ac =>
    cases ac with
    | FrameCap p r sz d m =>
      unfold Fl4SpecA64.capRightsUpdate Structures_A.cap_rights_update
        Fl4SpecA64.capRights Structures_A.cap_rights
      simp only [embCap, Structures_A.case_cap]
      change Cap.archObjectCap (Fl4SpecA64.acapRightsUpdate (embRightsSet r \ embRightsSet rights)
          (embArchCap (.FrameCap p r sz d m))) =
        Cap.archObjectCap (embArchCap (Arch_Structs_A.acap_rights_update (HolSub.subVal r rights)
          (.FrameCap p r sz d m)))
      rw [hdiff, acapRightsUpdate_eq]
    | _ =>
      simp only [embCap, embArchCap, Fl4SpecA64.capRightsUpdate, Structures_A.cap_rights_update,
        Structures_A.case_cap, Arch_Structs_A.case_arch_cap, 
        Fl4SpecA64.acapRightsUpdate, Arch_Structs_A.acap_rights_update]
  | EndpointCap _ _ R =>
    simp only [embCap, Fl4SpecA64.capRights, Structures_A.cap_rights, Structures_A.case_cap,
      hdiff, Fl4SpecA64.capRightsUpdate, Structures_A.cap_rights_update]
  | NotificationCap _ _ R =>
    simp only [embCap, Fl4SpecA64.capRights, Structures_A.cap_rights, Structures_A.case_cap,
      hdiff, Fl4SpecA64.capRightsUpdate, Structures_A.cap_rights_update]
    congr 1; ext r
    obtain ⟨rH, rfl⟩ : ∃ rH, r = embRights rH := ⟨unembRights r, (embRights_unemb r).symm⟩
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      embRightsSet_mem, HolSub.subVal, HolCompleteLattice.holBot, holInsert]
    cases rH <;> simp [embRights, Set.insert]
  | ReplyCap _ R =>
    simp only [embCap, Fl4SpecA64.capRights, Structures_A.cap_rights, Structures_A.case_cap,
      hdiff, Fl4SpecA64.capRightsUpdate, Structures_A.cap_rights_update]
    congr 1; ext r
    obtain ⟨rH, rfl⟩ : ∃ rH, r = embRights rH := ⟨unembRights r, (embRights_unemb r).symm⟩
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      embRightsSet_mem, HolSub.subVal, HolCompleteLattice.holSup, HolCompleteLattice.holBot, holInsert]
    cases rH <;> simp [embRights, Set.insert]
  | _ =>
    simp only [embCap, Fl4SpecA64.capRightsUpdate, Structures_A.cap_rights_update,
      Structures_A.case_cap]

theorem bufferCptrIndex_eq : Fl4SpecA64.bufferCptrIndex = Ipc_A.buffer_cptr_index := rfl

theorem isActive_eq (n : Structures_A.notification) :
    Fl4SpecA64.isActive (embNotification n) = Ipc_A.isActive n := by
  unfold Fl4SpecA64.isActive Ipc_A.isActive embNotification
  cases n.ntfn_obj <;> rfl

theorem isTimeoutFault_eq (f : ExceptionTypes_A.fault) :
    Fl4SpecA64.isTimeoutFault (embFault f) = Ipc_A.is_timeout_fault f := by
  unfold Fl4SpecA64.isTimeoutFault Ipc_A.is_timeout_fault embFault
  cases f <;> rfl

theorem receiveBlocked_eq (st : Structures_A.thread_state) :
    Fl4SpecA64.receiveBlocked (embThreadState st) = Ipc_A.receive_blocked st := by
  unfold Fl4SpecA64.receiveBlocked Ipc_A.receive_blocked embThreadState
  cases st <;> rfl

private theorem listRel_eq_refl {α : Type} : ∀ xs : List α, ListRel Eq xs xs
  | [] => ListRel.nil
  | _ :: tl => ListRel.cons rfl (listRel_eq_refl tl)

private theorem listRel_eq_eq {α : Type} {xs ys : List α} (h : ListRel Eq xs ys) : xs = ys := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => subst h1; exact congrArg _ ih

/-! ## Unconditional IPC helpers -/

theorem getMessageInfo_equiv (thread : ObjRef) :
    MRel SR (FunRel embMessageInfo)
      (Ipc_A.get_message_info thread) (Fl4SpecA64.getMessageInfo thread) := by
  unfold Ipc_A.get_message_info Fl4SpecA64.getMessageInfo
  refine mrel_bind (asUser_equiv (getRegister_equiv Machine_A.msg_info_register) thread)
    fun xH xL hx => ?_
  subst hx
  exact mrel_return (dataToMessageInfo_eq xH)

theorem getExtraCptrs_equiv (buf : Option ObjRef) (mi : Structures_A.message_info) :
    MRel SR (ListRel Eq)
      (Ipc_A.get_extra_cptrs buf mi) (Fl4SpecA64.getExtraCptrs buf (embMessageInfo mi)) := by
  cases buf with
  | none => exact mrel_return ListRel.nil
  | some b =>
    unfold Ipc_A.get_extra_cptrs Fl4SpecA64.getExtraCptrs
    simp only [holFunApp, embMessageInfo, bufferCptrIndex_eq]
    have hrange : holListUpt Ipc_A.buffer_cptr_index
        (HolAdd.addVal Ipc_A.buffer_cptr_index (holUnsigned mi.mi_extra_caps)) =
        List.range' Ipc_A.buffer_cptr_index
          (Ipc_A.buffer_cptr_index + Fl4SpecA64.unat mi.mi_extra_caps - Ipc_A.buffer_cptr_index) := by
      rfl
    rw [hrange]
    refine mrel_liftM (Ra := ListRel Eq) (Rb := ListRel Eq) ?_
      (mrel_mapM (fun nH nL hn => by subst hn; exact loadWordOffs_equiv b nH) (listRel_eq_refl _))
    intro wsH wsL hws
    rw [listRel_eq_eq hws]
    unfold holListMap
    have hmap : List.map Machine_A.data_to_cptr wsL = List.map Fl4SpecA64.dataToCptr wsL := by
      congr 1
    rw [hmap]
    exact listRel_eq_refl _

theorem getExtraCptr_equiv (buffer : ObjRef) (n : Nat) :
    MRel SR Eq
      (Ipc_A.get_extra_cptr buffer n) (Fl4SpecA64.getExtraCptr buffer n) := by
  unfold Ipc_A.get_extra_cptr Fl4SpecA64.getExtraCptr
  exact mrel_liftM (fun wH wL hw => by subst hw; exact (dataToCptr_eq wH).symm)
    (loadWordOffs_equiv buffer (n + Ipc_A.buffer_cptr_index))

theorem setExtraBadge_equiv (buffer badge : Word) (n : Nat) :
    MRel SR Eq
      (Ipc_A.set_extra_badge buffer badge n) (Fl4SpecA64.setExtraBadge buffer badge n) :=
  storeWordOffs_equiv buffer (Ipc_A.buffer_cptr_index + n) badge

theorem handleFaultReply_equiv (f : ExceptionTypes_A.fault) (thread label : Word)
    (msg : List Word) :
    MRel SR Eq
      (Ipc_A.handle_fault_reply f thread label msg)
      (Fl4SpecA64.handleFaultReply (embFault f) thread label msg) := by
  cases f with
  | CapFault _ _ _ => exact mrel_return rfl
  | UnknownSyscallException _ =>
    unfold Ipc_A.handle_fault_reply Fl4SpecA64.handleFaultReply embFault
    refine mrel_bind (archGetSanitiseRegisterInfo_equiv thread) fun tH tL ht => ?_; subst ht
    have hregs : ListRel (FunRel embRegister) MachineTypes.syscallMessage Fl4SpecA64.syscallMessage := by
      rw [syscallMessage_eq]
      induction MachineTypes.syscallMessage with
      | nil => exact ListRel.nil
      | cons _ _ ih => exact ListRel.cons rfl ih
    refine mrel_kbind (asUser_equiv (mrel_zipWithMx (Ra := FunRel embRegister) (Rb := Eq)
      (fun rH rL hr vH vL hv => by
        subst hr; subst hv
        rw [sanitiseRegister_eq tH rH vH]
        exact setRegister_equiv rH _) hregs (listRel_eq_refl msg)) thread) ?_
    exact mrel_return (by simp [holEq, HolZero.zeroVal])
  | UserException _ _ =>
    unfold Ipc_A.handle_fault_reply Fl4SpecA64.handleFaultReply embFault
    refine mrel_bind (archGetSanitiseRegisterInfo_equiv thread) fun tH tL ht => ?_; subst ht
    have hregs : ListRel (FunRel embRegister) MachineTypes.exceptionMessage Fl4SpecA64.exceptionMessage := by
      rw [exceptionMessage_eq]
      induction MachineTypes.exceptionMessage with
      | nil => exact ListRel.nil
      | cons _ _ ih => exact ListRel.cons rfl ih
    refine mrel_kbind (asUser_equiv (mrel_zipWithMx (Ra := FunRel embRegister) (Rb := Eq)
      (fun rH rL hr vH vL hv => by
        subst hr; subst hv
        rw [sanitiseRegister_eq tH rH vH]
        exact setRegister_equiv rH _) hregs (listRel_eq_refl msg)) thread) ?_
    exact mrel_return (by simp [holEq, HolZero.zeroVal])
  | Timeout _ =>
    unfold Ipc_A.handle_fault_reply Fl4SpecA64.handleFaultReply embFault
    refine mrel_bind (archGetSanitiseRegisterInfo_equiv thread) fun tH tL ht => ?_; subst ht
    have hregs : ListRel (FunRel embRegister) MachineTypes.timeoutMessage Fl4SpecA64.timeoutMessage := by
      rw [timeoutMessage_eq]
      induction MachineTypes.timeoutMessage with
      | nil => exact ListRel.nil
      | cons _ _ ih => exact ListRel.cons rfl ih
    refine mrel_kbind (asUser_equiv (mrel_zipWithMx (Ra := FunRel embRegister) (Rb := Eq)
      (fun rH rL hr vH vL hv => by
        subst hr; subst hv
        rw [sanitiseRegister_eq tH rH vH]
        exact setRegister_equiv rH _) hregs (listRel_eq_refl msg)) thread) ?_
    exact mrel_return (by simp [holEq, HolZero.zeroVal])
  | ArchFault af => exact handleArchFaultReply_equiv af thread label msg

theorem sendIpcBlocked_equiv (thread epptr badge : Word)
    (canGrant canGrantReply call : Bool) :
    MRel SR Eq
      (Ipc_A.send_ipc_blocked thread epptr badge canGrant canGrantReply call)
      (Fl4SpecA64.sendIpcBlocked thread epptr badge canGrant canGrantReply call) := by
  unfold Ipc_A.send_ipc_blocked Fl4SpecA64.sendIpcBlocked
  exact mrel_kbind (setThreadState_equiv thread (.BlockedOnSend epptr ⟨badge, canGrant, canGrantReply, call, ()⟩))
    (tcbEpAppend_equiv thread epptr false)

theorem completeSignal_equiv (hop : OpaqueRel RestRel) (ntfnptr tptr : ObjRef) :
    MRel SR Eq
      (Ipc_A.complete_signal ntfnptr tptr) (Fl4SpecA64.completeSignal ntfnptr tptr) := by
  unfold Ipc_A.complete_signal Fl4SpecA64.completeSignal
  refine mrel_bind (getNotification_equiv ntfnptr) fun nH nL hn => ?_; subst hn
  cases hobj : nH.ntfn_obj with
  | IdleNtfn => simp only [Structures_A.case_ntfn, embNotification, hobj]; exact mrel_fail
  | WaitingNtfn _ => simp only [Structures_A.case_ntfn, embNotification, hobj]; exact mrel_fail
  | ActiveNtfn badge =>
    simp only [Structures_A.case_ntfn, embNotification, hobj, holFunApp]
    refine mrel_kbind (asUser_equiv (setRegister_equiv Machine_A.badge_register badge) tptr) ?_
    refine mrel_kbind (setNotification_equiv ntfnptr
      (Structures_A.notification.ntfn_obj_update (holK .IdleNtfn) nH)) ?_
    refine mrel_kbind (maybeDonateSc_equiv hop tptr ntfnptr) ?_
    refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) tptr) fun scH scL hsc => ?_; subst hsc
    cases scH with
    | none => exact mrel_return rfl
    | some scp =>
      simp only [holMaybeM, NonDet.maybeM]
      refine mrel_bind (getSchedContext_equiv scp) fun sH' sL' hs' => ?_; subst hs'
      refine mrel_when (by simp [embSchedContext]) fun _ => ?_
      refine mrel_bind (getNtfnObjRef_equiv (fun _ => rfl) ntfnptr) fun nsH nsL hns => ?_; subst hns
      refine mrel_bind (mrel_gets fun _ _ hs => hs.curSc_eq.symm) fun csH csL hcs => ?_; subst hcs
      exact mrel_when (by simp [holConj_eq_true, holEq_eq_true, holNot_eq_true])
        fun _ => refillUnblockCheck_equiv scp

theorem doNbrecvFailedTransfer_equiv (thread : ObjRef) :
    MRel SR Eq
      (Ipc_A.do_nbrecv_failed_transfer thread) (Fl4SpecA64.doNbrecvFailedTransfer thread) := by
  unfold Ipc_A.do_nbrecv_failed_transfer Fl4SpecA64.doNbrecvFailedTransfer
  exact mrel_kbind (asUser_equiv (setRegister_equiv Machine_A.badge_register 0) thread) (mrel_return rfl)

theorem receiveIpcBlocked_equiv (isBlocking : Bool) (thread epptr : ObjRef)
    (reply : Option ObjRef) :
    MRel SR Eq
      (Ipc_A.receive_ipc_blocked isBlocking thread epptr reply)
      (Fl4SpecA64.receiveIpcBlocked isBlocking thread epptr reply) := by
  unfold Ipc_A.receive_ipc_blocked Fl4SpecA64.receiveIpcBlocked
  cases isBlocking with
  | false => exact doNbrecvFailedTransfer_equiv thread
  | true =>
    simp only [holIf_true, ↓reduceIte]
    refine mrel_kbind (setThreadState_equiv thread (.BlockedOnReceive epptr reply ⟨false, ()⟩)) ?_
    refine mrel_kbind (Ra := Eq) ?_ (tcbEpAppend_equiv thread epptr true)
    cases reply with
    | none => exact mrel_return rfl
    | some r => exact setReplyObjRef_equiv (fun _ _ => rfl) r (some thread)

theorem updateWaitingNtfn_equiv (hop : OpaqueRel RestRel)
    (ntfnptr : ObjRef) (queue : List ObjRef) (badge : Badge) :
    MRel SR Eq
      (Ipc_A.update_waiting_ntfn ntfnptr queue badge)
      (Fl4SpecA64.updateWaitingNtfn ntfnptr queue badge) := by
  cases queue with
  | nil =>
    unfold Ipc_A.update_waiting_ntfn Fl4SpecA64.updateWaitingNtfn
    simp only [holNot, holEq, decide_true, Bool.not_true, holAssert_false,
      ne_eq, not_true_eq_false, assert_false]
    exact mrel_bind_fail (αH := Unit) (αL := Unit) (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
  | cons dest rest =>
    unfold Ipc_A.update_waiting_ntfn Fl4SpecA64.updateWaitingNtfn
    refine mrel_kbind (mrel_assert (by simp [holNot_eq_true, holEq_eq_true])) ?_
    simp only [holHd, List.head?, the, holFunApp]
    refine mrel_bind (mrel_return (Ra := Eq) rfl) fun dH dL hd => ?_; subst hd
    refine mrel_kbind (tcbNtfnDequeue_equiv dH ntfnptr) ?_
    refine mrel_kbind (setThreadState_equiv dH .Running) ?_
    refine mrel_kbind (asUser_equiv (setRegister_equiv Machine_A.badge_register badge) dH) ?_
    refine mrel_kbind (maybeDonateSc_equiv hop dH ntfnptr) ?_
    refine mrel_bind (mrel_gets fun _ _ hs => (schedulable_eq hs dH).symm) fun scH scL hsc => ?_; subst hsc
    refine mrel_kbind (mrel_when (by simp) fun _ => possibleSwitchTo_equiv hop dH) ?_
    refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) dH) fun soH soL hso => ?_; subst hso
    exact ifSporadicCurScTestRefillUnblockCheck_equiv soH

theorem sendSignal_equiv (hop : OpaqueRel RestRel) (ntfnptr : ObjRef) (badge : Badge) :
    MRel SR Eq
      (Ipc_A.send_signal ntfnptr badge) (Fl4SpecA64.sendSignal ntfnptr badge) := by
  unfold Ipc_A.send_signal Fl4SpecA64.sendSignal
  refine mrel_bind (getNotification_equiv ntfnptr) fun nH nL hn => ?_; subst hn
  simp only [holCaseProd_eq, embNotification]
  cases hobj : nH.ntfn_obj with
  | IdleNtfn =>
    simp only [Structures_A.case_ntfn, embNtfn, holFunApp]
    cases hbt : nH.ntfn_bound_tcb with
    | none =>
      simp only [holCaseOption]
      have hn' : Fl4SpecA64.ntfnObjUpdate (fun _ => .activeNtfn badge)
          { ntfnObj := .idleNtfn, ntfnBoundTcb := none, ntfnSc := nH.ntfn_sc } =
          embNotification (Structures_A.notification.ntfn_obj_update (holK (.ActiveNtfn badge)) nH) := by
        simp [Fl4SpecA64.ntfnObjUpdate, embNotification, embNtfn, Structures_A.notification.ntfn_obj_update, holK, hbt]
      rw [hn']
      exact setNotification_equiv ntfnptr
        (Structures_A.notification.ntfn_obj_update (holK (.ActiveNtfn badge)) nH)
    | some tcb =>
      simp only [holCaseOption]
      refine mrel_bind (getThreadState_equiv tcb) fun stH stL hst => ?_; subst hst
      refine mrel_if (by rw [receiveBlocked_eq]) (fun _ => ?_) (fun _ => by
        have hn' : Fl4SpecA64.ntfnObjUpdate (fun _ => .activeNtfn badge)
            { ntfnObj := .idleNtfn, ntfnBoundTcb := some tcb, ntfnSc := nH.ntfn_sc } =
            embNotification (Structures_A.notification.ntfn_obj_update (holK (.ActiveNtfn badge)) nH) := by
          simp [Fl4SpecA64.ntfnObjUpdate, embNotification, embNtfn, Structures_A.notification.ntfn_obj_update, holK, hbt]
        rw [hn']
        exact setNotification_equiv ntfnptr
          (Structures_A.notification.ntfn_obj_update (holK (.ActiveNtfn badge)) nH))
      refine mrel_kbind (cancelIpc_equiv tcb) ?_
      refine mrel_kbind (setThreadState_equiv tcb .Running) ?_
      refine mrel_kbind (asUser_equiv (setRegister_equiv Machine_A.badge_register badge) tcb) ?_
      refine mrel_kbind (maybeDonateSc_equiv hop tcb ntfnptr) ?_
      refine mrel_bind (mrel_gets fun _ _ hs => (schedulable_eq hs tcb).symm) fun scH scL hsc => ?_; subst hsc
      refine mrel_kbind (mrel_when (by simp) fun _ => possibleSwitchTo_equiv hop tcb) ?_
      refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) tcb) fun soH soL hso => ?_; subst hso
      exact ifSporadicCurScTestRefillUnblockCheck_equiv soH
  | WaitingNtfn queue =>
    simp only [Structures_A.case_ntfn, embNtfn]
    exact updateWaitingNtfn_equiv hop ntfnptr queue badge
  | ActiveNtfn badge' =>
    simp only [Structures_A.case_ntfn, embNtfn, holFunApp]
    have hcomb : Fl4SpecA64.combineNtfnBadges badge badge' = Machine_A.combine_ntfn_badges badge badge' := rfl
    have hn' : Fl4SpecA64.ntfnObjUpdate (fun _ => .activeNtfn (Fl4SpecA64.combineNtfnBadges badge badge'))
        { ntfnObj := .activeNtfn badge', ntfnBoundTcb := nH.ntfn_bound_tcb, ntfnSc := nH.ntfn_sc } =
        embNotification (Structures_A.notification.ntfn_obj_update
          (holK (.ActiveNtfn (Machine_A.combine_ntfn_badges badge badge'))) nH) := by
      simp [Fl4SpecA64.ntfnObjUpdate, embNotification, embNtfn, Structures_A.notification.ntfn_obj_update, holK, hcomb]
    rw [hn']
    exact setNotification_equiv ntfnptr
      (Structures_A.notification.ntfn_obj_update (holK (.ActiveNtfn (Machine_A.combine_ntfn_badges badge badge'))) nH)

theorem receiveSignalBlocked_equiv (hop : OpaqueRel RestRel)
    (thread ntfnptr : ObjRef) (isBlocking : Bool) :
    MRel SR Eq
      (Ipc_A.receive_signal_blocked thread ntfnptr isBlocking)
      (Fl4SpecA64.receiveSignalBlocked thread ntfnptr isBlocking) := by
  unfold Ipc_A.receive_signal_blocked Fl4SpecA64.receiveSignalBlocked
  cases isBlocking with
  | false => exact doNbrecvFailedTransfer_equiv thread
  | true =>
    simp only [holIf_true, ↓reduceIte]
    refine mrel_kbind (setThreadState_equiv thread (.BlockedOnNotification ntfnptr)) ?_
    exact mrel_kbind (tcbNtfnAppend_equiv thread ntfnptr) (maybeReturnSc_equiv hop ntfnptr thread)

theorem receiveSignal_equiv (hop : OpaqueRel RestRel)
    (thread : ObjRef) (cap : Structures_A.cap) (isBlocking : Bool) :
    MRel SR Eq
      (Ipc_A.receive_signal thread cap isBlocking)
      (Fl4SpecA64.receiveSignal thread (embCap cap) isBlocking) := by
  unfold Ipc_A.receive_signal Fl4SpecA64.receiveSignal
  cases cap with
  | NotificationCap np _ _ =>
    simp only [Structures_A.case_cap, embCap]
    refine mrel_bind (mrel_return (Ra := Eq) rfl) fun npH npL hnp => ?_; subst hnp
    refine mrel_bind (getNotification_equiv npH) fun nH nL hn => ?_; subst hn
    cases hobj : nH.ntfn_obj with
    | ActiveNtfn badge =>
      simp only [Structures_A.case_ntfn, embNotification, hobj, holFunApp]
      refine mrel_kbind (asUser_equiv (setRegister_equiv Machine_A.badge_register badge) thread) ?_
      refine mrel_kbind (setNotification_equiv npH
        (Structures_A.notification.ntfn_obj_update (holK .IdleNtfn) nH)) ?_
      refine mrel_kbind (maybeDonateSc_equiv hop thread npH) ?_
      refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) thread) fun soH soL hso => ?_; subst hso
      exact ifSporadicCurScTestRefillUnblockCheck_equiv soH
    | IdleNtfn =>
      simp only [Structures_A.case_ntfn, embNotification, hobj]
      exact receiveSignalBlocked_equiv hop thread npH isBlocking
    | WaitingNtfn _ =>
      simp only [Structures_A.case_ntfn, embNotification, hobj]
      exact receiveSignalBlocked_equiv hop thread npH isBlocking
  | _ =>
    simp only [Structures_A.case_cap, embCap]
    exact mrel_bind_fail

theorem isValidTimeoutHandler_equiv (tptr : ObjRef) :
    MRel SR Eq
      (Ipc_A.is_valid_timeout_handler tptr) (Fl4SpecA64.isValidTimeoutHandler tptr) := by
  unfold Ipc_A.is_valid_timeout_handler Fl4SpecA64.isValidTimeoutHandler
  refine mrel_bind (mrel_return (Ra := fun x y => x = Tcb_A.get_tcb_timeout_handler_ptr tptr ∧ y = x)
    ⟨rfl, (getTcbTimeoutHandlerPtr_eq tptr).symm⟩) fun slH slL ⟨h1, h2⟩ => ?_; subst h1; subst h2
  have hnonExt : NonExtTcbSlot (Tcb_A.get_tcb_timeout_handler_ptr tptr).2 := by
    simp only [NonExtTcbSlot, Tcb_A.get_tcb_timeout_handler_ptr, Structures_A.tcb_cnode_index]
    decide
  refine mrel_bind (getCap_equiv_nonExt _ hnonExt) fun cH cL hc => ?_; subst hc
  exact mrel_return (isEpCap_eq cH).symm

theorem handleNoFault_equiv (tptr : ObjRef) :
    MRel SR Eq (Ipc_A.handle_no_fault tptr) (Fl4SpecA64.handleNoFault tptr) :=
  setThreadState_equiv tptr .Inactive

theorem refillResetRr_equiv (cscPtr : ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hne : HasNonEmptyRefills cscPtr sH) :
    MRelStep SR Eq
      (Ipc_A.refill_reset_rr cscPtr sH) (Fl4SpecA64.refillResetRr cscPtr sL) := by
  unfold Ipc_A.refill_reset_rr Fl4SpecA64.refillResetRr
  refine mrelStep_bind_mem (getRefillHead_equiv cscPtr sH sL hs) fun hdH hdL hhd s1H s1L hs1 hm1 => ?_
  subst hhd
  have hs1eq : s1H = sH := holGetsThe_state_eq _ sH s1H hdH hm1
  subst s1H
  refine mrelStep_bind_mem (getRefillTail_equiv cscPtr sH s1L hs1) fun tlH tlL htl s2H s2L hs2 hm2 => ?_
  subst htl
  have hs2eq : s2H = sH := holGetsThe_state_eq _ sH s2H tlH hm2
  subst s2H
  have hhd_upd := updateRefillHd_equiv_nonEmpty (RestRel := RestRel) (ZH := ZH) (ZL := ZL) cscPtr
    (fH := Structures_A.refill.r_amount_update fun _ => HolAdd.addVal hdH.r_amount tlH.r_amount)
    (fL := fun hd => { hd with rAmount := hdH.r_amount + tlH.r_amount })
    (fun _ => rfl) sH s2L ⟨hs2, hne⟩
  have hfull : MRelStep (fun sH sL => SR sH sL ∧ HasNonEmptyRefills cscPtr sH) Eq
      (holBind (Sporadic_A.update_refill_hd cscPtr (Structures_A.refill.r_amount_update fun _ => HolAdd.addVal hdH.r_amount tlH.r_amount))
        (holKBind (SchedContext_A.update_refill_tl cscPtr (Structures_A.refill.r_amount_update fun _ => 0))) sH)
      ((do
        Fl4SpecA64.updateRefillHd cscPtr fun hd => { hd with rAmount := hdH.r_amount + tlH.r_amount }
        Fl4SpecA64.updateRefillTl cscPtr fun r => { r with rAmount := 0 }) s2L) :=
    mrelStep_bind hhd_upd fun _ _ _ s3H s3L ⟨hs3, hne3⟩ =>
      updateRefillTl_equiv_nonEmpty (RestRel := RestRel) (ZH := ZH) (ZL := ZL) cscPtr
        (fH := Structures_A.refill.r_amount_update fun _ => 0)
        (fL := fun r => { r with rAmount := 0 })
        (fun _ => rfl) s3H s3L ⟨hs3, hne3⟩
  exact ⟨hfull.1,
    fun aH sH' hm => let ⟨aL, sL', hm', ha, hs'⟩ := hfull.2.1 aH sH' hm; ⟨aL, sL', hm', ha, hs'.1⟩,
    fun aL sL' hm => let ⟨aH, sH', hm', ha, hs'⟩ := hfull.2.2 aL sL' hm; ⟨aH, sH', hm', ha, hs'.1⟩⟩

/-- State-indexed, run-guarded safety predicate for `invoke_sched_control_configure_flags`. -/
def InvokeSchedControlSafe (iv : Invocations_A.sched_control_invocation)
    (sH : Structures_A.state ZH) : Prop :=
  match iv with
  | .InvokeSchedControlConfigureFlags scPtr budget period _ _ _ =>
    ∀ sc s1, (sc, s1) ∈ (KHeap_A.get_sched_context scPtr sH).1 →
      (sc.sc_tcb ≠ none →
        ∀ tp s3, (tp, s3) ∈ (holAssertOpt sc.sc_tcb s1).1 →
          ∀ s4, ((), s4) ∈ (KHeap_A.tcb_release_remove tp s3).1 →
            ∀ s5, ((), s5) ∈ (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_dequeue tp s4).1 →
              s5.cur_sc = scPtr → CommitTimeSafe s5) ∧
      (period ≠ budget →
        ∀ s2, ((), s2) ∈ (holWhen (holNot (holEq sc.sc_tcb none))
          (holBind (holAssertOpt sc.sc_tcb) fun tcb_ptr =>
            holBind (KHeap_A.tcb_release_remove tcb_ptr) (holKBind
              (holBind (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_dequeue tcb_ptr) (holKBind
                (holBind (holGets fun s => s.cur_sc) fun cur_sc =>
                  holWhen (holEq cur_sc scPtr) SchedContext_A.commit_time))))) s1).1 →
          ∀ sc2 n, s2.kheap scPtr = some (.SchedContext sc2 n) → sc2.sc_refills ≠ [])

theorem invokeSchedControlConfigureFlags_equiv (hop : OpaqueRel RestRel)
    (iv : Invocations_A.sched_control_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : InvokeSchedControlSafe iv sH) :
    MRelStep SR Eq
      (Ipc_A.invoke_sched_control_configure_flags iv sH)
      (Fl4SpecA64.invokeSchedControlConfigureFlags (embSchedControlInv iv) sL) := by
  cases iv with
  | InvokeSchedControlConfigureFlags scPtr budget period mrefills badge flag =>
    unfold Ipc_A.invoke_sched_control_configure_flags Fl4SpecA64.invokeSchedControlConfigureFlags
    simp only [Invocations_A.case_sched_control_invocation, embSchedControlInv]
    refine mrelStep_bind_mem (getSchedContext_equiv scPtr sH sL hs) fun scH scL hsc s1H s1L hs1 hm1 => ?_
    subst hsc
    obtain ⟨hcommit1, hrefills1⟩ := hsafe scH s1H hm1
    have hstep1 : MRelStep SR Eq
        (holFunApp (holWhen (holNot (holEq scH.sc_tcb none)))
          (holBind (holFunApp holAssertOpt scH.sc_tcb) fun tcb_ptr =>
            holBind (KHeap_A.tcb_release_remove tcb_ptr) (holKBind
              (holBind (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_dequeue tcb_ptr) (holKBind
                (holBind (holGets fun s => s.cur_sc) fun cur_sc =>
                  holFunApp (holWhen (holEq cur_sc scPtr)) SchedContext_A.commit_time))))) s1H)
        ((NonDet.when (scH.sc_tcb ≠ none) do
          let tcbPtr ← NonDet.assertOpt scH.sc_tcb
          Fl4SpecA64.tcbReleaseRemove tcbPtr
          Fl4SpecA64.tcbSchedAction Fl4SpecA64.tcbSchedDequeue tcbPtr
          let curSc ← NonDet.gets fun s : State ZL => s.curSc
          NonDet.when (curSc = scPtr) Fl4SpecA64.commitTime) s1L) := by
      by_cases hnt : scH.sc_tcb ≠ none
      · have hntH : holNot (holEq scH.sc_tcb none) = true := by simp [holNot_eq_true, holEq_eq_true, hnt]
        simp only [holFunApp, holWhen, NonDet.when, hntH, ite_true, ite_eq_left hnt]
        have haOpt : MRel SR Eq (holAssertOpt scH.sc_tcb) (NonDet.assertOpt scH.sc_tcb) :=
          mrel_assertOpt (by cases scH.sc_tcb <;> simp [OptRel])
        refine mrelStep_bind_mem (haOpt s1H s1L hs1)
          fun tpH tpL htp s3H s3L hs3 hm3 => ?_; subst htp
        refine mrelStep_bind_mem (tcbReleaseRemove_equiv tpH s3H s3L hs3)
          fun u4 _ _ s4H s4L hs4 hm4 => ?_; cases u4
        refine mrelStep_bind_mem (tcbSchedAction_equiv tcbSchedDequeue_eq tpH s4H s4L hs4)
          fun u5 _ _ s5H s5L hs5 hm5 => ?_; cases u5
        refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curSc_eq.symm) s5H s5L hs5)
          fun csH csL hcs s6H s6L hs6 hm6 => ?_; subst hcs
        obtain ⟨hcs0, hs6eq⟩ := holGets_mem _ s5H s6H csH hm6; subst s6H; subst csH
        by_cases hcsEq : s5H.cur_sc = scPtr
        · simp only [hcsEq, holEq, decide_true, ↓reduceIte]
          exact commitTime_equiv hop hs6 (hcommit1 hnt tpH s3H hm3 s4H hm4 s5H hm5 hcsEq)
        · simp only [hcsEq, holEq, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact mrel_return rfl s5H s6L hs6
      · have hntH : holNot (holEq scH.sc_tcb none) = false := by
          cases h : scH.sc_tcb
          · simp [holNot, holEq]
          · exact absurd (by simp [h]) hnt
        simp only [holFunApp, holWhen, NonDet.when, hntH, hnt, Bool.false_eq_true, ↓reduceIte]
        exact mrel_return rfl s1H s1L hs1
    refine mrelStep_bind_mem hstep1 fun u2 _ _ s2H s2L hs2 hm2 => ?_
    cases u2
    have htail : ∀ s3H s3L, SR s3H s3L → MRelStep SR Eq
        ((holBind (holFunApp (holWhen (holNot (holEq scH.sc_tcb none)))
          (holBind (SchedContext_A.sched_context_resume scPtr) (holKBind
            (holBind (holFunApp holAssertOpt scH.sc_tcb) fun tcb_ptr =>
              holBind (KHeap_A.get_thread_state tcb_ptr) fun st =>
                holBind (holGets fun s => s.cur_thread) fun ct =>
                  holIf (holEq tcb_ptr ct) KHeap_A.reschedule_required
                    (holFunApp (holWhen (Structures_A.runnable st)) (KHeap_A.possible_switch_to tcb_ptr)))))) (holKBind
          (holBind (KHeap_A.set_sc_obj_ref Structures_A.sched_context.sc_badge_update scPtr badge) (holKBind
            (KHeap_A.set_sc_obj_ref Structures_A.sched_context.sc_sporadic_update scPtr
              (holWordBit flag Structures_A.sc_sporadic_flag)))))) s3H)
        ((do
          NonDet.when (scH.sc_tcb ≠ none) do
            Fl4SpecA64.schedContextResume scPtr
            let tcbPtr ← NonDet.assertOpt scH.sc_tcb
            let st ← Fl4SpecA64.getThreadState tcbPtr
            let ct ← NonDet.gets fun s : State ZL => s.curThread
            if tcbPtr = ct then Fl4SpecA64.rescheduleRequired
            else NonDet.when (Fl4SpecA64.runnable st) (Fl4SpecA64.possibleSwitchTo tcbPtr)
          Fl4SpecA64.setScObjRef Fl4SpecA64.scBadgeUpdate scPtr badge
          Fl4SpecA64.setScObjRef Fl4SpecA64.scSporadicUpdate scPtr
            (Fl4SpecA64.testBit flag Fl4SpecA64.scSporadicFlag)) s3L) := by
      intro s3H s3L hs3
      refine mrelStep_bind (mrel_when (by simp [holNot_eq_true, holEq_eq_true]) (fun _ => by
        refine mrel_kbind (schedContextResume_equiv hop scPtr) ?_
        refine mrel_bind (mrel_assertOpt (Ra := Eq) (by cases scH.sc_tcb <;> simp [OptRel])) fun tpH tpL htp => ?_; subst htp
        refine mrel_bind (getThreadState_equiv tpH) fun stH stL hst => ?_; subst hst
        refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun ctH ctL hct => ?_; subst hct
        exact mrel_if (by simp [holEq_eq_true]) (fun _ => rescheduleRequired_equiv hop)
          (fun _ => mrel_when (by rw [runnable_eq]) fun _ => possibleSwitchTo_equiv hop tpH)) s3H s3L hs3)
        fun _ _ _ s4H s4L hs4 => ?_
      refine mrelStep_bind (setScObjRef_equiv (fun _ _ => rfl) scPtr badge s4H s4L hs4)
        fun _ _ _ s5H s5L hs5 => ?_
      have hbit : Fl4SpecA64.testBit flag Fl4SpecA64.scSporadicFlag =
          holWordBit flag Structures_A.sc_sporadic_flag := rfl
      rw [hbit]
      exact setScObjRef_equiv (fun _ _ => rfl) scPtr _ s5H s5L hs5
    by_cases hpb : period = budget
    · have hpbH : holEq period budget = true := by simp [holEq_eq_true, hpb]
      rw [hpbH, holIf_true]
      simp only [hpb, ↓reduceIte]
      exact mrelStep_bind (refillNew_equiv scPtr Structures_A.MIN_REFILLS budget 0 s2H s2L hs2)
        fun _ _ _ s3H s3L hs3 => htail s3H s3L hs3
    · have hpbH : holEq period budget = false := Bool.eq_false_iff.mpr (by simpa [holEq_eq_true])
      rw [hpbH, holIf_false]
      simp only [hpb, ↓reduceIte]
      rw [KHeap.holBind_assoc]
      refine mrelStep_bind_mem (getScActive_equiv scPtr s2H s2L hs2) fun aH aL ha s3H s3L hs3 hm3 => ?_; subst ha
      have hs3eq : s3H = s2H := holGetsThe_state_eq _ s2H s3H aH hm3
      subst s3H
      have hsc3 : ∃ sc n, s2H.kheap scPtr = some (.SchedContext sc n) := by
        unfold KHeap_A.get_sc_active holGetsThe KHeap_A.read_sc_active
          KHeap_A.read_sched_context KHeap_A.read_object at hm3
        cases hkh : s2H.kheap scPtr with
        | none => simp [hkh, holSwp, holOBind, holAssertOpt, holFail] at hm3
        | some k =>
          cases k with
          | SchedContext sc n => exact ⟨sc, n, rfl⟩
          | _ => simp [hkh, holSwp, holOBind, holOFail, Structures_A.case_kernel_object, holAssertOpt, holFail] at hm3
      by_cases hat : aH = true ∧ scH.sc_tcb ≠ none
      · have hatH : holConj aH (holNot (holEq scH.sc_tcb none)) = true := by
          simp [holConj_eq_true, holNot_eq_true, holEq_eq_true, hat]
        have hatL : aH = true ∧ (embSchedContext scH).scTcb ≠ none := hat
        rw [hatH, holIf_true, ite_eq_left hatL]
        simp only [holFunApp]
        rw [KHeap.holBind_assoc]
        refine mrelStep_bind_mem (mrel_assertOpt (Ra := Eq) (oH := scH.sc_tcb) (oL := (embSchedContext scH).scTcb)
            (by dsimp only [embSchedContext]; cases scH.sc_tcb <;> simp [OptRel]) s2H s3L hs3)
          fun tpH tpL htp s4H s4L hs4 hm4 => ?_; subst htp
        have hs4eq : s4H = s2H := by
          cases hopt : scH.sc_tcb with
          | none => simp [hopt, holAssertOpt, holFail] at hm4
          | some _ => simp [hopt, holAssertOpt, holReturn] at hm4; exact hm4.2
        subst s4H
        rw [KHeap.holBind_assoc]
        refine mrelStep_bind_mem (getThreadState_equiv tpH s2H s4L hs4) fun stH stL hst s5H s5L hs5 hm5 => ?_; subst hst
        have hs5eq : s5H = s2H := by
          unfold KHeap_A.get_thread_state KHeap_A.thread_get KHeap_A.get_tcb at hm5
          simp only [holBind, holReturn, holFunApp, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm5
          rcases hm5 with ⟨⟨_, sA⟩, hgt, _, hsA⟩
          rw [hsA]
          exact holGetsThe_state_eq _ s2H sA _ hgt
        subst s5H
        by_cases hrun : Structures_A.runnable stH = true
        · have hrunL : Fl4SpecA64.runnable (embThreadState stH) = true := by rw [runnable_eq, hrun]
          rw [hrun, holIf_true]
          simp only [hrunL, ↓reduceIte]
          have hne5 : HasNonEmptyRefills scPtr s2H := by
            rcases hsc3 with ⟨sc, n, hkh⟩
            exact ⟨sc, n, hkh, hrefills1 hpb s2H hm2 sc n hkh⟩
          have h := refillUpdate_equiv_nonEmpty (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
            scPtr period budget mrefills s2H s5L ⟨hs5, hne5⟩
          refine mrelStep_bind ⟨h.1,
            fun aH' sH' hm => let ⟨aL', sL', hm', ha', hs'⟩ := h.2.1 aH' sH' hm; ⟨aL', sL', hm', ha', hs'.1⟩,
            fun aL' sL' hm => let ⟨aH', sH', hm', ha', hs'⟩ := h.2.2 aL' sL' hm; ⟨aH', sH', hm', ha', hs'.1⟩⟩
            fun _ _ _ s6H s6L hs6 => htail s6H s6L hs6
        · have hrunF : Structures_A.runnable stH = false := Bool.eq_false_iff.mpr hrun
          have hrunLF : Fl4SpecA64.runnable (embThreadState stH) = false := by rw [runnable_eq, hrunF]
          rw [hrunF, holIf_false]
          simp only [hrunLF, Bool.false_eq_true, ↓reduceIte]
          exact mrelStep_bind (refillNew_equiv scPtr mrefills budget period s2H s5L hs5)
            fun _ _ _ s6H s6L hs6 => htail s6H s6L hs6
      · have hatH : holConj aH (holNot (holEq scH.sc_tcb none)) = false :=
          Bool.eq_false_iff.mpr (by simpa [holConj_eq_true, holNot_eq_true, holEq_eq_true] using hat)
        have hatL : ¬(aH = true ∧ (embSchedContext scH).scTcb ≠ none) := hat
        rw [hatH, holIf_false, ite_eq_right hatL]
        exact mrelStep_bind (refillNew_equiv scPtr mrefills budget period s2H s3L hs3)
          fun _ _ _ s4H s4L hs4 => htail s4H s4L hs4

/-! ## Patched IPC operations (composing Deltas #2, #3, #4) -/

def lookup_extra_caps_p (thread : ObjRef) (buffer : Option Word)
    (mi : Structures_A.message_info) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.fault (List (Structures_A.cap × CslotPtr))) :=
  holBindE (holLiftE (Ipc_A.get_extra_cptrs buffer mi)) fun cptrs =>
    holMapME (fun cptr =>
      Exceptions_A.cap_fault_on_failure (holOfBl (w := 64) cptr) false
        (lookup_cap_and_slot_p thread cptr)) cptrs

theorem patched_lookupExtraCaps_equiv (thread : ObjRef) (buffer : Option Word)
    (mi : Structures_A.message_info) :
    MRelE SR (FunRel embFault) (ListRel (ProdRel (FunRel embCap) Eq))
      (lookup_extra_caps_p thread buffer mi)
      (Fl4SpecA64.lookupExtraCaps thread buffer (embMessageInfo mi)) := by
  unfold lookup_extra_caps_p Fl4SpecA64.lookupExtraCaps
  refine mrele_bindE (mrele_liftE (getExtraCptrs_equiv buffer mi)) fun csH csL hcs => ?_
  rw [listRel_eq_eq hcs]
  exact mrele_mapME (fun cH cL hc => by
    subst hc
    exact capFaultOnFailure_equiv _ false (patched_lookupCapAndSlot_equiv thread cH)) (listRel_eq_refl _)

def transfer_caps_loop_p (ep : Option ObjRef) (rcv_buffer : ObjRef) :
    Nat → List (Structures_A.cap × CslotPtr) → List CslotPtr → Structures_A.message_info →
    HolNonDet (Structures_A.state ZH) Structures_A.message_info
  | n, [], _slots, mi =>
    holReturn (.MI mi.mi_length (holOfNat n) mi.mi_caps_unwrapped mi.mi_label)
  | n, (cap, slot) :: morecaps, slots, mi =>
    Exceptions_A.const_on_failure (.MI mi.mi_length (holOfNat n) mi.mi_caps_unwrapped mi.mi_label)
      (holBindE (holReturnOk (ε := ExceptionTypes_A.syscall_error)
          (transfer_caps_loop_p ep rcv_buffer (n + 1) morecaps)) fun transfer_rest =>
        holIf (holConj (Structures_A.is_ep_cap cap) (holEq ep (some (Structures_A.obj_ref_of cap))))
          (holBindE (holLiftE (Ipc_A.set_extra_badge rcv_buffer (Structures_A.cap_ep_badge cap) n)) (holKBind
            (holLiftE (transfer_rest slots
              (.MI mi.mi_length mi.mi_extra_caps (holWordOr mi.mi_caps_unwrapped (holWordShiftl (1 : Word) n)) mi.mi_label)))))
          (holIf (holNot (holEq slots []))
            (holBindE (CSpace_A.derive_cap slot cap) fun cap' =>
              holBindE (holWhenE (holEq cap' .NullCap) (holThrowError (holUndefined (α := ExceptionTypes_A.syscall_error)))) (holKBind
                (holBindE (holLiftE (cap_insert_p cap' slot (holHd slots))) (holKBind
                  (holLiftE (transfer_rest (holTl slots) mi))))))
            (holReturnOk (.MI mi.mi_length (holOfNat n) mi.mi_caps_unwrapped mi.mi_label))))

/-- State-indexed, run-guarded safety predicate for `transfer_caps_loop_p` (structural recursion on `caps`). -/
def TransferCapsLoopSafe (ep : Option ObjRef) (rcvBuffer : ObjRef) (n : Nat)
    (caps : List (Structures_A.cap × CslotPtr)) (slots : List CslotPtr)
    (mi : Structures_A.message_info) (sH : Structures_A.state ZH) : Prop :=
  match caps with
  | [] => True
  | (cap, slot) :: rest =>
    if Structures_A.is_ep_cap cap = true ∧ ep = some (Structures_A.obj_ref_of cap) then
      ∀ s1, ((), s1) ∈ (Ipc_A.set_extra_badge rcvBuffer (Structures_A.cap_ep_badge cap) n sH).1 →
        TransferCapsLoopSafe ep rcvBuffer (n + 1) rest slots
          (.MI mi.mi_length mi.mi_extra_caps
            (holWordOr mi.mi_caps_unwrapped (holWordShiftl (1 : Word) n)) mi.mi_label) s1
    else
      match slots with
      | [] => True
      | dst :: dsts =>
        NonExtTcbSlot slot.2 ∧ NonExtTcbSlot dst.2 ∧
        ∀ c' s1, (Sum.inr c', s1) ∈ (CSpace_A.derive_cap slot cap sH).1 →
          c' ≠ .NullCap →
            CapInsertSrcValid (ZH := ZH) c' slot s1 ∧
            ∀ s2, ((), s2) ∈ (cap_insert_p c' slot dst s1).1 →
              TransferCapsLoopSafe ep rcvBuffer (n + 1) rest dsts mi s2

private theorem constOnFailure_step_equiv {FH FL αH αL : Type} [Nonempty FH] [Nonempty αH]
    {Rf : FH → FL → Prop} {Ra : αH → αL → Prop}
    {cH : αH} {cL : αL} (hc : Ra cH cL)
    {mH : HolNonDet (Structures_A.state ZH) (Sum FH αH)}
    {mL : NonDetE (State ZL) FL αL}
    {sH : Structures_A.state ZH} {sL : State ZL}
    (hm : MRelStep SR (SumExceptRel Rf Ra) (mH sH) (ExceptT.run mL sL)) :
    MRelStep SR Ra
      (Exceptions_A.const_on_failure cH mH sH) (Fl4SpecA64.constOnFailure cL mL sL) := by
  unfold Exceptions_A.const_on_failure Fl4SpecA64.constOnFailure holCatch NonDetE.catch
  refine mrelStep_bind hm fun rH rL hr s1H s1L hs1 => ?_
  cases rH <;> cases rL <;> simp only [SumExceptRel] at hr
  · exact mrel_return hc s1H s1L hs1
  · exact mrel_return hr s1H s1L hs1

theorem patched_transferCapsLoop_equiv (ep : Option ObjRef) (rcvBuffer : ObjRef)
    (n : Nat) (caps : List (Structures_A.cap × CslotPtr)) (slots : List CslotPtr)
    (mi : Structures_A.message_info)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : TransferCapsLoopSafe ep rcvBuffer n caps slots mi sH) :
    MRelStep SR (FunRel embMessageInfo)
      (transfer_caps_loop_p ep rcvBuffer n caps slots mi sH)
      (Fl4SpecA64.transferCapsLoop ep rcvBuffer n (caps.map fun p => (embCap p.1, p.2)) slots (embMessageInfo mi) sL) := by
  induction caps generalizing n slots mi sH sL with
  | nil => exact mrel_return (by cases mi; simp [embMessageInfo, holOfNat, HolNumeral.ofNatVal]; rfl) sH sL hs
  | cons hd tl ih =>
    rcases hd with ⟨cap, slot⟩
    unfold transfer_caps_loop_p Fl4SpecA64.transferCapsLoop
    simp only [List.map]
    refine constOnFailure_step_equiv (Rf := fun _ _ => True) (Ra := FunRel embMessageInfo)
      (by cases mi; simp [embMessageInfo, holOfNat, HolNumeral.ofNatVal]; rfl) ?_
    -- Peel the `returnOk transfer_rest` binding at state `sH`, `sL`
    have hcondIff : (Structures_A.is_ep_cap cap = true ∧ ep = some (Structures_A.obj_ref_of cap)) ↔
        (Fl4SpecA64.isEpCap (embCap cap) = true ∧ ep = some (Fl4SpecA64.objRefOf (embCap cap))) := by
      rw [isEpCap_eq]
      constructor
      · rintro ⟨hep, hobj⟩
        refine ⟨hep, ?_⟩
        cases cap with
        | EndpointCap r _ _ => exact hobj
        | _ => simp [Structures_A.is_ep_cap] at hep
      · rintro ⟨hep, hobj⟩
        refine ⟨hep, ?_⟩
        cases cap with
        | EndpointCap r _ _ => exact hobj
        | _ => simp [Structures_A.is_ep_cap] at hep
    refine mrelEStep_bindE_mem
      (mrele_returnOk (Re := fun _ _ => True)
        (Ra := fun (fH : List CslotPtr → Structures_A.message_info → HolNonDet (Structures_A.state ZH) Structures_A.message_info)
          (fL : List CslotPtr → MessageInfo → SMonad ZL MessageInfo) =>
          ∀ sls mi' sH' sL', SR sH' sL' →
          TransferCapsLoopSafe ep rcvBuffer (n + 1) tl sls mi' sH' →
          MRelStep SR (FunRel embMessageInfo) (fH sls mi' sH') (fL sls (embMessageInfo mi') sL'))
        (fun sls mi' _ _ hs' hsf => ih (n + 1) sls mi' hs' hsf) sH sL hs)
      fun trH trL htr s0H s0L hs0 hm0 => ?_
    simp only [holReturnOk, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm0
    obtain ⟨_, hs0eq⟩ := hm0
    subst s0H
    by_cases hcond : Structures_A.is_ep_cap cap = true ∧ ep = some (Structures_A.obj_ref_of cap)
    · have hcondH : holConj (Structures_A.is_ep_cap cap) (holEq ep (some (Structures_A.obj_ref_of cap))) = true := by
        simp [holConj_eq_true, holEq_eq_true, hcond]
      have hcondL := hcondIff.mp hcond
      unfold TransferCapsLoopSafe at hsafe
      rw [ite_eq_left hcond] at hsafe
      rw [hcondH, holIf_true, ite_eq_left hcondL]
      have hbg : Fl4SpecA64.capEpBadge (embCap cap) = Structures_A.cap_ep_badge cap := by
        have h1 := hcond.1
        cases cap with
        | EndpointCap _ _ _ => rfl
        | _ => simp [Structures_A.is_ep_cap] at h1
      rw [hbg]
      have hbadge : MRelStep SR (SumExceptRel (εH := ExceptionTypes_A.syscall_error) (εL := SyscallError) (fun _ _ => True) Eq)
          (holLiftE (Ipc_A.set_extra_badge rcvBuffer (Structures_A.cap_ep_badge cap) n) sH)
          (NonDetE.liftE (Fl4SpecA64.setExtraBadge rcvBuffer (Structures_A.cap_ep_badge cap) n) s0L) :=
        mrele_liftE (setExtraBadge_equiv rcvBuffer _ n) sH s0L hs0
      refine mrelEStep_bindE_mem hbadge fun _ _ _ s1H s1L hs1 hm1 => ?_
      have hm1' : ((), s1H) ∈ (Ipc_A.set_extra_badge rcvBuffer (Structures_A.cap_ep_badge cap) n sH).1 := by
        simp only [holLiftE, holLiftM, holBind, holReturn, Set.mem_ofPred_eq,
          Set.mem_singleton_iff, Prod.mk.injEq] at hm1
        rcases hm1 with ⟨⟨r0, s0⟩, hm, _, hs0e⟩
        cases r0; subst hs0e; exact hm
      have hstep := htr slots
        (.MI mi.mi_length mi.mi_extra_caps
          (holWordOr mi.mi_caps_unwrapped (holWordShiftl (1 : Word) n)) mi.mi_label)
        s1H s1L hs1 (hsafe s1H hm1')
      unfold holLiftE holLiftM NonDetE.liftE ExceptT.lift ExceptT.mk
      exact mrelStep_bind hstep fun aH aL ha sA sB hsA =>
        mrel_return (aH := Sum.inr aH) (aL := Except.ok aL)
          (Ra := SumExceptRel (fun _ _ => True) (FunRel embMessageInfo)) ha sA sB hsA
    · have hcondH : holConj (Structures_A.is_ep_cap cap) (holEq ep (some (Structures_A.obj_ref_of cap))) = false :=
        Bool.eq_false_iff.mpr (by simpa [holConj_eq_true, holEq_eq_true] using hcond)
      have hcondL : ¬(Fl4SpecA64.isEpCap (embCap cap) = true ∧ ep = some (Fl4SpecA64.objRefOf (embCap cap))) :=
        mt hcondIff.mpr hcond
      simp only [TransferCapsLoopSafe, hcond, ↓reduceIte] at hsafe
      rw [hcondH, holIf_false, ite_eq_right hcondL]
      cases slots with
      | nil =>
        simp only [holNot, holEq, decide_true, Bool.not_true, holIf_false, ne_eq, not_true_eq_false, ↓reduceIte]
        exact mrele_returnOk (by cases mi; simp [embMessageInfo, holOfNat, HolNumeral.ofNatVal]; rfl) sH s0L hs0
      | cons dst dsts =>
        simp only [holNot, holEq, List.cons_ne_nil, decide_false, Bool.not_false, holIf_true,
          ne_eq, not_false_eq_true, ↓reduceIte, holHd, holTl, List.head?, the, List.tail]
        obtain ⟨hsl1, hsl2, hderSafe⟩ := hsafe
        have hder : MRelStep SR (SumExceptRel (fun _ _ => True) (FunRel embCap))
            (CSpace_A.derive_cap slot cap sH) (Fl4SpecA64.deriveCap slot (embCap cap) s0L) := by
          have hd := deriveCap_equiv slot cap sH s0L hs0
          refine ⟨hd.1, ?_, ?_⟩
          · intro aH sH' hm
            obtain ⟨aL, sL', hm', ha, hs'⟩ := hd.2.1 aH sH' hm
            exact ⟨aL, sL', hm', by cases aH <;> cases aL <;> simp [SumExceptRel] at ha ⊢; exact ha, hs'⟩
          · intro aL sL' hm
            obtain ⟨aH, sH', hm', ha, hs'⟩ := hd.2.2 aL sL' hm
            exact ⟨aH, sH', hm', by cases aH <;> cases aL <;> simp [SumExceptRel] at ha ⊢; exact ha, hs'⟩
        refine mrelEStep_bindE_mem hder fun c'H c'L hc' s1H s1L hs1 hm1 => ?_
        subst hc'
        by_cases hN : c'H = .NullCap
        · subst hN
          simp only [holWhenE, NonDetE.whenE, decide_true, ↓reduceIte, embCap]
          exact mrelEStep_bindE_mem (mrele_throwError (Re := fun _ _ => True) (Ra := Eq) trivial s1H s1L hs1)
            (fun _ _ _ _ _ _ hm => by simp [holThrowError, holReturn] at hm)
        · have hNLF : embCap c'H ≠ .nullCap := by intro h; exact hN (by cases c'H <;> simp [embCap] at h; rfl)
          simp only [holWhenE, NonDetE.whenE, hN, decide_false, hNLF, Bool.false_eq_true, ↓reduceIte]
          refine mrelEStep_bindE_mem (mrele_returnOk (Re := fun _ _ => True) (Ra := Eq) rfl s1H s1L hs1)
            fun _ _ _ s2H s2L hs2 hm2 => ?_
          simp only [holReturnOk, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm2
          obtain ⟨_, hs2eq⟩ := hm2
          subst s2H
          obtain ⟨hsrcV, hrestSafe⟩ := hderSafe c'H s1H hm1 hN
          have hinsStep : MRelStep SR (SumExceptRel (εH := ExceptionTypes_A.syscall_error) (εL := SyscallError) (fun _ _ => True) Eq)
              (holLiftE (ε := ExceptionTypes_A.syscall_error) (cap_insert_p c'H slot dst) s1H)
              (NonDetE.liftE (ε := SyscallError) (Fl4SpecA64.capInsert (embCap c'H) slot dst) s2L) := by
            have hci := patched_capInsert_equiv c'H slot dst hs2 hsrcV (Or.inl hsl1) (Or.inl hsl2)
            unfold holLiftE holLiftM NonDetE.liftE ExceptT.lift ExceptT.mk
            exact mrelStep_bind hci fun aH aL ha sA sB hsA =>
              mrel_return (aH := Sum.inr aH) (aL := Except.ok aL)
                (Ra := SumExceptRel (fun _ _ => True) Eq) ha sA sB hsA
          refine mrelEStep_bindE_mem hinsStep fun _ _ _ s3H s3L hs3 hm3 => ?_
          have hm3' : ((), s3H) ∈ (cap_insert_p c'H slot dst s1H).1 := by
            simp only [holLiftE, holLiftM, holBind, holReturn, Set.mem_ofPred_eq,
              Set.mem_singleton_iff, Prod.mk.injEq] at hm3
            rcases hm3 with ⟨⟨r0, s0⟩, hm, _, hs0e⟩
            cases r0; subst hs0e; exact hm
          have hstep := htr dsts mi s3H s3L hs3 (hrestSafe s3H hm3')
          unfold holLiftE holLiftM NonDetE.liftE ExceptT.lift ExceptT.mk
          exact mrelStep_bind hstep fun aH aL ha sA sB hsA =>
            mrel_return (aH := Sum.inr aH) (aL := Except.ok aL)
              (Ra := SumExceptRel (fun _ _ => True) (FunRel embMessageInfo)) ha sA sB hsA

def transfer_caps_p (info : Structures_A.message_info) (caps : List (Structures_A.cap × CslotPtr))
    (endpoint : Option ObjRef) (receiver : ObjRef) (recv_buffer : Option ObjRef) :
    HolNonDet (Structures_A.state ZH) Structures_A.message_info :=
  holBind (get_receive_slots_p receiver recv_buffer) fun dest_slots =>
    holBind (holReturn (.MI info.mi_length 0 0 info.mi_label)) fun mi' =>
      match recv_buffer with
      | none => holReturn mi'
      | some receive_buffer => transfer_caps_loop_p endpoint receive_buffer 0 caps dest_slots mi'

/-- State-indexed, run-guarded safety predicate for `transfer_caps_p`. -/
def TransferCapsSafe (info : Structures_A.message_info) (caps : List (Structures_A.cap × CslotPtr))
    (endpoint : Option ObjRef) (receiver : ObjRef) (recvBuffer : Option ObjRef)
    (sH : Structures_A.state ZH) : Prop :=
  match recvBuffer with
  | none => True
  | some rb =>
    ∀ ds s1, (ds, s1) ∈ (get_receive_slots_p receiver (some rb) sH).1 →
      TransferCapsLoopSafe endpoint rb 0 caps ds (.MI info.mi_length 0 0 info.mi_label) s1

theorem patched_transferCaps_equiv (info : Structures_A.message_info)
    (caps : List (Structures_A.cap × CslotPtr))
    (endpoint : Option ObjRef) (receiver : ObjRef) (recvBuffer : Option ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : TransferCapsSafe info caps endpoint receiver recvBuffer sH) :
    MRelStep SR (FunRel embMessageInfo)
      (transfer_caps_p info caps endpoint receiver recvBuffer sH)
      (Fl4SpecA64.transferCaps (embMessageInfo info) (caps.map fun p => (embCap p.1, p.2))
        endpoint receiver recvBuffer sL) := by
  unfold transfer_caps_p Fl4SpecA64.transferCaps
  refine mrelStep_bind_mem (patched_getReceiveSlots_equiv receiver recvBuffer sH sL hs)
    fun dsH dsL hds s1H s1L hs1 hm1 => ?_
  subst hds
  refine mrelStep_bind_mem (mrel_return (Ra := FunRel embMessageInfo) (by cases info; simp [embMessageInfo]; rfl) s1H s1L hs1)
    fun mi'H mi'L hmi' s2H s2L hs2 hm2 => ?_
  subst hmi'
  simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm2
  obtain ⟨hmiEq, hs2eq⟩ := hm2
  subst hmiEq; subst s2H
  cases recvBuffer with
  | none => exact mrel_return (Ra := FunRel embMessageInfo) rfl s1H s2L hs2
  | some rb =>
    exact patched_transferCapsLoop_equiv endpoint rb 0 caps dsH _ hs2 (hsafe dsH s1H hm1)

def make_fault_msg_p : ExceptionTypes_A.fault → ObjRef →
    HolNonDet (Structures_A.state ZH) (Word × List Word)
  | .CapFault cptr rp lf, thread =>
    holBind (KHeap_A.as_user thread MachineOps.getRestartPC) fun pc =>
      holReturn (1, pc :: cptr :: (if rp then 1 else 0) :: ExceptionTypes_A.msg_from_lookup_failure lf)
  | .UnknownSyscallException n, thread =>
    holBind (KHeap_A.as_user thread (holMapM MachineOps.getRegister MachineTypes.syscallMessage)) fun msg =>
      holReturn (2, msg ++ [n])
  | .UserException exception code, thread =>
    holBind (KHeap_A.as_user thread (holMapM MachineOps.getRegister MachineTypes.exceptionMessage)) fun msg =>
      holReturn (3, msg ++ [exception, code])
  | .Timeout badge, thread =>
    holBind (holGetsThe (KHeap_A.get_tcb thread)) fun tcb =>
      match tcb.tcb_sched_context with
      | none => holReturn (5, [badge])
      | some sc =>
        holBind (SchedContext_A.sched_context_update_consumed sc) fun consumed =>
          holReturn (5, badge :: Arch_Structs_A.words_from_time consumed)
  | .ArchFault af, thread => make_arch_fault_msg_p af thread

theorem patched_makeFaultMsg_equiv (hop : OpaqueRel RestRel)
    (f : ExceptionTypes_A.fault) (thread : ObjRef) :
    MRel SR Eq
      (make_fault_msg_p f thread) (Fl4SpecA64.makeFaultMsg (embFault f) thread) := by
  cases f with
  | CapFault cptr rp lf =>
    unfold make_fault_msg_p Fl4SpecA64.makeFaultMsg embFault
    refine mrel_bind (asUser_equiv getRestartPC_equiv thread) fun pcH pcL hpc => ?_; subst hpc
    exact mrel_return (by rw [msgFromLookupFailure_eq])
  | UnknownSyscallException n =>
    unfold make_fault_msg_p Fl4SpecA64.makeFaultMsg embFault
    have hregs : ListRel (FunRel embRegister) MachineTypes.syscallMessage Fl4SpecA64.syscallMessage := by
      rw [syscallMessage_eq]
      induction MachineTypes.syscallMessage with
      | nil => exact ListRel.nil
      | cons _ _ ih => exact ListRel.cons rfl ih
    refine mrel_bind (asUser_equiv (mrel_mapM (fun rH rL hr => by subst hr; exact getRegister_equiv rH) hregs) thread)
      fun mH mL hm => ?_
    rw [listRel_eq_eq hm]
    exact mrel_return rfl
  | UserException exception code =>
    unfold make_fault_msg_p Fl4SpecA64.makeFaultMsg embFault
    have hregs : ListRel (FunRel embRegister) MachineTypes.exceptionMessage Fl4SpecA64.exceptionMessage := by
      rw [exceptionMessage_eq]
      induction MachineTypes.exceptionMessage with
      | nil => exact ListRel.nil
      | cons _ _ ih => exact ListRel.cons rfl ih
    refine mrel_bind (asUser_equiv (mrel_mapM (fun rH rL hr => by subst hr; exact getRegister_equiv rH) hregs) thread)
      fun mH mL hm => ?_
    rw [listRel_eq_eq hm]
    exact mrel_return rfl
  | Timeout badge =>
    unfold make_fault_msg_p Fl4SpecA64.makeFaultMsg embFault
    refine mrel_bind (mrel_getsThe (getTcb_equiv thread)) fun tH tL ht => ?_; subst ht
    cases hsc : tH.tcb_sched_context with
    | none => simp [embTcb, hsc]; exact mrel_return rfl
    | some sc =>
      simp only [embTcb, hsc]
      refine mrel_bind (schedContextUpdateConsumed_equiv hop sc) fun cH cL hc => ?_; subst hc
      exact mrel_return (by rw [wordsFromTime_eq])
  | ArchFault af => exact patched_makeArchFaultMsg_equiv af thread

def do_fault_transfer_p (badge sender receiver : ObjRef) (buf : Option ObjRef) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_fault sender) fun fault =>
    holBind (match fault with | some f => holReturn f | none => holFail) fun f =>
      holBind (make_fault_msg_p f sender) fun (label, msg) =>
        holBind (TcbAcc_A.set_mrs receiver buf msg) fun sent =>
          holBind (TcbAcc_A.set_message_info receiver (.MI sent 0 0 label)) (holKBind
            (KHeap_A.as_user receiver (MachineOps.setRegister Machine_A.badge_register badge)))

theorem patched_doFaultTransfer_equiv (hop : OpaqueRel RestRel)
    (badge sender receiver : ObjRef) (buf : Option ObjRef) :
    MRel SR Eq
      (do_fault_transfer_p badge sender receiver buf)
      (Fl4SpecA64.doFaultTransfer badge sender receiver buf) := by
  unfold do_fault_transfer_p Fl4SpecA64.doFaultTransfer
  refine mrel_bind (threadGet_equiv (Ra := OptRel (FunRel embFault))
    (fun t => by cases hf' : t.tcb_fault <;> simp [OptRel, embTcb, hf']) sender) fun fH fL hf => ?_
  cases fH with
  | none =>
    cases fL with
    | none => exact mrel_bind_fail
    | some _ => simp [OptRel] at hf
  | some fH' =>
    cases fL with
    | none => simp [OptRel] at hf
    | some fL' =>
      simp only [OptRel, FunRel] at hf
      subst hf
      refine mrel_bind (mrel_return (Ra := FunRel embFault) rfl) fun xH xL hx => ?_; subst hx
      refine mrel_bind (patched_makeFaultMsg_equiv hop xH sender) fun pH pL hp => ?_; subst hp
      rcases pH with ⟨label, msg⟩
      refine mrel_bind (setMrs_equiv receiver buf msg) fun sH' sL' hs' => ?_; subst hs'
      refine mrel_kbind (setMessageInfo_equiv receiver (.MI sH' 0 0 label)) ?_
      exact asUser_equiv (setRegister_equiv Machine_A.badge_register badge) receiver

def do_normal_transfer_p (sender : ObjRef) (sbuf endpoint : Option ObjRef) (badge : Word)
    (grant : Bool) (receiver : ObjRef) (rbuf : Option ObjRef) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (Ipc_A.get_message_info sender) fun mi =>
    holBind (if grant then holCatch (lookup_extra_caps_p sender sbuf mi) (fun _ => holReturn [])
      else holReturn []) fun caps =>
      holBind (Tcb_A.copy_mrs sender sbuf receiver rbuf mi.mi_length) fun mrs_transferred =>
        holBind (transfer_caps_p mi caps endpoint receiver rbuf) fun mi' =>
          holBind (TcbAcc_A.set_message_info receiver (.MI mrs_transferred mi'.mi_extra_caps mi'.mi_caps_unwrapped mi.mi_label))
            (holKBind (KHeap_A.as_user receiver (MachineOps.setRegister Machine_A.badge_register badge)))

/-- State-indexed, run-guarded safety predicate for `do_normal_transfer_p` (trivially `True` when `grant = false`). -/
def DoNormalTransferSafe (sender : ObjRef) (sbuf endpoint : Option ObjRef)
    (grant : Bool) (receiver : ObjRef) (rbuf : Option ObjRef)
    (sH : Structures_A.state ZH) : Prop :=
  grant = true →
  ∀ mi s1, (mi, s1) ∈ (Ipc_A.get_message_info sender sH).1 →
    ∀ caps s2, (caps, s2) ∈ (holCatch (lookup_extra_caps_p sender sbuf mi) (fun _ => holReturn []) s1).1 →
      ∀ mrs s3, (mrs, s3) ∈ (Tcb_A.copy_mrs sender sbuf receiver rbuf mi.mi_length s2).1 →
        TransferCapsSafe mi caps endpoint receiver rbuf s3

theorem patched_doNormalTransfer_equiv
    (sender : ObjRef) (sbuf endpoint : Option ObjRef) (badge : Word)
    (grant : Bool) (receiver : ObjRef) (rbuf : Option ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : DoNormalTransferSafe sender sbuf endpoint grant receiver rbuf sH) :
    MRelStep SR Eq
      (do_normal_transfer_p sender sbuf endpoint badge grant receiver rbuf sH)
      (Fl4SpecA64.doNormalTransfer sender sbuf endpoint badge grant receiver rbuf sL) := by
  unfold do_normal_transfer_p Fl4SpecA64.doNormalTransfer
  refine mrelStep_bind_mem (getMessageInfo_equiv sender sH sL hs) fun miH miL hmi s1H s1L hs1 hm1 => ?_
  subst hmi
  have hcont : ∀ cH cL, ListRel (ProdRel (FunRel embCap) Eq) cH cL →
      ∀ s2H s2L, SR s2H s2L →
      (∀ mrs s3, (mrs, s3) ∈ (Tcb_A.copy_mrs sender sbuf receiver rbuf miH.mi_length s2H).1 →
        TransferCapsSafe miH cH endpoint receiver rbuf s3) →
      MRelStep SR Eq
        ((holBind (Tcb_A.copy_mrs sender sbuf receiver rbuf miH.mi_length) fun mrs_transferred =>
          holBind (transfer_caps_p miH cH endpoint receiver rbuf) fun mi' =>
            holBind (TcbAcc_A.set_message_info receiver (.MI mrs_transferred mi'.mi_extra_caps mi'.mi_caps_unwrapped miH.mi_label))
              (holKBind (KHeap_A.as_user receiver (MachineOps.setRegister Machine_A.badge_register badge)))) s2H)
        ((do
          let mrsTransferred ← Fl4SpecA64.copyMrs sender sbuf receiver rbuf (embMessageInfo miH).miLength
          let mi' ← Fl4SpecA64.transferCaps (embMessageInfo miH) cL endpoint receiver rbuf
          Fl4SpecA64.setMessageInfo receiver
            { miLength := mrsTransferred, miExtraCaps := mi'.miExtraCaps,
              miCapsUnwrapped := mi'.miCapsUnwrapped, miLabel := (embMessageInfo miH).miLabel }
          Fl4SpecA64.asUser receiver (Fl4SpecA64.setRegister Fl4SpecA64.badgeRegister badge)) s2L) := by
    intro cH cL hc s2H s2L hs2 hcapsSafe
    have hcEq : cL = cH.map (fun p => (embCap p.1, p.2)) := by
      have aux : ∀ {lH : List (Structures_A.cap × CslotPtr)} {lL : List (Cap × CslotPtr)},
          ListRel (ProdRel (FunRel embCap) Eq) lH lL → lL = lH.map (fun p => (embCap p.1, p.2)) := by
        intro lH lL h
        induction h with
        | nil => rfl
        | cons hd _ ih =>
          rcases hd with ⟨ha, hb⟩; dsimp only [FunRel] at ha
          exact congrArg₂ List.cons (Prod.ext ha hb.symm) ih
      exact aux hc
    subst hcEq
    refine mrelStep_bind_mem (copyMrs_equiv sender sbuf receiver rbuf miH.mi_length s2H s2L hs2)
      fun mtH mtL hmt s3H s3L hs3 hm3 => ?_; subst hmt
    refine mrelStep_bind (patched_transferCaps_equiv miH cH endpoint receiver rbuf hs3 (hcapsSafe mtH s3H hm3))
      fun mi'H mi'L hmi' s4H s4L hs4 => ?_; subst hmi'
    refine mrelStep_bind (setMessageInfo_equiv receiver
        (.MI mtH mi'H.mi_extra_caps mi'H.mi_caps_unwrapped miH.mi_label) s4H s4L hs4)
      fun _ _ _ s5H s5L hs5 => ?_
    exact asUser_equiv (setRegister_equiv Machine_A.badge_register badge) receiver s5H s5L hs5
  cases grant with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine mrelStep_bind_mem (mrel_return (Ra := ListRel (ProdRel (FunRel embCap) Eq)) (aH := []) (aL := []) ListRel.nil s1H s1L hs1)
      fun cH cL hc s2H s2L hs2 hm2 => ?_
    simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm2
    obtain ⟨rfl, _⟩ := hm2
    exact hcont [] cL hc s2H s2L hs2 (fun _ _ _ => by
      cases rbuf with
      | none => trivial
      | some rb => intro _ _ _; trivial)
  | true =>
    simp only [↓reduceIte]
    refine mrelStep_bind_mem (mrele_catch (patched_lookupExtraCaps_equiv sender sbuf miH)
        (fun _ _ _ => mrel_return (aH := []) (aL := []) ListRel.nil) s1H s1L hs1) fun cH cL hc s2H s2L hs2 hm2 => ?_
    exact hcont cH cL hc s2H s2L hs2 (hsafe rfl miH s1H hm1 cH s2H hm2)

def do_ipc_transfer_p (sender : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (receiver : ObjRef) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (Patched.lookup_ipc_buffer true receiver) fun recv_buffer =>
    holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_fault sender) fun fault =>
      match fault with
      | none =>
        holBind (Patched.lookup_ipc_buffer false sender) fun send_buffer =>
          do_normal_transfer_p sender send_buffer ep badge grant receiver recv_buffer
      | some _ => do_fault_transfer_p badge sender receiver recv_buffer

/-- State-indexed, run-guarded safety predicate for `do_ipc_transfer_p`. -/
def DoIpcTransferSafe (sender : ObjRef) (ep : Option ObjRef) (grant : Bool)
    (receiver : ObjRef) (sH : Structures_A.state ZH) : Prop :=
  grant = true →
  ∀ rbuf s1, (rbuf, s1) ∈ (Patched.lookup_ipc_buffer true receiver sH).1 →
    ∀ s2, (none, s2) ∈ (KHeap_A.thread_get Structures_A.tcb_ext.tcb_fault sender s1).1 →
      ∀ sbuf s3, (sbuf, s3) ∈ (Patched.lookup_ipc_buffer false sender s2).1 →
        DoNormalTransferSafe sender sbuf ep true receiver rbuf s3

theorem patched_doIpcTransfer_equiv (hop : OpaqueRel RestRel)
    (sender : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (receiver : ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : DoIpcTransferSafe sender ep grant receiver sH) :
    MRelStep SR Eq
      (do_ipc_transfer_p sender ep badge grant receiver sH)
      (Fl4SpecA64.doIpcTransfer sender ep badge grant receiver sL) := by
  unfold do_ipc_transfer_p Fl4SpecA64.doIpcTransfer
  refine mrelStep_bind_mem (Patched.patched_lookupIpcBuffer_equiv true receiver sH sL hs)
    fun rbH rbL hrb s1H s1L hs1 hm1 => ?_; subst hrb
  refine mrelStep_bind_mem (threadGet_equiv (Ra := OptRel (FunRel embFault))
    (fun t => by cases hf' : t.tcb_fault <;> simp [OptRel, embTcb, hf']) sender s1H s1L hs1)
    fun fH fL hf s2H s2L hs2 hm2 => ?_
  cases fH <;> cases fL <;> simp only [OptRel] at hf
  · refine mrelStep_bind_mem (Patched.patched_lookupIpcBuffer_equiv false sender s2H s2L hs2)
      fun sbH sbL hsb s3H s3L hs3 hm3 => ?_; subst hsb
    exact patched_doNormalTransfer_equiv sender sbH ep badge grant receiver rbH hs3
      (fun hg => by subst hg; exact hsafe rfl rbH s1H hm1 s2H hm2 sbH s3H hm3 rfl)
  · exact patched_doFaultTransfer_equiv hop badge sender receiver rbH s2H s2L hs2

def send_ipc_p (block call : Bool) (badge : Badge)
    (can_grant can_grant_reply can_donate : Bool) (thread epptr : ObjRef) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (KHeap_A.get_simple_ko Structures_A.kernel_object.Endpoint epptr) fun ep =>
    match ep, block with
    | .IdleEP, true => Ipc_A.send_ipc_blocked thread epptr badge can_grant can_grant_reply call
    | .SendEP _, true => Ipc_A.send_ipc_blocked thread epptr badge can_grant can_grant_reply call
    | .IdleEP, false => holReturn ()
    | .SendEP _, false => holReturn ()
    | .RecvEP (dest :: _), _ =>
      holBind (IpcCancel_A.tcb_ep_dequeue dest epptr) (holKBind
        (holBind (KHeap_A.get_thread_state dest) fun recv_state =>
          holBind (match recv_state with | .BlockedOnReceive _ reply _ => holReturn reply | _ => holFail) fun reply =>
            holBind (do_ipc_transfer_p thread (some epptr) badge can_grant dest) (holKBind
              (holBind (holMaybeM (IpcCancel_A.reply_unlink_tcb dest) reply) (holKBind
                (holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context dest) fun sc_opt =>
                  holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_fault thread) fun fault =>
                    holBind (if call ∨ fault ≠ none then
                        if (can_grant ∨ can_grant_reply) ∧ reply ≠ none then
                          IpcCancel_A.reply_push thread dest (holTheOpt reply) can_donate
                        else KHeap_A.set_thread_state thread .Inactive
                      else holWhen (holConj can_donate (holEq sc_opt none))
                        (holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context thread) fun thread_sc =>
                          IpcCancel_A.sched_context_donate (holTheOpt thread_sc) dest)) (holKBind
                      (holBind (KHeap_A.set_thread_state dest .Running) (holKBind
                        (holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context dest) fun dest_sc =>
                          holBind (Sporadic_A.if_cond_refill_unblock_check dest_sc (some false) (some false)) (holKBind
                            (KHeap_A.possible_switch_to dest))))))))))))
    | .RecvEP [], _ => holFail

/-- State-indexed, run-guarded safety predicate for `send_ipc_p`. -/
def SendIpcSafe (canGrant : Bool) (thread epptr : ObjRef) (sH : Structures_A.state ZH) : Prop :=
  canGrant = true →
  ∀ dest rest s1, (.RecvEP (dest :: rest), s1) ∈ (KHeap_A.get_simple_ko Structures_A.kernel_object.Endpoint epptr sH).1 →
    ∀ s2, ((), s2) ∈ (IpcCancel_A.tcb_ep_dequeue dest epptr s1).1 →
      ∀ b rep d s3, (.BlockedOnReceive b rep d, s3) ∈ (KHeap_A.get_thread_state dest s2).1 →
        DoIpcTransferSafe thread (some epptr) true dest s3

theorem patched_sendIpc_equiv (hop : OpaqueRel RestRel)
    (block call : Bool) (badge : Badge)
    (canGrant canGrantReply canDonate : Bool) (thread epptr : ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : SendIpcSafe canGrant thread epptr sH) :
    MRelStep SR Eq
      (send_ipc_p block call badge canGrant canGrantReply canDonate thread epptr sH)
      (Fl4SpecA64.sendIpc block call badge canGrant canGrantReply canDonate thread epptr sL) := by
  unfold send_ipc_p Fl4SpecA64.sendIpc
  refine mrelStep_bind_mem (getEndpoint_equiv epptr sH sL hs) fun epH epL hep s1H s1L hs1 hm1 => ?_; subst hep
  cases epH with
  | IdleEP => cases block <;> first | exact mrel_return rfl s1H s1L hs1 | exact sendIpcBlocked_equiv thread epptr badge canGrant canGrantReply call s1H s1L hs1
  | SendEP q => cases block <;> first | exact mrel_return rfl s1H s1L hs1 | exact sendIpcBlocked_equiv thread epptr badge canGrant canGrantReply call s1H s1L hs1
  | RecvEP q =>
    cases q with
    | nil => exact mrel_fail s1H s1L hs1
    | cons dest rest =>
      simp only [embEndpoint]
      refine mrelStep_bind_mem (tcbEpDequeue_equiv dest epptr s1H s1L hs1) fun u2 _ _ s2H s2L hs2 hm2 => ?_
      cases u2
      refine mrelStep_bind_mem (getThreadState_equiv dest s2H s2L hs2) fun rsH rsL hrs s3H s3L hs3 hm3 => ?_; subst hrs
      cases rsH with
      | BlockedOnReceive b rep d =>
        simp only [embThreadState]
        refine mrelStep_bind_mem (mrel_return (Ra := Eq) rfl s3H s3L hs3) fun repH repL hrep' s4H s4L hs4 hm4 => ?_; subst hrep'
        simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm4
        obtain ⟨hreq, hs4eq⟩ := hm4; subst repH; subst s4H
        refine mrelStep_bind (patched_doIpcTransfer_equiv hop thread (some epptr) badge canGrant dest hs4
            (fun hg => by subst hg; exact hsafe rfl dest rest s1H hm1 s2H hm2 b rep d s3H hm3 rfl))
          fun _ _ _ s5H s5L hs5 => ?_
        refine mrelStep_bind (by cases rep with | none => exact mrel_return rfl s5H s5L hs5 | some r => exact replyUnlinkTcb_equiv dest r s5H s5L hs5)
          fun _ _ _ s6H s6L hs6 => ?_
        refine mrelStep_bind (getTcbObjRef_equiv (fun _ => rfl) dest s6H s6L hs6) fun soH soL hso s7H s7L hs7 => ?_; subst hso
        refine mrelStep_bind (threadGet_equiv (Ra := OptRel (FunRel embFault))
          (fun t => by cases hf' : t.tcb_fault <;> simp [OptRel, embTcb, hf']) thread s7H s7L hs7)
          fun fH fL hf s8H s8L hs8 => ?_
        have hfNone : fH ≠ none ↔ fL ≠ none := by cases fH <;> cases fL <;> simp [OptRel] at hf ⊢
        have htail : MRel SR Eq
            (holBind (KHeap_A.set_thread_state dest .Running) (holKBind
              (holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context dest) fun dest_sc =>
                holBind (Sporadic_A.if_cond_refill_unblock_check dest_sc (some false) (some false)) (holKBind
                  (KHeap_A.possible_switch_to dest)))))
            (do
              Fl4SpecA64.setThreadState dest .running
              let destSc ← Fl4SpecA64.getTcbObjRef Tcb.tcbSchedContext dest
              Fl4SpecA64.ifSporadicCurScTestRefillUnblockCheck destSc
              Fl4SpecA64.possibleSwitchTo dest) := by
          refine mrel_kbind (setThreadState_equiv dest .Running) ?_
          refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) dest) fun dsH dsL hds => ?_; subst hds
          exact mrel_kbind (ifSporadicCurScTestRefillUnblockCheck_equiv dsH) (possibleSwitchTo_equiv hop dest)
        by_cases hcf : call = true ∨ fH ≠ none
        · have hcfL : call = true ∨ fL ≠ none := by rwa [← hfNone]
          simp only [hcf, hcfL, ↓reduceIte]
          by_cases hgr : (canGrant = true ∨ canGrantReply = true) ∧ rep ≠ none
          · simp only [hgr]
            cases rep with
            | none => exact absurd rfl hgr.2
            | some r => exact (mrel_kbind (replyPush_equiv hop thread dest r canDonate) htail) s8H s8L hs8
          · simp only [hgr, ↓reduceIte]
            exact (mrel_kbind (setThreadState_equiv thread .Inactive) htail) s8H s8L hs8
        · have hcfL : ¬(call = true ∨ fL ≠ none) := by rwa [← hfNone]
          simp only [hcf, hcfL, ↓reduceIte]
          refine (mrel_kbind (Ra := Eq) ?_ htail) s8H s8L hs8
          refine mrel_when (by simp [holConj_eq_true, holEq_eq_true]) fun _ => ?_
          refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) thread) fun tsH tsL hts => ?_; subst hts
          exact schedContextDonate_equiv hop (holTheOpt tsH) dest
      | _ => simp only [embThreadState]; exact mrel_bind_fail s3H s3L hs3

def receive_ipc_p (thread : ObjRef) (cap : Structures_A.cap) (is_blocking : Bool)
    (reply_cap : Structures_A.cap) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (match cap with | .EndpointCap ref _ rights => holReturn (ref, rights) | _ => holFail) fun (epptr, _rights) =>
    holBind (match reply_cap with
      | .ReplyCap r _ =>
        holBind (holLiftM Structures_A.reply_ext.reply_tcb (KHeap_A.get_simple_ko Structures_A.kernel_object.Reply r)) fun tptr =>
          holBind (holWhen (holConj (holNot (holEq tptr none)) (holNot (holEq (holTheOpt tptr) thread)))
            (IpcCancel_A.cancel_ipc (holTheOpt tptr))) (holKBind (holReturn (some r)))
      | .NullCap => holReturn none
      | _ => holFail) fun reply =>
      holBind (KHeap_A.get_simple_ko Structures_A.kernel_object.Endpoint epptr) fun ep =>
        holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_bound_notification thread) fun ntfnptr =>
          holBind (match ntfnptr with | none => holReturn Structures_A.default_notification | some p => KHeap_A.get_simple_ko Structures_A.kernel_object.Notification p) fun ntfn =>
            if ntfnptr ≠ none ∧ Ipc_A.isActive ntfn = true then
              Ipc_A.complete_signal (holTheOpt ntfnptr) thread
            else
              holBind (holWhen (holConj (holNot (holEq ntfnptr none)) is_blocking)
                (SchedContext_A.maybe_return_sc (holTheOpt ntfnptr) thread)) (holKBind
                (match ep with
                | .SendEP q =>
                  holBind (holAssert (holNot (holEq q []))) (holKBind
                    (holBind (holReturn (holHd q)) fun sender =>
                      holBind (IpcCancel_A.tcb_ep_dequeue sender epptr) (holKBind
                        (holBind (KHeap_A.get_thread_state sender) fun sender_state =>
                          holBind (match sender_state with | .BlockedOnSend _ data => holReturn data | _ => holFail) fun data =>
                            holBind (do_ipc_transfer_p sender (some epptr) data.sender_badge data.sender_can_grant thread) (holKBind
                              (holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context sender) fun sc_ptr =>
                                holBind (Sporadic_A.if_cond_refill_unblock_check sc_ptr (some false) (some true)) (holKBind
                                  (holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_fault sender) fun fault =>
                                    if data.sender_is_call = true ∨ fault ≠ none then
                                      if (data.sender_can_grant = true ∨ data.sender_can_grant_reply = true) ∧ reply ≠ none then
                                        holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context sender) fun sender_sc =>
                                          holBind (holReturn (decide (sender_sc ≠ none ∧ ¬(fault.elim false Ipc_A.is_timeout_fault = true)))) fun donate =>
                                            IpcCancel_A.reply_push sender thread (holTheOpt reply) donate
                                      else KHeap_A.set_thread_state sender .Inactive
                                    else
                                      holBind (KHeap_A.set_thread_state sender .Running) (holKBind
                                        (KHeap_A.possible_switch_to sender))))))))))
                | _ => Ipc_A.receive_ipc_blocked is_blocking thread epptr reply))

/-- State-indexed, run-guarded safety predicate for `receive_ipc_p`. -/
def ReceiveIpcSafe (thread : ObjRef) (cap : Structures_A.cap) (isBlocking : Bool)
    (replyCap : Structures_A.cap) (sH : Structures_A.state ZH) : Prop :=
  match cap with
  | .EndpointCap epptr _ _ =>
    ∀ (rep : Option ObjRef) s1, (rep, s1) ∈ ((match replyCap with
        | .ReplyCap r _ =>
          holBind (holLiftM Structures_A.reply_ext.reply_tcb (KHeap_A.get_simple_ko Structures_A.kernel_object.Reply r)) fun tptr =>
            holBind (holWhen (holConj (holNot (holEq tptr none)) (holNot (holEq (holTheOpt tptr) thread)))
              (IpcCancel_A.cancel_ipc (holTheOpt tptr))) (holKBind (holReturn (some r)))
        | .NullCap => holReturn none
        | _ => holFail : HolNonDet (Structures_A.state ZH) (Option ObjRef)) sH).1 →
      ∀ ep s2, (ep, s2) ∈ (KHeap_A.get_simple_ko Structures_A.kernel_object.Endpoint epptr s1).1 →
        ∀ ntfnptr s3, (ntfnptr, s3) ∈ (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_bound_notification thread s2).1 →
          ∀ ntfn s4, (ntfn, s4) ∈ ((match ntfnptr with
              | none => holReturn Structures_A.default_notification
              | some p => KHeap_A.get_simple_ko Structures_A.kernel_object.Notification p :
                HolNonDet (Structures_A.state ZH) Structures_A.notification) s3).1 →
            ¬(ntfnptr ≠ none ∧ Ipc_A.isActive ntfn = true) →
            ∀ s5, ((), s5) ∈ (holWhen (holConj (holNot (holEq ntfnptr none)) isBlocking)
                (SchedContext_A.maybe_return_sc (holTheOpt ntfnptr) thread) s4).1 →
              match ep with
              | .SendEP (sender :: _) =>
                ∀ s6, ((), s6) ∈ (IpcCancel_A.tcb_ep_dequeue sender epptr s5).1 →
                  ∀ ptr data s7, (.BlockedOnSend ptr data, s7) ∈ (KHeap_A.get_thread_state sender s6).1 →
                    DoIpcTransferSafe sender (some epptr) data.sender_can_grant thread s7
              | _ => True
  | _ => True

theorem patched_receiveIpc_equiv (hop : OpaqueRel RestRel)
    (thread : ObjRef) (cap : Structures_A.cap) (isBlocking : Bool)
    (replyCap : Structures_A.cap)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : ReceiveIpcSafe thread cap isBlocking replyCap sH) :
    MRelStep SR Eq
      (receive_ipc_p thread cap isBlocking replyCap sH)
      (Fl4SpecA64.receiveIpc thread (embCap cap) isBlocking (embCap replyCap) sL) := by
  unfold receive_ipc_p Fl4SpecA64.receiveIpc
  cases cap with
  | EndpointCap epptr _ rights =>
    simp only [embCap]
    refine mrelStep_bind_mem (mrel_return (Ra := ProdRel Eq (FunRel embRightsSet)) ⟨rfl, rfl⟩ sH sL hs)
      fun pH pL hp s0H s0L hs0 hm0 => ?_
    rcases pH with ⟨epptrH, _⟩; rcases pL with ⟨epptrL, _⟩; rcases hp with ⟨hep, _⟩; subst hep
    simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm0
    obtain ⟨⟨hepp, _⟩, hs0eq⟩ := hm0
    subst epptrH; subst s0H
    have hcontRep : ∀ repH repL, repH = repL → ∀ s1H s1L, SR s1H s1L →
        (∀ ep s2, (ep, s2) ∈ (KHeap_A.get_simple_ko Structures_A.kernel_object.Endpoint epptr s1H).1 →
          ∀ ntfnptr s3, (ntfnptr, s3) ∈ (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_bound_notification thread s2).1 →
            ∀ ntfn s4, (ntfn, s4) ∈ ((match ntfnptr with
                | none => holReturn Structures_A.default_notification
                | some p => KHeap_A.get_simple_ko Structures_A.kernel_object.Notification p :
                  HolNonDet (Structures_A.state ZH) Structures_A.notification) s3).1 →
              ¬(ntfnptr ≠ none ∧ Ipc_A.isActive ntfn = true) →
              ∀ s5, ((), s5) ∈ (holWhen (holConj (holNot (holEq ntfnptr none)) isBlocking)
                  (SchedContext_A.maybe_return_sc (holTheOpt ntfnptr) thread) s4).1 →
                match ep with
                | .SendEP (sender :: _) =>
                  ∀ s6, ((), s6) ∈ (IpcCancel_A.tcb_ep_dequeue sender epptr s5).1 →
                    ∀ ptr data s7, (.BlockedOnSend ptr data, s7) ∈ (KHeap_A.get_thread_state sender s6).1 →
                      DoIpcTransferSafe sender (some epptr) data.sender_can_grant thread s7
                | _ => True) →
        MRelStep SR Eq
          ((holBind (KHeap_A.get_simple_ko Structures_A.kernel_object.Endpoint epptr) fun ep =>
            holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_bound_notification thread) fun ntfnptr =>
              holBind (match ntfnptr with | none => holReturn Structures_A.default_notification | some p => KHeap_A.get_simple_ko Structures_A.kernel_object.Notification p) fun ntfn =>
                if ntfnptr ≠ none ∧ Ipc_A.isActive ntfn = true then
                  Ipc_A.complete_signal (holTheOpt ntfnptr) thread
                else
                  holBind (holWhen (holConj (holNot (holEq ntfnptr none)) isBlocking)
                    (SchedContext_A.maybe_return_sc (holTheOpt ntfnptr) thread)) (holKBind
                    (match ep with
                    | .SendEP q =>
                      holBind (holAssert (holNot (holEq q []))) (holKBind
                        (holBind (holReturn (holHd q)) fun sender =>
                          holBind (IpcCancel_A.tcb_ep_dequeue sender epptr) (holKBind
                            (holBind (KHeap_A.get_thread_state sender) fun sender_state =>
                              holBind (match sender_state with | .BlockedOnSend _ data => holReturn data | _ => holFail) fun data =>
                                holBind (do_ipc_transfer_p sender (some epptr) data.sender_badge data.sender_can_grant thread) (holKBind
                                  (holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context sender) fun sc_ptr =>
                                    holBind (Sporadic_A.if_cond_refill_unblock_check sc_ptr (some false) (some true)) (holKBind
                                      (holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_fault sender) fun fault =>
                                        if data.sender_is_call = true ∨ fault ≠ none then
                                          if (data.sender_can_grant = true ∨ data.sender_can_grant_reply = true) ∧ repH ≠ none then
                                            holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context sender) fun sender_sc =>
                                              holBind (holReturn (decide (sender_sc ≠ none ∧ ¬(fault.elim false Ipc_A.is_timeout_fault = true)))) fun donate =>
                                                IpcCancel_A.reply_push sender thread (holTheOpt repH) donate
                                          else KHeap_A.set_thread_state sender .Inactive
                                        else
                                          holBind (KHeap_A.set_thread_state sender .Running) (holKBind
                                            (KHeap_A.possible_switch_to sender))))))))))
                    | _ => Ipc_A.receive_ipc_blocked isBlocking thread epptr repH))) s1H)
          ((do
            let ep ← Fl4SpecA64.getEndpoint epptr
            let ntfnptr ← Fl4SpecA64.getTcbObjRef Tcb.tcbBoundNotification thread
            let ntfn ← match ntfnptr with
              | none => pure Fl4SpecA64.defaultNotification
              | some p => Fl4SpecA64.getNotification p
            if ntfnptr ≠ none ∧ Fl4SpecA64.isActive ntfn then
              Fl4SpecA64.completeSignal (the ntfnptr) thread
            else do
              NonDet.when (ntfnptr ≠ none ∧ isBlocking) (Fl4SpecA64.maybeReturnSc (the ntfnptr) thread)
              match ep with
              | .sendEP q => do
                NonDet.assert (q ≠ [])
                let sender ← pure (the q.head?)
                Fl4SpecA64.tcbEpDequeue sender epptr
                let senderState ← Fl4SpecA64.getThreadState sender
                let data ← match senderState with | .blockedOnSend _ data => pure data | _ => NonDet.fail
                Fl4SpecA64.doIpcTransfer sender (some epptr) data.senderBadge data.senderCanGrant thread
                let scPtr ← Fl4SpecA64.getTcbObjRef Tcb.tcbSchedContext sender
                Fl4SpecA64.ifSporadicCurScAssertRefillUnblockCheck scPtr
                let fault ← Fl4SpecA64.threadGet Tcb.tcbFault sender
                if data.senderIsCall ∨ fault ≠ none then
                  if (data.senderCanGrant ∨ data.senderCanGrantReply) ∧ repL ≠ none then do
                    let senderSc ← Fl4SpecA64.getTcbObjRef Tcb.tcbSchedContext sender
                    let donate ← pure (decide (senderSc ≠ none ∧ ¬(fault.elim false Fl4SpecA64.isTimeoutFault = true)))
                    Fl4SpecA64.replyPush sender thread (the repL) donate
                  else Fl4SpecA64.setThreadState sender .inactive
                else do
                  Fl4SpecA64.setThreadState sender .running
                  Fl4SpecA64.possibleSwitchTo sender
              | _ => Fl4SpecA64.receiveIpcBlocked isBlocking thread epptr repL) s1L) := by
      intro repH repL hrep s1H s1L hs1 hsafe1; subst hrep
      refine mrelStep_bind_mem (getEndpoint_equiv epptr s1H s1L hs1) fun epH epL hep s2H s2L hs2 hm2 => ?_; subst hep
      refine mrelStep_bind_mem (getTcbObjRef_equiv (fun _ => rfl) thread s2H s2L hs2) fun npH npL hnp s3H s3L hs3 hm3 => ?_; subst hnp
      have hcontNtfn : ∀ nH nL, FunRel embNotification nH nL → ∀ s4H s4L, SR s4H s4L →
          (nH, s4H) ∈ ((match npH with
            | none => holReturn Structures_A.default_notification
            | some p => KHeap_A.get_simple_ko Structures_A.kernel_object.Notification p) s3H).1 →
          MRelStep SR Eq
            ((if npH ≠ none ∧ Ipc_A.isActive nH = true then
              Ipc_A.complete_signal (holTheOpt npH) thread
            else
              holBind (holWhen (holConj (holNot (holEq npH none)) isBlocking)
                (SchedContext_A.maybe_return_sc (holTheOpt npH) thread)) (holKBind
                (match epH with
                | .SendEP q =>
                  holBind (holAssert (holNot (holEq q []))) (holKBind
                    (holBind (holReturn (holHd q)) fun sender =>
                      holBind (IpcCancel_A.tcb_ep_dequeue sender epptr) (holKBind
                        (holBind (KHeap_A.get_thread_state sender) fun sender_state =>
                          holBind (match sender_state with | .BlockedOnSend _ data => holReturn data | _ => holFail) fun data =>
                            holBind (do_ipc_transfer_p sender (some epptr) data.sender_badge data.sender_can_grant thread) (holKBind
                              (holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context sender) fun sc_ptr =>
                                holBind (Sporadic_A.if_cond_refill_unblock_check sc_ptr (some false) (some true)) (holKBind
                                  (holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_fault sender) fun fault =>
                                    if data.sender_is_call = true ∨ fault ≠ none then
                                      if (data.sender_can_grant = true ∨ data.sender_can_grant_reply = true) ∧ repH ≠ none then
                                        holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context sender) fun sender_sc =>
                                          holBind (holReturn (decide (sender_sc ≠ none ∧ ¬(fault.elim false Ipc_A.is_timeout_fault = true)))) fun donate =>
                                            IpcCancel_A.reply_push sender thread (holTheOpt repH) donate
                                      else KHeap_A.set_thread_state sender .Inactive
                                    else
                                      holBind (KHeap_A.set_thread_state sender .Running) (holKBind
                                        (KHeap_A.possible_switch_to sender))))))))))
                | _ => Ipc_A.receive_ipc_blocked isBlocking thread epptr repH))) s4H)
            ((if npH ≠ none ∧ Fl4SpecA64.isActive nL then
              Fl4SpecA64.completeSignal (the npH) thread
            else do
              NonDet.when (npH ≠ none ∧ isBlocking) (Fl4SpecA64.maybeReturnSc (the npH) thread)
              match embEndpoint epH with
              | .sendEP q => do
                NonDet.assert (q ≠ [])
                let sender ← pure (the q.head?)
                Fl4SpecA64.tcbEpDequeue sender epptr
                let senderState ← Fl4SpecA64.getThreadState sender
                let data ← match senderState with | .blockedOnSend _ data => pure data | _ => NonDet.fail
                Fl4SpecA64.doIpcTransfer sender (some epptr) data.senderBadge data.senderCanGrant thread
                let scPtr ← Fl4SpecA64.getTcbObjRef Tcb.tcbSchedContext sender
                Fl4SpecA64.ifSporadicCurScAssertRefillUnblockCheck scPtr
                let fault ← Fl4SpecA64.threadGet Tcb.tcbFault sender
                if data.senderIsCall ∨ fault ≠ none then
                  if (data.senderCanGrant ∨ data.senderCanGrantReply) ∧ repH ≠ none then do
                    let senderSc ← Fl4SpecA64.getTcbObjRef Tcb.tcbSchedContext sender
                    let donate ← pure (decide (senderSc ≠ none ∧ ¬(fault.elim false Fl4SpecA64.isTimeoutFault = true)))
                    Fl4SpecA64.replyPush sender thread (the repH) donate
                  else Fl4SpecA64.setThreadState sender .inactive
                else do
                  Fl4SpecA64.setThreadState sender .running
                  Fl4SpecA64.possibleSwitchTo sender
              | _ => Fl4SpecA64.receiveIpcBlocked isBlocking thread epptr repH) s4L) := by
        intro nH nL hn s4H s4L hs4 hm4; subst hn
        rw [isActive_eq nH]
        by_cases hact : npH ≠ none ∧ Ipc_A.isActive nH = true
        · simp only [hact]
          cases npH with
          | none => exact absurd rfl hact.1
          | some p => exact completeSignal_equiv hop p thread s4H s4L hs4
        · simp only [hact, ↓reduceIte]
          refine mrelStep_bind_mem (mrel_when (by simp [holConj_eq_true, holNot_eq_true, holEq_eq_true])
            (fun h => by
              cases npH with
              | none => simp at h
              | some p => exact maybeReturnSc_equiv hop p thread) s4H s4L hs4)
            fun u5 _ _ s5H s5L hs5 hm5 => ?_
          cases u5
          cases epH with
          | IdleEP => exact receiveIpcBlocked_equiv isBlocking thread epptr repH s5H s5L hs5
          | RecvEP _ => exact receiveIpcBlocked_equiv isBlocking thread epptr repH s5H s5L hs5
          | SendEP q =>
            cases q with
            | nil =>
              simp only [embEndpoint, holNot, holEq, decide_true, Bool.not_true,
                holAssert_false, ne_eq, not_true_eq_false, assert_false]
              exact mrel_bind_fail (αH := Unit) (αL := Unit) (RestRel := RestRel) (ZH := ZH) (ZL := ZL) s5H s5L hs5
            | cons sender rest =>
              simp only [embEndpoint, holHd, List.head?, the]
              refine mrelStep_bind_mem (mrel_assert (by simp [holNot_eq_true, holEq_eq_true]) s5H s5L hs5)
                fun u5a _ _ s5aH s5aL hs5a hm5a => ?_
              have hs5aeq : s5aH = s5H := by
                simp only [holAssert, holNot, holEq, List.cons_ne_nil, decide_false, Bool.not_false,
                  Set.mem_ofPred_eq, Prod.mk.injEq] at hm5a
                exact hm5a.2.2
              subst s5aH
              refine mrelStep_bind_mem (mrel_return (Ra := Eq) rfl s5H s5aL hs5a)
                fun sH' sL' hs' s5bH s5bL hs5b hm5b => ?_; subst hs'
              simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm5b
              obtain ⟨hseq, hs5beq⟩ := hm5b; subst sH'; subst s5bH
              refine mrelStep_bind_mem (tcbEpDequeue_equiv sender epptr s5H s5bL hs5b)
                fun u6 _ _ s6H s6L hs6 hm6 => ?_; cases u6
              refine mrelStep_bind_mem (getThreadState_equiv sender s6H s6L hs6)
                fun ssH ssL hss s7H s7L hs7 hm7 => ?_; subst hss
              cases ssH with
              | BlockedOnSend ptr data =>
                simp only [embThreadState]
                refine mrelStep_bind_mem (mrel_return (Ra := FunRel embSenderPayload) rfl s7H s7L hs7)
                  fun dH dL hd s7aH s7aL hs7a hm7a => ?_; subst hd
                simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm7a
                obtain ⟨hdeq, hs7aeq⟩ := hm7a; subst dH; subst s7aH
                have hdit := hsafe1 (.SendEP (sender :: rest)) s2H hm2 npH s3H hm3 nH s4H hm4 hact s5H hm5
                  s6H hm6 ptr data s7H hm7
                refine mrelStep_bind (patched_doIpcTransfer_equiv hop sender (some epptr) data.sender_badge data.sender_can_grant thread hs7a hdit)
                  fun _ _ _ s8H s8L hs8 => ?_
                refine mrelStep_bind (getTcbObjRef_equiv (fun _ => rfl) sender s8H s8L hs8) fun spH spL hsp s9H s9L hs9 => ?_; subst hsp
                refine mrelStep_bind (ifSporadicCurScAssertRefillUnblockCheck_equiv spH s9H s9L hs9) fun _ _ _ s10H s10L hs10 => ?_
                refine mrelStep_bind (threadGet_equiv (Ra := OptRel (FunRel embFault))
                  (fun t => by cases hf' : t.tcb_fault <;> simp [OptRel, embTcb, hf']) sender s10H s10L hs10)
                  fun fH fL hf s11H s11L hs11 => ?_
                have hfNone : fH ≠ none ↔ fL ≠ none := by cases fH <;> cases fL <;> simp [OptRel] at hf ⊢
                have hto : fH.elim false Ipc_A.is_timeout_fault = fL.elim false Fl4SpecA64.isTimeoutFault := by
                  cases fH <;> cases fL <;> simp only [OptRel, FunRel] at hf
                  · rfl
                  · subst hf; exact (isTimeoutFault_eq _).symm
                by_cases hcf : data.sender_is_call = true ∨ fH ≠ none
                · have hcfL : data.sender_is_call = true ∨ fL ≠ none := by rwa [← hfNone]
                  simp only [embSenderPayload, hcf, hcfL, ↓reduceIte]
                  by_cases hgr : (data.sender_can_grant = true ∨ data.sender_can_grant_reply = true) ∧ repH ≠ none
                  · simp only [hgr, true_and, ne_eq, not_false_eq_true, ↓reduceIte]
                    refine mrelStep_bind (getTcbObjRef_equiv (fun _ => rfl) sender s11H s11L hs11) fun sscH sscL hssc s12H s12L hs12 => ?_; subst hssc
                    refine mrelStep_bind (mrel_return (Ra := Eq) (by rw [hto]) s12H s12L hs12) fun dnH dnL hdn s13H s13L hs13 => ?_; subst hdn
                    cases repH with
                    | none => exact absurd rfl hgr.2
                    | some r => exact replyPush_equiv hop sender thread r dnH s13H s13L hs13
                  · simp only [hgr, ↓reduceIte]; exact setThreadState_equiv sender .Inactive s11H s11L hs11
                · have hcfL : ¬(data.sender_is_call = true ∨ fL ≠ none) := by rwa [← hfNone]
                  simp only [embSenderPayload, hcf, hcfL, ↓reduceIte]
                  exact (mrel_kbind (setThreadState_equiv sender .Running) (possibleSwitchTo_equiv hop sender)) s11H s11L hs11
              | _ =>
                simp only [embThreadState]
                exact mrel_bind_fail (αH := Structures_A.sender_payload) (αL := SenderPayload)
                  (RestRel := RestRel) (ZH := ZH) (ZL := ZL) s7H s7L hs7
      cases npH with
      | none =>
        exact mrelStep_bind_mem (mrel_return (Ra := FunRel embNotification) rfl s3H s3L hs3)
          fun nH nL hn s4H s4L hs4 hm4 => hcontNtfn nH nL hn s4H s4L hs4 hm4
      | some p =>
        exact mrelStep_bind_mem (getNotification_equiv p s3H s3L hs3)
          fun nH nL hn s4H s4L hs4 hm4 => hcontNtfn nH nL hn s4H s4L hs4 hm4
    cases replyCap with
    | NullCap =>
      exact mrelStep_bind_mem (mrel_return (Ra := Eq) rfl sH s0L hs0)
        fun rH rL hr s1H s1L hs1 hm1 => hcontRep rH rL hr s1H s1L hs1 (hsafe rH s1H hm1)
    | ReplyCap r b =>
      simp only []
      rw [KHeap.holBind_assoc]
      refine mrelStep_bind_mem (getReplyTcb_equiv r sH s0L hs0) fun tpH tpL htp sA1H sA1L hsA1 hmA1 => ?_; subst htp
      rw [KHeap.holBind_assoc]
      refine mrelStep_bind_mem (mrel_when
          (by cases tpH <;> simp [holConj_eq_true, holNot_eq_true, holEq_eq_true, holTheOpt, the])
          (fun h => by
            cases tpH with
            | none => simp at h
            | some t =>
              simp only [holTheOpt, the]
              exact cancelIpc_equiv t) sA1H sA1L hsA1)
        fun uA2 _ _ sA2H sA2L hsA2 hmA2 => ?_
      cases uA2
      dsimp only [holKBind]
      refine mrelStep_bind_mem (mrel_return (Ra := Eq) rfl sA2H sA2L hsA2) fun rH rL hr s1H s1L hs1 hm1 => ?_
      have hrepMem : (rH, s1H) ∈ ((holBind (holLiftM Structures_A.reply_ext.reply_tcb
          (KHeap_A.get_simple_ko Structures_A.kernel_object.Reply r)) fun tptr =>
          holBind (holWhen (holConj (holNot (holEq tptr none)) (holNot (holEq (holTheOpt tptr) thread)))
            (IpcCancel_A.cancel_ipc (holTheOpt tptr))) (holKBind (holReturn (some r)))) sH).1 := by
        simp only [holBind, holKBind, Set.mem_ofPred_eq]
        exact ⟨(tpH, sA1H), hmA1, ((), sA2H), hmA2, hm1⟩
      exact hcontRep rH rL hr s1H s1L hs1 (hsafe rH s1H hrepMem)
    | _ =>
      simp only []
      exact mrel_bind_fail (αH := Option ObjRef) (αL := Option ObjRef) (RestRel := RestRel) (ZH := ZH) (ZL := ZL) sH s0L hs0
  | _ =>
    simp only [embCap]
    exact mrel_bind_fail (αH := ObjRef × Set CapRights_A.rights) (αL := ObjRef × CapRights)
      (RestRel := RestRel) (ZH := ZH) (ZL := ZL) sH sL hs

private theorem holAssert_mem {σ : Type} {b : Bool} {s s1 : σ} {u : Unit}
    (h : (u, s1) ∈ (holAssert b s).1) : b = true ∧ s1 = s := by
  simp only [holAssert, Set.mem_ofPred_eq, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.2⟩

private theorem getObject_mem {ptr : ObjRef} {ko : Structures_A.kernel_object}
    {s s1 : Structures_A.state ZH}
    (hm : (ko, s1) ∈ (KHeap_A.get_object ptr s).1) :
    s1 = s ∧ s.kheap ptr = some ko := by
  unfold KHeap_A.get_object KHeap_A.read_object at hm
  simp only [holFunApp, holGetsThe, holSwp] at hm
  cases hkh : s.kheap ptr with
  | none => simp [hkh, holAssertOpt, holFail] at hm
  | some k =>
    simp only [hkh, holAssertOpt, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm
    exact ⟨hm.2, congrArg some hm.1.symm⟩

private theorem setObject_mem {ptr : ObjRef} {obj : Structures_A.kernel_object}
    {s s1 : Structures_A.state ZH}
    (hm : ((), s1) ∈ (KHeap_A.set_object ptr obj s).1) :
    s1 = Structures_A.abstract_state.kheap_update (fun _ => holFunUpd s.kheap ptr (some obj)) s := by
  unfold KHeap_A.set_object at hm
  simp only [holBind, holKBind, holGet, holPut, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm
  rcases hm with ⟨⟨kobj, s0⟩, h0, ⟨_, sa⟩, ha, ⟨st, sb⟩, ⟨rfl, rfl⟩, _, hs1⟩
  have hs0 : s0 = s := (getObject_mem h0).1; subst s0
  have hsa : sa = s := (holAssert_mem ha).2; subst sa
  exact hs1

private theorem getSimpleKo_ep_mem {epptr : ObjRef} {ep : Structures_A.endpoint}
    {s s1 : Structures_A.state ZH}
    (hm : (ep, s1) ∈ (KHeap_A.get_simple_ko Structures_A.kernel_object.Endpoint epptr s).1) :
    s1 = s ∧ s.kheap epptr = some (.Endpoint ep) := by
  unfold KHeap_A.get_simple_ko at hm
  simp only [holBind, holKBind, Set.mem_ofPred_eq] at hm
  rcases hm with ⟨⟨ko, s0⟩, h0, ⟨_, sa⟩, ha, h1⟩
  have ⟨hs0, hkh⟩ := getObject_mem h0; subst s0
  have hsa : sa = s := (holAssert_mem ha).2; subst sa
  dsimp only at h1
  cases hko : ko with
  | Endpoint ep' =>
    have hpinv : Lib.partial_inv Structures_A.kernel_object.Endpoint (.Endpoint ep') = some ep' := by
      unfold Lib.partial_inv
      have hex1' : ∃! y, holEq (Structures_A.kernel_object.Endpoint y) (.Endpoint ep') = true :=
        ⟨ep', by simp [holEq], fun y hy => by simp only [holEq, decide_eq_true_eq] at hy; injection hy⟩
      have hex1 : holEx1 (fun y => holEq (Structures_A.kernel_object.Endpoint y) (.Endpoint ep')) = true := by
        simp [holEx1, holEq]
      have hthe : holThe (fun y => holEq (Structures_A.kernel_object.Endpoint y) (.Endpoint ep')) = ep' := by
        unfold holThe
        rw [dite_eq_left hex1']
        exact ((Classical.choose_spec hex1').2 ep' (by simp [holEq])).symm
      simp [hex1, hthe, holIf_true]
    rw [hko, hpinv] at h1
    simp only [holCaseOption, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at h1
    exact ⟨h1.2, by rw [hkh, hko, h1.1]⟩
  | _ =>
    have hpinv : Lib.partial_inv Structures_A.kernel_object.Endpoint ko = none := by
      unfold Lib.partial_inv
      have hex1 : holEx1 (fun y => holEq (Structures_A.kernel_object.Endpoint y) ko) = false := by
        simp only [holEx1, decide_eq_false_iff_not]
        rintro ⟨y, hy, _⟩; subst hko; simp [holEq] at hy
      simp [hex1, holIf_false]
    rw [hpinv] at h1
    simp [holCaseOption, holFail] at h1

private theorem tcbEpDequeue_kheap_ne {dest epptr q : ObjRef} {s s1 : Structures_A.state ZH}
    (hm : ((), s1) ∈ (IpcCancel_A.tcb_ep_dequeue dest epptr s).1) (hne : q ≠ epptr) :
    s1.kheap q = s.kheap q := by
  unfold IpcCancel_A.tcb_ep_dequeue at hm
  simp only [holBind, holKBind, holFunApp, holReturn, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm
  rcases hm with ⟨⟨ep, s0⟩, h0, ⟨_, sa⟩, ⟨rfl, rfl⟩, ⟨_, sb⟩, hassert, ⟨_, sc⟩, ⟨rfl, rfl⟩, ⟨ep', sd⟩, ⟨rfl, rfl⟩, hset⟩
  have hs0 := (getSimpleKo_ep_mem h0).1; subst s0
  have hsb : sb = s := (holAssert_mem hassert).2; subst sb
  unfold KHeap_A.set_simple_ko at hset
  simp only [holBind, holKBind, Set.mem_ofPred_eq] at hset
  rcases hset with ⟨⟨obj, se⟩, hget, ⟨_, sf⟩, ha1, ⟨_, sg⟩, ha2, hso⟩
  have hse : se = s := (getObject_mem hget).1; subst se
  have hsf : sf = s := (holAssert_mem ha1).2; subst sf
  have hsg : sg = s := (holAssert_mem ha2).2; subst sg
  rw [setObject_mem hso]
  simp [Structures_A.abstract_state.kheap_update, holFunUpd, hne]

private theorem threadGet_mem {α : Type} [Nonempty α] (f : Structures_A.tcb_ext Unit → α)
    {t : ObjRef} {v : α} {s s1 : Structures_A.state ZH}
    (hm : (v, s1) ∈ (KHeap_A.thread_get f t s).1) :
    s1 = s ∧ ∃ tcb, s.kheap t = some (.TCB tcb) ∧ f tcb = v := by
  unfold KHeap_A.thread_get KHeap_A.get_tcb KHeap_A.read_object at hm
  simp only [holBind, holFunApp, holGetsThe, holSwp, holReturn, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm
  rcases hm with ⟨⟨tcb, s0⟩, h0, hv, hs1⟩
  subst s1
  cases hkh : s.kheap t with
  | none => simp [hkh, holCaseOption, holAssertOpt, holFail] at h0
  | some ko =>
    cases ko with
    | TCB tcb' =>
      simp only [hkh, holCaseOption, Structures_A.case_kernel_object, holAssertOpt, holReturn,
        Set.mem_singleton_iff, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl⟩
      exact ⟨rfl, tcb, rfl, hv.symm⟩
    | _ =>
      simp [hkh, holCaseOption, Structures_A.case_kernel_object, holAssertOpt, holFail] at h0

private theorem lookupIpcBuffer_state_eq {isRcv : Bool} {t : ObjRef} {rbuf : Option ObjRef}
    {s s1 : Structures_A.state ZH}
    (hm : (rbuf, s1) ∈ (Patched.lookup_ipc_buffer isRcv t s).1) : s1 = s := by
  unfold Patched.lookup_ipc_buffer at hm
  simp only [holBind, holReturn, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm
  rcases hm with ⟨⟨bp, sa⟩, ha, ⟨sl, sb⟩, hsb, ⟨cap, sc⟩, hc, hcase⟩
  have hsa := (threadGet_mem _ ha).1; subst sa
  obtain ⟨hsl, hsbeq⟩ := Prod.mk.inj hsb
  subst sl; subst sb
  have hsc : sc = s := by
    unfold CSpaceAcc_A.get_cap at hc
    rcases hc with ⟨⟨obj, s0⟩, h0, ⟨caps, s0'⟩, h1, h2⟩
    have hs0 : s0 = s := (getObject_mem h0).1; subst s0
    have hs0' : s0' = s := by
      cases obj with
      | CNode sz cn =>
        simp only [Structures_A.case_kernel_object, holBind, holKBind, holReturn, Set.mem_ofPred_eq] at h1
        rcases h1 with ⟨⟨_, sx⟩, hx, hy⟩
        have hsx := (holAssert_mem hx).2; subst sx
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hy
        exact hy.2
      | TCB tcb => simp only [Structures_A.case_kernel_object, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at h1; exact h1.2
      | _ => simp [Structures_A.case_kernel_object, holFail] at h1
    subst s0'
    cases hcs : caps (t, Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 2)).2 with
    | none => simp [holAssertOpt, hcs, holFail] at h2
    | some cp => simp only [holAssertOpt, hcs, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at h2; exact h2.2
  subst sc
  cases cap with
  | ArchObjectCap ac =>
    cases ac with
    | FrameCap p R sz dev _ =>
      cases dev with
      | true =>
        simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap, holCaseBool_true,
          holFunApp, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hcase
        exact hcase.2
      | false =>
        simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap, holCaseBool_false,
          holFunApp] at hcase
        by_cases hc : holDisj (holLe VMRights_A.vm_read_write R)
            (holConj (holLe VMRights_A.vm_read_only R) (holNot isRcv)) = true
        · simp only [hc, holIf_true, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hcase; exact hcase.2
        · have hcF : holDisj (holLe VMRights_A.vm_read_write R)
              (holConj (holLe VMRights_A.vm_read_only R) (holNot isRcv)) = false := Bool.eq_false_iff.mpr hc
          simp only [hcF, holIf_false, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hcase; exact hcase.2
    | _ =>
      simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hcase
      exact hcase.2
  | _ =>
    simp only [Structures_A.case_cap, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hcase
    exact hcase.2

private theorem sendIpcSafe_of_fault {tptr epptr : ObjRef} {f : ExceptionTypes_A.fault}
    {s : Structures_A.state ZH}
    (hfault : ∃ tcb, s.kheap tptr = some (.TCB tcb) ∧ tcb.tcb_fault = some f) :
    ∀ canGrant, SendIpcSafe canGrant tptr epptr s := by
  rcases hfault with ⟨tcb, htcb, htf⟩
  intro canGrant _ dest rest s1 hm1 s2 hm2 b rep d s3 hm3 _ rbuf s4 hm4 s5 hm5
  have ⟨hs1, hep⟩ := getSimpleKo_ep_mem hm1; subst s1
  have hne : tptr ≠ epptr := by intro h; subst h; rw [htcb] at hep; cases hep
  have hk2 : s2.kheap tptr = some (.TCB tcb) := by rw [tcbEpDequeue_kheap_ne hm2 hne, htcb]
  have hs3 : s3 = s2 := (threadGet_mem _ hm3).1; subst s3
  have hs4 : s4 = s2 := lookupIpcBuffer_state_eq hm4; subst s4
  have ⟨_, tcb', htcb', hnone⟩ := threadGet_mem _ hm5
  rw [hk2] at htcb'; injection htcb' with h1; injection h1 with h2; subst h2
  rw [htf] at hnone; cases hnone

def send_fault_ipc_p (tptr : ObjRef) (handler_cap : Structures_A.cap)
    (fault : ExceptionTypes_A.fault) (can_donate : Bool) :
    HolNonDet (Structures_A.state ZH) Bool :=
  match handler_cap with
  | .EndpointCap _ref _badge rights =>
    holBind (KHeap_A.thread_set (fun tcb => Structures_A.tcb.tcb_fault_update (fun _ => some fault) tcb) tptr) (holKBind
      (holBind (send_ipc_p true false (Structures_A.cap_ep_badge handler_cap)
          (holMember .AllowGrant rights) (holMember .AllowGrantReply rights) can_donate tptr
          (Structures_A.cap_ep_ptr handler_cap)) (holKBind (holReturn true))))
  | .NullCap => holReturn false
  | _ => holFail

theorem patched_sendFaultIpc_equiv (hop : OpaqueRel RestRel)
    (tptr : ObjRef) (handlerCap : Structures_A.cap)
    (fault : ExceptionTypes_A.fault) (canDonate : Bool) :
    MRel SR Eq
      (send_fault_ipc_p tptr handlerCap fault canDonate)
      (Fl4SpecA64.sendFaultIpc tptr (embCap handlerCap) (embFault fault) canDonate) := by
  intro sH sL hs
  cases handlerCap with
  | NullCap => exact mrel_return rfl sH sL hs
  | EndpointCap ref badge rights =>
    unfold send_fault_ipc_p Fl4SpecA64.sendFaultIpc
    simp only [embCap, Structures_A.cap_ep_badge, Structures_A.cap_ep_ptr,
      Fl4SpecA64.capEpBadge, Fl4SpecA64.capEpPtr]
    refine mrelStep_bind_mem (threadSet_equiv (fun t => by simp [embTcb, Structures_A.tcb.tcb_fault_update]) tptr sH sL hs)
      fun u1 _ _ s1H s1L hs1 hm1 => ?_
    cases u1
    have hfault : ∃ tcb, s1H.kheap tptr = some (.TCB tcb) ∧ tcb.tcb_fault = some fault := by
      unfold KHeap_A.thread_set at hm1
      simp only [holBind, holFunApp, Set.mem_ofPred_eq] at hm1
      rcases hm1 with ⟨⟨tcb, s0⟩, _, hso⟩
      rw [setObject_mem hso]
      exact ⟨Structures_A.tcb.tcb_fault_update (fun _ => some fault) tcb,
        by simp [Structures_A.abstract_state.kheap_update, holFunUpd],
        by simp [Structures_A.tcb.tcb_fault_update]⟩
    have hG : holMember CapRights_A.rights.AllowGrant rights = decide (Rights.allowGrant ∈ embRightsSet rights) := by
      apply Bool.eq_iff_iff.mpr
      rw [holMember_eq_true, decide_eq_true_eq]
      exact (embRightsSet_mem .AllowGrant rights).symm
    have hGR : holMember CapRights_A.rights.AllowGrantReply rights = decide (Rights.allowGrantReply ∈ embRightsSet rights) := by
      apply Bool.eq_iff_iff.mpr
      rw [holMember_eq_true, decide_eq_true_eq]
      exact (embRightsSet_mem .AllowGrantReply rights).symm
    rw [hG, hGR]
    refine mrelStep_bind (patched_sendIpc_equiv hop true false badge _ _ canDonate tptr ref hs1
        (sendIpcSafe_of_fault hfault _))
      fun _ _ _ s2H s2L hs2 => mrel_return rfl s2H s2L hs2
  | _ => exact mrel_fail sH sL hs

def handle_timeout_p (tptr : ObjRef) (ex : ExceptionTypes_A.fault) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (Ipc_A.is_valid_timeout_handler tptr) fun valid =>
    holBind (holAssert valid) (holKBind
      (holBind (holReturn (Tcb_A.get_tcb_timeout_handler_ptr tptr)) fun slot =>
        holBind (CSpaceAcc_A.get_cap slot) fun cap =>
          holBind (send_fault_ipc_p tptr cap ex false) (holKBind (holReturn ()))))

theorem patched_handleTimeout_equiv (hop : OpaqueRel RestRel)
    (tptr : ObjRef) (ex : ExceptionTypes_A.fault) :
    MRel SR Eq
      (handle_timeout_p tptr ex) (Fl4SpecA64.handleTimeout tptr (embFault ex)) := by
  unfold handle_timeout_p Fl4SpecA64.handleTimeout
  refine mrel_bind (isValidTimeoutHandler_equiv tptr) fun vH vL hv => ?_; subst hv
  refine mrel_kbind (mrel_assert (by simp)) ?_
  refine mrel_bind (mrel_return (Ra := fun x y => x = Tcb_A.get_tcb_timeout_handler_ptr tptr ∧ y = x)
    ⟨rfl, (getTcbTimeoutHandlerPtr_eq tptr).symm⟩) fun slH slL ⟨h1, h2⟩ => ?_; subst h1; subst h2
  have hnonExt : NonExtTcbSlot (Tcb_A.get_tcb_timeout_handler_ptr tptr).2 := by
    simp only [NonExtTcbSlot, Tcb_A.get_tcb_timeout_handler_ptr, Structures_A.tcb_cnode_index]; decide
  refine mrel_bind (getCap_equiv_nonExt _ hnonExt) fun cH cL hc => ?_; subst hc
  exact mrel_kbind (patched_sendFaultIpc_equiv hop tptr cH ex false) (mrel_return rfl)

def handle_fault_p (thread : ObjRef) (ex : ExceptionTypes_A.fault) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holReturn (Tcb_A.get_tcb_fault_handler_ptr thread)) fun slot =>
    holBind (CSpaceAcc_A.get_cap slot) fun cap =>
      holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_sched_context thread) fun sc_opt =>
        holBind (send_fault_ipc_p thread cap ex (holNot (holEq sc_opt none))) fun has_fh =>
          holBind (holUnless has_fh (Ipc_A.handle_no_fault thread)) (holKBind (holReturn ()))

theorem patched_handleFault_equiv (hop : OpaqueRel RestRel)
    (thread : ObjRef) (ex : ExceptionTypes_A.fault) :
    MRel SR Eq
      (handle_fault_p thread ex) (Fl4SpecA64.handleFault thread (embFault ex)) := by
  unfold handle_fault_p Fl4SpecA64.handleFault
  refine mrel_bind (mrel_return (Ra := fun x y => x = Tcb_A.get_tcb_fault_handler_ptr thread ∧ y = x)
    ⟨rfl, (getTcbFaultHandlerPtr_eq thread).symm⟩) fun slH slL ⟨h1, h2⟩ => ?_; subst h1; subst h2
  have hnonExt : NonExtTcbSlot (Tcb_A.get_tcb_fault_handler_ptr thread).2 := by
    simp only [NonExtTcbSlot, Tcb_A.get_tcb_fault_handler_ptr, Structures_A.tcb_cnode_index]; decide
  refine mrel_bind (getCap_equiv_nonExt _ hnonExt) fun cH cL hc => ?_; subst hc
  refine mrel_bind (threadGet_equiv (fun _ => rfl) thread) fun soH soL hso => ?_; subst hso
  have hdon : holNot (holEq soH none) = decide (soH ≠ none) := by cases soH <;> simp [holNot, holEq]
  rw [hdon]
  refine mrel_bind (patched_sendFaultIpc_equiv hop thread cH ex _) fun fhH fhL hfh => ?_; subst hfh
  exact mrel_kbind (mrel_unless (by simp) fun _ => handleNoFault_equiv thread) (mrel_return rfl)

def do_reply_transfer_p (sender reply : ObjRef) (grant : Bool) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holLiftM Structures_A.reply_ext.reply_tcb (KHeap_A.get_simple_ko Structures_A.kernel_object.Reply reply)) fun recv_opt =>
    holMaybeM (fun receiver =>
      holBind (KHeap_A.get_thread_state receiver) fun state =>
        match state with
        | .BlockedOnReply r =>
          holBind (holAssert (holEq r reply)) (holKBind
            (holBind (IpcCancel_A.reply_remove receiver reply) (holKBind
              (holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context receiver) fun sc_opt =>
                holBind (Sporadic_A.if_cond_refill_unblock_check sc_opt (some false) (some false)) (holKBind
                  (holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_fault receiver) fun fault =>
                    holBind (match fault with
                      | none =>
                        holBind (do_ipc_transfer_p sender none 0 grant receiver) (holKBind
                          (KHeap_A.set_thread_state receiver .Running))
                      | some f =>
                        holBind (Ipc_A.get_message_info sender) fun mi =>
                          holBind (Patched.lookup_ipc_buffer false sender) fun buf =>
                            holBind (Tcb_A.get_mrs sender buf mi) fun mrs =>
                              holBind (Ipc_A.handle_fault_reply f receiver mi.mi_label mrs) fun restart =>
                                holBind (KHeap_A.thread_set (fun tcb => Structures_A.tcb.tcb_fault_update (fun _ => none) tcb) receiver) (holKBind
                                  (KHeap_A.set_thread_state receiver (if restart then .Restart else .Inactive)))) (holKBind
                      (holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context receiver) fun sc_opt1 =>
                        holBind (KHeap_A.get_thread_state receiver) fun state1 =>
                          holWhen (holConj (holNot (holEq sc_opt1 none)) (Structures_A.runnable state1))
                            (holBind (holAssertOpt sc_opt1) fun sc_ptr =>
                              holBind (KHeap_A.get_sched_context sc_ptr) fun sc =>
                                holBind (holGets fun s => s.cur_time) fun curtime =>
                                  if KHeap_A.refill_ready' 0 curtime (holHd sc.sc_refills) = true ∧
                                     KHeap_A.refill_sufficient 0 (holHd sc.sc_refills) = true then
                                    KHeap_A.possible_switch_to receiver
                                  else
                                    holBind (holGetsThe (KHeap_A.get_tcb receiver)) fun tcb =>
                                      if Structures_A.is_ep_cap tcb.tcb_timeout_handler = true ∧
                                         ¬(fault.elim false Ipc_A.is_timeout_fault = true) then
                                        handle_timeout_p receiver (.Timeout sc.sc_badge)
                                      else SchedContext_A.postpone sc_ptr)))))))))
        | _ => holReturn ()) recv_opt

/-- State-indexed, run-guarded safety predicate for `do_reply_transfer_p`. -/
def DoReplyTransferSafe (sender reply : ObjRef) (grant : Bool)
    (sH : Structures_A.state ZH) : Prop :=
  ∀ receiver s1, (some receiver, s1) ∈ (holLiftM Structures_A.reply_ext.reply_tcb
      (KHeap_A.get_simple_ko Structures_A.kernel_object.Reply reply) sH).1 →
    ∀ s2, (.BlockedOnReply reply, s2) ∈ (KHeap_A.get_thread_state receiver s1).1 →
      ∀ s4, ((), s4) ∈ (IpcCancel_A.reply_remove receiver reply s2).1 →
        ∀ scOpt s5, (scOpt, s5) ∈ (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context receiver s4).1 →
          ∀ s6, ((), s6) ∈ (Sporadic_A.if_cond_refill_unblock_check scOpt (some false) (some false) s5).1 →
            ∀ (fault : Option ExceptionTypes_A.fault) s7,
                (fault, s7) ∈ (KHeap_A.thread_get Structures_A.tcb_ext.tcb_fault receiver s6).1 →
              (fault = none → DoIpcTransferSafe sender none grant receiver s7) ∧
              ∀ s8, ((), s8) ∈ ((match fault with
                | none =>
                  holBind (do_ipc_transfer_p sender none 0 grant receiver) (holKBind
                    (KHeap_A.set_thread_state receiver .Running))
                | some f =>
                  holBind (Ipc_A.get_message_info sender) fun mi =>
                    holBind (Patched.lookup_ipc_buffer false sender) fun buf =>
                      holBind (Tcb_A.get_mrs sender buf mi) fun mrs =>
                        holBind (Ipc_A.handle_fault_reply f receiver mi.mi_label mrs) fun restart =>
                          holBind (KHeap_A.thread_set (fun tcb => Structures_A.tcb.tcb_fault_update (fun _ => none) tcb) receiver) (holKBind
                            (KHeap_A.set_thread_state receiver (if restart then .Restart else .Inactive))) :
                  HolNonDet (Structures_A.state ZH) Unit) s7).1 →
                ∀ scPtr s9, (some scPtr, s9) ∈ (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context receiver s8).1 →
                  ∀ st1 s10, (st1, s10) ∈ (KHeap_A.get_thread_state receiver s9).1 →
                    Structures_A.runnable st1 = true →
                    ∀ sc s11, (sc, s11) ∈ (KHeap_A.get_sched_context scPtr s10).1 →
                      sc.sc_refills ≠ []

theorem patched_doReplyTransfer_equiv (hop : OpaqueRel RestRel)
    (sender reply : ObjRef) (grant : Bool)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : DoReplyTransferSafe sender reply grant sH) :
    MRelStep SR Eq
      (do_reply_transfer_p sender reply grant sH) (Fl4SpecA64.doReplyTransfer sender reply grant sL) := by
  unfold do_reply_transfer_p Fl4SpecA64.doReplyTransfer
  refine mrelStep_bind_mem (getReplyTcb_equiv reply sH sL hs) fun roH roL hro s1H s1L hs1 hm1 => ?_; subst hro
  cases roH with
  | none => exact mrel_return rfl s1H s1L hs1
  | some receiver =>
    simp only [holMaybeM, NonDet.maybeM]
    refine mrelStep_bind_mem (getThreadState_equiv receiver s1H s1L hs1) fun stH stL hst s2H s2L hs2 hm2 => ?_; subst hst
    cases stH with
    | BlockedOnReply r =>
      simp only [embThreadState]
      refine mrelStep_bind_mem (mrel_assert (by simp [holEq_eq_true]) s2H s2L hs2) fun u3 _ _ s3H s3L hs3 hm3 => ?_
      have hreq : r = reply ∧ s3H = s2H := by
        by_cases he : r = reply
        · simp only [holAssert, holEq, he, decide_true, Set.mem_ofPred_eq, Prod.mk.injEq] at hm3
          exact ⟨he, hm3.2.2⟩
        · simp [holAssert, holEq, he] at hm3
      rcases hreq with ⟨rfl, rfl⟩
      refine mrelStep_bind_mem (replyRemove_equiv hop receiver r s3H s3L hs3) fun u4 _ _ s4H s4L hs4 hm4 => ?_; cases u4
      refine mrelStep_bind_mem (getTcbObjRef_equiv (fun _ => rfl) receiver s4H s4L hs4) fun soH soL hso s5H s5L hs5 hm5 => ?_; subst hso
      refine mrelStep_bind_mem (ifSporadicCurScTestRefillUnblockCheck_equiv soH s5H s5L hs5) fun u6 _ _ s6H s6L hs6 hm6 => ?_; cases u6
      refine mrelStep_bind_mem (threadGet_equiv (Ra := OptRel (FunRel embFault))
        (fun t => by cases hf' : t.tcb_fault <;> simp [OptRel, embTcb, hf']) receiver s6H s6L hs6) fun fH fL hf s7H s7L hs7 hm7 => ?_
      obtain ⟨hditSafe, htailRefills⟩ := hsafe receiver s1H hm1 s3H hm2 s4H hm4 soH s5H hm5 s6H hm6 fH s7H hm7
      have htail : ∀ s8H s8L, SR s8H s8L →
          (∀ scPtr s9, (some scPtr, s9) ∈ (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context receiver s8H).1 →
            ∀ st1 s10, (st1, s10) ∈ (KHeap_A.get_thread_state receiver s9).1 →
              Structures_A.runnable st1 = true →
              ∀ sc s11, (sc, s11) ∈ (KHeap_A.get_sched_context scPtr s10).1 →
                sc.sc_refills ≠ []) →
          MRelStep SR Eq
          ((holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context receiver) fun sc_opt1 =>
            holBind (KHeap_A.get_thread_state receiver) fun state1 =>
              holWhen (holConj (holNot (holEq sc_opt1 none)) (Structures_A.runnable state1))
                (holBind (holAssertOpt sc_opt1) fun sc_ptr =>
                  holBind (KHeap_A.get_sched_context sc_ptr) fun sc =>
                    holBind (holGets fun s => s.cur_time) fun curtime =>
                      if KHeap_A.refill_ready' 0 curtime (holHd sc.sc_refills) = true ∧
                         KHeap_A.refill_sufficient 0 (holHd sc.sc_refills) = true then
                        KHeap_A.possible_switch_to receiver
                      else
                        holBind (holGetsThe (KHeap_A.get_tcb receiver)) fun tcb =>
                          if Structures_A.is_ep_cap tcb.tcb_timeout_handler = true ∧
                             ¬(fH.elim false Ipc_A.is_timeout_fault = true) then
                            handle_timeout_p receiver (.Timeout sc.sc_badge)
                          else SchedContext_A.postpone sc_ptr)) s8H)
          ((do
            let scOpt1 ← Fl4SpecA64.getTcbObjRef Tcb.tcbSchedContext receiver
            let state1 ← Fl4SpecA64.getThreadState receiver
            NonDet.when (scOpt1 ≠ none ∧ Fl4SpecA64.runnable state1) do
              let scPtr ← NonDet.assertOpt scOpt1
              let sc ← Fl4SpecA64.getSchedContext scPtr
              let curtime ← NonDet.gets fun s : State ZL => s.curTime
              if Fl4SpecA64.refillReady curtime (Fl4SpecA64.refillHd sc) ∧
                 Fl4SpecA64.refillSufficient 0 (Fl4SpecA64.refillHd sc) then
                Fl4SpecA64.possibleSwitchTo receiver
              else do
                let tcb ← NonDet.getsThe (Fl4SpecA64.getTcb receiver)
                if Fl4SpecA64.isEpCap tcb.tcbTimeoutHandler ∧
                   ¬(fL.elim false Fl4SpecA64.isTimeoutFault = true) then
                  Fl4SpecA64.handleTimeout receiver (.timeout sc.scBadge)
                else Fl4SpecA64.postpone scPtr) s8L) := by
        intro s8H s8L hs8 href8
        refine mrelStep_bind_mem (getTcbObjRef_equiv (fun _ => rfl) receiver s8H s8L hs8) fun so1H so1L hso1 s9H s9L hs9 hm9 => ?_; subst hso1
        refine mrelStep_bind_mem (getThreadState_equiv receiver s9H s9L hs9) fun st1H st1L hst1 s10H s10L hs10 hm10 => ?_; subst hst1
        by_cases hcondW : so1H ≠ none ∧ Structures_A.runnable st1H = true
        · have hcondH : holConj (holNot (holEq so1H none)) (Structures_A.runnable st1H) = true := by
            simp [holConj_eq_true, holNot_eq_true, holEq_eq_true, hcondW]
          have hcondL : so1H ≠ none ∧ Fl4SpecA64.runnable (embThreadState st1H) = true := by
            rw [runnable_eq]; exact hcondW
          simp only [holWhen, NonDet.when, hcondH, ite_true, ite_eq_left hcondL]
          obtain ⟨hneOpt, hrun1⟩ := hcondW
          cases so1H with
          | none => exact absurd rfl hneOpt
          | some sp0 =>
            refine mrelStep_bind_mem (mrel_assertOpt (Ra := Eq) (by simp [OptRel]) s10H s10L hs10)
              fun spH spL hsp s12H s12L hs12 hm12 => ?_; subst hsp
            simp only [holAssertOpt, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm12
            obtain ⟨hspEq, hs12eq⟩ := hm12; subst spH; subst s12H
            refine mrelStep_bind_mem (getSchedContext_equiv sp0 s10H s12L hs12)
              fun scH scL hsc s13H s13L hs13 hm13 => ?_; subst hsc
            have hne : scH.sc_refills ≠ [] := href8 sp0 s9H hm9 st1H s10H hm10 hrun1 scH s13H hm13
            refine mrelStep_bind (mrel_gets (Ra := Eq) (fun _ _ hs => hs.curTime_eq.symm) s13H s13L hs13)
              fun ctH ctL hct s14H s14L hs14 => ?_; subst hct
            have hrhd : Fl4SpecA64.refillHd (embSchedContext scH) = embRefill (holHd scH.sc_refills) := by
              cases hrf : scH.sc_refills with
              | nil => exact absurd hrf hne
              | cons r rs =>
                simp [Fl4SpecA64.refillHd, embSchedContext, hrf, holHd, the]
            have hcond : (KHeap_A.refill_ready' 0 ctH (holHd scH.sc_refills) = true ∧
                KHeap_A.refill_sufficient 0 (holHd scH.sc_refills) = true) ↔
                (Fl4SpecA64.refillReady ctH (Fl4SpecA64.refillHd (embSchedContext scH)) = true ∧
                 Fl4SpecA64.refillSufficient 0 (Fl4SpecA64.refillHd (embSchedContext scH)) = true) := by
              rw [hrhd, Fl4SpecA64.refillReady, refillReady'_eq, refillSufficient_eq hop]
            by_cases hrr : KHeap_A.refill_ready' 0 ctH (holHd scH.sc_refills) = true ∧
                KHeap_A.refill_sufficient 0 (holHd scH.sc_refills) = true
            · have hrrL := hcond.mp hrr
              simp only [hrr, hrrL]
              exact possibleSwitchTo_equiv hop receiver s14H s14L hs14
            · have hrrL := mt hcond.mpr hrr
              simp only [hrr, hrrL, ↓reduceIte]
              refine mrelStep_bind (mrel_getsThe (getTcb_equiv receiver) s14H s14L hs14) fun tH tL ht s15H s15L hs15 => ?_; subst ht
              have hto : fH.elim false Ipc_A.is_timeout_fault = fL.elim false Fl4SpecA64.isTimeoutFault := by
                cases fH <;> cases fL <;> simp only [OptRel, FunRel] at hf
                · rfl
                · subst hf; exact (isTimeoutFault_eq _).symm
              have hth : Structures_A.is_ep_cap tH.tcb_timeout_handler = Fl4SpecA64.isEpCap (embTcb tH).tcbTimeoutHandler :=
                (isEpCap_eq tH.tcb_timeout_handler).symm
              rw [hth, hto]
              by_cases hthc : Fl4SpecA64.isEpCap (embTcb tH).tcbTimeoutHandler = true ∧
                  ¬(fL.elim false Fl4SpecA64.isTimeoutFault = true)
              · simp only [hthc]
                exact patched_handleTimeout_equiv hop receiver (.Timeout scH.sc_badge) s15H s15L hs15
              · simp only [hthc, ↓reduceIte]
                exact postpone_equiv sp0 s15H s15L hs15
        · have hcondH : holConj (holNot (holEq so1H none)) (Structures_A.runnable st1H) = false :=
            Bool.eq_false_iff.mpr (by simpa [holConj_eq_true, holNot_eq_true, holEq_eq_true] using hcondW)
          have hcondL : ¬(so1H ≠ none ∧ Fl4SpecA64.runnable (embThreadState st1H) = true) := by
            rw [runnable_eq]; exact hcondW
          simp only [holWhen, NonDet.when, hcondH, Bool.false_eq_true, ite_false, ite_eq_right hcondL]
          exact mrel_return rfl s10H s10L hs10
      cases fH with
      | none =>
        cases fL with
        | none =>
          rw [KHeap.holBind_assoc]
          refine mrelStep_bind_mem (patched_doIpcTransfer_equiv hop sender none 0 grant receiver hs7 (hditSafe rfl))
            fun u8 _ _ s8H s8L hs8 hm8 => ?_; cases u8
          refine mrelStep_bind_mem (setThreadState_equiv receiver .Running s8H s8L hs8)
            fun u9 _ _ s9H s9L hs9 hm9 => ?_; cases u9
          exact htail s9H s9L hs9 (htailRefills s9H ⟨((), s8H), hm8, hm9⟩)
        | some _ => simp [OptRel] at hf
      | some fH' =>
        cases fL with
        | none => simp [OptRel] at hf
        | some fL' =>
          simp only [OptRel, FunRel] at hf
          subst hf
          rw [KHeap.holBind_assoc]
          refine mrelStep_bind_mem (getMessageInfo_equiv sender s7H s7L hs7) fun miH miL hmi s8H s8L hs8 hm8 => ?_; subst hmi
          rw [KHeap.holBind_assoc]
          refine mrelStep_bind_mem (Patched.patched_lookupIpcBuffer_equiv false sender s8H s8L hs8) fun bH bL hb s9H s9L hs9 hm9 => ?_; subst hb
          rw [KHeap.holBind_assoc]
          refine mrelStep_bind_mem (getMrs_equiv sender bH miH s9H s9L hs9) fun mH mL hm s10H s10L hs10 hm10 => ?_; subst hm
          rw [KHeap.holBind_assoc]
          refine mrelStep_bind_mem (handleFaultReply_equiv fH' receiver miH.mi_label mH s10H s10L hs10) fun rH rL hr s11H s11L hs11 hm11 => ?_; subst hr
          rw [KHeap.holBind_assoc]
          refine mrelStep_bind_mem (threadSet_equiv (fun t => by simp [embTcb, Structures_A.tcb.tcb_fault_update]) receiver s11H s11L hs11)
            fun u12 _ _ s12H s12L hs12 hm12 => ?_; cases u12
          cases rH with
          | true =>
            refine mrelStep_bind_mem (setThreadState_equiv receiver .Restart s12H s12L hs12)
              fun u13 _ _ s13H s13L hs13 hm13 => ?_; cases u13
            exact htail s13H s13L hs13 (htailRefills s13H
              ⟨(miH, s8H), hm8, (bH, s9H), hm9, (mH, s10H), hm10, (true, s11H), hm11, ((), s12H), hm12, hm13⟩)
          | false =>
            refine mrelStep_bind_mem (setThreadState_equiv receiver .Inactive s12H s12L hs12)
              fun u13 _ _ s13H s13L hs13 hm13 => ?_; cases u13
            exact htail s13H s13L hs13 (htailRefills s13H
              ⟨(miH, s8H), hm8, (bH, s9H), hm9, (mH, s10H), hm10, (false, s11H), hm11, ((), s12H), hm12, hm13⟩)
    | _ => exact mrel_return rfl s2H s2L hs2

/-! ## Delta #5: `endTimeslice` (`ThreadState.ext .runningVM` guard) -/

/-- State invariant: `curThread` points to a TCB in `kheap`. -/
def CurThreadIsTcb (sH : Structures_A.state ZH) : Prop :=
  ∃ tcb, sH.kheap sH.cur_thread = some (.TCB tcb)

/-- **DELTA #5 (`endTimeslice` FL4 hook on `ThreadState.ext .runningVM`)**:
When `sL.curThread` holds a TCB in the FL4 extension state `ThreadState.ext .runningVM`,
`Fl4SpecA64.endTimeslice canTimeout` evaluates `valid := false` and skips
`handleTimeout` (proceeding directly to the requeue/postpone `else` branch),
even when `canTimeout = true`, `¬roundRobin`, and `tcb.tcbTimeoutHandler` is
a valid `EndpointCap`. On every state in the image of `embThreadState`,
`tcbState` is never `.ext _`, so `patched_endTimeslice_equiv` recovers exact
bisimulation under `StateRel ∧ CurThreadIsTcb`. -/
theorem endTimeslice_runningVM_delta (sL : State ZL) (tcb : Tcb)
    (htcb : sL.kheap sL.curThread = some (.tcb tcb))
    (hvm : tcb.tcbState = .ext .runningVM) (canTimeout : Bool) :
    Fl4SpecA64.endTimeslice canTimeout sL =
      (do
        let scPtr ← NonDet.gets fun s : State ZL => s.curSc
        let _ ← Fl4SpecA64.isRoundRobin scPtr
        let ct ← NonDet.gets fun s : State ZL => s.curThread
        let ready ← Fl4SpecA64.getScRefillReady scPtr
        let sufficient ← Fl4SpecA64.getScRefillSufficient scPtr 0
        if ready ∧ sufficient then Fl4SpecA64.tcbSchedAction Fl4SpecA64.tcbSchedAppend ct
        else Fl4SpecA64.postpone scPtr) sL := by
  have hisRR_st : ∀ b s', (b, s') ∈ (Fl4SpecA64.isRoundRobin sL.curSc sL).1 → s' = sL := by
    intro b s' hm
    unfold Fl4SpecA64.isRoundRobin Fl4SpecA64.getSchedContext Fl4SpecA64.getObject at hm
    simp only [NonDet.bind, NonDet.pure, Bind.bind, Pure.pure,
      Set.mem_singleton_iff] at hm
    rcases hm with ⟨⟨sc, s1⟩, ⟨⟨ko, s2⟩, hko, hcase⟩, rfl, rfl⟩
    have hs2 := getsThe_state_eq _ sL s2 ko hko
    subst s2
    cases ko <;> simp [NonDet.fail, NonDet.pure] at hcase
    exact hcase.2
  have hts : Fl4SpecA64.getThreadState sL.curThread sL = ({(ThreadState.ext .runningVM, sL)}, False) := by
    unfold Fl4SpecA64.getThreadState Fl4SpecA64.threadGet Fl4SpecA64.getTcb Fl4SpecA64.readObject
    simp [NonDet.bind, NonDet.getsThe, NonDet.assertOpt, NonDet.pure, Bind.bind, Pure.pure, htcb, hvm]
  have hcont : ∀ (rr : Bool),
      ((do
        let ct ← NonDet.gets fun s : State ZL => s.curThread
        let ts ← Fl4SpecA64.getThreadState ct
        let valid ← match ts with
          | .ext .runningVM => pure false
          | _ => Fl4SpecA64.isValidTimeoutHandler ct
        if canTimeout ∧ ¬rr ∧ valid then do
          let sc ← Fl4SpecA64.getSchedContext sL.curSc
          Fl4SpecA64.handleTimeout ct (.timeout sc.scBadge)
        else do
          let ready ← Fl4SpecA64.getScRefillReady sL.curSc
          let sufficient ← Fl4SpecA64.getScRefillSufficient sL.curSc 0
          if ready ∧ sufficient then Fl4SpecA64.tcbSchedAction Fl4SpecA64.tcbSchedAppend ct
          else Fl4SpecA64.postpone sL.curSc) sL) =
      ((do
        let ct ← NonDet.gets fun s : State ZL => s.curThread
        let ready ← Fl4SpecA64.getScRefillReady sL.curSc
        let sufficient ← Fl4SpecA64.getScRefillSufficient sL.curSc 0
        if ready ∧ sufficient then Fl4SpecA64.tcbSchedAction Fl4SpecA64.tcbSchedAppend ct
        else Fl4SpecA64.postpone sL.curSc) sL) := by
    intro rr
    simp only [NonDet.bind, NonDet.gets, NonDet.pure, Bind.bind, Pure.pure, hts,
      Set.mem_singleton_iff, exists_eq_left, false_or, Bool.false_eq_true, and_false, ↓reduceIte]
    rfl
  change NonDet.bind (NonDet.gets fun s : State ZL => s.curSc) (fun scPtr =>
      NonDet.bind (Fl4SpecA64.isRoundRobin scPtr) (fun rr =>
        do
          let ct ← NonDet.gets fun s : State ZL => s.curThread
          let ts ← Fl4SpecA64.getThreadState ct
          let valid ← match ts with
            | .ext .runningVM => pure false
            | _ => Fl4SpecA64.isValidTimeoutHandler ct
          if canTimeout ∧ ¬rr ∧ valid then do
            let sc ← Fl4SpecA64.getSchedContext scPtr
            Fl4SpecA64.handleTimeout ct (.timeout sc.scBadge)
          else do
            let ready ← Fl4SpecA64.getScRefillReady scPtr
            let sufficient ← Fl4SpecA64.getScRefillSufficient scPtr 0
            if ready ∧ sufficient then Fl4SpecA64.tcbSchedAction Fl4SpecA64.tcbSchedAppend ct
            else Fl4SpecA64.postpone scPtr)) sL =
    NonDet.bind (NonDet.gets fun s : State ZL => s.curSc) (fun scPtr =>
      NonDet.bind (Fl4SpecA64.isRoundRobin scPtr) (fun _ =>
        do
          let ct ← NonDet.gets fun s : State ZL => s.curThread
          let ready ← Fl4SpecA64.getScRefillReady scPtr
          let sufficient ← Fl4SpecA64.getScRefillSufficient scPtr 0
          if ready ∧ sufficient then Fl4SpecA64.tcbSchedAction Fl4SpecA64.tcbSchedAppend ct
          else Fl4SpecA64.postpone scPtr)) sL
  simp only [NonDet.bind, NonDet.gets, Set.mem_singleton_iff, exists_eq_left, false_or]
  apply Prod.ext
  · ext ⟨a, s'⟩
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨⟨rr, s1⟩, hmem, hrest⟩
    · have hs1 : s1 = sL := hisRR_st rr s1 hmem; subst s1
      exact ⟨(rr, sL), hmem, by rw [← hcont rr]; exact hrest⟩
    · have hs1 : s1 = sL := hisRR_st rr s1 hmem; subst s1
      exact ⟨(rr, sL), hmem, by rw [hcont rr]; exact hrest⟩
  · apply propext
    constructor <;> rintro (h | ⟨⟨rr, s1⟩, hmem, hfail⟩)
    · exact Or.inl h
    · have hs1 : s1 = sL := hisRR_st rr s1 hmem; subst s1
      exact Or.inr ⟨(rr, sL), hmem, by rw [← hcont rr]; exact hfail⟩
    · exact Or.inl h
    · have hs1 : s1 = sL := hisRR_st rr s1 hmem; subst s1
      exact Or.inr ⟨(rr, sL), hmem, by rw [hcont rr]; exact hfail⟩

def end_timeslice_p (canTimeout : Bool) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holGets fun s => s.cur_sc) fun sc_ptr =>
    holBind (Sporadic_A.is_round_robin sc_ptr) fun round_robin =>
      holBind (holGets fun s => s.cur_thread) fun ct =>
        holBind (Ipc_A.is_valid_timeout_handler ct) fun valid =>
          if canTimeout = true ∧ round_robin = false ∧ valid = true then
            holBind (KHeap_A.get_sched_context sc_ptr) fun sc =>
              handle_timeout_p ct (.Timeout sc.sc_badge)
          else
            holBind (KHeap_A.get_sc_refill_ready sc_ptr) fun ready =>
              holBind (KHeap_A.get_sc_refill_sufficient sc_ptr 0) fun sufficient =>
                if ready = true ∧ sufficient = true then
                  KHeap_A.tcb_sched_action KHeap_A.tcb_sched_append ct
                else SchedContext_A.postpone sc_ptr

/-- **Delta #5 exact agreement on non-ext states (`StateRel ∧ CurThreadIsTcb`)**:
Because `embThreadState` never produces `.ext .runningVM`, `Fl4SpecA64.endTimeslice`
is bisimilar to `end_timeslice_p` whenever `curThread` is a TCB. -/
theorem patched_endTimeslice_equiv (hop : OpaqueRel RestRel)
    (canTimeout : Bool)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hct : CurThreadIsTcb sH) :
    MRelStep SR Eq
      (end_timeslice_p canTimeout sH) (Fl4SpecA64.endTimeslice canTimeout sL) := by
  unfold end_timeslice_p Fl4SpecA64.endTimeslice
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curSc_eq.symm) sH sL hs)
    fun scH scL hsc s1H s1L hs1 hm1 => ?_; subst hsc
  obtain ⟨hscEq, hs1eq⟩ := holGets_mem _ sH s1H scH hm1; subst s1H; subst scH
  refine mrelStep_bind_mem (isRoundRobin_equiv sH.cur_sc sH s1L hs1) fun rrH rrL hrr s2H s2L hs2 hm2 => ?_
  subst hrr
  have hs2eq : s2H = sH := isRoundRobin_state_eq sH.cur_sc sH s2H rrH hm2
  subst s2H
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm) sH s2L hs2)
    fun ctH ctL hctEq s3H s3L hs3 hm3 => ?_; subst hctEq
  obtain ⟨hctEq', hs3eq⟩ := holGets_mem _ sH s3H ctH hm3; subst s3H; subst ctH
  -- On `s3L`, `getThreadState ctH` succeeds deterministically with `embThreadState tcb.tcb_state`
  -- without modifying `s3L`, and `embThreadState` is never `.ext _`.
  obtain ⟨tcbH, htcbH⟩ := hct
  have htsL : Fl4SpecA64.getThreadState sH.cur_thread s3L =
      ({(embThreadState tcbH.tcb_state, s3L)}, False) := by
    unfold Fl4SpecA64.getThreadState Fl4SpecA64.threadGet Fl4SpecA64.getTcb Fl4SpecA64.readObject
    have hkhL := hs3.kheap_eq sH.cur_thread
    rw [htcbH] at hkhL
    simp [NonDet.bind, NonDet.getsThe, NonDet.assertOpt, NonDet.pure, Bind.bind, Pure.pure,
      hkhL, embKernelObject, embTcb]
  have hbind_eq : ∀ {α β : Type} (m : SMonad ZL α) (f : α → SMonad ZL β) (a : α) (s : State ZL),
      m s = ({(a, s)}, False) → (m >>= f) s = f a s := by
    intro α β m f a s hm
    change NonDet.bind m f s = f a s
    unfold NonDet.bind; rw [hm]
    apply Prod.ext
    · ext x; simp
    · simp
  rw [hbind_eq _ _ _ _ htsL]
  have hpost : MRelStep SR Eq
      (holBind (Ipc_A.is_valid_timeout_handler sH.cur_thread)
        (fun valid =>
          if canTimeout = true ∧ rrH = false ∧ valid = true then
            holBind (KHeap_A.get_sched_context sH.cur_sc) fun sc =>
              handle_timeout_p sH.cur_thread (.Timeout sc.sc_badge)
          else
            holBind (KHeap_A.get_sc_refill_ready sH.cur_sc) fun ready =>
              holBind (KHeap_A.get_sc_refill_sufficient sH.cur_sc 0) fun sufficient =>
                if ready = true ∧ sufficient = true then
                  KHeap_A.tcb_sched_action KHeap_A.tcb_sched_append sH.cur_thread
                else SchedContext_A.postpone sH.cur_sc) sH)
      ((Fl4SpecA64.isValidTimeoutHandler sH.cur_thread >>= fun valid =>
        if canTimeout ∧ ¬rrH ∧ valid then do
          let sc ← Fl4SpecA64.getSchedContext sH.cur_sc
          Fl4SpecA64.handleTimeout sH.cur_thread (.timeout sc.scBadge)
        else do
          let ready ← Fl4SpecA64.getScRefillReady sH.cur_sc
          let sufficient ← Fl4SpecA64.getScRefillSufficient sH.cur_sc 0
          if ready ∧ sufficient then Fl4SpecA64.tcbSchedAction Fl4SpecA64.tcbSchedAppend sH.cur_thread
          else Fl4SpecA64.postpone sH.cur_sc) s3L) := by
    refine mrelStep_bind (isValidTimeoutHandler_equiv sH.cur_thread sH s3L hs3) fun vH vL hv s4H s4L hs4 => ?_; subst hv
    by_cases hcond : canTimeout = true ∧ rrH = false ∧ vH = true
    · have hcondL : canTimeout = true ∧ ¬rrH = true ∧ vH = true := by
        rcases hcond with ⟨h1, h2, h3⟩; exact ⟨h1, by simp [h2], h3⟩
      rw [ite_eq_left hcond, ite_eq_left hcondL]
      refine mrelStep_bind (getSchedContext_equiv sH.cur_sc s4H s4L hs4) fun sH' sL' hs' s5H s5L hs5 => ?_; subst hs'
      exact patched_handleTimeout_equiv hop sH.cur_thread (.Timeout sH'.sc_badge) s5H s5L hs5
    · have hcondL : ¬(canTimeout = true ∧ ¬rrH = true ∧ vH = true) := by
        intro ⟨h1, h2, h3⟩; exact hcond ⟨h1, Bool.eq_false_iff.mpr h2, h3⟩
      rw [ite_eq_right hcond, ite_eq_right hcondL]
      refine mrelStep_bind (getScRefillReady_equiv sH.cur_sc s4H s4L hs4) fun rH rL hr s5H s5L hs5 => ?_; subst hr
      refine mrelStep_bind (getScRefillSufficient_equiv hop sH.cur_sc 0 s5H s5L hs5) fun suH suL hsu s6H s6L hs6 => ?_; subst hsu
      by_cases hrs : rH = true ∧ suH = true
      · simp only [hrs]
        exact tcbSchedAction_equiv tcbSchedAppend_eq sH.cur_thread s6H s6L hs6
      · simp only [hrs, ↓reduceIte]
        exact postpone_equiv sH.cur_sc s6H s6L hs6
  cases tcbH.tcb_state <;> exact hpost

/-! ## Budget charging (`charge_budget_p`, `check_budget_p`, `check_budget_restart_p`) -/

/-- Helper: `schedulable ct sH = true` implies `CurThreadIsTcb sH` (when `ct = sH.cur_thread`). -/
theorem schedulable_implies_tcb (t : ObjRef) (sH : Structures_A.state ZH)
    (h : KHeap_A.schedulable t sH = true) :
    ∃ tcb, sH.kheap t = some (.TCB tcb) := by
  unfold KHeap_A.schedulable at h
  simp only [holConj_eq_true] at h
  have h1 := h.1
  cases hkh : sH.kheap t with
  | none =>
    simp [holOptPred, holOptMap, KHeap_A.tcbs_of_kh, hkh] at h1
  | some ko =>
    cases ko with
    | TCB tcb => exact ⟨tcb, rfl⟩
    | _ =>
      simp [holOptPred, holOptMap, KHeap_A.tcbs_of_kh, KHeap_A.tcb_of, hkh,
        Structures_A.case_kernel_object] at h1

def charge_budget_p (consumed : Ticks) (canTimeout : Bool) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holGets fun s => s.cur_sc) fun csc_ptr =>
    holBind (holWhen (holNot (holEq csc_ptr Machine_A.idle_sc_ptr))
      (holBind (Sporadic_A.is_round_robin csc_ptr) fun robin =>
        holBind (if robin then Ipc_A.refill_reset_rr csc_ptr else SchedContext_A.refill_budget_check consumed) (holKBind
          (KHeap_A.update_sched_context csc_ptr fun sc =>
            Structures_A.sched_context.sc_consumed_update (fun _ => HolAdd.addVal sc.sc_consumed consumed) sc)))) (holKBind
      (holBind (holModify (Structures_A.abstract_state.consumed_time_update (holK 0))) (holKBind
        (holBind (holGets fun s => s.cur_thread) fun ct =>
          holBind (holGets (KHeap_A.schedulable ct)) fun sched =>
            holWhen sched
              (holBind (end_timeslice_p canTimeout) (holKBind
                (holBind KHeap_A.reschedule_required (holKBind
                  (holModify (Structures_A.abstract_state.reprogram_timer_update (fun _ => true)))))))))))

/-- Side condition for `chargeBudget`: when `cur_sc ≠ idle_sc_ptr`, `cur_sc` has
non-empty refills (for `refill_reset_rr`) and satisfies `RefillBudgetCheckSafe`. -/
def ChargeBudgetSafe (consumed : Ticks) (sH : Structures_A.state ZH) : Prop :=
  sH.cur_sc ≠ Machine_A.idle_sc_ptr →
    HasNonEmptyRefills sH.cur_sc sH ∧ RefillBudgetCheckSafe consumed sH

theorem patched_chargeBudget_equiv (hop : OpaqueRel RestRel)
    (consumed : Ticks) (canTimeout : Bool)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hcb : ChargeBudgetSafe consumed sH) :
    MRelStep SR Eq
      (charge_budget_p consumed canTimeout sH)
      (Fl4SpecA64.chargeBudget consumed canTimeout sL) := by
  unfold charge_budget_p Fl4SpecA64.chargeBudget
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curSc_eq.symm) sH sL hs)
    fun csH csL hcs s1H s1L hs1 hm1 => ?_; subst hcs
  obtain ⟨hcsEq, hs1eq⟩ := holGets_mem _ sH s1H csH hm1; subst s1H; subst csH
  have hstep1 : MRelStep SR Eq
      (holWhen (holNot (holEq sH.cur_sc Machine_A.idle_sc_ptr))
        (holBind (Sporadic_A.is_round_robin sH.cur_sc) fun robin =>
          holBind (if robin then Ipc_A.refill_reset_rr sH.cur_sc else SchedContext_A.refill_budget_check consumed) (holKBind
            (KHeap_A.update_sched_context sH.cur_sc fun sc =>
              Structures_A.sched_context.sc_consumed_update (fun _ => HolAdd.addVal sc.sc_consumed consumed) sc))) sH)
      ((NonDet.when (sH.cur_sc ≠ Fl4SpecA64.idleScPtr) do
        let robin ← Fl4SpecA64.isRoundRobin sH.cur_sc
        if robin then Fl4SpecA64.refillResetRr sH.cur_sc else Fl4SpecA64.refillBudgetCheck consumed
        Fl4SpecA64.updateSchedContext sH.cur_sc (fun sc => { sc with scConsumed := sc.scConsumed + consumed })) s1L) := by
    by_cases hne : sH.cur_sc = Machine_A.idle_sc_ptr
    · have hneL : sH.cur_sc = Fl4SpecA64.idleScPtr := by rwa [idleScPtr_eq]
      simp only [holWhen, NonDet.when, holNot, holEq, hne, decide_true, Bool.not_true,
        Bool.false_eq_true, ne_eq, ↓reduceIte]
      exact mrel_return rfl sH s1L hs1
    · have hneL : sH.cur_sc ≠ Fl4SpecA64.idleScPtr := by rwa [idleScPtr_eq]
      simp only [holWhen, NonDet.when, holNot, holEq, hne, hneL, decide_false, Bool.not_false,
        ne_eq, not_false_eq_true, ↓reduceIte]
      have ⟨hneRef, hrbc⟩ := hcb hne
      refine mrelStep_bind_mem (isRoundRobin_equiv sH.cur_sc sH s1L hs1) fun rH rL hr s3H s3L hs3 hm3 => ?_; subst hr
      have hs3eq : s3H = sH := isRoundRobin_state_eq sH.cur_sc sH s3H rH hm3
      subst s3H
      cases rH with
      | true =>
        simp only [↓reduceIte]
        refine mrelStep_bind (refillResetRr_equiv sH.cur_sc hs3 hneRef) fun _ _ _ s4H s4L hs4 => ?_
        exact updateSchedContext_equiv (fun _ => rfl) sH.cur_sc s4H s4L hs4
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine mrelStep_bind (refillBudgetCheck_equiv hop consumed hs3 hrbc) fun _ _ _ s4H s4L hs4 => ?_
        exact updateSchedContext_equiv (fun _ => rfl) sH.cur_sc s4H s4L hs4
  refine mrelStep_bind hstep1 fun _ _ _ s2H s2L hs2 => ?_
  refine mrelStep_bind (mrel_modify (fun _ _ h => { h with consumedTime_eq := rfl }) s2H s2L hs2)
    fun _ _ _ s3H s3L hs3 => ?_
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm) s3H s3L hs3)
    fun ctH ctL hct s4H s4L hs4 hm4 => ?_; subst hct
  obtain ⟨hctEq, hs4eq⟩ := holGets_mem _ s3H s4H ctH hm4; subst s4H; subst ctH
  refine mrelStep_bind_mem (mrel_gets (fH := KHeap_A.schedulable s3H.cur_thread)
      (fL := Fl4SpecA64.schedulable s3H.cur_thread) (Ra := Eq)
      (fun _ _ h => (schedulable_eq h s3H.cur_thread).symm) s3H s4L hs4)
    fun scH scL hsc s5H s5L hs5 hm5 => ?_; subst hsc
  obtain ⟨hscEq, hs5eq⟩ := holGets_mem _ s3H s5H scH hm5; subst s5H; subst scH
  by_cases hscT : KHeap_A.schedulable s3H.cur_thread s3H = true
  · simp only [holWhen, NonDet.when, hscT, ↓reduceIte]
    have hcurTcb : CurThreadIsTcb s3H := schedulable_implies_tcb s3H.cur_thread s3H hscT
    refine mrelStep_bind (patched_endTimeslice_equiv hop canTimeout hs5 hcurTcb)
      fun _ _ _ s7H s7L hs7 => ?_
    refine mrelStep_bind (rescheduleRequired_equiv hop s7H s7L hs7) fun _ _ _ s8H s8L hs8 => ?_
    exact mrel_modify (fun _ _ h => { h with reprogramTimer_eq := rfl }) s8H s8L hs8
  · have hscF : KHeap_A.schedulable s3H.cur_thread s3H = false := Bool.eq_false_iff.mpr hscT
    simp only [holWhen, NonDet.when, hscF, Bool.false_eq_true, ↓reduceIte]
    exact mrel_return rfl s3H s5L hs5

def check_budget_p : HolNonDet (Structures_A.state ZH) Bool :=
  holBind (holGets fun s => s.cur_sc) fun csc =>
    holBind (holGets fun s => s.consumed_time) fun consumed =>
      holBind (KHeap_A.get_sc_refill_sufficient csc consumed) fun sufficient =>
        if sufficient then
          holBind (holGets KHeap_A.is_cur_domain_expired) fun dom_exp =>
            holReturn (!dom_exp)
        else
          holBind (holGets fun s => s.consumed_time) fun consumed1 =>
            holBind (charge_budget_p consumed1 true) (holKBind (holReturn false))

theorem patched_checkBudget_equiv (hcfg : ConfigRel) (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hcb : ChargeBudgetSafe sH.consumed_time sH) :
    MRelStep SR Eq (check_budget_p sH) (Fl4SpecA64.checkBudget sL) := by
  unfold check_budget_p Fl4SpecA64.checkBudget
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curSc_eq.symm) sH sL hs)
    fun cscH cscL hcsc s1H s1L hs1 hm1 => ?_; subst hcsc
  obtain ⟨hcscEq, hs1eq⟩ := holGets_mem _ sH s1H cscH hm1; subst s1H; subst cscH
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.consumedTime_eq.symm) sH s1L hs1)
    fun conH conL hcon s2H s2L hs2 hm2 => ?_; subst hcon
  obtain ⟨hconEq, hs2eq⟩ := holGets_mem _ sH s2H conH hm2; subst s2H; subst conH
  refine mrelStep_bind_mem (getScRefillSufficient_equiv hop sH.cur_sc sH.consumed_time sH s2L hs2)
    fun suH suL hsu s3H s3L hs3 hm3 => ?_; subst hsu
  have hs3eq : s3H = sH := holGetsThe_state_eq _ sH s3H suH hm3
  subst s3H
  cases suH with
  | true =>
    simp only [↓reduceIte]
    refine mrelStep_bind (mrel_gets (fH := KHeap_A.is_cur_domain_expired)
        (fL := Fl4SpecA64.isCurDomainExpired) (Ra := Eq)
        (fun _ _ h => (isCurDomainExpired_eq hcfg h).symm) sH s3L hs3)
      fun dH dL hd s4H s4L hs4 => ?_; subst hd
    exact mrel_return rfl s4H s4L hs4
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.consumedTime_eq.symm) sH s3L hs3)
      fun c1H c1L hc1 s4H s4L hs4 hm4 => ?_; subst hc1
    obtain ⟨hc1Eq, hs4eq⟩ := holGets_mem _ sH s4H c1H hm4; subst s4H; subst c1H
    refine mrelStep_bind (patched_chargeBudget_equiv hop sH.consumed_time true hs4 hcb)
      fun _ _ _ s5H s5L hs5 => ?_
    exact mrel_return rfl s5H s5L hs5

def check_budget_restart_p : HolNonDet (Structures_A.state ZH) Bool :=
  holBind check_budget_p fun result =>
    holBind (holGets fun s => s.cur_thread) fun cur =>
      holBind (KHeap_A.get_thread_state cur) fun st =>
        holBind (holWhen (holConj (holNot result) (Structures_A.runnable st))
          (KHeap_A.set_thread_state cur .Restart)) (holKBind (holReturn result))

theorem patched_checkBudgetRestart_equiv (hcfg : ConfigRel) (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hcb : ChargeBudgetSafe sH.consumed_time sH) :
    MRelStep SR Eq (check_budget_restart_p sH) (Fl4SpecA64.checkBudgetRestart sL) := by
  unfold check_budget_restart_p Fl4SpecA64.checkBudgetRestart
  refine mrelStep_bind (patched_checkBudget_equiv hcfg hop hs hcb) fun rH rL hr s1H s1L hs1 => ?_; subst hr
  refine mrelStep_bind (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm) s1H s1L hs1)
    fun ctH ctL hct s2H s2L hs2 => ?_; subst hct
  refine mrelStep_bind (getThreadState_equiv ctH s2H s2L hs2) fun stH stL hst s3H s3L hs3 => ?_; subst hst
  refine mrelStep_bind (mrel_when (by simp [holConj_eq_true, holNot_eq_true, runnable_eq])
    (fun _ => setThreadState_equiv ctH .Restart) s3H s3L hs3) fun _ _ _ s4H s4L hs4 => ?_
  exact mrel_return rfl s4H s4L hs4

end
end
end L4vRefA64.Equiv.Ipc
