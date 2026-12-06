import L4vRefX64.Spec.IpcCancel_A
import L4vRefX64.Equiv.CSpaceAcc

namespace L4vRefX64.Equiv.IpcCancel

open L4vRefX64.Prim
open L4vRefX64.Rel
open L4vRefX64.Spec
open L4vRefX64.Equiv.Machine
open L4vRefX64.Equiv.Structures
open L4vRefX64.Equiv.Deterministic
open L4vRefX64.Equiv.KHeap
open L4vRefX64.Equiv.CSpaceAcc
open Fl4Spec
open Classical

noncomputable section

theorem holBind_kbind_return_left {σ β : Type} (a : Unit) (m : HolNonDet σ β) :
    holBind (holReturn a) (holKBind m) = m :=
  holBind_return_left a (holKBind m)

theorem holBind_kbind_assoc {σ α β γ : Type} (m : HolNonDet σ α) (n : HolNonDet σ β)
    (g : β → HolNonDet σ γ) :
    holBind (holBind m (holKBind n)) g = holBind m (holKBind (holBind n g)) := by
  rw [KHeap.holBind_assoc]; rfl

theorem nonDet_bind_pure_left {σ α β : Type} (a : α) (f : α → NonDet σ β) :
    NonDet.bind (NonDet.pure a) f = f a := by
  funext s
  apply Prod.ext
  · ext ⟨b, s'⟩
    simp [NonDet.bind, NonDet.pure]
  · simp [NonDet.bind, NonDet.pure]

private theorem set_insert_empty {α : Type} (x : α) : insert x (∅ : Set α) = {x} := by
  ext y
  simp

theorem updateEpQueue_eq (ep : Structures_A.endpoint) (q : List ObjRef) (isRecv : Bool) :
    Fl4Spec.updateEpQueue (embEndpoint ep) q isRecv =
      embEndpoint (IpcCancel_A.update_ep_queue ep q isRecv) := by
  cases ep with
  | IdleEP => cases isRecv <;> rfl
  | SendEP _ => rfl
  | RecvEP _ => rfl

theorem ntfnQueueOf_eq (n : Structures_A.notification) :
    Fl4Spec.ntfnQueueOf (embNotification n) = IpcCancel_A.ntfn_queue_of n := by
  unfold Fl4Spec.ntfnQueueOf IpcCancel_A.ntfn_queue_of
  exact ntfnQueue_eq n.ntfn_obj

theorem updateNtfnQueue_waiting_eq (q0 q : List ObjRef) :
    Fl4Spec.updateNtfnQueue (embNtfn (.WaitingNtfn q0)) q =
      embNtfn (IpcCancel_A.update_ntfn_queue (.WaitingNtfn q0) q) := rfl

theorem epBlocked_eq (ts : Structures_A.thread_state) :
    Fl4Spec.epBlocked (embThreadState ts) = IpcCancel_A.ep_blocked ts := by
  cases ts <;> rfl

theorem ntfnBlocked_eq (ts : Structures_A.thread_state) :
    Fl4Spec.ntfnBlocked (embThreadState ts) = IpcCancel_A.ntfn_blocked ts := by
  cases ts <;> rfl

theorem removeAll_eq {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    Fl4Spec.removeAll x xs = holListRemoveAll x xs := by
  unfold Fl4Spec.removeAll holListRemoveAll
  congr 1; funext y
  by_cases h : x = y <;> simp [h, eq_comm]

theorem ntfn_isWaitingNtfn_eq (n : Structures_A.ntfn) :
    (embNtfn n).isWaitingNtfn = n.is_WaitingNtfn := by
  cases n <;> apply Bool.eq_iff_iff.mpr <;>
    simp [Ntfn.isWaitingNtfn, Structures_A.ntfn.is_WaitingNtfn, embNtfn, holEx_eq_true, holEq_eq_true]

theorem blockingIpcBadge_eq (ts : Structures_A.thread_state) :
    Fl4Spec.blockingIpcBadge (embThreadState ts) = IpcCancel_A.blocking_ipc_badge ts := by
  cases ts <;> rfl

theorem capIrqOpt_eq (c : Structures_A.cap) :
    Fl4Spec.capIrqOpt (embCap c) = (IpcCancel_A.cap_irq_opt c).map embIrq := by
  cases c <;> rfl

theorem capIrqs_eq (c : Structures_A.cap) :
    Fl4Spec.capIrqs (embCap c) = embIrq '' IpcCancel_A.cap_irqs c := by
  unfold Fl4Spec.capIrqs IpcCancel_A.cap_irqs holSetOption
  ext irq
  simp only [Set.mem_ofPred_eq, Set.mem_image, capIrqOpt_eq]
  cases IpcCancel_A.cap_irq_opt c with
  | none => simp
  | some i =>
    simp [Option.map, eq_comm]

section IpcCancelMonad

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem schedContextBindNtfn_equiv (sc ntfn : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.sched_context_bind_ntfn sc ntfn)
      (Fl4Spec.schedContextBindNtfn sc ntfn) := by
  unfold IpcCancel_A.sched_context_bind_ntfn Fl4Spec.schedContextBindNtfn
  exact mrel_kbind
    (setNtfnObjRef_equiv (fun _ _ => rfl) ntfn (some sc))
    (setScObjRef_equiv (fun _ _ => rfl) sc (some ntfn))

theorem doUnbindNtfnSc_equiv (ntfnptr scptr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.do_unbind_ntfn_sc ntfnptr scptr)
      (Fl4Spec.doUnbindNtfnSc ntfnptr scptr) := by
  unfold IpcCancel_A.do_unbind_ntfn_sc Fl4Spec.doUnbindNtfnSc
  exact mrel_kbind
    (setNtfnObjRef_equiv (fun _ _ => rfl) ntfnptr none)
    (setScObjRef_equiv (fun _ _ => rfl) scptr none)

theorem schedContextUnbindNtfn_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.sched_context_unbind_ntfn scPtr)
      (Fl4Spec.schedContextUnbindNtfn scPtr) := by
  unfold IpcCancel_A.sched_context_unbind_ntfn Fl4Spec.schedContextUnbindNtfn
  refine mrel_bind (getScObjRef_equiv (fun _ => rfl) scPtr) fun oH oL ho => ?_
  subst ho
  cases oH with
  | none => exact mrel_return rfl
  | some ntfn => exact doUnbindNtfnSc_equiv ntfn scPtr

theorem schedContextMaybeUnbindNtfn_equiv (ntfnPtr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.sched_context_maybe_unbind_ntfn ntfnPtr)
      (Fl4Spec.schedContextMaybeUnbindNtfn ntfnPtr) := by
  unfold IpcCancel_A.sched_context_maybe_unbind_ntfn Fl4Spec.schedContextMaybeUnbindNtfn
  refine mrel_bind (getNtfnObjRef_equiv (fun _ => rfl) ntfnPtr) fun oH oL ho => ?_
  subst ho
  cases oH with
  | none => exact mrel_return rfl
  | some sc => exact doUnbindNtfnSc_equiv ntfnPtr sc

theorem schedContextUnbindReply_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.sched_context_unbind_reply scPtr)
      (Fl4Spec.schedContextUnbindReply scPtr) := by
  unfold IpcCancel_A.sched_context_unbind_reply Fl4Spec.schedContextUnbindReply
  refine mrel_bind (mrel_liftM (Rb := Eq) (fun scH scL hsc => by subst hsc; rfl) (getSchedContext_equiv scPtr))
    fun rH rL hr => ?_
  subst hr
  cases rH with
  | nil =>
    have hnil : holEq ([] : List ObjRef) [] = true := by simp [holEq]
    simp only [holFunApp, holUnless, hnil, NonDet.unless, ↓reduceIte]
    exact mrel_return rfl
  | cons hd tl =>
    have hne : holEq (hd :: tl) [] = false := by simp [holEq]
    simp only [holFunApp, holUnless, hne, NonDet.unless, reduceCtorEq, ↓reduceIte, holHd, the]
    exact mrel_kbind
      (setReplyObjRef_equiv (fun _ _ => rfl) hd none)
      (setScObjRef_equiv (fun _ _ => rfl) scPtr [])

theorem schedContextUnbindTcb_equiv (hop : OpaqueRel RestRel) (scPtr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.sched_context_unbind_tcb scPtr)
      (Fl4Spec.schedContextUnbindTcb scPtr) := by
  unfold IpcCancel_A.sched_context_unbind_tcb Fl4Spec.schedContextUnbindTcb
  refine mrel_bind (getSchedContext_equiv scPtr) fun scH scL hsc => ?_
  subst hsc
  simp only [holFunApp]
  refine mrel_bind (mrel_assertOpt (Ra := Eq) (by simp only [embSchedContext]; cases scH.sc_tcb <;> simp [OptRel])) fun tH tL ht => ?_
  subst ht
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun cH cL hc => ?_
  subst hc
  refine mrel_kbind (mrel_when (by simp [holEq_eq_true]) fun _ => rescheduleRequired_equiv hop) ?_
  refine mrel_kbind (tcbSchedAction_equiv tcbSchedDequeue_eq tH) ?_
  refine mrel_kbind (tcbReleaseRemove_equiv tH) ?_
  refine mrel_kbind (setTcbObjRef_equiv (fun _ _ => rfl) tH none) ?_
  exact setScObjRef_equiv (fun _ _ => rfl) scPtr none

theorem testReschedule_equiv (hop : OpaqueRel RestRel) (fromTptr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.test_reschedule fromTptr)
      (Fl4Spec.testReschedule fromTptr) := by
  unfold IpcCancel_A.test_reschedule Fl4Spec.testReschedule
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun cH cL hc => ?_
  subst hc
  refine mrel_bind (mrel_gets (Ra := FunRel embSchedulerAction) fun _ _ hs => hs.schedulerAction_eq)
    fun aH aL ha => ?_
  subst ha
  have hflag : ∀ (bH : Bool) (P : Prop),
      (bH = true ↔ P) →
      MRel SR Eq
        (holBind (holReturn bH) fun flag =>
          holWhen (holDisj (holEq fromTptr cH) flag) KHeap_A.reschedule_required)
        (do let flag ← pure P; NonDet.when (fromTptr = cH ∨ flag) Fl4Spec.rescheduleRequired) := by
    intro bH P hbp
    refine mrel_bind (Ra := fun x y => x = true ↔ y) (mrel_return hbp) fun fH fL hf => ?_
    exact mrel_when (by simp [holDisj_eq_true, holEq_eq_true, hf]) fun _ =>
      rescheduleRequired_equiv hop
  cases aH with
  | resume_cur_thread =>
    simp only [Structures_A.case_scheduler_action, embSchedulerAction, holFunApp]
    exact hflag _ _ (by simp)
  | choose_new_thread =>
    simp only [Structures_A.case_scheduler_action, embSchedulerAction, holFunApp]
    exact hflag _ _ (by simp)
  | switch_thread p =>
    simp only [Structures_A.case_scheduler_action, embSchedulerAction, holFunApp]
    exact hflag _ _ (by simp [holEq_eq_true])

theorem schedContextDonate_equiv (hop : OpaqueRel RestRel) (scPtr tcbPtr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.sched_context_donate scPtr tcbPtr)
      (Fl4Spec.schedContextDonate scPtr tcbPtr) := by
  unfold IpcCancel_A.sched_context_donate Fl4Spec.schedContextDonate
  refine mrel_bind (getScObjRef_equiv (fun _ => rfl) scPtr) fun oH oL ho => ?_
  subst ho
  refine mrel_kbind (mrel_when (by simp [holNot_eq_true, ne_eq, holEq_eq_true]) fun _ => ?_) ?_
  · refine mrel_bind (mrel_assertOpt (Ra := Eq) (by cases oH <;> simp [OptRel])) fun fH fL hf => ?_
    subst hf
    refine mrel_kbind (tcbSchedAction_equiv tcbSchedDequeue_eq fH) ?_
    refine mrel_kbind (tcbReleaseRemove_equiv fH) ?_
    refine mrel_kbind (setTcbObjRef_equiv (fun _ _ => rfl) fH none) ?_
    exact testReschedule_equiv hop fH
  · refine mrel_kbind (setScObjRef_equiv (fun _ _ => rfl) scPtr (some tcbPtr)) ?_
    exact setTcbObjRef_equiv (fun _ _ => rfl) tcbPtr (some scPtr)

theorem replyUnlinkSc_equiv (scPtr replyPtr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.reply_unlink_sc scPtr replyPtr)
      (Fl4Spec.replyUnlinkSc scPtr replyPtr) := by
  unfold IpcCancel_A.reply_unlink_sc Fl4Spec.replyUnlinkSc
  refine mrel_bind (mrel_liftM (Rb := Eq) (fun scH scL hsc => by subst hsc; rfl) (getSchedContext_equiv scPtr))
    fun rsH rsL hrs => ?_
  subst hrs
  refine mrel_bind (getReply_equiv replyPtr) fun rH rL hr => ?_
  subst hr
  have hhd : holHd rsH = the rsH.head? := by cases rsH <;> rfl
  refine mrel_if (by simp [holEq_eq_true, hhd]) (fun _ => ?_) (fun _ => ?_)
  · refine mrel_kbind (mrel_assert (by simp [holEq_eq_true, embReply])) ?_
    refine mrel_kbind (updateSchedContext_equiv (fun sc => by
      cases sc; simp only [embSchedContext, Structures_A.sched_context.sc_replies_update,
        Fl4Spec.scRepliesUpdate]
      congr 1; cases ‹List (BitVec 64)› <;> rfl) scPtr) ?_
    cases rsH with
    | nil =>
      simp only [holTl, holCaseList, List.tail_nil, holBind_kbind_return_left]
      exact setReplyObjRef_equiv (fun _ _ => rfl) replyPtr none
    | cons _ tl =>
      cases tl with
      | nil =>
        simp only [holTl, holCaseList, List.tail_cons, holBind_kbind_return_left]
        exact setReplyObjRef_equiv (fun _ _ => rfl) replyPtr none
      | cons r' _ =>
        simp only [holTl, holCaseList, List.tail_cons]
        exact mrel_kbind (setReplyObjRef_equiv (fun _ _ => rfl) r' (some scPtr))
          (setReplyObjRef_equiv (fun _ _ => rfl) replyPtr none)
  · refine mrel_kbind (mrel_assert (by simp [holEq_eq_true, embReply])) ?_
    exact updateSchedContext_equiv (fun sc => by
      simp only [embSchedContext, Structures_A.sched_context.sc_replies_update,
        Fl4Spec.scRepliesUpdate, holListTakeWhile]
      congr 1; congr 1; funext r
      by_cases h : r = replyPtr <;> simp [h, holNot, holEq]) scPtr

theorem replyUnlinkTcb_equiv (t r : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.reply_unlink_tcb t r) (Fl4Spec.replyUnlinkTcb t r) := by
  unfold IpcCancel_A.reply_unlink_tcb Fl4Spec.replyUnlinkTcb
  refine mrel_bind (getReply_equiv r) fun rH rL hr => ?_
  subst hr
  refine mrel_kbind (mrel_assert (by simp [holEq_eq_true, embReply])) ?_
  refine mrel_bind (getThreadState_equiv t) fun tsH tsL hts => ?_
  subst hts
  have hcond : holDisj (holEq tsH (.BlockedOnReply r))
      (holEx fun ep => holEx fun d => holEq tsH (.BlockedOnReceive ep (some r) d)) = true ↔
      (embThreadState tsH = .blockedOnReply r ∨
       ∃ ep d, embThreadState tsH = .blockedOnReceive ep (some r) d) := by
    simp only [holDisj_eq_true, holEx_eq_true, holEq_eq_true]
    cases tsH with
    | BlockedOnReply r' => simp [embThreadState]
    | BlockedOnReceive ep ro d =>
      simp only [embThreadState, reduceCtorEq, false_or, ThreadState.blockedOnReceive.injEq,
        Structures_A.thread_state.BlockedOnReceive.injEq]
      constructor
      · rintro ⟨ep', d', rfl, rfl, rfl⟩; exact ⟨ep, embReceiverPayload d, rfl, rfl, rfl⟩
      · rintro ⟨ep', d', rfl, rfl, h⟩; exact ⟨ep, d, rfl, rfl, rfl⟩
    | _ => simp [embThreadState]
  refine mrel_kbind (mrel_assert hcond) ?_
  refine mrel_kbind (setReplyObjRef_equiv (fun _ _ => rfl) r none) ?_
  exact setThreadState_equiv t .Inactive

theorem scWithReply_eq {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (r : ObjRef) :
    Fl4Spec.scWithReply r sL = IpcCancel_A.sc_with_reply r sH := by
  unfold Fl4Spec.scWithReply IpcCancel_A.sc_with_reply
  have hrel := partialInv_rel (e := id) (bH := true) (bL := true)
    (fH := fun sc_ptr => holEx fun sc => holEx fun n =>
      holConj (holEq (sH.kheap sc_ptr) (some (.SchedContext sc n)))
        (holMember r (holListSet sc.sc_replies)))
    (fL := fun scPtr => decide (∃ sc n, sL.kheap scPtr = some (.schedContext sc n) ∧ r ∈ sc.scReplies))
    (fun scPtr => by
      simp only [id_eq, holEx_eq_true, holConj_eq_true, holEq_eq_true, holMember_eq_true,
        holListSet_eq, decide_eq_true_eq, hs.kheap_eq scPtr]
      constructor
      · rintro ⟨sc, n, hkh, hmem⟩
        exact ⟨embSchedContext sc, n, by simp [hkh, embKernelObject], hmem⟩
      · rintro ⟨scL, n, hkh, hmem⟩
        cases h0 : sH.kheap scPtr with
        | none => simp [h0] at hkh
        | some ko =>
          cases ko with
          | SchedContext scH nH =>
            simp only [h0, Option.map_some, Option.some.injEq, embKernelObject,
              KernelObject.schedContext.injEq] at hkh
            rcases hkh with ⟨rfl, rfl⟩
            exact ⟨scH, nH, rfl, hmem⟩
          | _ => simp [h0, embKernelObject] at hkh)
    (fun _ _ _ _ h => h)
    (fun aL _ => ⟨aL, rfl⟩)
  rw [optRel_funRel] at hrel
  simpa using hrel

theorem replyRemove_equiv (hop : OpaqueRel RestRel) (caller r : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.reply_remove caller r) (Fl4Spec.replyRemove caller r) := by
  unfold IpcCancel_A.reply_remove Fl4Spec.replyRemove
  refine mrel_bind (getReply_equiv r) fun rH rL hr => ?_
  subst hr
  refine mrel_kbind (mrel_assert (by simp [holEq_eq_true, embReply])) ?_
  refine mrel_bind (mrel_gets fun _ _ hs => (scWithReply_eq hs r).symm) fun oH oL ho => ?_
  subst ho
  cases oH with
  | none =>
    simp only [holCaseOption_none, holBind_kbind_return_left]
    exact replyUnlinkTcb_equiv caller r
  | some scPtr =>
    simp only [holCaseOption_some, KHeap.holBind_assoc, holKBind_eq]
    refine mrel_bind (mrel_liftM (Rb := Eq) (fun scH scL hsc => by subst hsc; rfl) (getSchedContext_equiv scPtr))
      fun rsH rsL hrs => ?_
    subst hrs
    refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) caller) fun csH csL hcs => ?_
    subst hcs
    refine mrel_bind (replyUnlinkSc_equiv scPtr r) fun _ _ _ => ?_
    have hhd : holHd rsH = the rsH.head? := by cases rsH <;> rfl
    refine mrel_bind (mrel_when (by simp [holConj_eq_true, holEq_eq_true, hhd]) fun _ =>
      schedContextDonate_equiv hop scPtr caller) fun _ _ _ => ?_
    exact replyUnlinkTcb_equiv caller r

theorem replyRemoveTcb_equiv (tptr rptr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.reply_remove_tcb tptr rptr) (Fl4Spec.replyRemoveTcb tptr rptr) := by
  unfold IpcCancel_A.reply_remove_tcb Fl4Spec.replyRemoveTcb
  refine mrel_bind (getThreadState_equiv tptr) fun tsH tsL hts => ?_
  subst hts
  refine mrel_kbind (mrel_assert (by
    cases tsH <;> simp [holEq_eq_true, embThreadState])) ?_
  refine mrel_bind (mrel_gets fun _ _ hs => (scWithReply_eq hs rptr).symm) fun oH oL ho => ?_
  subst ho
  cases oH with
  | none =>
    simp only [holCaseOption_none, holBind_kbind_return_left]
    exact replyUnlinkTcb_equiv tptr rptr
  | some scPtr =>
    simp only [holCaseOption_some, KHeap.holBind_assoc, holKBind_eq]
    refine mrel_bind (mrel_liftM (Rb := Eq) (fun scH scL hsc => by subst hsc; rfl) (getSchedContext_equiv scPtr))
      fun rsH rsL hrs => ?_
    subst hrs
    refine mrel_bind (getReplyObjRef_equiv (fun _ => rfl) rptr) fun rscH rscL hrsc => ?_
    subst hrsc
    have hhd : holHd rsH = the rsH.head? := by cases rsH <;> rfl
    have ha : holIf (holEq (holHd rsH) rptr) (holEq rscH (some scPtr)) (holEq rscH none) = true ↔
        (if the rsH.head? = rptr then rscH = some scPtr else rscH = none) := by
      rw [← hhd]
      by_cases h : holHd rsH = rptr <;> simp [h, holIf_eq, holEq_eq_true]
    refine mrel_bind (mrel_assert ha) fun _ _ _ => ?_
    refine mrel_bind (updateSchedContext_equiv (fun sc => by
      simp only [embSchedContext, Structures_A.sched_context.sc_replies_update,
        Fl4Spec.scRepliesUpdate, holListTakeWhile]
      congr 1; congr 1; funext r
      by_cases h : r = rptr <;> simp [h, holNot, holEq]) scPtr) fun _ _ _ => ?_
    refine mrel_bind (setReplyObjRef_equiv (fun _ _ => rfl) rptr none) fun _ _ _ => ?_
    exact replyUnlinkTcb_equiv tptr rptr

theorem noReplyInTs_equiv (tptr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.no_reply_in_ts tptr) (Fl4Spec.noReplyInTs tptr) := by
  unfold IpcCancel_A.no_reply_in_ts Fl4Spec.noReplyInTs
  refine mrel_bind (getThreadState_equiv tptr) fun tsH tsL hts => ?_
  subst hts
  cases tsH with
  | BlockedOnReceive _ r _ =>
    exact mrel_return (by cases r <;> simp [holEq])
  | _ => exact mrel_return rfl

theorem bindScReply_equiv (scPtr replyPtr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.bind_sc_reply scPtr replyPtr) (Fl4Spec.bindScReply scPtr replyPtr) := by
  unfold IpcCancel_A.bind_sc_reply Fl4Spec.bindScReply
  refine mrel_bind (mrel_liftM (Rb := Eq) (fun scH scL hsc => by subst hsc; rfl) (getSchedContext_equiv scPtr))
    fun rsH rsL hrs => ?_
  subst hrs
  cases rsH with
  | nil =>
    simp only [holCaseList, holBind_kbind_return_left]
    refine mrel_kbind (setScObjRef_equiv (fun _ _ => rfl) scPtr [replyPtr]) ?_
    exact setReplyObjRef_equiv (fun _ _ => rfl) replyPtr (some scPtr)
  | cons r tl =>
    simp only [holCaseList]
    refine mrel_kbind (setReplyObjRef_equiv (fun _ _ => rfl) r none) ?_
    refine mrel_kbind (setScObjRef_equiv (fun _ _ => rfl) scPtr (replyPtr :: r :: tl)) ?_
    exact setReplyObjRef_equiv (fun _ _ => rfl) replyPtr (some scPtr)

theorem replyPush_equiv (hop : OpaqueRel RestRel) (caller callee replyPtr : ObjRef)
    (canDonate : Bool) :
    MRel SR Eq
      (IpcCancel_A.reply_push caller callee replyPtr canDonate)
      (Fl4Spec.replyPush caller callee replyPtr canDonate) := by
  unfold IpcCancel_A.reply_push Fl4Spec.replyPush
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) caller) fun scH scL hsc => ?_
  subst hsc
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) callee) fun ccH ccL hcc => ?_
  subst hcc
  refine mrel_kbind (setReplyObjRef_equiv (fun _ _ => rfl) replyPtr (some caller)) ?_
  refine mrel_kbind (setThreadState_equiv caller (.BlockedOnReply replyPtr)) ?_
  refine mrel_when (by simp [holConj_eq_true, holNot_eq_true, ne_eq, holEq_eq_true]) fun _ => ?_
  have hthe : holTheOpt scH = the scH := by cases scH <;> rfl
  rw [hthe]
  exact mrel_kbind (bindScReply_equiv (the scH) replyPtr)
    (schedContextDonate_equiv hop (the scH) callee)

theorem tcbEpDequeue_equiv (tptr epPtr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.tcb_ep_dequeue tptr epPtr) (Fl4Spec.tcbEpDequeue tptr epPtr) := by
  unfold IpcCancel_A.tcb_ep_dequeue Fl4Spec.tcbEpDequeue
  refine mrel_bind (getEndpoint_equiv epPtr) fun epH epL hep => ?_
  subst hep
  refine mrel_bind (mrel_return (epQueue_eq epH).symm) fun qH qL hq => ?_
  subst hq
  refine mrel_kbind (mrel_assert (by simp [holMember_eq_true, holListSet_eq])) ?_
  refine mrel_bind (mrel_return (removeAll_eq tptr qH).symm) fun q'H q'L hq' => ?_
  subst hq'
  refine mrel_bind (Ra := FunRel embEndpoint) ?_ fun ep'H ep'L hep' => by
    subst hep'; exact setEndpoint_equiv epPtr ep'H
  cases q'H with
  | nil => exact mrel_return rfl
  | cons a as => exact mrel_return (updateEpQueue_eq epH (a :: as) true)

theorem tcbNtfnDequeue_equiv (tptr ntfnPtr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.tcb_ntfn_dequeue tptr ntfnPtr) (Fl4Spec.tcbNtfnDequeue tptr ntfnPtr) := by
  unfold IpcCancel_A.tcb_ntfn_dequeue Fl4Spec.tcbNtfnDequeue
  refine mrel_bind (getNotification_equiv ntfnPtr) fun nH nL hn => ?_
  subst hn
  refine mrel_bind (mrel_return (ntfnQueueOf_eq nH).symm) fun qH qL hq => ?_
  subst hq
  refine mrel_kbind (mrel_assert (by simp [holMember_eq_true, holListSet_eq])) ?_
  refine mrel_bind (mrel_return (removeAll_eq tptr qH).symm) fun q'H q'L hq' => ?_
  subst hq'
  refine mrel_bind (Ra := FunRel embNotification) ?_ fun n'H n'L hn' => by
    subst hn'; exact setNotification_equiv ntfnPtr n'H
  cases q'H <;> exact mrel_return rfl

theorem orderedInsert_equiv {α β : Type} [Nonempty α] [Nonempty β]
    (t : α) (ts : List α)
    {fH : α → HolLookup (Structures_A.state ZH) β}
    {fL : α → Lookup (State ZL) β}
    (hf : ∀ x, LookupRel SR Eq (fH x) (fL x))
    {RH : β → β → Bool} {RL : β → β → Prop}
    (hR : ∀ x y, RH x y = decide (RL x y)) :
    MRel SR Eq
      (IpcCancel_A.ordered_insert t ts fH RH)
      (Fl4Spec.orderedInsert t ts fL RL) := by
  unfold IpcCancel_A.ordered_insert Fl4Spec.orderedInsert
  refine mrel_bind (mrel_getsThe (hf t)) fun vH vL hv => ?_
  subst hv
  refine mrel_bind (mrel_mapM (fun xH xL hx => by subst hx; exact mrel_getsThe (hf xH))
    (listRel_eq ts)) fun vsH vsL hvs => ?_
  have hvs' : vsH = vsL := by
    induction hvs with
    | nil => rfl
    | cons h _ ih => subst h; rw [ih]
  cases hvs'
  refine mrel_bind (mrel_return (aH := holListZip ts vsH) rfl) fun zH zL hz => ?_
  subst hz
  have htw : (zH.takeWhile (fun (_, val') => decide (RL val' vH)) ++ [(t, vH)] ++
      zH.dropWhile (fun (_, val') => decide (RL val' vH))) =
      holListAppend (holListTakeWhile (holCaseProd fun _ val' => RH val' vH) zH)
        (holListAppend [(t, vH)] (holListDropWhile (holCaseProd fun _ val' => RH val' vH) zH)) := by
    have hpred : (fun p : α × β => decide (RL p.2 vH)) =
        (holCaseProd fun (_ : α) (val' : β) => RH val' vH) := by
      funext ⟨_, val'⟩; simp [holCaseProd_eq, hR]
    simp [holListAppend, holListTakeWhile, holListDropWhile, hpred, List.append_assoc]
  refine mrel_bind (mrel_return htw.symm) fun z'H z'L hz' => ?_
  subst hz'
  exact mrel_return (by simp [holListMap_eq])

theorem tcbAppend_equiv (tptr : ObjRef) (qs : List ObjRef) :
    MRel SR Eq
      (IpcCancel_A.tcb_append tptr qs) (Fl4Spec.tcbAppend tptr qs) := by
  unfold IpcCancel_A.tcb_append Fl4Spec.tcbAppend
  refine orderedInsert_equiv (β := BitVec 8) tptr qs ?_ (fun x y => by
    unfold holLe HolOrd.leVal instHolOrdBitVec
    by_cases h : y ≤ x <;> simp [h])
  intro x
  have h := threadRead_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
    (fH := Structures_A.tcb_ext.tcb_priority) (fL := Tcb.tcbPriority) (fun _ => rfl) x
  exact h

theorem tcbEpAppend_equiv (tptr epPtr : ObjRef) (isRecv : Bool) :
    MRel SR Eq
      (IpcCancel_A.tcb_ep_append tptr epPtr isRecv)
      (Fl4Spec.tcbEpAppend tptr epPtr isRecv) := by
  unfold IpcCancel_A.tcb_ep_append Fl4Spec.tcbEpAppend
  refine mrel_bind (getEndpoint_equiv epPtr) fun epH epL hep => ?_
  subst hep
  refine mrel_bind (mrel_return (epQueue_eq epH).symm) fun qH qL hq => ?_
  subst hq
  refine mrel_bind (tcbAppend_equiv tptr qH) fun q'H q'L hq' => ?_
  subst hq'
  rw [updateEpQueue_eq]
  exact setEndpoint_equiv epPtr _

theorem tcbNtfnAppend_equiv (tptr ntfnPtr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.tcb_ntfn_append tptr ntfnPtr)
      (Fl4Spec.tcbNtfnAppend tptr ntfnPtr) := by
  unfold IpcCancel_A.tcb_ntfn_append Fl4Spec.tcbNtfnAppend
  refine mrel_bind (getNotification_equiv ntfnPtr) fun nH nL hn => ?_
  subst hn
  refine mrel_bind (mrel_return (ntfnQueueOf_eq nH).symm) fun qH qL hq => ?_
  subst hq
  refine mrel_bind (tcbAppend_equiv tptr qH) fun q'H q'L hq' => ?_
  subst hq'
  exact setNotification_equiv ntfnPtr _

theorem reorderEp_equiv (epPtr tptr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.reorder_ep epPtr tptr) (Fl4Spec.reorderEp epPtr tptr) := by
  unfold IpcCancel_A.reorder_ep Fl4Spec.reorderEp
  refine mrel_bind (getEndpoint_equiv epPtr) fun epH epL hep => ?_
  subst hep
  refine mrel_kbind (mrel_assert (by cases epH <;> simp [holNot, holEq, embEndpoint])) ?_
  refine mrel_bind (mrel_return (epQueue_eq epH).symm) fun qH qL hq => ?_
  subst hq
  refine mrel_kbind (mrel_assert (by simp [holNot_eq_true, ne_eq, holEq_eq_true])) ?_
  refine mrel_bind (mrel_return (removeAll_eq tptr qH).symm) fun q'H q'L hq' => ?_
  subst hq'
  refine mrel_bind (tcbAppend_equiv tptr q'H) fun q''H q''L hq'' => ?_
  subst hq''
  rw [updateEpQueue_eq]
  exact setEndpoint_equiv epPtr _

theorem reorderNtfn_equiv (ntfnPtr tptr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.reorder_ntfn ntfnPtr tptr) (Fl4Spec.reorderNtfn ntfnPtr tptr) := by
  unfold IpcCancel_A.reorder_ntfn Fl4Spec.reorderNtfn
  refine mrel_bind (getNotification_equiv ntfnPtr) fun nH nL hn => ?_
  subst hn
  refine mrel_kbind (mrel_assert (by simp [embNotification, ntfn_isWaitingNtfn_eq])) ?_
  refine mrel_bind (mrel_return (ntfnQueueOf_eq nH).symm) fun qH qL hq => ?_
  subst hq
  refine mrel_kbind (mrel_assert (by simp [holNot_eq_true, ne_eq, holEq_eq_true])) ?_
  refine mrel_bind (mrel_return (removeAll_eq tptr qH).symm) fun q'H q'L hq' => ?_
  subst hq'
  refine mrel_bind (tcbAppend_equiv tptr q'H) fun q''H q''L hq'' => ?_
  subst hq''
  exact setNotification_equiv ntfnPtr _

theorem setPriority_equiv (hop : OpaqueRel RestRel) (tptr : ObjRef) (prio : Priority) :
    MRel SR Eq
      (IpcCancel_A.set_priority tptr prio) (Fl4Spec.setPriority tptr prio) := by
  unfold IpcCancel_A.set_priority Fl4Spec.setPriority
  refine mrel_bind (getThreadState_equiv tptr) fun tsH tsL hts => ?_
  subst hts
  refine mrel_if (by simp [runnable_eq]) (fun _ => ?_) (fun _ => ?_)
  · refine mrel_bind (threadGet_equiv (fun _ => rfl) tptr) fun dH dL hd => ?_
    subst hd
    refine mrel_bind (threadGet_equiv (fun _ => rfl) tptr) fun pH pL hp => ?_
    subst hp
    refine mrel_bind (getTcbQueue_equiv dH pH) fun qH qL hq => ?_
    subst hq
    refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun cH cL hc => ?_
    subst hc
    refine mrel_if (by simp [holDisj_eq_true, holMember_eq_true, holListSet_eq, holEq_eq_true])
      (fun _ => ?_) (fun _ => threadSetPriority_equiv tptr prio)
    refine mrel_kbind (tcbSchedAction_equiv tcbSchedDequeue_eq tptr) ?_
    refine mrel_kbind (threadSetPriority_equiv tptr prio) ?_
    refine mrel_kbind (tcbSchedAction_equiv tcbSchedEnqueue_eq tptr) ?_
    exact rescheduleRequired_equiv hop
  · refine mrel_kbind (threadSetPriority_equiv tptr prio) ?_
    refine mrel_kbind (Ra := Eq) ?_ ?_
    · rw [epBlocked_eq]
      cases IpcCancel_A.ep_blocked tsH with
      | none => exact mrel_return rfl
      | some ep => exact reorderEp_equiv ep tptr
    · rw [ntfnBlocked_eq]
      cases IpcCancel_A.ntfn_blocked tsH with
      | none => exact mrel_return rfl
      | some ntfn => exact reorderNtfn_equiv ntfn tptr

theorem restartThreadIfNoFault_equiv (hop : OpaqueRel RestRel) (t : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.restart_thread_if_no_fault t)
      (Fl4Spec.restartThreadIfNoFault t) := by
  unfold IpcCancel_A.restart_thread_if_no_fault Fl4Spec.restartThreadIfNoFault
  refine mrel_bind (threadGet_equiv (Ra := OptRel (FunRel embFault))
    (fun tcb => by rw [optRel_funRel]; rfl) t) fun fH fL hf => ?_
  have hnone : holEq fH none = true ↔ fL = none := by
    rw [optRel_funRel] at hf; rw [hf]; cases fH <;> simp [holEq]
  refine mrel_if hnone (fun _ => ?_) (fun _ => setThreadState_equiv t .Inactive)
  refine mrel_kbind (setThreadState_equiv t .Restart) ?_
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) t) fun scH scL hsc => ?_
  subst hsc
  refine mrel_kbind (ifSporadicCurScAssertRefillUnblockCheck_equiv scH) ?_
  exact possibleSwitchTo_equiv hop t

theorem removeAndRestartEpQueuedThread_equiv (hop : OpaqueRel RestRel) (t epptr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.remove_and_restart_ep_queued_thread t epptr)
      (Fl4Spec.removeAndRestartEpQueuedThread t epptr) := by
  unfold IpcCancel_A.remove_and_restart_ep_queued_thread Fl4Spec.removeAndRestartEpQueuedThread
  refine mrel_kbind (tcbEpDequeue_equiv t epptr) ?_
  refine mrel_bind (getThreadState_equiv t) fun tsH tsL hts => ?_
  subst hts
  have hro : (if Fl4Spec.isBlockedOnReceive (embThreadState tsH) then
      Fl4Spec.replyObject (embThreadState tsH) else none) =
      holIf (Structures_A.is_blocked_on_receive tsH) (Structures_A.reply_object tsH) none := by
    cases tsH <;> simp [Fl4Spec.isBlockedOnReceive, Structures_A.is_blocked_on_receive,
      Fl4Spec.replyObject, Structures_A.reply_object, embThreadState, holIf_eq,
      holEx_eq_true, holEq_eq_true]
  refine mrel_bind (mrel_return hro.symm) fun rH rL hr => ?_
  subst hr
  refine mrel_kbind (mrel_maybeM (Ra := Eq) (fun rH rL hr => by
    subst hr; exact replyUnlinkTcb_equiv t rH) (by cases rH <;> simp [OptRel]))
    (restartThreadIfNoFault_equiv hop t)

theorem cancelAllIpc_equiv (hop : OpaqueRel RestRel) (epptr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.cancel_all_ipc epptr) (Fl4Spec.cancelAllIpc epptr) := by
  unfold IpcCancel_A.cancel_all_ipc Fl4Spec.cancelAllIpc
  refine mrel_bind (getEndpoint_equiv epptr) fun epH epL hep => ?_
  subst hep
  cases epH with
  | IdleEP => exact mrel_return rfl
  | SendEP q =>
    simp only [Structures_A.case_endpoint, embEndpoint]
    refine mrel_bind (Ra := Eq) (mrel_return rfl) fun qH qL hq => ?_
    subst hq
    exact mrel_kbind
      (mrel_mapMx (Ra := Eq) (Rb := Eq) (fun tH tL ht => by subst ht; exact removeAndRestartEpQueuedThread_equiv hop tH epptr)
        (listRel_eq qH))
      (rescheduleRequired_equiv hop)
  | RecvEP q =>
    simp only [Structures_A.case_endpoint, embEndpoint]
    refine mrel_bind (Ra := Eq) (mrel_return rfl) fun qH qL hq => ?_
    subst hq
    exact mrel_kbind
      (mrel_mapMx (Ra := Eq) (Rb := Eq) (fun tH tL ht => by subst ht; exact removeAndRestartEpQueuedThread_equiv hop tH epptr)
        (listRel_eq qH))
      (rescheduleRequired_equiv hop)

theorem removeAndRestartBadgedThread_equiv (hop : OpaqueRel RestRel) (t epptr : ObjRef)
    (badge : Badge) :
    MRel SR Eq
      (IpcCancel_A.remove_and_restart_badged_thread t epptr badge)
      (Fl4Spec.removeAndRestartBadgedThread t epptr badge) := by
  unfold IpcCancel_A.remove_and_restart_badged_thread Fl4Spec.removeAndRestartBadgedThread
  refine mrel_bind (getThreadState_equiv t) fun tsH tsL hts => ?_
  subst hts
  refine mrel_when (by simp [holEq_eq_true, blockingIpcBadge_eq]) fun _ => ?_
  exact mrel_kbind (tcbEpDequeue_equiv t epptr) (restartThreadIfNoFault_equiv hop t)

theorem cancelBadgedSends_equiv (hop : OpaqueRel RestRel) (epptr : ObjRef) (badge : Badge) :
    MRel SR Eq
      (IpcCancel_A.cancel_badged_sends epptr badge)
      (Fl4Spec.cancelBadgedSends epptr badge) := by
  unfold IpcCancel_A.cancel_badged_sends Fl4Spec.cancelBadgedSends
  refine mrel_bind (getEndpoint_equiv epptr) fun epH epL hep => ?_
  subst hep
  cases epH with
  | SendEP q =>
    exact mrel_kbind
      (mrel_mapMx (fun tH tL ht => by
        subst ht; exact removeAndRestartBadgedThread_equiv hop tH epptr badge) (listRel_eq q))
      (rescheduleRequired_equiv hop)
  | _ => exact mrel_return rfl

theorem doUnbindNotification_equiv (ntfnptr tcbptr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.do_unbind_notification ntfnptr tcbptr)
      (Fl4Spec.doUnbindNotification ntfnptr tcbptr) := by
  unfold IpcCancel_A.do_unbind_notification Fl4Spec.doUnbindNotification
  exact mrel_kbind
    (setNtfnObjRef_equiv (fun _ _ => rfl) ntfnptr none)
    (setTcbObjRef_equiv (fun _ _ => rfl) tcbptr none)

theorem unbindNotification_equiv (tcb : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.unbind_notification tcb) (Fl4Spec.unbindNotification tcb) := by
  unfold IpcCancel_A.unbind_notification Fl4Spec.unbindNotification
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) tcb) fun oH oL ho => ?_
  subst ho
  cases oH with
  | none => exact mrel_return rfl
  | some nptr => exact doUnbindNotification_equiv nptr tcb

theorem unbindMaybeNotification_equiv (ntfnptr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.unbind_maybe_notification ntfnptr)
      (Fl4Spec.unbindMaybeNotification ntfnptr) := by
  unfold IpcCancel_A.unbind_maybe_notification Fl4Spec.unbindMaybeNotification
  refine mrel_bind (getNtfnObjRef_equiv (fun _ => rfl) ntfnptr) fun oH oL ho => ?_
  subst ho
  cases oH with
  | none => exact mrel_return rfl
  | some t => exact doUnbindNotification_equiv ntfnptr t

theorem removeAndRestartNtfnQueuedThread_equiv (hop : OpaqueRel RestRel) (t ntfnptr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.remove_and_restart_ntfn_queued_thread t ntfnptr)
      (Fl4Spec.removeAndRestartNtfnQueuedThread t ntfnptr) := by
  unfold IpcCancel_A.remove_and_restart_ntfn_queued_thread Fl4Spec.removeAndRestartNtfnQueuedThread
  refine mrel_kbind (tcbNtfnDequeue_equiv t ntfnptr) ?_
  refine mrel_kbind (setThreadState_equiv t .Restart) ?_
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) t) fun scH scL hsc => ?_
  subst hsc
  refine mrel_kbind (ifSporadicCurScAssertRefillUnblockCheck_equiv scH) ?_
  exact possibleSwitchTo_equiv hop t

theorem cancelAllSignals_equiv (hop : OpaqueRel RestRel) (ntfnptr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.cancel_all_signals ntfnptr) (Fl4Spec.cancelAllSignals ntfnptr) := by
  unfold IpcCancel_A.cancel_all_signals Fl4Spec.cancelAllSignals
  refine mrel_bind (getNotification_equiv ntfnptr) fun nH nL hn => ?_
  subst hn
  rcases nH with ⟨nobj, nbound, nsc, nmore⟩
  cases nobj with
  | WaitingNtfn q =>
    exact mrel_kbind
      (mrel_mapMx (Ra := Eq) (Rb := Eq) (fun tH tL ht => by
        subst ht; exact removeAndRestartNtfnQueuedThread_equiv hop tH ntfnptr) (listRel_eq q))
      (rescheduleRequired_equiv hop)
  | _ => exact mrel_return rfl

theorem getBlockingObject_equiv (state : Structures_A.thread_state) :
    MRel SR Eq
      (IpcCancel_A.get_blocking_object state)
      (Fl4Spec.getBlockingObject (embThreadState state)) := by
  unfold IpcCancel_A.get_blocking_object Fl4Spec.getBlockingObject
  rw [epBlocked_eq]
  exact mrel_assertOpt (Ra := Eq) (by cases IpcCancel_A.ep_blocked state <;> simp [OptRel])

theorem blockedCancelIpc_equiv (state : Structures_A.thread_state) (tptr : ObjRef)
    (replyOpt : Option ObjRef) :
    MRel SR Eq
      (IpcCancel_A.blocked_cancel_ipc state tptr replyOpt)
      (Fl4Spec.blockedCancelIpc (embThreadState state) tptr replyOpt) := by
  unfold IpcCancel_A.blocked_cancel_ipc Fl4Spec.blockedCancelIpc
  refine mrel_bind (getBlockingObject_equiv state) fun epH epL hep => ?_
  subst hep
  refine mrel_kbind (tcbEpDequeue_equiv tptr epH) ?_
  cases replyOpt with
  | none =>
    simp only [holCaseOption_none, holBind_kbind_return_left]
    exact setThreadState_equiv tptr .Inactive
  | some r =>
    simp only [holCaseOption_some]
    exact mrel_kbind (replyUnlinkTcb_equiv tptr r) (setThreadState_equiv tptr .Inactive)


theorem schedContextUnbindAllTcbs_equiv (hop : OpaqueRel RestRel) (scPtr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.sched_context_unbind_all_tcbs scPtr)
      (Fl4Spec.schedContextUnbindAllTcbs scPtr) := by
  unfold IpcCancel_A.sched_context_unbind_all_tcbs Fl4Spec.schedContextUnbindAllTcbs
  refine mrel_bind (getSchedContext_equiv scPtr) fun scH scL hsc => ?_
  subst hsc
  intro sH sL hs
  change MRelStep SR Eq _ (NonDet.bind (NonDet.gets (fun s : State ZL => s.idleSc)) _ sL)
  rw [nonDet_bind_gets_at]
  exact (mrel_when (by simp [holConj_eq_true, holNot_eq_true, ne_eq, holEq_eq_true,
    embSchedContext, hs.idleSc_eq]) fun _ => schedContextUnbindTcb_equiv hop scPtr) sH sL hs

theorem cancelSignal_equiv (threadptr ntfnptr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.cancel_signal threadptr ntfnptr)
      (Fl4Spec.cancelSignal threadptr ntfnptr) := by
  unfold IpcCancel_A.cancel_signal Fl4Spec.cancelSignal
  exact mrel_kbind (tcbNtfnDequeue_equiv threadptr ntfnptr)
    (setThreadState_equiv threadptr .Inactive)

theorem cancelIpc_equiv (tptr : ObjRef) :
    MRel SR Eq
      (IpcCancel_A.cancel_ipc tptr) (Fl4Spec.cancelIpc tptr) := by
  unfold IpcCancel_A.cancel_ipc Fl4Spec.cancelIpc
  refine mrel_bind (getThreadState_equiv tptr) fun tsH tsL hts => ?_
  subst hts
  refine mrel_kbind (threadSet_equiv (fun _ => rfl) tptr) ?_
  cases tsH with
  | BlockedOnSend _ _ => exact blockedCancelIpc_equiv _ tptr none
  | BlockedOnReceive _ reply _ => exact blockedCancelIpc_equiv _ tptr reply
  | BlockedOnNotification event => exact cancelSignal_equiv tptr event
  | BlockedOnReply reply => exact replyRemoveTcb_equiv tptr reply
  | _ => exact mrel_return rfl

end IpcCancelMonad

end

end L4vRefX64.Equiv.IpcCancel
