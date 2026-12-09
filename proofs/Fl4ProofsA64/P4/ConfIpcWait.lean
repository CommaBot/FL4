/-
P4 (DESIGN.md §9), confidentiality **C3b/C3c, the waiting branches** (l4v `proof/infoflow/Ipc_IF.thy`:
`send_ipc_reads_respects`, `receive_ipc_reads_respects`): the paths of Send/Call and Recv that find no partner.

* `sendIpcBlocked_reads_respects`: the sender blocks and enters the endpoint's send queue;
* `receiveIpcBlocked_reads_respects` / `receiveIpcBlocked_reply_reads_respects`: the receiver blocks and enters the receive queue,
  without / with a Reply object;
* `receiveIpcBlocked_nb_reads_respects`: a non-blocking receive writes badge `0`.

The queue is ordered by priority, so the written endpoint depends on the TCBs of the queued threads. `EpPeer` (each queued
thread, and the one that enters, has a `syncSend` / `call` / `receive` edge to the endpoint's label) makes them observed
whenever the endpoint is (C0 rules `epSenders` / `epCallers` / `epReceivers`). It is part of the precondition.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfStep
import Fl4ProofsA64.P4.ConfSched
import Fl4ProofsA64.P3.NtfnBlockA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] [ExtView Z]

/-- Thread `y` is a possible queue member of endpoint `e` in the policy. -/
def EpPeer (aag : PASA L) (y e : ObjRef) : Prop :=
  ∃ a : Auth, (a = .syncSend ∨ a = .call ∨ a = .receive) ∧ (aag.objAbs y, a, aag.objAbs e) ∈ aag.policy

/-- Whoever observes an endpoint observes its queue members. -/
theorem EpPeer.obs {aag : PASA L} {l : L} {y e : ObjRef} (h : EpPeer aag y e)
    (he : aag.canRead e ∨ aag.canAffect l e) : aag.canRead y ∨ aag.canAffect l y := by
  have step : ∀ s : L, SubjectReads aag.policy s (aag.objAbs e) → SubjectReads aag.policy s (aag.objAbs y) := by
    intro s hs
    obtain ⟨a, ha, hm⟩ := h
    rcases ha with rfl | rfl | rfl
    · exact .epSenders hs hm
    · exact .epCallers hs hm
    · exact .epReceivers hs hm
  exact he.imp (step _) fun ⟨hc, hr⟩ => ⟨hc, step _ hr⟩

/-- Two runs write `a` and `b` at `p`, equal when `p` is observed. -/
theorem write2_equiv {aag : PASA L} {l : L} {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (p : ObjRef) {a b : KernelObject} (ha : NonArch a) (hb : NonArch b)
    (hobs : aag.canRead p ∨ aag.canAffect l p → a = b) :
    ReadsEquiv aag (updK s p a) (updK t p b) ∧ AffectsEquiv aag l (updK s p a) (updK t p b) := by
  by_cases h : aag.canRead p ∨ aag.canAffect l p
  · rw [← hobs h]
    exact ⟨hI.write_same p ha, hA.write_same p ha⟩
  · push_neg at h
    exact ⟨hI.write_unobs ha hb h.1, hA.write_unobs ha hb h.2⟩

theorem NonArch.reply (r : Reply) : NonArch (.reply r) := fun _ h => KernelObject.noConfusion h

/-! ### Setting a non-runnable state -/

/-- The state after `set_thread_state t ts` for a non-runnable `ts`, `x` the TCB of `t`. -/
def blockStep (σ : State Z) (t : ObjRef) (x : Tcb) (ts : ThreadState) : State Z :=
  if t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread
  then schedUpd (updK σ t (.tcb { x with tcbState := ts })) .chooseNewThread
  else updK σ t (.tcb { x with tcbState := ts })

theorem blockStep_kheap (σ : State Z) (t : ObjRef) (x : Tcb) (ts : ThreadState) :
    (blockStep σ t x ts).kheap = Function.update σ.kheap t (some (.tcb { x with tcbState := ts })) := by
  unfold blockStep; split_ifs <;> rfl

theorem setThreadState_block_eq {σ : State Z} {t : ObjRef} {x : Tcb} {ts : ThreadState} (hk : σ.kheap t = some (.tcb x))
    (hr : runnable ts = false) : setThreadState (Z := Z) t ts σ = ({((), blockStep σ t x ts)}, False) := by
  rw [setThreadState_eq ts hk]
  have hs : ¬ schedulable t (updK σ t (.tcb { x with tcbState := ts })) = true := by
    simp [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4SpecA64.tcbOf, updK, hr]
  have e : stsAct (updK σ t (.tcb { x with tcbState := ts })) t = blockStep σ t x ts := by
    unfold stsAct blockStep
    by_cases h : t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread
    · rw [if_pos h]; exact if_pos ⟨h.1, h.2, hs⟩
    · rw [if_neg h]; exact if_neg fun c => h ⟨c.1, c.2.1⟩
  rw [e]

theorem blockStep_equiv {aag : PASA L} {l : L} {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {p : ObjRef} {x y : Tcb} (ts : ThreadState) (hx : s.kheap p = some (.tcb x)) (hy : t.kheap p = some (.tcb y)) :
    ReadsEquiv aag (blockStep s p x ts) (blockStep t p y ts) ∧
      AffectsEquiv aag l (blockStep s p x ts) (blockStep t p y ts) := by
  have w := write2_equiv hI hA p (NonArch.tcb { x with tcbState := ts }) (NonArch.tcb { y with tcbState := ts }) fun h => by
    have e := kheap_eq_of_obs hI hA h
    rw [hx, hy] at e
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at e
    rw [e]
  unfold blockStep
  rw [← hI.curThread, ← hI.schedulerAction]
  split_ifs
  · exact ⟨w.1.schedUpd_same _, w.2.schedUpd_any _ _⟩
  · exact w

/-! ### Entering an endpoint queue -/

/-- The priority of the TCB at `y`. -/
def prioAt (σ : State Z) (y : ObjRef) : Priority :=
  match σ.kheap y with
  | some (.tcb x) => x.tcbPriority
  | _ => 0

/-- Thread `p` (TCB) and endpoint `e` with a queue of TCBs, all peers of `e` in the policy. -/
structure EpWaitPre (aag : PASA L) (p e : ObjRef) (σ : State Z) : Prop where
  thread : ∃ x, σ.kheap p = some (.tcb x)
  peer : EpPeer aag p e
  ep : ∃ q, σ.kheap e = some (.endpoint q) ∧ ∀ y ∈ q.epQueue, (∃ x, σ.kheap y = some (.tcb x)) ∧ EpPeer aag y e

/-- The endpoint after `p` entered its queue. -/
def epEnter (σ : State Z) (p : ObjRef) (q : Endpoint) (isRecv : Bool) : Endpoint :=
  updateEpQueue q (specIns q.epQueue (prioAt σ) (prioAt σ p) p) isRecv

/-- `tcb_ep_append` in a state `σ'` that has `σ`'s endpoint and priorities. -/
theorem tcbEpAppend_prio_eq {σ σ' : State Z} {p e : ObjRef} {q : Endpoint} (isRecv : Bool)
    (he : σ'.kheap e = some (.endpoint q))
    (hq : ∀ y, y = p ∨ y ∈ q.epQueue → ∃ x, σ'.kheap y = some (.tcb x) ∧ x.tcbPriority = prioAt σ y) :
    tcbEpAppend (Z := Z) p e isRecv σ' = ({((), updK σ' e (.endpoint (epEnter σ p q isRecv)))}, False) := by
  obtain ⟨x, hx, hp⟩ := hq p (Or.inl rfl)
  rw [tcbEpAppend_eq he hx (prioAt σ) (fun y hy => hq y (Or.inr hy)) isRecv, hp]
  rfl

/-- A TCB write that keeps the priority keeps every thread's `prioAt`. -/
theorem prio_after {σ σ' : State Z} {p y : ObjRef} {x x' : Tcb} (hx : σ.kheap p = some (.tcb x))
    (hp : x'.tcbPriority = x.tcbPriority) (hk : σ'.kheap y = Function.update σ.kheap p (some (.tcb x')) y)
    (hy : ∃ z, σ.kheap y = some (.tcb z)) : ∃ z, σ'.kheap y = some (.tcb z) ∧ z.tcbPriority = prioAt σ y := by
  by_cases h : y = p
  · subst h
    refine ⟨x', by rw [hk, Function.update_self], ?_⟩
    simp only [prioAt, hx, hp]
  · obtain ⟨z, hz⟩ := hy
    refine ⟨z, by rw [hk, Function.update_of_ne h, hz], ?_⟩
    simp only [prioAt, hz]

theorem epEnter_obs {aag : PASA L} {l : L} {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {p e : ObjRef} {q q' : Endpoint} (hP : EpPeer aag p e) (hq : s.kheap e = some (.endpoint q))
    (hq' : t.kheap e = some (.endpoint q')) (hm : ∀ y ∈ q.epQueue, EpPeer aag y e) (isRecv : Bool)
    (h : aag.canRead e ∨ aag.canAffect l e) : epEnter s p q isRecv = epEnter t p q' isRecv := by
  have eq : q = q' := by
    have := kheap_eq_of_obs hI hA h
    rw [hq, hq'] at this
    simpa using this
  subst eq
  have pr : ∀ y, EpPeer aag y e → prioAt s y = prioAt t y := fun y hy => by
    simp only [prioAt, kheap_eq_of_obs hI hA (hy.obs h)]
  unfold epEnter specIns
  rw [pr p hP]
  congr 2
  · exact takeWhile_congr' fun y hy => by rw [pr y (hm y hy)]
  · congr 1
    exact dropWhile_congr' fun y hy => by rw [pr y (hm y hy)]

/-- The endpoint write that ends every waiting branch, after writes that left the endpoint `e` alone. -/
theorem epEnter_equiv {aag : PASA L} {l : L} {s t s' t' : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hI' : ReadsEquiv aag s' t') (hA' : AffectsEquiv aag l s' t') {p e : ObjRef} {q q' : Endpoint} (hP : EpPeer aag p e)
    (hq : s.kheap e = some (.endpoint q)) (hq' : t.kheap e = some (.endpoint q'))
    (hm : ∀ y ∈ q.epQueue, EpPeer aag y e) (isRecv : Bool) :
    ReadsEquiv aag (updK s' e (.endpoint (epEnter s p q isRecv))) (updK t' e (.endpoint (epEnter t p q' isRecv))) ∧
      AffectsEquiv aag l (updK s' e (.endpoint (epEnter s p q isRecv))) (updK t' e (.endpoint (epEnter t p q' isRecv))) :=
  write2_equiv hI' hA' e (NonArch.endpoint _) (NonArch.endpoint _) fun h => by
    rw [epEnter_obs hI hA hP hq hq' hm isRecv h]

/-! ### Send / Call with no receiver -/

/-- The endpoint object at `e` (`idleEP` where there is none). -/
def epAt (σ : State Z) (e : ObjRef) : Endpoint :=
  match σ.kheap e with
  | some (.endpoint q) => q
  | _ => .idleEP

def tcbAt (σ : State Z) (p : ObjRef) : Tcb :=
  match σ.kheap p with
  | some (.tcb x) => x
  | _ => defaultTcb 0

/-- Block `p` in state `ts`, then enter `e`'s queue. -/
def waitStep (σ : State Z) (p e : ObjRef) (ts : ThreadState) (isRecv : Bool) : State Z :=
  updK (blockStep σ p (tcbAt σ p) ts) e (.endpoint (epEnter σ p (epAt σ e) isRecv))

theorem EpWaitPre.ne {aag : PASA L} {p e : ObjRef} {σ : State Z} (h : EpWaitPre aag p e σ) : e ≠ p := fun c => by
  obtain ⟨x, hx⟩ := h.thread
  obtain ⟨q, hq, -⟩ := h.ep
  rw [c, hx] at hq
  simp at hq

theorem wait_out {aag : PASA L} {p e : ObjRef} {σ : State Z} {ts : ThreadState} (h : EpWaitPre aag p e σ)
    (hr : runnable ts = false) (isRecv : Bool) :
    (setThreadState (Z := Z) p ts >>= fun _ => tcbEpAppend p e isRecv) σ = ({((), waitStep σ p e ts isRecv)}, False) := by
  obtain ⟨x, hx⟩ := h.thread
  obtain ⟨q, hq, hm⟩ := h.ep
  have et : tcbAt σ p = x := by simp only [tcbAt, hx]
  have ee : epAt σ e = q := by simp only [epAt, hq]
  rw [nd_bind_one (setThreadState_block_eq hx hr)]
  unfold waitStep
  rw [et, ee]
  refine tcbEpAppend_prio_eq isRecv ?_ fun y hy => ?_
  · rw [blockStep_kheap, Function.update_of_ne h.ne, hq]
  · refine prio_after (x' := { x with tcbState := ts }) hx rfl (by rw [blockStep_kheap]) ?_
    rcases hy with rfl | hy
    · exact ⟨x, hx⟩
    · exact (hm y hy).1

theorem wait_equiv {aag : PASA L} {l : L} {p e : ObjRef} {s t : State Z} {ts : ThreadState} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hs : EpWaitPre aag p e s) (ht : EpWaitPre aag p e t) (isRecv : Bool) :
    ReadsEquiv aag (waitStep s p e ts isRecv) (waitStep t p e ts isRecv) ∧
      AffectsEquiv aag l (waitStep s p e ts isRecv) (waitStep t p e ts isRecv) := by
  obtain ⟨x, hx⟩ := hs.thread
  obtain ⟨y, hy⟩ := ht.thread
  obtain ⟨q, hq, hm⟩ := hs.ep
  obtain ⟨q', hq', -⟩ := ht.ep
  have ex : tcbAt s p = x := by simp only [tcbAt, hx]
  have ey : tcbAt t p = y := by simp only [tcbAt, hy]
  have es : epAt s e = q := by simp only [epAt, hq]
  have et : epAt t e = q' := by simp only [epAt, hq']
  have b := blockStep_equiv hI hA ts hx hy
  unfold waitStep
  rw [ex, ey, es, et]
  exact epEnter_equiv hI hA b.1 b.2 hs.peer hq hq' (fun z hz => (hm z hz).2) isRecv

/-- **A blocking Send / Call with no receiver respects reads.** -/
theorem sendIpcBlocked_reads_respects (aag : PASA L) (l : L) (p e : ObjRef) (badge : Badge) (cg cgr call : Bool) :
    ReadsRespects aag l (EpWaitPre (Z := Z) aag p e) (sendIpcBlocked p e badge cg cgr call) :=
  ReadsRespects.of_outcome_unit aag l
    (fun σ => waitStep σ p e (.blockedOnSend e
      { senderBadge := badge, senderCanGrant := cg, senderCanGrantReply := cgr, senderIsCall := call }) false)
    (fun σ h => congrArg Prod.fst (wait_out h rfl false))
    (fun _ _ hI hA hs ht => wait_equiv hI hA hs ht false)

/-! ### Receive with no sender -/

theorem receiveIpcBlocked_none_eq (p e : ObjRef) (σ : State Z) : receiveIpcBlocked (Z := Z) true p e none σ =
    (setThreadState p (.blockedOnReceive e none { receiverCanGrant := false }) >>= fun _ => tcbEpAppend p e true) σ := by
  unfold receiveIpcBlocked
  rw [if_pos rfl]
  refine congrArg (fun k => (setThreadState (Z := Z) p (.blockedOnReceive e none { receiverCanGrant := false }) >>= k) σ) ?_
  funext _ s
  exact nd_pure_bind' () _ s

/-- **A blocking Receive without a Reply object, with no sender, respects reads.** -/
theorem receiveIpcBlocked_reads_respects (aag : PASA L) (l : L) (p e : ObjRef) :
    ReadsRespects aag l (EpWaitPre (Z := Z) aag p e) (receiveIpcBlocked true p e none) := by
  refine ReadsRespects.of_outcome_unit aag l
    (fun σ => waitStep σ p e (.blockedOnReceive e none { receiverCanGrant := false }) true)
    (fun σ h => ?_) (fun _ _ hI hA hs ht => wait_equiv hI hA hs ht true)
  rw [receiveIpcBlocked_none_eq]
  exact congrArg Prod.fst (wait_out (ts := .blockedOnReceive e none { receiverCanGrant := false }) h rfl true)

/-- `EpWaitPre` with a Reply object at `r`. -/
structure EpWaitReplyPre (aag : PASA L) (p e r : ObjRef) (σ : State Z) : Prop extends EpWaitPre aag p e σ where
  reply : ∃ y, σ.kheap r = some (.reply y)

def replyAt (σ : State Z) (r : ObjRef) : Reply :=
  match σ.kheap r with
  | some (.reply y) => y
  | _ => defaultReply

/-- Block, link the Reply object to `p`, enter the queue. -/
def waitReplyStep (σ : State Z) (p e r : ObjRef) : State Z :=
  updK (updK (blockStep σ p (tcbAt σ p) (.blockedOnReceive e (some r) { receiverCanGrant := false })) r
    (.reply { replyAt σ r with replyTcb := some p })) e (.endpoint (epEnter σ p (epAt σ e) true))

theorem waitReply_out {aag : PASA L} {p e r : ObjRef} {σ : State Z} (h : EpWaitReplyPre aag p e r σ) :
    receiveIpcBlocked (Z := Z) true p e (some r) σ = ({((), waitReplyStep σ p e r)}, False) := by
  obtain ⟨x, hx⟩ := h.thread
  obtain ⟨q, hq, hm⟩ := h.ep
  obtain ⟨y, hy⟩ := h.reply
  have et : tcbAt σ p = x := by simp only [tcbAt, hx]
  have ee : epAt σ e = q := by simp only [epAt, hq]
  have er : replyAt σ r = y := by simp only [replyAt, hy]
  have rp : r ≠ p := fun c => by rw [c, hx] at hy; simp at hy
  have re : e ≠ r := fun c => by rw [c, hy] at hq; simp at hq
  unfold receiveIpcBlocked waitReplyStep
  rw [if_pos rfl, et, ee, er,
    nd_bind_one (setThreadState_block_eq (ts := .blockedOnReceive e (some r) { receiverCanGrant := false }) hx rfl)]
  generalize hσ1 : blockStep σ p x (.blockedOnReceive e (some r) { receiverCanGrant := false }) = σ1
  have k1 : σ1.kheap = Function.update σ.kheap p
      (some (.tcb { x with tcbState := .blockedOnReceive e (some r) { receiverCanGrant := false } })) := by
    rw [← hσ1, blockStep_kheap]
  have hy1 : σ1.kheap r = some (.reply y) := by rw [k1, Function.update_of_ne rp, hy]
  have hset : setReplyObjRef (Z := Z) replyTcbUpdate r (some p) σ1 =
      ({((), updK σ1 r (.reply { y with replyTcb := some p }))}, False) := by
    show updateSkObjRef KernelObject.reply replyTcbUpdate r (some p) σ1 = _
    unfold updateSkObjRef
    rw [nd_bind_one (show getSimpleKo (Z := Z) KernelObject.reply r σ1 = ({(y, σ1)}, False) from getReply_eq hy1)]
    exact setReply_eq _ hy1
  show (NonDet.maybeM _ (some r) >>= _) σ1 = _
  rw [nd_bind_one (show NonDet.maybeM (fun r' => setReplyObjRef (Z := Z) replyTcbUpdate r' (some p)) (some r) σ1 =
    ({((), updK σ1 r (.reply { y with replyTcb := some p }))}, False) from hset)]
  refine tcbEpAppend_prio_eq true ?_ fun z hz => ?_
  · show Function.update σ1.kheap r _ e = _
    rw [Function.update_of_ne re, k1, Function.update_of_ne h.toEpWaitPre.ne, hq]
  · have hz' : ∃ w, σ.kheap z = some (.tcb w) := by
      rcases hz with rfl | hz
      · exact ⟨x, hx⟩
      · exact (hm z hz).1
    have zr : z ≠ r := fun c => by
      obtain ⟨w, hw⟩ := hz'
      rw [c, hy] at hw; simp at hw
    refine prio_after (x' := { x with tcbState := .blockedOnReceive e (some r) { receiverCanGrant := false } }) hx rfl ?_ hz'
    show Function.update σ1.kheap r _ z = _
    rw [Function.update_of_ne zr, k1]

/-- **A blocking Receive with a Reply object, with no sender, respects reads.** -/
theorem receiveIpcBlocked_reply_reads_respects (aag : PASA L) (l : L) (p e r : ObjRef) :
    ReadsRespects aag l (EpWaitReplyPre (Z := Z) aag p e r) (receiveIpcBlocked true p e (some r)) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => waitReplyStep σ p e r)
    (fun σ h => congrArg Prod.fst (waitReply_out h)) (fun s t hI hA hs ht => ?_)
  obtain ⟨x, hx⟩ := hs.thread
  obtain ⟨x', hx'⟩ := ht.thread
  obtain ⟨q, hq, hm⟩ := hs.ep
  obtain ⟨q', hq', -⟩ := ht.ep
  obtain ⟨y, hy⟩ := hs.reply
  obtain ⟨y', hy'⟩ := ht.reply
  have e1 : tcbAt s p = x := by simp only [tcbAt, hx]
  have e2 : tcbAt t p = x' := by simp only [tcbAt, hx']
  have e3 : epAt s e = q := by simp only [epAt, hq]
  have e4 : epAt t e = q' := by simp only [epAt, hq']
  have e5 : replyAt s r = y := by simp only [replyAt, hy]
  have e6 : replyAt t r = y' := by simp only [replyAt, hy']
  have b := blockStep_equiv hI hA (.blockedOnReceive e (some r) { receiverCanGrant := false }) hx hx'
  have w := write2_equiv b.1 b.2 r (NonArch.reply { y with replyTcb := some p })
    (NonArch.reply { y' with replyTcb := some p }) fun h => by
      have c := kheap_eq_of_obs hI hA h
      rw [hy, hy'] at c
      simp only [Option.some.injEq, KernelObject.reply.injEq] at c
      rw [c]
  unfold waitReplyStep
  rw [e1, e2, e3, e4, e5, e6]
  exact epEnter_equiv hI hA w.1 w.2 hs.peer hq hq' (fun z hz => (hm z hz).2) true

/-- **A non-blocking Receive with no sender respects reads** (badge `0` to the caller). -/
theorem receiveIpcBlocked_nb_reads_respects (aag : PASA L) (l : L) (p e : ObjRef) (r : Option ObjRef) :
    ReadsRespects aag l (fun σ : State Z => ∃ x, σ.kheap p = some (.tcb x)) (receiveIpcBlocked false p e r) := by
  refine ReadsRespects.of_outcome_unit aag l
    (fun σ => updK σ p (.tcb (setReg (tcbAt σ p) badge_register 0))) (fun σ ⟨x, hx⟩ => ?_) (fun s t hI hA ⟨x, hx⟩ ⟨y, hy⟩ => ?_)
  · have et : tcbAt σ p = x := by simp only [tcbAt, hx]
    have h : receiveIpcBlocked (Z := Z) false p e r σ = ({((), updK σ p (.tcb (setReg x badge_register 0)))}, False) := by
      unfold receiveIpcBlocked doNbrecvFailedTransfer
      rw [if_neg (by decide), nd_bind_one (asUser_setRegister_eq badge_register 0 hx)]
      rfl
    rw [et]
    exact congrArg Prod.fst h
  · have e1 : tcbAt s p = x := by simp only [tcbAt, hx]
    have e2 : tcbAt t p = y := by simp only [tcbAt, hy]
    rw [e1, e2]
    refine write2_equiv hI hA p (NonArch.tcb _) (NonArch.tcb _) fun h => ?_
    have c := kheap_eq_of_obs hI hA h
    rw [hx, hy] at c
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at c
    rw [c]

end

end Fl4ProofsA64.P4
