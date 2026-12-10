/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1b, I3: the waiting branches** (l4v `Ipc_IF`; port of the A64 `ConfIpcWait`):
Send / Call and Receive when there is no partner (the sender or receiver blocks and enters the endpoint queue), and the non-blocking
receive. The queue is ordered by priority, so the written endpoint depends on the queued threads' TCBs: `xbl_EpPeer` (each queued
thread, and the one that enters, has a `syncSend` / `call` / `receive` edge to the endpoint's label) makes them observed whenever the
endpoint is. It is part of the precondition. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcXferX
import Fl4Proofs.P4.ConfSchedRelX
import Fl4Proofs.P3.NtfnSched
import Fl4Proofs.P3.NtfnBlock
import Fl4Proofs.P3.EpSpec

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- Thread `y` is a possible queue member of endpoint `e` in the policy. -/
def xbl_EpPeer (aag : PASX L) (y e : ObjRef) : Prop :=
  ∃ a : Auth, (a = .syncSend ∨ a = .call ∨ a = .receive) ∧ (aag.objAbs y, a, aag.objAbs e) ∈ aag.policy

/-- Whoever observes an endpoint observes its queue members. -/
theorem xbl_EpPeer.obs {aag : PASX L} {l : L} {y e : ObjRef} (h : xbl_EpPeer aag y e)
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
theorem xbl_write2 {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (p : ObjRef) {a b : KernelObject} (ha : NonArchObj a) (hb : NonArchObj b)
    (hobs : aag.canRead p ∨ aag.canAffect l p → a = b) :
    ReadsEquivX aag (updK s p a) (updK t p b) ∧ AffectsEquivX aag l (updK s p a) (updK t p b) :=
  ⟨xcb_reads_write hI ha hb fun h => hobs (Or.inl h), xcb_affects_write hA ha hb fun h => hobs (Or.inr h)⟩

theorem xbl_reads_act {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) (a : SchedulerAction) :
    ReadsEquivX aag (schedUpd s a) (schedUpd t a) := by
  have e : setCAX t s.curThread a = schedUpd t a := by unfold setCAX schedUpd; rw [h.curThread]
  have x := h.sched s.curThread a
  rw [e] at x
  exact x

/-! ### Setting a non-runnable state -/

/-- The state after `set_thread_state t ts` for a non-runnable `ts`, `x` the TCB of `t`. -/
def xbl_blockStep (σ : State DetExt) (t : ObjRef) (x : Tcb) (ts : ThreadState) : State DetExt :=
  if t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread
  then schedUpd (updK σ t (.tcb { x with tcbState := ts })) .chooseNewThread
  else updK σ t (.tcb { x with tcbState := ts })

theorem xbl_blockStep_kheap (σ : State DetExt) (t : ObjRef) (x : Tcb) (ts : ThreadState) :
    (xbl_blockStep σ t x ts).kheap = Function.update σ.kheap t (some (.tcb { x with tcbState := ts })) := by
  unfold xbl_blockStep; split_ifs <;> rfl

theorem xbl_setThreadState_block_eq {σ : State DetExt} {t : ObjRef} {x : Tcb} {ts : ThreadState} (hk : σ.kheap t = some (.tcb x))
    (hr : runnable ts = false) : setThreadState (Z := DetExt) t ts σ = ({((), xbl_blockStep σ t x ts)}, False) := by
  rw [setThreadState_eq ts hk]
  have hs : ¬ schedulable t (updK σ t (.tcb { x with tcbState := ts })) = true := by
    simp [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4Spec.tcbOf, updK, hr]
  have e : stsAct (updK σ t (.tcb { x with tcbState := ts })) t = xbl_blockStep σ t x ts := by
    unfold stsAct xbl_blockStep
    by_cases h : t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread
    · rw [if_pos h]; exact if_pos ⟨h.1, h.2, hs⟩
    · rw [if_neg h]; exact if_neg fun c => h ⟨c.1, c.2.1⟩
  rw [e]

theorem xbl_blockStep_equiv {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {p : ObjRef} {x y : Tcb} (ts : ThreadState) (hx : s.kheap p = some (.tcb x)) (hy : t.kheap p = some (.tcb y)) :
    ReadsEquivX aag (xbl_blockStep s p x ts) (xbl_blockStep t p y ts) ∧
      AffectsEquivX aag l (xbl_blockStep s p x ts) (xbl_blockStep t p y ts) := by
  have w := xbl_write2 hI hA p (a := .tcb { x with tcbState := ts }) (b := .tcb { y with tcbState := ts }) trivial trivial fun h => by
    have e := xix_kheap_eq hI hA h
    rw [hx, hy] at e
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at e
    rw [e]
  unfold xbl_blockStep
  rw [← hI.curThread, ← hI.schedulerAction]
  split_ifs
  · exact ⟨xbl_reads_act w.1 _, w.2.actUpd _ _ _ _⟩
  · exact w

/-! ### Entering an endpoint queue -/

/-- The priority of the TCB at `y`. -/
def xbl_prioAt (σ : State DetExt) (y : ObjRef) : Priority :=
  match σ.kheap y with
  | some (.tcb x) => x.tcbPriority
  | _ => 0

/-- Thread `p` (TCB) and endpoint `e` with a queue of TCBs, all peers of `e` in the policy. -/
structure xbl_EpWaitPre (aag : PASX L) (p e : ObjRef) (σ : State DetExt) : Prop where
  thread : ∃ x, σ.kheap p = some (.tcb x)
  peer : xbl_EpPeer aag p e
  ep : ∃ q, σ.kheap e = some (.endpoint q) ∧ ∀ y ∈ q.epQueue, (∃ x, σ.kheap y = some (.tcb x)) ∧ xbl_EpPeer aag y e

/-- The endpoint after `p` entered its queue. -/
def xbl_epEnter (σ : State DetExt) (p : ObjRef) (q : Endpoint) (isRecv : Bool) : Endpoint :=
  updateEpQueue q (specIns q.epQueue (xbl_prioAt σ) (xbl_prioAt σ p) p) isRecv

/-- `tcb_ep_append` in a state `σ'` that has `σ`'s endpoint and priorities. -/
theorem xbl_tcbEpAppend_prio_eq {σ σ' : State DetExt} {p e : ObjRef} {q : Endpoint} (isRecv : Bool)
    (he : σ'.kheap e = some (.endpoint q))
    (hq : ∀ y, y = p ∨ y ∈ q.epQueue → ∃ x, σ'.kheap y = some (.tcb x) ∧ x.tcbPriority = xbl_prioAt σ y) :
    tcbEpAppend (Z := DetExt) p e isRecv σ' = ({((), updK σ' e (.endpoint (xbl_epEnter σ p q isRecv)))}, False) := by
  obtain ⟨x, hx, hp⟩ := hq p (Or.inl rfl)
  rw [tcbEpAppend_eq he hx (xbl_prioAt σ) (fun y hy => hq y (Or.inr hy)) isRecv, hp]
  rfl

/-- A TCB write that keeps the priority keeps every thread's `xbl_prioAt`. -/
theorem xbl_prio_after {σ σ' : State DetExt} {p y : ObjRef} {x x' : Tcb} (hx : σ.kheap p = some (.tcb x))
    (hp : x'.tcbPriority = x.tcbPriority) (hk : σ'.kheap y = Function.update σ.kheap p (some (.tcb x')) y)
    (hy : ∃ z, σ.kheap y = some (.tcb z)) : ∃ z, σ'.kheap y = some (.tcb z) ∧ z.tcbPriority = xbl_prioAt σ y := by
  by_cases h : y = p
  · subst h
    refine ⟨x', by rw [hk, Function.update_self], ?_⟩
    simp only [xbl_prioAt, hx, hp]
  · obtain ⟨z, hz⟩ := hy
    refine ⟨z, by rw [hk, Function.update_of_ne h, hz], ?_⟩
    simp only [xbl_prioAt, hz]

theorem xbl_epEnter_obs {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {p e : ObjRef} {q q' : Endpoint} (hP : xbl_EpPeer aag p e) (hq : s.kheap e = some (.endpoint q))
    (hq' : t.kheap e = some (.endpoint q')) (hm : ∀ y ∈ q.epQueue, xbl_EpPeer aag y e) (isRecv : Bool)
    (h : aag.canRead e ∨ aag.canAffect l e) : xbl_epEnter s p q isRecv = xbl_epEnter t p q' isRecv := by
  have eq : q = q' := by
    have := xix_kheap_eq hI hA h
    rw [hq, hq'] at this
    simpa using this
  subst eq
  have pr : ∀ y, xbl_EpPeer aag y e → xbl_prioAt s y = xbl_prioAt t y := fun y hy => by
    simp only [xbl_prioAt, xix_kheap_eq hI hA (hy.obs h)]
  unfold xbl_epEnter specIns
  rw [pr p hP]
  congr 2
  · exact takeWhile_congr' fun y hy => by rw [pr y (hm y hy)]
  · congr 1
    exact dropWhile_congr' fun y hy => by rw [pr y (hm y hy)]

/-- The endpoint write that ends every waiting branch, after writes that left the endpoint `e` alone. -/
theorem xbl_epEnter_equiv {aag : PASX L} {l : L} {s t s' t' : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hI' : ReadsEquivX aag s' t') (hA' : AffectsEquivX aag l s' t') {p e : ObjRef} {q q' : Endpoint} (hP : xbl_EpPeer aag p e)
    (hq : s.kheap e = some (.endpoint q)) (hq' : t.kheap e = some (.endpoint q'))
    (hm : ∀ y ∈ q.epQueue, xbl_EpPeer aag y e) (isRecv : Bool) :
    ReadsEquivX aag (updK s' e (.endpoint (xbl_epEnter s p q isRecv))) (updK t' e (.endpoint (xbl_epEnter t p q' isRecv))) ∧
      AffectsEquivX aag l (updK s' e (.endpoint (xbl_epEnter s p q isRecv))) (updK t' e (.endpoint (xbl_epEnter t p q' isRecv))) :=
  xbl_write2 hI' hA' e (a := .endpoint (xbl_epEnter s p q isRecv)) (b := .endpoint (xbl_epEnter t p q' isRecv))
    trivial trivial fun h => by
    rw [xbl_epEnter_obs hI hA hP hq hq' hm isRecv h]

/-! ### Send / Call with no receiver -/

/-- The endpoint object at `e` (`idleEP` where there is none). -/
def xbl_epAt (σ : State DetExt) (e : ObjRef) : Endpoint :=
  match σ.kheap e with
  | some (.endpoint q) => q
  | _ => .idleEP

def xbl_tcbAt (σ : State DetExt) (p : ObjRef) : Tcb :=
  match σ.kheap p with
  | some (.tcb x) => x
  | _ => defaultTcb 0

/-- Block `p` in state `ts`, then enter `e`'s queue. -/
def xbl_waitStep (σ : State DetExt) (p e : ObjRef) (ts : ThreadState) (isRecv : Bool) : State DetExt :=
  updK (xbl_blockStep σ p (xbl_tcbAt σ p) ts) e (.endpoint (xbl_epEnter σ p (xbl_epAt σ e) isRecv))

theorem xbl_EpWaitPre.ne {aag : PASX L} {p e : ObjRef} {σ : State DetExt} (h : xbl_EpWaitPre aag p e σ) : e ≠ p := fun c => by
  obtain ⟨x, hx⟩ := h.thread
  obtain ⟨q, hq, -⟩ := h.ep
  rw [c, hx] at hq
  simp at hq

theorem xbl_wait_out {aag : PASX L} {p e : ObjRef} {σ : State DetExt} {ts : ThreadState} (h : xbl_EpWaitPre aag p e σ)
    (hr : runnable ts = false) (isRecv : Bool) :
    (setThreadState (Z := DetExt) p ts >>= fun _ => tcbEpAppend p e isRecv) σ = ({((), xbl_waitStep σ p e ts isRecv)}, False) := by
  obtain ⟨x, hx⟩ := h.thread
  obtain ⟨q, hq, hm⟩ := h.ep
  have et : xbl_tcbAt σ p = x := by simp only [xbl_tcbAt, hx]
  have ee : xbl_epAt σ e = q := by simp only [xbl_epAt, hq]
  rw [nd_bind_one (xbl_setThreadState_block_eq hx hr)]
  unfold xbl_waitStep
  rw [et, ee]
  refine xbl_tcbEpAppend_prio_eq isRecv ?_ fun y hy => ?_
  · rw [xbl_blockStep_kheap, Function.update_of_ne h.ne, hq]
  · refine xbl_prio_after (x' := { x with tcbState := ts }) hx rfl (by rw [xbl_blockStep_kheap]) ?_
    rcases hy with rfl | hy
    · exact ⟨x, hx⟩
    · exact (hm y hy).1

theorem xbl_wait_equiv {aag : PASX L} {l : L} {p e : ObjRef} {s t : State DetExt} {ts : ThreadState} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hs : xbl_EpWaitPre aag p e s) (ht : xbl_EpWaitPre aag p e t) (isRecv : Bool) :
    ReadsEquivX aag (xbl_waitStep s p e ts isRecv) (xbl_waitStep t p e ts isRecv) ∧
      AffectsEquivX aag l (xbl_waitStep s p e ts isRecv) (xbl_waitStep t p e ts isRecv) := by
  obtain ⟨x, hx⟩ := hs.thread
  obtain ⟨y, hy⟩ := ht.thread
  obtain ⟨q, hq, hm⟩ := hs.ep
  obtain ⟨q', hq', -⟩ := ht.ep
  have ex : xbl_tcbAt s p = x := by simp only [xbl_tcbAt, hx]
  have ey : xbl_tcbAt t p = y := by simp only [xbl_tcbAt, hy]
  have es : xbl_epAt s e = q := by simp only [xbl_epAt, hq]
  have et : xbl_epAt t e = q' := by simp only [xbl_epAt, hq']
  have b := xbl_blockStep_equiv hI hA ts hx hy
  unfold xbl_waitStep
  rw [ex, ey, es, et]
  exact xbl_epEnter_equiv hI hA b.1 b.2 hs.peer hq hq' (fun z hz => (hm z hz).2) isRecv

/-- **A blocking Send / Call with no receiver respects reads.** -/
theorem xbl_rr_sendIpcBlocked (aag : PASX L) (l : L) (p e : ObjRef) (badge : Badge) (cg cgr call : Bool) :
    ReadsRespectsX aag l (xbl_EpWaitPre aag p e) (sendIpcBlocked p e badge cg cgr call) :=
  xix_rr_of_step
    (fun σ => xbl_waitStep σ p e (.blockedOnSend e
      { senderBadge := badge, senderCanGrant := cg, senderCanGrantReply := cgr, senderIsCall := call }) false)
    (fun σ h => congrArg Prod.fst (xbl_wait_out h rfl false))
    (fun _ _ hI hA hs ht => xbl_wait_equiv hI hA hs ht false)

/-! ### Receive with no sender -/

theorem xbl_receiveIpcBlocked_none_eq (p e : ObjRef) (σ : State DetExt) : receiveIpcBlocked (Z := DetExt) true p e none σ =
    (setThreadState p (.blockedOnReceive e none { receiverCanGrant := false }) >>= fun _ => tcbEpAppend p e true) σ := by
  unfold receiveIpcBlocked
  rw [if_pos rfl]
  refine congrArg (fun k => (setThreadState (Z := DetExt) p (.blockedOnReceive e none { receiverCanGrant := false }) >>= k) σ) ?_
  funext _ s
  exact nd_pure_bind' () _ s

/-- **A blocking Receive without a Reply object, with no sender, respects reads.** -/
theorem xbl_rr_receiveIpcBlocked (aag : PASX L) (l : L) (p e : ObjRef) :
    ReadsRespectsX aag l (xbl_EpWaitPre aag p e) (receiveIpcBlocked true p e none) := by
  refine xix_rr_of_step
    (fun σ => xbl_waitStep σ p e (.blockedOnReceive e none { receiverCanGrant := false }) true)
    (fun σ h => ?_) (fun _ _ hI hA hs ht => xbl_wait_equiv hI hA hs ht true)
  rw [xbl_receiveIpcBlocked_none_eq]
  exact congrArg Prod.fst (xbl_wait_out (ts := .blockedOnReceive e none { receiverCanGrant := false }) h rfl true)

/-- `xbl_EpWaitPre` with a Reply object at `r`. -/
structure xbl_EpWaitReplyPre (aag : PASX L) (p e r : ObjRef) (σ : State DetExt) : Prop extends xbl_EpWaitPre aag p e σ where
  reply : ∃ y, σ.kheap r = some (.reply y)

def xbl_replyAt (σ : State DetExt) (r : ObjRef) : Reply :=
  match σ.kheap r with
  | some (.reply y) => y
  | _ => defaultReply

/-- Block, link the Reply object to `p`, enter the queue. -/
def xbl_waitReplyStep (σ : State DetExt) (p e r : ObjRef) : State DetExt :=
  updK (updK (xbl_blockStep σ p (xbl_tcbAt σ p) (.blockedOnReceive e (some r) { receiverCanGrant := false })) r
    (.reply { xbl_replyAt σ r with replyTcb := some p })) e (.endpoint (xbl_epEnter σ p (xbl_epAt σ e) true))

theorem xbl_waitReply_out {aag : PASX L} {p e r : ObjRef} {σ : State DetExt} (h : xbl_EpWaitReplyPre aag p e r σ) :
    receiveIpcBlocked (Z := DetExt) true p e (some r) σ = ({((), xbl_waitReplyStep σ p e r)}, False) := by
  obtain ⟨x, hx⟩ := h.thread
  obtain ⟨q, hq, hm⟩ := h.ep
  obtain ⟨y, hy⟩ := h.reply
  have et : xbl_tcbAt σ p = x := by simp only [xbl_tcbAt, hx]
  have ee : xbl_epAt σ e = q := by simp only [xbl_epAt, hq]
  have er : xbl_replyAt σ r = y := by simp only [xbl_replyAt, hy]
  have rp : r ≠ p := fun c => by rw [c, hx] at hy; simp at hy
  have re : e ≠ r := fun c => by rw [c, hy] at hq; simp at hq
  unfold receiveIpcBlocked xbl_waitReplyStep
  rw [if_pos rfl, et, ee, er,
    nd_bind_one (xbl_setThreadState_block_eq (ts := .blockedOnReceive e (some r) { receiverCanGrant := false }) hx rfl)]
  generalize hσ1 : xbl_blockStep σ p x (.blockedOnReceive e (some r) { receiverCanGrant := false }) = σ1
  have k1 : σ1.kheap = Function.update σ.kheap p
      (some (.tcb { x with tcbState := .blockedOnReceive e (some r) { receiverCanGrant := false } })) := by
    rw [← hσ1, xbl_blockStep_kheap]
  have hy1 : σ1.kheap r = some (.reply y) := by rw [k1, Function.update_of_ne rp, hy]
  have hset : setReplyObjRef (Z := DetExt) replyTcbUpdate r (some p) σ1 =
      ({((), updK σ1 r (.reply { y with replyTcb := some p }))}, False) := by
    show updateSkObjRef KernelObject.reply replyTcbUpdate r (some p) σ1 = _
    unfold updateSkObjRef
    rw [nd_bind_one (show getSimpleKo (Z := DetExt) KernelObject.reply r σ1 = ({(y, σ1)}, False) from getReply_eq hy1)]
    exact setReply_eq _ hy1
  show (NonDet.maybeM _ (some r) >>= _) σ1 = _
  rw [nd_bind_one (show NonDet.maybeM (fun r' => setReplyObjRef (Z := DetExt) replyTcbUpdate r' (some p)) (some r) σ1 =
    ({((), updK σ1 r (.reply { y with replyTcb := some p }))}, False) from hset)]
  refine xbl_tcbEpAppend_prio_eq true ?_ fun z hz => ?_
  · show Function.update σ1.kheap r _ e = _
    rw [Function.update_of_ne re, k1, Function.update_of_ne h.ne, hq]
  · have hz' : ∃ w, σ.kheap z = some (.tcb w) := by
      rcases hz with rfl | hz
      · exact ⟨x, hx⟩
      · exact (hm z hz).1
    have zr : z ≠ r := fun c => by
      obtain ⟨w, hw⟩ := hz'
      rw [c, hy] at hw; simp at hw
    refine xbl_prio_after (x' := { x with tcbState := .blockedOnReceive e (some r) { receiverCanGrant := false } }) hx rfl ?_ hz'
    show Function.update σ1.kheap r _ z = _
    rw [Function.update_of_ne zr, k1]

/-- **A blocking Receive with a Reply object, with no sender, respects reads.** -/
theorem xbl_rr_receiveIpcBlocked_reply (aag : PASX L) (l : L) (p e r : ObjRef) :
    ReadsRespectsX aag l (xbl_EpWaitReplyPre aag p e r) (receiveIpcBlocked true p e (some r)) := by
  refine xix_rr_of_step (fun σ => xbl_waitReplyStep σ p e r)
    (fun σ h => congrArg Prod.fst (xbl_waitReply_out h)) (fun s t hI hA hs ht => ?_)
  obtain ⟨x, hx⟩ := hs.thread
  obtain ⟨x', hx'⟩ := ht.thread
  obtain ⟨q, hq, hm⟩ := hs.ep
  obtain ⟨q', hq', -⟩ := ht.ep
  obtain ⟨y, hy⟩ := hs.reply
  obtain ⟨y', hy'⟩ := ht.reply
  have e1 : xbl_tcbAt s p = x := by simp only [xbl_tcbAt, hx]
  have e2 : xbl_tcbAt t p = x' := by simp only [xbl_tcbAt, hx']
  have e3 : xbl_epAt s e = q := by simp only [xbl_epAt, hq]
  have e4 : xbl_epAt t e = q' := by simp only [xbl_epAt, hq']
  have e5 : xbl_replyAt s r = y := by simp only [xbl_replyAt, hy]
  have e6 : xbl_replyAt t r = y' := by simp only [xbl_replyAt, hy']
  have b := xbl_blockStep_equiv hI hA (.blockedOnReceive e (some r) { receiverCanGrant := false }) hx hx'
  have w := xbl_write2 b.1 b.2 r (a := .reply { y with replyTcb := some p })
    (b := .reply { y' with replyTcb := some p }) trivial trivial fun h => by
      have c := xix_kheap_eq hI hA h
      rw [hy, hy'] at c
      simp only [Option.some.injEq, KernelObject.reply.injEq] at c
      rw [c]
  unfold xbl_waitReplyStep
  rw [e1, e2, e3, e4, e5, e6]
  exact xbl_epEnter_equiv hI hA w.1 w.2 hs.peer hq hq' (fun z hz => (hm z hz).2) true

/-- **A non-blocking Receive with no sender respects reads** (badge `0` to the caller). -/
theorem xbl_rr_receiveIpcBlocked_nb (aag : PASX L) (l : L) (p e : ObjRef) (r : Option ObjRef) :
    ReadsRespectsX aag l (fun σ : State DetExt => ∃ x, σ.kheap p = some (.tcb x)) (receiveIpcBlocked false p e r) := by
  refine xix_rr_of_step
    (fun σ => updK σ p (.tcb (setReg (xbl_tcbAt σ p) badge_register 0))) (fun σ ⟨x, hx⟩ => ?_) (fun s t hI hA ⟨x, hx⟩ ⟨y, hy⟩ => ?_)
  · have et : xbl_tcbAt σ p = x := by simp only [xbl_tcbAt, hx]
    have h : receiveIpcBlocked (Z := DetExt) false p e r σ = ({((), updK σ p (.tcb (setReg x badge_register 0)))}, False) := by
      unfold receiveIpcBlocked doNbrecvFailedTransfer
      rw [if_neg (by decide), nd_bind_one (asUser_setRegister_eq badge_register 0 hx)]
      rfl
    rw [et]
    exact congrArg Prod.fst h
  · have e1 : xbl_tcbAt s p = x := by simp only [xbl_tcbAt, hx]
    have e2 : xbl_tcbAt t p = y := by simp only [xbl_tcbAt, hy]
    rw [e1, e2]
    refine xbl_write2 hI hA p (a := .tcb (setReg x badge_register 0)) (b := .tcb (setReg y badge_register 0))
      trivial trivial fun h => ?_
    have c := xix_kheap_eq hI hA h
    rw [hx, hy] at c
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at c
    rw [c]

end

end Fl4Proofs.P4
