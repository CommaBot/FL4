/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-2): **spec facts and write sets of the donating call to a waiting receiver**
(`send_ipc_recv_pushDonate_fpA`).

* **`RfKA`**: the clock kept, the release queue only shrinking, every SC's refills and refill maximum kept; across
  `do_ipc_transfer` (no fault, no extra caps), `reply_unlink_tcb` and `reply_push`.
* **`relIfBoundSc_donPushA`**: the receiver's `RelIfBoundSc` after the donating push (the donating body's
  `hReleased`): the SC it receives is the sender's, released at the send (`RelIfBound` of the runnable sender) with
  the same refills and clock.
* **`sendIpc_push_senderA`**: after a call with a reply push the sender is `BlockedOnReply`.
* **`donFpA_splitA`**: the donating write set `DonFpA` is `IpcFpA` or a reply object's word.

No named premise. New module.
-/
import Fl4ProofsA64.P3.IpcScSendPushA
import Fl4ProofsA64.P3.Stage3IpcFl4KeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-! ## The refills are kept -/

/-- The clock kept, the release queue only shrinking, every SC's refills and refill maximum kept. -/
def RfKA (σ σ' : State Unit) : Prop :=
  σ'.curTime = σ.curTime ∧ (∀ y ∈ σ'.releaseQueue, y ∈ σ.releaseQueue) ∧
    ∀ p y' k, σ'.kheap p = some (.schedContext y' k) →
      ∃ y, σ.kheap p = some (.schedContext y k) ∧ y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax

instance rfPreOA : PreO RfKA :=
  ⟨fun _ => ⟨rfl, fun _ h => h, fun _ y _ h => ⟨y, h, rfl, rfl⟩⟩, fun h1 h2 =>
    ⟨h2.1.trans h1.1, fun y h => h1.2.1 y (h2.2.1 y h), fun p y'' k h => by
      obtain ⟨y', e', a, b⟩ := h2.2.2 p y'' k h
      obtain ⟨y, e, a', b'⟩ := h1.2.2 p y' k e'
      exact ⟨y, e, a.trans a', b.trans b'⟩⟩⟩

/-- A step that keeps the heap and the clock and only shrinks the release queue. -/
theorem RfKA.ofKh {σ σ' : State Unit} (hk : σ'.kheap = σ.kheap) (ht : σ'.curTime = σ.curTime)
    (hr : ∀ y ∈ σ'.releaseQueue, y ∈ σ.releaseQueue) : RfKA σ σ' :=
  ⟨ht, hr, fun _ y _ h => ⟨y, by rw [← hk]; exact h, rfl, rfl⟩⟩

/-- One object replaced by one that is no SC, or an SC with the same refills. -/
theorem RfKA.upd {σ : State Unit} {p : ObjRef} {o' : KernelObject}
    (h : ∀ y' k, o' = .schedContext y' k →
      ∃ y, σ.kheap p = some (.schedContext y k) ∧ y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax) :
    RfKA σ { σ with kheap := Function.update σ.kheap p (some o') } := by
  refine ⟨rfl, fun _ h => h, fun q y' k hq => ?_⟩
  change Function.update σ.kheap p (some o') q = _ at hq
  by_cases e : q = p
  · subst e
    rw [Function.update_self] at hq
    exact h y' k (Option.some.inj hq)
  · rw [Function.update_of_ne e] at hq
    exact ⟨y', hq, rfl, rfl⟩

theorem eqPres_rfA {α : Type} {m : SMonad Unit α} (h : PresR (@Eq (State Unit)) m) : PresR RfKA m :=
  fun s x hx => by rw [← h s x hx]; exact PreO.refl s

theorem asUser_rfA {α : Type} (t : ObjRef) (f : UserMonad α) : PresR RfKA (asUser (Z := Unit) t f) := by
  intro σ r hr
  obtain ⟨x, uc, hk, e⟩ := asUser_memA t f hr
  rw [e]
  exact RfKA.upd fun _ _ h => by cases h

theorem doMachineOp_rfA {α : Type} (mop : NonDet MachineState α) : PresR RfKA (doMachineOp (Z := Unit) mop) := by
  intro σ r hr
  obtain ⟨y1, hy1, hr⟩ := hr
  have e1 : y1 = (σ.machineState, σ) := hy1
  subst e1
  obtain ⟨⟨⟨a, ms'⟩, s2⟩, hy2, hr⟩ := hr
  have e2 : s2 = σ := hy2.2
  subst e2
  obtain ⟨y3, hy3, hr⟩ := hr
  have e3 : y3 = ((), { s2 with machineState := ms' }) := hy3
  subst e3
  have e4 : r = (a, { s2 with machineState := ms' }) := hr
  rw [e4]
  exact RfKA.ofKh rfl rfl fun _ h => h

theorem threadSet_rfA (f : Tcb → Tcb) (t : ObjRef) : PresR RfKA (threadSet (Z := Unit) f t) := by
  intro σ r hr
  obtain ⟨x, hk, e⟩ := threadSet_memA _ t hr
  rw [e]
  exact RfKA.upd fun _ _ h => by cases h

theorem setThreadState_rfA (t : ObjRef) (ts : ThreadState) : PresR RfKA (setThreadState (Z := Unit) t ts) := by
  unfold Fl4SpecA64.setThreadState
  refine PresR.bind (threadSet_rfA _ t) (fun _ => fun σ r hr => ?_)
  rw [setThreadStateAct_eq] at hr
  have : r = ((), stsAct σ t) := hr
  rw [this]
  unfold stsAct
  split_ifs
  · exact RfKA.ofKh rfl rfl fun _ h => h
  · exact PreO.refl σ

theorem setReplyObjRef_rfA (f : (Option ObjRef → Option ObjRef) → Reply → Reply) (p : ObjRef) (v : Option ObjRef) :
    PresR RfKA (setReplyObjRef (Z := Unit) f p v) := by
  intro σ r hr
  unfold setReplyObjRef updateSkObjRef at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have ex : σ = x.2 := getSimpleKo_eqPres _ p σ x hx
  rw [← ex] at hr
  obtain ⟨-, -, hr2⟩ := setSimpleKo_memA _ _ _ hr
  rw [hr2]
  exact RfKA.upd fun _ _ h => by cases h

theorem updateSc_rfA (p : ObjRef) (f : SchedContext → SchedContext)
    (hf : ∀ x, (f x).scRefills = x.scRefills ∧ (f x).scRefillMax = x.scRefillMax) :
    PresR RfKA (updateSchedContext (Z := Unit) p f) := by
  intro σ r hr
  obtain ⟨y, n, hk, e⟩ := updateSchedContext_memA p f hr
  rw [e]
  refine RfKA.upd fun y' k h => ?_
  cases h
  exact ⟨y, hk, (hf y).1, (hf y).2⟩

theorem tcbSchedDeq_khA (t : ObjRef) : ∀ σ : State Unit, ∀ r ∈ (tcbSchedAction (Z := Unit) tcbSchedDequeue t σ).1,
    r.2.kheap = σ.kheap := by
  intro σ r hr
  unfold tcbSchedAction at hr
  obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have hq : PresR (@Eq (State Unit)) (getTcbQueue (Z := Unit) d pr) := by unfold getTcbQueue; eqpres
  obtain ⟨q, -, hr⟩ := eqPres_mem hq hr
  obtain ⟨q', hq'', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (tcbSchedDequeue t q, σ) := hq''
  subst eq'
  have er : r = ((), { σ with readyQueues := fun d' p =>
      if d' = d ∧ p = pr then tcbSchedDequeue t q else σ.readyQueues d' p }) := hr
  rw [er]

theorem tcbSchedDeq_rfA (t : ObjRef) : PresR RfKA (tcbSchedAction (Z := Unit) tcbSchedDequeue t) := fun σ r hr => by
  have K := tcbSchedDeq_sikA (i := σ.idleThread) (M := fun _ => False) (N := fun _ => False) (don := false) t σ r hr
  exact RfKA.ofKh (tcbSchedDeq_khA t σ r hr) (by rw [K.frame]) K.rls

theorem tcbReleaseRemove_khA (t : ObjRef) : ∀ σ : State Unit, ∀ r ∈ (tcbReleaseRemove (Z := Unit) t σ).1,
    r.2.kheap = σ.kheap := by
  intro σ r hr
  unfold tcbReleaseRemove at hr
  obtain ⟨qs, hqs, hr⟩ := mem_bindA.1 hr
  have e : qs = (σ.releaseQueue, σ) := hqs
  subst e
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  have hu' : u.2.kheap = σ.kheap := by
    unfold NonDet.when at hu
    split_ifs at hu
    · have : u = ((), { σ with reprogramTimer := true }) := hu
      rw [this]
    · have : u = ((), σ) := hu
      rw [this]
  obtain ⟨q', hq', hr⟩ := mem_bindA.1 hr
  have eq : q' = (tcbSchedDequeue t σ.releaseQueue, u.2) := hq'
  subst eq
  have er : r = ((), { u.2 with releaseQueue := tcbSchedDequeue t σ.releaseQueue }) := hr
  rw [er]
  exact hu'

theorem tcbReleaseRemove_rfA (t : ObjRef) : PresR RfKA (tcbReleaseRemove (Z := Unit) t) := fun σ r hr => by
  have K := tcbReleaseRemove_sikA (i := σ.idleThread) (M := fun _ => False) (N := fun _ => False) (don := false)
    t σ r hr
  exact RfKA.ofKh (tcbReleaseRemove_khA t σ r hr) (by rw [K.frame]) K.rls

theorem rescheduleRequired_rfA : PresR RfKA (rescheduleRequired (Z := Unit)) := fun σ r hr => by
  have K := rescheduleRequired_sikA (i := σ.idleThread) (M := fun _ => False) (N := fun _ => False) (don := false)
    σ r hr
  obtain ⟨q, -⟩ := rescheduleRequired_memA hr
  exact RfKA.ofKh (by rw [q.1]) (by rw [K.frame]) K.rls

/-- `sched_context_donate` along any frame of its steps. -/
theorem schedContextDonate_genA {R : State Unit → State Unit → Prop} [PreO R]
    (hE : ∀ {α : Type} {m : SMonad Unit α}, PresR (@Eq (State Unit)) m → PresR R m)
    (h1 : ∀ t, PresR R (tcbSchedAction (Z := Unit) tcbSchedDequeue t)) (h2 : ∀ t, PresR R (tcbReleaseRemove (Z := Unit) t))
    (h3 : ∀ t v, PresR R (setTcbObjRef (Z := Unit) tcbSchedContextUpdate t v))
    (h4 : PresR R (rescheduleRequired (Z := Unit)))
    (h5 : ∀ p v, PresR R (setScObjRef (Z := Unit) scTcbUpdate p v)) (sc d : ObjRef) :
    PresR R (schedContextDonate (Z := Unit) sc d) := by
  unfold schedContextDonate
  refine PresR.bind (hE (by unfold getScObjRef; eqpres)) (fun f => ?_)
  have tail : PresR R (do
      setScObjRef scTcbUpdate sc (some d)
      setTcbObjRef (Z := Unit) tcbSchedContextUpdate d (some sc)) := PresR.bind (h5 _ _) fun _ => h3 _ _
  refine PresR.bind (PresR.when ?_) (fun _ => tail)
  refine PresR.bind (hE (by eqpres)) (fun t => ?_)
  refine PresR.bind (h1 _) fun _ => PresR.bind (h2 _) fun _ => PresR.bind (h3 _ _) fun _ => ?_
  unfold testReschedule
  refine PresR.bind (PresR.gets _) (fun _ => PresR.bind (PresR.gets _) (fun _ => ?_))
  exact PresR.bind (PresR.pure _) (fun _ => PresR.when h4)

theorem schedContextDonate_rfA (sc d : ObjRef) : PresR RfKA (schedContextDonate (Z := Unit) sc d) :=
  schedContextDonate_genA eqPres_rfA tcbSchedDeq_rfA tcbReleaseRemove_rfA (fun t _ => threadSet_rfA _ t)
    rescheduleRequired_rfA (fun p _ => updateSc_rfA p _ fun _ => ⟨rfl, rfl⟩) sc d

/-! ## The TCB states are kept -/

/-- Every TCB's state is kept (backwards). -/
def StKA (σ σ' : State Unit) : Prop :=
  ∀ q y, σ'.kheap q = some (.tcb y) → ∃ x, σ.kheap q = some (.tcb x) ∧ y.tcbState = x.tcbState

instance stkPreOA : PreO StKA :=
  ⟨fun _ _ y h => ⟨y, h, rfl⟩, fun h1 h2 q z h => by
    obtain ⟨y, hy, e⟩ := h2 q z h
    obtain ⟨x, hx, e'⟩ := h1 q y hy
    exact ⟨x, hx, e.trans e'⟩⟩

theorem StKA.ofKh {σ σ' : State Unit} (hk : σ'.kheap = σ.kheap) : StKA σ σ' :=
  fun _ y h => ⟨y, by rw [← hk]; exact h, rfl⟩

theorem StKA.upd {σ : State Unit} {p : ObjRef} {o' : KernelObject}
    (h : ∀ y, o' = .tcb y → ∃ x, σ.kheap p = some (.tcb x) ∧ y.tcbState = x.tcbState) :
    StKA σ { σ with kheap := Function.update σ.kheap p (some o') } := by
  intro q y hq
  change Function.update σ.kheap p (some o') q = _ at hq
  by_cases e : q = p
  · subst e
    rw [Function.update_self] at hq
    exact h y (Option.some.inj hq)
  · rw [Function.update_of_ne e] at hq
    exact ⟨y, hq, rfl⟩

theorem eqPres_stkA {α : Type} {m : SMonad Unit α} (h : PresR (@Eq (State Unit)) m) : PresR StKA m :=
  fun s x hx => by rw [← h s x hx]; exact PreO.refl s

theorem updateSc_stkA (p : ObjRef) (f : SchedContext → SchedContext) :
    PresR StKA (updateSchedContext (Z := Unit) p f) := by
  intro σ r hr
  obtain ⟨y, n, hk, e⟩ := updateSchedContext_memA p f hr
  rw [e]
  exact StKA.upd fun _ h => by cases h

theorem schedContextDonate_stkA (sc d : ObjRef) : PresR StKA (schedContextDonate (Z := Unit) sc d) := by
  refine schedContextDonate_genA eqPres_stkA (fun t s x hx => ?_) (fun t s x hx => ?_) (fun t v s x hx => ?_)
    (fun s x hx => ?_) (fun p _ => updateSc_stkA p _) sc d
  · exact StKA.ofKh (tcbSchedDeq_khA t s x hx)
  · exact StKA.ofKh (tcbReleaseRemove_khA t s x hx)
  · obtain ⟨y, hk, e⟩ := threadSet_memA _ t hx
    rw [e]
    exact StKA.upd fun z h => by cases h; exact ⟨y, hk, rfl⟩
  · obtain ⟨q, -⟩ := rescheduleRequired_memA hx
    exact StKA.ofKh (by rw [q.1])

theorem bindScReply_stkA (sc r : ObjRef) : PresR StKA (bindScReply (Z := Unit) sc r) := by
  have ro : ∀ (f : (Option ObjRef → Option ObjRef) → Reply → Reply) p v,
      PresR StKA (setReplyObjRef (Z := Unit) f p v) := fun f p v σ x hx => by
    unfold setReplyObjRef updateSkObjRef at hx
    obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
    have ey : σ = y.2 := getSimpleKo_eqPres _ p σ y hy
    rw [← ey] at hx
    obtain ⟨-, -, e⟩ := setSimpleKo_memA _ _ _ hx
    rw [e]
    exact StKA.upd fun _ h => by cases h
  unfold bindScReply
  refine PresR.bind (eqPres_stkA ?_) (fun l => ?_)
  · show PresR (@Eq (State Unit)) (NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) sc))
    unfold NonDet.liftM
    exact PresR.bind (getSchedContext_eqPres sc) (fun _ => PresR.pure _)
  have rest : PresR StKA (do
      setScObjRef scRepliesUpdate sc (r :: l)
      setReplyObjRef (Z := Unit) replyScUpdate r (some sc)) :=
    PresR.bind (updateSc_stkA sc _) fun _ => ro _ _ _
  cases l with
  | nil => exact rest
  | cons a l => exact PresR.bind (ro _ _ _) (fun _ => rest)

theorem StIs.stk {t : ObjRef} {ts : ThreadState} {σ σ' : State Unit} (h : StIs t ts σ) (k : StKA σ σ') :
    StIs t ts σ' := fun y hy => by
  obtain ⟨x, hx, e⟩ := k t y hy
  rw [e]; exact h x hx

theorem bindScReply_rfA (sc r : ObjRef) : PresR RfKA (bindScReply (Z := Unit) sc r) := by
  unfold bindScReply
  refine PresR.bind (eqPres_rfA ?_) (fun l => ?_)
  · show PresR (@Eq (State Unit)) (NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) sc))
    unfold NonDet.liftM
    exact PresR.bind (getSchedContext_eqPres sc) (fun _ => PresR.pure _)
  have rest : PresR RfKA (do
      setScObjRef scRepliesUpdate sc (r :: l)
      setReplyObjRef (Z := Unit) replyScUpdate r (some sc)) :=
    PresR.bind (updateSc_rfA sc _ fun _ => ⟨rfl, rfl⟩) fun _ => setReplyObjRef_rfA _ _ _
  cases l with
  | nil => exact rest
  | cons a l => exact PresR.bind (setReplyObjRef_rfA _ _ _) (fun _ => rest)

theorem replyPush_rfA (t d r : ObjRef) (cd : Bool) : PresR RfKA (replyPush (Z := Unit) t d r cd) := by
  unfold replyPush
  refine PresR.bind (eqPres_rfA (by unfold getTcbObjRef; exact threadGet_eqPres _ _)) (fun a => ?_)
  refine PresR.bind (eqPres_rfA (by unfold getTcbObjRef; exact threadGet_eqPres _ _)) (fun b => ?_)
  refine PresR.bind (setReplyObjRef_rfA _ _ _) (fun _ => ?_)
  refine PresR.bind (setThreadState_rfA _ _) (fun _ => ?_)
  exact PresR.when (PresR.bind (bindScReply_rfA _ _) fun _ => schedContextDonate_rfA _ _)

theorem replyUnlinkTcb_rfA (t r : ObjRef) : PresR RfKA (replyUnlinkTcb (Z := Unit) t r) := by
  unfold replyUnlinkTcb
  refine PresR.bind (eqPres_rfA (getReply_eqPres r)) (fun _ => PresR.bind (PresR.assert _) (fun _ => ?_))
  refine PresR.bind (eqPres_rfA ?_) (fun _ => PresR.bind (PresR.assert _) (fun _ => ?_))
  · unfold getThreadState; exact threadGet_eqPres _ _
  exact PresR.bind (setReplyObjRef_rfA _ _ _) (fun _ => setThreadState_rfA t _)

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `do_ipc_transfer` (no fault, no extra caps) keeps the refills. -/
theorem doIpcTransfer_rfA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {snd rcv : U64}
    (htr : th rcv = some .tcb) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) (hf : xs.tcbFault = none)
    (hal : ∀ rb, ipcBufOfA true xr = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) :
    ∀ x ∈ (doIpcTransfer (Z := Unit) (specPtr snd) ep badge grant (specPtr rcv) σ).1, RfKA σ x.2 := by
  let B := BufBytesA (ipcBufOfA true xr)
  let R : State Unit → State Unit → Prop := fun a b => UFrA B a b ∧ RfKA a b
  haveI : PreO R := ⟨fun s => ⟨PreO.refl s, PreO.refl s⟩,
    fun h1 h2 => ⟨PreO.trans h1.1 h2.1, PreO.trans h1.2 h2.2⟩⟩
  have key := doIpcTransfer_genA (R := R) (B := B) (fun _ _ h => h.1)
    (fun t f s y hy => ⟨UFrA.of_fr (asUser_presA t f s y hy), asUser_rfA t f s y hy⟩)
    (fun a s y hy => ⟨UFrA.of_fr (doMachineOp_presA _ (loadWord_keepA a) s y hy), doMachineOp_rfA _ s y hy⟩)
    (rbo := ipcBufOfA true xr) (fun rb e k hk v s y hy => by
      refine ⟨by show UFrA (BufBytesA (ipcBufOfA true xr)) _ _; rw [e]; exact storeWordOffs_ufrA rb hk v s y hy, ?_⟩
      unfold storeWordOffs at hy
      exact (PresR.bind (R := RfKA) PresR.get fun _ => PresR.bind (PresR.assert _) fun _ =>
        doMachineOp_rfA _) s y hy)
    hPl sf hR hV htr hks hkr rfl hf hal ep badge grant hcaps
  exact fun x hx => (key σ rfl x hx).2

/-- **The receiver's `RelIfBoundSc` after the donating push** (module docstring). -/
theorem relIfBoundSc_donPushA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} {e : ObjRef} {z : Endpoint}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint z)) (z' : Endpoint)
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hf : xt.tcbFault = none) (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (htd : specPtr t ≠ specPtr d) (hd0 : xd.tcbSchedContext = none) {sc : ObjRef}
    (hsc : xt.tcbSchedContext = some sc) (hD : DonA σ (specPtr t) xt)
    (hti : specPtr t ≠ σ.idleThread) (hdi : specPtr d ≠ σ.idleThread)
    (hrl : specPtr t ∉ σ.releaseQueue) (hRB : RelIfBound σ (specPtr t))
    (badge : Badge) (g : Bool)
    (hcaps : g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) (r : ObjRef) :
    ∀ σ2 σ3 σ4,
      doIpcTransfer (Z := Unit) (specPtr t) (some e) badge g (specPtr d)
        (updK σ e (.endpoint z')) = ({((), σ2)}, False) →
      replyUnlinkTcb (Z := Unit) (specPtr d) r σ2 = ({((), σ3)}, False) →
      replyPush (Z := Unit) (specPtr t) (specPtr d) r true σ3 = ({((), σ4)}, False) →
      RelIfBoundSc σ4 (specPtr d) := by
  intro σ2 σ3 σ4 hT hU hP
  set σ0 := updK σ e (.endpoint z') with hσ0
  have hte : specPtr t ≠ e := fun h => by rw [← h, hkt] at hk; cases hk
  have hde : specPtr d ≠ e := fun h => by rw [← h, hkd] at hk; cases hk
  have hkt0 : σ0.kheap (specPtr t) = some (.tcb xt) := by rw [hσ0, updK_kheap, Function.update_of_ne hte, hkt]
  have hkd0 : σ0.kheap (specPtr d) = some (.tcb xd) := by rw [hσ0, updK_kheap, Function.update_of_ne hde, hkd]
  have HS : SpecSchedA σ σ0 := by
    refine ⟨fun p => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    by_cases h : p = e
    · subst h
      exact Or.inr (Or.inr ⟨_, _, hk, by rw [hσ0, updK_kheap, Function.update_self],
        Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))⟩)
    · exact Or.inl (by rw [hσ0, updK_kheap, Function.update_of_ne h])
  have R0 : RfKA σ σ0 := RfKA.upd fun _ _ h => by cases h
  have m2 : ((), σ2) ∈ (doIpcTransfer (Z := Unit) (specPtr t) (some e) badge g (specPtr d) σ0).1 := by
    rw [hT]; exact Set.mem_singleton _
  have m3 : ((), σ3) ∈ (replyUnlinkTcb (Z := Unit) (specPtr d) r σ2).1 := by rw [hU]; exact Set.mem_singleton _
  have m4 : ((), σ4) ∈ (replyPush (Z := Unit) (specPtr t) (specPtr d) r true σ3).1 := by
    rw [hP]; exact Set.mem_singleton _
  have R2 : RfKA σ0 σ2 := doIpcTransfer_rfA hPl sf (hR.specSchedA HS) hV htr hkt0 hkd0 hf hal _ _ _ hcaps _ m2
  have R3 : RfKA σ2 σ3 := replyUnlinkTcb_rfA _ _ _ _ m3
  have R4 : RfKA σ3 σ4 := replyPush_rfA _ _ _ _ _ _ m4
  have RF : RfKA σ σ4 := PreO.trans R0 (PreO.trans R2 (PreO.trans R3 R4))
  -- the SC bindings before the push
  have K2 : SIKA σ.idleThread (fun p => p = specPtr d) (fun _ => False) false σ0 σ2 :=
    doIpcTransfer_sikA hPl sf (hR.specSchedA HS) hV htr hkt0 hkd0 hf hal _ _ _ hcaps σ0 rfl _ m2
  have K3 : SIKA σ.idleThread (fun p => p = specPtr d) (fun _ => False) false σ2 σ3 :=
    replyUnlinkTcb_sikA (i := σ.idleThread) (M := fun p => p = specPtr d) (N := fun _ => False) (don := false)
      (specPtr d) r rfl _ _ m3
  have K := K2.trans K3
  obtain ⟨xt3, hkt3, gt⟩ := K.tcbF hkt0
  obtain ⟨xd3, hkd3, gd⟩ := K.tcbF hkd0
  have et : xt3.tcbSchedContext = some sc := (gt.sc.resolve_right fun c => by cases c.1).trans hsc
  have ed : xd3.tcbSchedContext = none := (gd.sc.resolve_right fun c => by cases c.1).trans hd0
  -- the push binds the sender's SC to the receiver
  have bound : ∀ y, σ4.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext = some sc := by
    have H : HT (fun s => s = σ3) (replyPush (Z := Unit) (specPtr t) (specPtr d) r true)
        (fun _ s => ∀ y, s.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext = some sc) := by
      unfold replyPush
      refine HT.bind (Q := fun a s => s = σ3 ∧ a = some sc) (fun s h x hx => ?_) fun a => ?_
      · subst h
        unfold getTcbObjRef at hx
        rw [threadGet_valA _ hkt3 hx]
        exact ⟨rfl, et⟩
      refine HT.bind (Q := fun b s => a = some sc ∧ b = none) (fun s h x hx => ?_) fun b => ?_
      · obtain ⟨rfl, ha⟩ := h
        unfold getTcbObjRef at hx
        rw [threadGet_valA _ hkd3 hx]
        exact ⟨ha, ed⟩
      refine HT.bind (Q := fun _ _ => a = some sc ∧ b = none) (fun _ h _ _ => h) fun _ => ?_
      refine HT.bind (Q := fun _ _ => a = some sc ∧ b = none) (fun _ h _ _ => h) fun _ => ?_
      intro s ⟨ha, hb⟩ x hx
      subst ha hb
      unfold NonDet.when at hx
      rw [if_pos (by simp)] at hx
      obtain ⟨u, -, hx⟩ := mem_bindA.1 hx
      exact donate_bindsA sc (specPtr d) u.2 trivial x hx
    exact H σ3 rfl _ m4
  intro x scp y n hx hscp hy ha _
  have e1 : scp = sc := Option.some.inj (hscp.symm.trans (bound x hx))
  subst e1
  obtain ⟨y0, hy0, er, em⟩ := RF.2.2 _ _ _ hy
  have a0 : scActive y0 = true := by unfold scActive at ha ⊢; rw [← em]; exact ha
  have rel := hRB xt scp y0 n hkt hsc hy0 a0 hrl
  unfold releasedSc
  unfold released at rel
  have eh : refillHd y = refillHd y0 := by unfold refillHd; rw [er]
  rw [RF.1, eh]
  exact rel

end

/-! ## The sender after the push -/

/-- **After a call with a reply push the sender is `BlockedOnReply`** (every outcome). -/
theorem sendIpc_push_senderA {σ : State Unit} {t d e r : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.recvEP (d :: q)))) {xd : Tcb} (hkd : σ.kheap d = some (.tcb xd))
    {e' : ObjRef} {dd : ReceiverPayload} (hst : xd.tcbState = .blockedOnReceive e' (some r) dd)
    (htd : t ≠ d) (blk : Bool) (badge : Badge) (g gr cd : Bool) (hg : g = true ∨ gr = true) :
    ∀ x ∈ (sendIpc (Z := Unit) blk true badge g gr cd t e σ).1, StIs t (.blockedOnReply r) x.2 := by
  have skip : ∀ {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} {Q : β → State Unit → Prop},
      (∀ a, HT (fun _ => True) (f a) Q) → HT (fun _ => True) (m >>= f) Q :=
    fun h => HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) h
  let B : State Unit → Prop := StIs t (.blockedOnReply r)
  have tail : HT B (do
      setThreadState (Z := Unit) d .running
      let destSc ← getTcbObjRef Tcb.tcbSchedContext d
      ifSporadicCurScTestRefillUnblockCheck destSc
      possibleSwitchTo d) (fun _ σ => B σ) := by
    refine HT.bind (Q := fun _ σ => B σ) ?_ fun _ => ?_
    · unfold Fl4SpecA64.setThreadState
      refine HT.bind (Q := fun _ σ => B σ) (fun σ h r hr y hy => ?_) fun _ σ h r hr => ?_
      · obtain ⟨x, -, e⟩ := threadSet_memA _ d hr
        rw [e] at hy
        exact h y (by simpa only [Function.update_of_ne htd] using hy)
      · rw [setThreadStateAct_eq] at hr
        have e : r = ((), stsAct σ d) := hr
        rw [e]
        exact fun y hy => h y (by rwa [stsAct_kheap] at hy)
    refine HT.bind (Q := fun _ σ => B σ) (fun σ h r hr => by
      have e : r.2 = σ := ((threadGet_eqPres _ _) σ r hr).symm
      rw [e]; exact h) fun sc => ?_
    refine HT.bind (Q := fun _ σ => B σ) (fun σ h r hr =>
      (StIs.frame t _).keep σ _ ((by unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck; tpres :
        TPres (ifSporadicCurScTestRefillUnblockCheck (Z := Unit) sc)) σ r hr) h) fun _ => ?_
    intro σ h r hr y hy
    exact h y (((KPresInst.pres : PresR TcbCellsEq (possibleSwitchTo (Z := Unit) d)) σ r hr).2 _ _ |>.2 hy)
  have push : ∀ r', r' = r → HT (fun _ => True) (replyPush (Z := Unit) t d r' cd) (fun _ σ => B σ) := by
    intro r' er
    subst er
    unfold replyPush
    refine skip fun _ => skip fun _ => skip fun _ => ?_
    refine HT.bind (Q := fun _ σ => B σ) ?_ fun _ => ?_
    · unfold Fl4SpecA64.setThreadState
      refine HT.bind (Q := fun _ σ => B σ) (fun σ _ z hz y hy => ?_) fun _ σ h z hz => ?_
      · obtain ⟨x, -, e⟩ := threadSet_memA _ t hz
        rw [e] at hy
        have : ({ x with tcbState := .blockedOnReply r' } : Tcb) = y := by simpa using hy
        rw [← this]
      · rw [setThreadStateAct_eq] at hz
        have e : z = ((), stsAct σ t) := hz
        rw [e]
        exact fun y hy => h y (by rwa [stsAct_kheap] at hy)
    refine HT.when (fun _ => ?_) (fun _ _ h => h)
    refine HT.bind (Q := fun _ σ => B σ) (fun σ h z hz => h.stk (bindScReply_stkA _ _ σ z hz)) fun _ => ?_
    intro σ h z hz
    exact h.stk (schedContextDonate_stkA _ _ σ z hz)
  suffices H : HT (fun s => s = σ) (sendIpc (Z := Unit) blk true badge g gr cd t e) (fun _ s => B s) from
    fun x hx => H σ rfl x hx
  unfold sendIpc
  intro s hs x hx
  subst hs
  obtain ⟨y, hy, hx'⟩ := mem_bindA.1 hx
  clear hx
  rw [getEndpoint_eq hk] at hy
  have ey : y = (.recvEP (d :: q), s) := hy
  subst ey
  revert x hx'
  cases blk <;> dsimp only
  all_goals
    intro x hx
    refine (?_ : HT (fun σ' => σ' = s) _ (fun _ s => B s)) s rfl x hx
    refine HT.bind (Q := fun _ s1 => TcbKeepA s s1) (fun σ' h z hz => by subst h; exact TKInst.pres σ' z hz) fun _ => ?_
    refine HT.bind (Q := fun rs _ => rs = .blockedOnReceive e' (some r) dd) (fun σ' h z hz => ?_) fun rs => ?_
    · have hz' : z = (xd.tcbState, σ') := by
        unfold getThreadState at hz
        exact threadGet_valA _ (h _ _ hkd) hz
      subst hz'
      exact hst
    intro σ' ers z hz
    subst ers
    refine (?_ : HT (fun _ => True) _ (fun _ s => B s)) σ' trivial z hz
    dsimp only
    refine HT.bind (Q := fun a _ => a = some r) (fun _ _ z hz => by
      have e : z.1 = some r := congrArg Prod.fst (show z = (some r, _) from hz)
      exact e) fun reply => ?_
    intro σ' er z hz
    subst er
    refine (?_ : HT (fun _ => True) _ (fun _ s => B s)) σ' trivial z hz
    refine skip fun _ => skip fun _ => skip fun _ => skip fun fault => ?_
    rw [if_pos (Or.inl rfl), if_pos ⟨hg, by simp⟩]
    exact HT.bind (push _ rfl) fun _ => tail

end

end Fl4ProofsA64.P3.Sched

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {Z : XSetsA} {E Rp : Set U64}
  {Bf : Set (U64 × Word)} {m : McState} {σ : State Unit} {s : S}

/-- **The donating write set is `IpcFpA` or a reply object's word** (module docstring). -/
theorem donFpA_splitA (hP : TcbPlaced Z.T) {t e d b : U64} (ht : t ∈ Z.T) (he : e ∈ E) (hd : d ∈ Z.T)
    (h : DonFpA st Z m Rp Bf σ s t e d b) : IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b := by
  have tw : ∀ u ∈ Z.T, ∀ c : U64, Aligned c ∧ TF u c → TWOffN (c.val - u.val) → IpcFpA st Z E Rp Bf m σ s c :=
    fun u hu c h w => Or.inl (Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inl ⟨h.2.1, w⟩⟩)))
  have stw : ∀ u ∈ Z.T, IpcFpA st Z E Rp Bf m σ s (stA u) := fun u hu => by
    refine tw u hu _ (a_st (hP u hu)) ?_
    rw [val_st (hP u hu), Nat.add_sub_cancel_left]; unfold TWOffN; simp
  rcases h with (h | ⟨r, hr, h⟩ | ⟨-, h⟩ | h | h) | h | h
  · rcases h with h | ⟨w, hw, -, h⟩ | ⟨r, h⟩ | h
    · exact Or.inl (Or.inl (Or.inl ⟨e, he, h⟩))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl ⟨w, hw, Or.inr h⟩))))
    · have hv := regA_val (hP d hd) (regIdxA_lt r)
      have := regIdxA_lt r
      refine Or.inl (Or.inl (Or.inr (Or.inr (Or.inl ⟨d, hd, Or.inl ⟨by omega, ?_⟩⟩))))
      unfold TWOffN; omega
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨r, hr, by rw [h, Endp.rTcbA_val]⟩)))
  · rw [h]; exact Or.inl (stw t ht)
  · rw [h]; exact Or.inl (stw d hd)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
  · rw [h]
    refine Or.inl (tw t ht _ (a_reply (hP t ht)) ?_)
    rw [val_reply (hP t ht), Nat.add_sub_cancel_left]; unfold TWOffN; simp

end

end

end Fl4ProofsA64.P3
