/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the queue invariants' spec side across `send_ipc` to a waiting receiver.**

* **`sendIpc_recv_qsA`**: every outcome of `send_ipc` to a waiting receiver is `QSendA` (every transfer case, with or
  without reply push and donation).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SendFaultSpecA
import Fl4ProofsA64.P3.Stage3QKeepPresA
import Fl4ProofsA64.P3.Stage3SchedHoareA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- The step relation of the walk: `QKeepA` except that the replies of `ex` may gain a caller and the SC of `sc0`
may gain replies. -/
structure QStepA (ex sc0 : Option ObjRef) (σ σ' : State Unit) : Prop where
  prio : ∀ t y, σ'.kheap t = some (.tcb y) → ∃ x, σ.kheap t = some (.tcb x) ∧ y.tcbPriority = x.tcbPriority
  ep : ∀ p x', σ'.kheap p = some (.endpoint x') →
    ∃ x, σ.kheap p = some (.endpoint x) ∧ x'.epQueue.Sublist x.epQueue
  ntfn : ∀ p x', σ'.kheap p = some (.notification x') →
    ∃ x, σ.kheap p = some (.notification x) ∧ x'.ntfnObj.ntfnQueue.Sublist x.ntfnObj.ntfnQueue
  sc : ∀ p y' k, σ'.kheap p = some (.schedContext y' k) →
    ∃ y k0, σ.kheap p = some (.schedContext y k0) ∧ (y'.scReplies ≠ [] → y.scReplies ≠ [] ∨ some p = sc0)
  rt : ∀ p y, σ'.kheap p = some (.reply y) →
    ∃ x, σ.kheap p = some (.reply x) ∧ (some p ≠ ex → x.replyTcb = none → y.replyTcb = none)

variable {ex sc0 : Option ObjRef}

theorem _root_.Fl4ProofsA64.P3.QKeepA.toStep {σ σ' : State Unit} (Q : QKeepA σ σ') : QStepA ex sc0 σ σ' :=
  ⟨Q.prio, Q.ep, Q.ntfn, fun p y k h => by
    obtain ⟨y0, k0, h0, a⟩ := Q.sc p y k h
    exact ⟨y0, k0, h0, fun r => Or.inl (a r).1⟩,
   fun p y h => by
    obtain ⟨x, hx, a⟩ := Q.rt p y h
    exact ⟨x, hx, fun _ => a⟩⟩

theorem QStepA.trans {σ1 σ2 σ3 : State Unit} (h1 : QStepA ex sc0 σ1 σ2) (h2 : QStepA ex sc0 σ2 σ3) :
    QStepA ex sc0 σ1 σ3 := by
  refine ⟨fun t x hx => ?_, fun p x hx => ?_, fun p x hx => ?_, fun p y k hy => ?_, fun p y hy => ?_⟩
  · obtain ⟨y, hy, ey⟩ := h2.prio t x hx
    obtain ⟨z, hz, ez⟩ := h1.prio t y hy
    exact ⟨z, hz, ey.trans ez⟩
  · obtain ⟨y, hy, sy⟩ := h2.ep p x hx
    obtain ⟨z, hz, sz⟩ := h1.ep p y hy
    exact ⟨z, hz, sy.trans sz⟩
  · obtain ⟨y, hy, sy⟩ := h2.ntfn p x hx
    obtain ⟨z, hz, sz⟩ := h1.ntfn p y hy
    exact ⟨z, hz, sy.trans sz⟩
  · obtain ⟨y2, k2, hy2, a2⟩ := h2.sc p y k hy
    obtain ⟨y1, k1, hy1, a1⟩ := h1.sc p y2 k2 hy2
    exact ⟨y1, k1, hy1, fun h => (a2 h).elim a1 Or.inr⟩
  · obtain ⟨y2, hy2, a2⟩ := h2.rt p y hy
    obtain ⟨y1, hy1, a1⟩ := h1.rt p y2 hy2
    exact ⟨y1, hy1, fun n h => a2 n (a1 n h)⟩

instance : PreO (QStepA ex sc0) := ⟨fun s => (QKeepA.refl s).toStep, QStepA.trans⟩

theorem qk_stepA {α : Type} {m : SMonad Unit α} (h : PresR QKeepA m) : PresR (QStepA ex sc0) m :=
  fun s x hx => (h s x hx).toStep

/-- The user-memory frame together with `QKeepA`. -/
def UQA (B : Word → Prop) (σ σ' : State Unit) : Prop := UFrA B σ σ' ∧ QKeepA σ σ'

instance (B : Word → Prop) : PreO (UQA B) :=
  ⟨fun s => ⟨PreO.refl s, QKeepA.refl s⟩, fun h1 h2 => ⟨PreO.trans h1.1 h2.1, h1.2.trans h2.2⟩⟩

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem storeWordOffs_qA (rb : ObjRef) (k : Nat) :
    ∀ v, PresR QKeepA (storeWordOffs (Z := Unit) rb k v) := by
  intro v
  unfold storeWordOffs
  exact PresR.bind PresR.get fun _ => PresR.bind (PresR.assert _) fun _ => doMachineOp_qA _

/-- `do_ipc_transfer` (no extra caps, or a fault) keeps the queues. -/
theorem doIpcTransfer_any_qA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {snd rcv : U64}
    (htr : th rcv = some .tcb) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr))
    (hal : ∀ rb, ipcBufOfA true xr = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (ep : Option ObjRef) (badge : Badge) (grant : Bool) (hcase : XferCaseA xs grant) :
    PresRC QKeepA (· = σ) (doIpcTransfer (Z := Unit) (specPtr snd) ep badge grant (specPtr rcv)) := by
  rcases hcase with ⟨hf, hcaps⟩ | ⟨f, hf⟩
  · intro s hs x hx
    exact (doIpcTransfer_genA (R := UQA (BufBytesA (ipcBufOfA true xr))) (B := BufBytesA (ipcBufOfA true xr))
      (fun _ _ h => h.1) (fun t f s y hy => ⟨UFrA.of_fr (asUser_presA t f s y hy), asUser_qA t f s y hy⟩)
      (fun a s y hy => ⟨UFrA.of_fr (doMachineOp_presA _ (loadWord_keepA a) s y hy), doMachineOp_qA _ s y hy⟩)
      (rbo := ipcBufOfA true xr)
      (fun rb e k hk v s y hy => ⟨e ▸ storeWordOffs_ufrA rb hk v s y hy, storeWordOffs_qA rb k v s y hy⟩)
      hPl sf hR hV htr hks hkr rfl hf hal ep badge grant hcaps s hs x hx).2
  refine doIpcTransfer_fault_genA hks hkr hf ep badge grant ?_
  refine doFaultTransfer_genA (fun a b e => e ▸ QKeepA.refl a) (fun t g => asUser_qA t g)
    (fun p => (inferInstance : QInst (schedContextUpdateConsumed (Z := Unit) p)).pres) _ _ _ _
    (fun s x regs hx => QKeepA.upd hx (QObjA.ofTcb rfl))
    (fun rb _ k _ v => storeWordOffs_qA rb k v)

theorem bindScReply_stepA (sc r : ObjRef) : PresR (QStepA ex (some sc)) (bindScReply (Z := Unit) sc r) := by
  unfold bindScReply
  refine PresR.bind (qk_stepA ?_) (fun l => ?_)
  · show PresR QKeepA (NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) sc))
    unfold NonDet.liftM
    exact PresR.bind (inferInstance : QInst (getSchedContext (Z := Unit) sc)).pres (fun _ => PresR.pure _)
  have push : PresR (QStepA ex (some sc)) (setScObjRef (Z := Unit) scRepliesUpdate sc (r :: l)) := by
    intro s x hx
    obtain ⟨y, n, hk, e⟩ := updateSchedContext_memA sc _ hx
    rw [e]
    have key : ∀ q w, Function.update s.kheap sc (some (.schedContext (scRepliesUpdate (fun _ => r :: l) y) n)) q
        = some w → (q = sc ∧ w = .schedContext (scRepliesUpdate (fun _ => r :: l) y) n) ∨
          (q ≠ sc ∧ s.kheap q = some w) := fun q w h => by
      by_cases hq : q = sc
      · subst hq; rw [Function.update_self] at h; exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
      · rw [Function.update_of_ne hq] at h; exact Or.inr ⟨hq, h⟩
    refine ⟨fun q z h => ?_, fun q z h => ?_, fun q z h => ?_, fun q z k h => ?_, fun q z h => ?_⟩
    · rcases key q _ h with ⟨-, c⟩ | ⟨-, h'⟩
      · cases c
      · exact ⟨z, h', rfl⟩
    · rcases key q _ h with ⟨-, c⟩ | ⟨-, h'⟩
      · cases c
      · exact ⟨z, h', List.Sublist.refl _⟩
    · rcases key q _ h with ⟨-, c⟩ | ⟨-, h'⟩
      · cases c
      · exact ⟨z, h', List.Sublist.refl _⟩
    · rcases key q _ h with ⟨rfl, c⟩ | ⟨-, h'⟩
      · exact ⟨y, n, hk, fun _ => Or.inr rfl⟩
      · exact ⟨z, k, h', Or.inl⟩
    · rcases key q _ h with ⟨-, c⟩ | ⟨-, h'⟩
      · cases c
      · exact ⟨z, h', fun _ => id⟩
  have rest : PresR (QStepA ex (some sc)) (do
      setScObjRef scRepliesUpdate sc (r :: l)
      setReplyObjRef (Z := Unit) replyScUpdate r (some sc)) :=
    PresR.bind push fun _ => qk_stepA (inferInstance : QInst (setReplyObjRef (Z := Unit) replyScUpdate r (some sc))).pres
  cases l with
  | nil => exact rest
  | cons a l =>
    exact PresR.bind (qk_stepA (inferInstance : QInst (setReplyObjRef (Z := Unit) replyScUpdate a none)).pres)
      (fun _ => rest)

/-- The caller link of a reply push. -/
theorem setReplyTcb_stepA (r c : ObjRef) :
    PresR (QStepA (some r) sc0) (setReplyObjRef (Z := Unit) replyTcbUpdate r (some c)) := by
  intro σ z hz
  unfold setReplyObjRef updateSkObjRef at hz
  obtain ⟨x, hx, hz⟩ := mem_bindA.1 hz
  have ex : σ = x.2 := getSimpleKo_eqPres _ r σ x hx
  rw [← ex] at hz
  have hk := getReplyKo_memA hx
  obtain ⟨-, -, hr2⟩ := setSimpleKo_memA _ _ _ hz
  rw [hr2]
  have key : ∀ (o : Reply) q w, Function.update σ.kheap r (some (.reply o)) q = some w →
      (q = r ∧ w = .reply o) ∨ (q ≠ r ∧ σ.kheap q = some w) := fun o q w h => by
    by_cases hq : q = r
    · subst hq; rw [Function.update_self] at h; exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    · rw [Function.update_of_ne hq] at h; exact Or.inr ⟨hq, h⟩
  refine ⟨fun q z h => ?_, fun q z h => ?_, fun q z h => ?_, fun q z k h => ?_, fun q z h => ?_⟩
  · rcases key _ q _ h with ⟨-, c⟩ | ⟨-, h'⟩
    · cases c
    · exact ⟨z, h', rfl⟩
  · rcases key _ q _ h with ⟨-, c⟩ | ⟨-, h'⟩
    · cases c
    · exact ⟨z, h', List.Sublist.refl _⟩
  · rcases key _ q _ h with ⟨-, c⟩ | ⟨-, h'⟩
    · cases c
    · exact ⟨z, h', List.Sublist.refl _⟩
  · rcases key _ q _ h with ⟨-, c⟩ | ⟨-, h'⟩
    · cases c
    · exact ⟨z, k, h', Or.inl⟩
  · rcases key _ q _ h with ⟨rfl, c⟩ | ⟨-, h'⟩
    · exact ⟨_, hk, fun n => absurd rfl n⟩
    · exact ⟨z, h', fun _ => id⟩

/-- `reply_push` of a caller whose SC is `sc0`. -/
theorem replyPush_stepA {i : ObjRef} {M N : ObjRef → Prop} {σ : State Unit} {t d r : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (cd : Bool) :
    PresRC (QStepA (some r) (if cd then x.tcbSchedContext else none)) (SIKA i M N false σ) (replyPush (Z := Unit) t d r cd) := by
  unfold replyPush
  intro s hs z hz
  obtain ⟨⟨c, s1⟩, h1, hz⟩ := mem_bindA.1 hz
  unfold getTcbObjRef at h1
  obtain ⟨y, hy, ey⟩ := SIKA.tcbScA hs hk
  obtain ⟨ec, es⟩ := Prod.mk.inj (threadGet_valA Tcb.tcbSchedContext hy h1)
  subst es
  rw [ey] at ec
  subst ec
  dsimp only at hz
  refine (?_ : PresR (QStepA (some r) (if cd then x.tcbSchedContext else none)) _) s1 z hz
  refine PresR.bind (qk_stepA (inferInstance : QInst (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d)).pres)
    fun cc => ?_
  refine PresR.bind (setReplyTcb_stepA r t) fun _ => ?_
  refine PresR.bind (qk_stepA (inferInstance : QInst (setThreadState (Z := Unit) t (.blockedOnReply r))).pres)
    fun _ => ?_
  intro s2 w hw
  unfold NonDet.when at hw
  split_ifs at hw with hg
  swap
  · have : w = ((), s2) := hw
    rw [this]; exact PreO.refl _
  cases hsc : x.tcbSchedContext with
  | none => exact absurd hsc hg.1
  | some sc =>
    have hcd : cd = true := hg.2.2
    rw [hsc] at hw
    rw [if_pos hcd]
    exact (PresR.bind (bindScReply_stepA sc r) fun _ =>
      qk_stepA (inferInstance : QInst (schedContextDonate (Z := Unit) sc d)).pres) s2 w hw

/-- **Every outcome of `send_ipc` to a waiting receiver `d` is `QStepA`**: only the receiver's reply may gain a
caller, only the sender's SC may gain replies. -/
theorem sendIpc_recv_stepA {i : ObjRef} {M N : ObjRef → Prop} {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (sf : S) {σ : State Unit} (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64}
    {e : ObjRef} {q : List ObjRef}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool) (hcase : XferCaseA xt g)
    (hMt : M (specPtr t)) (hMd : M (specPtr d))
    {ex : Option ObjRef} (hex : ∀ e' r dd, xd.tcbState = .blockedOnReceive e' (some r) dd → ex = some r) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e σ).1,
      QStepA ex (if cd then xt.tcbSchedContext else none) σ x.2 := by
  suffices H : PresRC (QStepA ex (if cd then xt.tcbSchedContext else none)) (· = σ)
      (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e) from fun x hx => H σ rfl x hx
  unfold sendIpc
  refine PresRC.bind_oneA (getEndpoint_eq hk) ?_
  refine PresRC.monoPA (P' := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s)
    (fun s h => h ▸ ⟨fun _ _ h => h, PreO.refl s, SIKA.refl s⟩) ?_
  cases blk <;> dsimp only
  all_goals
    refine PresRC.bind_inv (fun s hs x hx => ?_) (fun _ => ?_)
    · have h1 := tcbEpDequeue_sikA (i := i) (M := M) (N := N) (don := false) _ e hMd s x hx
      have h2 : SchedFrameA s x.2 := SPresInst.pres s x hx
      exact ⟨(tcbEpDequeue_qA _ e s x hx).toStep, PreO.trans hs.1 (TKInst.pres s x hx), PreO.trans hs.2.1 h2,
        hs.2.2.trans h1⟩
    refine PresRC.bind_valA (P := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s)
      (Q := fun rs => rs = xd.tcbState) (fun s hs x hx => ?_) (fun recvState hrs => ?_)
    · have hz : x = (xd.tcbState, s) := by
        unfold getThreadState at hx
        exact threadGet_valA _ (hs.1 _ _ hkd) hx
      subst hz; exact ⟨PreO.refl s, hs, rfl⟩
    cases recvState
    case blockedOnReceive a r dd =>
      dsimp only
      refine PresRC.bind_pureA r ?_
      refine PresRC.monoPA (P' := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s) (fun _ h => h) ?_
      intro s hs x hx
      obtain ⟨y, hy, hx⟩ := hx
      have hT : SIKA i M N false s y.2 :=
        doIpcTransfer_any_sikA hPl sf (hR.specSchedA hs.2.1.1) hV htr (hs.1 _ _ hkt) (hs.1 _ _ hkd) hal _ _ _ hcase
          s rfl y hy
      have hQ : QKeepA s y.2 :=
        doIpcTransfer_any_qA hPl sf (hR.specSchedA hs.2.1.1) hV htr (hs.1 _ _ hkt) (hs.1 _ _ hkd) hal _ _ _ hcase
          s rfl y hy
      refine PreO.trans hQ.toStep ?_
      refine (?_ : PresRC (QStepA ex (if cd then xt.tcbSchedContext else none)) (SIKA i M N false σ) _) y.2 (hs.2.2.trans hT) x hx
      have step : ∀ {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β}, PresR (SIKA i M N false) m →
          PresR QKeepA m → (∀ a, PresRC (QStepA ex (if cd then xt.tcbSchedContext else none)) (SIKA i M N false σ) (f a)) →
          PresRC (QStepA ex (if cd then xt.tcbSchedContext else none)) (SIKA i M N false σ) (NonDet.bind m f) :=
        fun h1 h2 hf => PresRC.bind_inv (fun s hs x hx => ⟨(h2 s x hx).toStep, hs.trans (h1 s x hx)⟩) hf
      refine step ?_ ?_ (fun _ => ?_)
      · cases r with
        | none => exact PresR.pure _
        | some r => exact replyUnlinkTcb_sikA _ _ hMd
      · cases r with
        | none => exact PresR.pure _
        | some r => exact (inferInstance : QInst (replyUnlinkTcb (Z := Unit) (specPtr d) r)).pres
      refine step (eqPres_sikA (threadGet_eqPres _ _)) (fun s x hx => ?_) (fun scOpt => ?_)
      · rw [← threadGet_eqPres _ _ s x hx]; exact QKeepA.refl s
      refine step (eqPres_sikA (threadGet_eqPres _ _)) (fun s x hx => ?_) (fun fault => ?_)
      · rw [← threadGet_eqPres _ _ s x hx]; exact QKeepA.refl s
      have tail : PresR (QStepA ex (if cd then xt.tcbSchedContext else none)) (do
          setThreadState (specPtr d) .running
          let destSc ← getTcbObjRef Tcb.tcbSchedContext (specPtr d)
          ifSporadicCurScTestRefillUnblockCheck destSc
          possibleSwitchTo (Z := Unit) (specPtr d)) :=
        qk_stepA (by unfold ifSporadicCurScTestRefillUnblockCheck; qpres)
      have inact : PresRC (QStepA ex (if cd then xt.tcbSchedContext else none)) (SIKA i M N false σ)
          (setThreadState (Z := Unit) (specPtr t) .inactive) :=
        PresRC.of_pres (qk_stepA (inferInstance : QInst (setThreadState (Z := Unit) (specPtr t) .inactive)).pres)
      generalize hS : (if cd = true then xt.tcbSchedContext else none) = S0 at tail inact ⊢
      split_ifs with c1 c2
      · refine PresRC.bind_last ?_ (fun _ => tail)
        cases r with
        | none => exact absurd rfl c2.2
        | some r =>
          have e : ex = some r := hex _ _ _ hrs.symm
          rw [e, ← hS]
          exact replyPush_stepA hkt _
      · exact PresRC.bind_last inact (fun _ => tail)
      · refine PresRC.bind_last ?_ (fun _ => tail)
        refine PresRC.of_pres (qk_stepA ?_)
        intro s x hx
        unfold NonDet.when at hx
        split_ifs at hx with hg
        swap
        · have : x = ((), s) := hx
          rw [this]; exact QKeepA.refl _
        obtain ⟨⟨c, s1⟩, h1, hx⟩ := mem_bindA.1 hx
        have es : s = s1 := by
          unfold getTcbObjRef at h1
          exact threadGet_eqPres _ _ s _ h1
        subst es
        exact (inferInstance : QInst (schedContextDonate (Z := Unit) _ _)).pres s x hx
    all_goals (dsimp only; exact PresRC.bind_fail)

/-- The sender's SC is active (the form `sendIpc_recv_qsA`'s `hact` takes). -/
theorem scActive_of_actTcbA {σ : State Unit} {t : ObjRef} (h : ActTcbA σ t) {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) :
    ∀ sc, x.tcbSchedContext = some sc → ∀ y k, σ.kheap sc = some (.schedContext y k) → scActive y = true := by
  intro sc hs y k hy
  obtain ⟨x', sc', ex, es, y0, k0, e0, a⟩ := h
  rw [hk] at ex
  cases ex
  rw [hs] at es
  cases es
  rw [hy] at e0
  cases e0
  exact a

theorem SIKA.domk {i : ObjRef} {M N : ObjRef → Prop} {don : Bool} {σ σ' : State Unit} (K : SIKA i M N don σ σ') :
    DomKeepA σ σ' :=
  ⟨congrArg (·.domainIndex) K.frame, congrArg (·.domainStartIndex) K.frame, congrArg (·.domainList) K.frame,
    congrArg (·.archState.armUsGlobalVspace) K.frame⟩

/-- **Every outcome of `send_ipc` to a waiting receiver is `QSendA`** (module docstring). The receiver's reply object
has a caller; a donating send's SC is active. -/
theorem sendIpc_recv_qsA {i : ObjRef} {M N : ObjRef → Prop} {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (sf : S) {σ : State Unit} (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64}
    {e : ObjRef} {q : List ObjRef}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool) (hcase : XferCaseA xt g)
    (hMt : M (specPtr t)) (hMd : M (specPtr d)) (hNd : N (specPtr d))
    (hti : specPtr t ≠ i) (hdi : specPtr d ≠ i) (hD : DonA σ (specPtr t) xt)
    (hcd : cd = true → xt.tcbSchedContext ≠ none)
    (hact : cd = true → ∀ sc, xt.tcbSchedContext = some sc → ∀ y k, σ.kheap sc = some (.schedContext y k) →
      scActive y = true)
    (hrc : ∀ e' r dd, xd.tcbState = .blockedOnReceive e' (some r) dd →
      ∃ x, σ.kheap r = some (.reply x) ∧ x.replyTcb ≠ none) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e σ).1, QSendA σ x.2 := by
  intro x hx
  have K : SIKA i M N true σ x.2 :=
    sendIpc_recv_sikFA hPl sf hR hV htr hk hkt hkd hal blk call badge g gr cd hcase hMt hMd hNd hti hdi hD hcd
      (don := true) (fun h => by cases h) x hx
  have hex : ∃ ex : Option ObjRef, (∀ e' r dd, xd.tcbState = .blockedOnReceive e' (some r) dd → ex = some r) ∧
      ∀ r, ex = some r → ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb ≠ none := by
    by_cases h : ∃ e' r dd, xd.tcbState = .blockedOnReceive e' (some r) dd
    · obtain ⟨e', r, dd, h⟩ := h
      refine ⟨some r, fun e'' r' dd' h' => ?_, fun r' er => ?_⟩
      · rw [h] at h'; injection h'
      · cases er; exact hrc _ _ _ h
    · exact ⟨none, fun e' r dd h' => absurd ⟨e', r, dd, h'⟩ h, fun _ er => by cases er⟩
  obtain ⟨ex, h1, h2⟩ := hex
  have Q : QStepA ex (if cd then xt.tcbSchedContext else none) σ x.2 :=
    sendIpc_recv_stepA (i := i) (M := M) (N := N) hPl sf hR hV htr hk hkt hkd hal blk call badge g gr cd hcase hMt hMd
      h1 x hx
  refine ⟨Q.prio, Q.ep, Q.ntfn, fun A p y' k hp hr => ?_, fun p y hp => ?_, K.domk⟩
  · obtain ⟨y, k0, hy, a⟩ := Q.sc p y' k hp
    obtain ⟨y1, hy1, s⟩ := SIKA.scF K hy
    have rm : y'.scRefillMax = y.scRefillMax := by
      rw [hp] at hy1
      cases hy1
      exact s.rm
    have act : scActive y = true := (a hr).elim (A p y k0 hy) fun h => by
      cases hc : cd
      · rw [hc] at h; cases h
      · rw [hc] at h; exact hact hc p h.symm y k0 hy
    unfold scActive at act ⊢
    rw [rm]; exact act
  · obtain ⟨z, hz, a⟩ := Q.rt p y hp
    refine ⟨z, hz, fun n => a (fun h => ?_) n⟩
    obtain ⟨w, hw, c⟩ := h2 p h.symm
    rw [hz] at hw
    cases hw
    exact c n

end

end

end Fl4ProofsA64.P3.Sched
