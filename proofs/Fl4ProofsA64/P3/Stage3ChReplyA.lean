/-
P3 (aarch64, A64-P3 Stage-3 integration, line chg): **`ChKA` of the whole `reply_remove` and `cancel_ipc`**.

Both break `ChKA` at intermediate steps (`reply_remove` donates the SC to the caller before it unlinks it,
`cancel_ipc` clears the fault before it blocks the thread). `TtA t` is the frame of everything but the one thread `t`:
every other TCB keeps its state and fault, the current thread and SC are kept, and the current SC gains a bound
thread only if it is `t`. `t` itself is made `Inactive` by the last step; `FinTt` carries that.

No named premise.
-/
import Fl4ProofsA64.P3.Stage3ChCancelA
import Fl4ProofsA64.P3.Stage3KEntryChargeA

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Classical

noncomputable section

/-- **Everything but the thread `t`** (module docstring). -/
structure TtA (t : ObjRef) (σ σ' : State Unit) : Prop where
  cur : σ'.curThread = σ.curThread
  csc : σ'.curSc = σ.curSc
  tcb : ∀ p x', σ'.kheap p = some (.tcb x') → ∃ x, σ.kheap p = some (.tcb x) ∧
    (p ≠ t → x'.tcbState = x.tcbState ∧ x'.tcbFault = x.tcbFault)
  bind : ∀ y' n o, σ'.kheap σ.curSc = some (.schedContext y' n) → y'.scTcb = some o →
    (∃ y k, σ.kheap σ.curSc = some (.schedContext y k) ∧ y.scTcb = some o) ∨ o = t

theorem TtA.ofKheap {t : ObjRef} {σ σ' : State Unit} (hc : σ'.curThread = σ.curThread) (hs : σ'.curSc = σ.curSc)
    (hk : σ'.kheap = σ.kheap) : TtA t σ σ' :=
  ⟨hc, hs, fun _ x h => ⟨x, hk ▸ h, fun _ => ⟨rfl, rfl⟩⟩, fun y n _ h ho => Or.inl ⟨y, n, hk ▸ h, ho⟩⟩

instance (t : ObjRef) : PreO (TtA t) where
  refl _ := TtA.ofKheap rfl rfl rfl
  trans {a b c} h1 h2 := by
    refine ⟨h2.cur.trans h1.cur, h2.csc.trans h1.csc, fun p x' hx' => ?_, fun y' n o hy ho => ?_⟩
    · obtain ⟨x1, hx1, c2⟩ := h2.tcb p x' hx'
      obtain ⟨x0, hx0, c1⟩ := h1.tcb p x1 hx1
      exact ⟨x0, hx0, fun ne => ⟨(c2 ne).1.trans (c1 ne).1, (c2 ne).2.trans (c1 ne).2⟩⟩
    · rcases h2.bind y' n o (by rw [h1.csc]; exact hy) ho with ⟨y1, k1, hy1, ho1⟩ | e
      · rw [h1.csc] at hy1
        rcases h1.bind y1 k1 o hy1 ho1 with h0 | e
        · exact Or.inl h0
        · exact Or.inr e
      · exact Or.inr e

/-- One object replaced. -/
theorem TtA.upd {t p : ObjRef} {σ : State Unit} {o' : KernelObject}
    (ht : ∀ x', o' = .tcb x' → ∃ x, σ.kheap p = some (.tcb x) ∧
      (p ≠ t → x'.tcbState = x.tcbState ∧ x'.tcbFault = x.tcbFault))
    (hs : p = σ.curSc → ∀ y' n o, o' = .schedContext y' n → y'.scTcb = some o →
      (∃ y k, σ.kheap p = some (.schedContext y k) ∧ y.scTcb = some o) ∨ o = t) :
    TtA t σ { σ with kheap := Function.update σ.kheap p (some o') } := by
  refine ⟨rfl, rfl, fun q x' hq => ?_, fun y' n o hy ho => ?_⟩
  · change Function.update σ.kheap p _ q = _ at hq
    by_cases e : q = p
    · subst e
      rw [Function.update_self] at hq
      exact ht x' (Option.some.inj hq)
    · rw [Function.update_of_ne e] at hq
      exact ⟨x', hq, fun _ => ⟨rfl, rfl⟩⟩
  · change Function.update σ.kheap p _ σ.curSc = _ at hy
    by_cases e : σ.curSc = p
    · rw [e, Function.update_self] at hy
      rw [e]
      exact hs e.symm y' n o (Option.some.inj hy) ho
    · rw [Function.update_of_ne e] at hy
      exact Or.inl ⟨y', n, hy, ho⟩

/-- Only the heap-independent fields change. -/
def KhA (σ σ' : State Unit) : Prop :=
  σ'.kheap = σ.kheap ∧ σ'.curThread = σ.curThread ∧ σ'.curSc = σ.curSc

instance : PreO KhA where
  refl _ := ⟨rfl, rfl, rfl⟩
  trans h1 h2 := ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem KhA.tt {t : ObjRef} {σ σ' : State Unit} (h : KhA σ σ') : TtA t σ σ' := TtA.ofKheap h.2.1 h.2.2 h.1

theorem tt_ofEq {t : ObjRef} {α : Type} {m : SMonad Unit α} (h : PresR (@Eq (State Unit)) m) : PresR (TtA t) m :=
  PresR.ofEq' h

theorem tt_ofKh {t : ObjRef} {α : Type} {m : SMonad Unit α} (h : PresR KhA m) : PresR (TtA t) m :=
  fun σ r hr => (h σ r hr).tt

theorem setAction_khA (a : SchedulerAction) : PresR KhA (setSchedulerAction (Z := Unit) a) := by
  unfold setSchedulerAction
  exact PresR.modify _ fun σ => ⟨rfl, rfl, rfl⟩

theorem setSimple_ttA {t : ObjRef} {α : Type} [Nonempty α] (C : α → KernelObject) (hC : ∀ a x, C a ≠ .tcb x)
    (hS : ∀ a y n, C a ≠ .schedContext y n) (p : ObjRef) (a : α)
    (h : ∀ σ r, r ∈ (setSimpleKo (Z := Unit) C p a σ).1 →
      ∃ y : α, σ.kheap p = some (C y) ∧ r.2 = { σ with kheap := Function.update σ.kheap p (some (C a)) }) :
    PresR (TtA t) (setSimpleKo (Z := Unit) C p a) := by
  intro σ r hr
  obtain ⟨y, -, e⟩ := h σ r hr
  rw [e]
  exact TtA.upd (fun x' h => absurd h (hC a x')) (fun _ y' n _ h => absurd h (hS a y' n))

theorem setEndpoint_ttA {t : ObjRef} (p : ObjRef) (a : Endpoint) : PresR (TtA t) (setEndpoint (Z := Unit) p a) :=
  setSimple_ttA KernelObject.endpoint (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) p a
    fun _ _ hr => setSimpleKo_memA KernelObject.endpoint p a hr

theorem setReply_ttA {t : ObjRef} (p : ObjRef) (a : Reply) : PresR (TtA t) (setReply (Z := Unit) p a) :=
  setSimple_ttA KernelObject.reply (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) p a
    fun _ _ hr => setSimpleKo_memA KernelObject.reply p a hr

theorem setNotification_ttA {t : ObjRef} (p : ObjRef) (a : Notification) :
    PresR (TtA t) (setNotification (Z := Unit) p a) :=
  setSimple_ttA KernelObject.notification (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) p a
    fun _ _ hr => setSimpleKo_memA KernelObject.notification p a hr

/-- A `threadSet` that keeps the state and the fault. -/
theorem threadSet_ttA {t : ObjRef} (f : Tcb → Tcb) (hf : ∀ x, (f x).tcbState = x.tcbState ∧ (f x).tcbFault = x.tcbFault)
    (p : ObjRef) : PresR (TtA t) (threadSet (Z := Unit) f p) := by
  intro σ r hr
  obtain ⟨x, hx, e⟩ := threadSet_memA f p hr
  rw [e]
  exact TtA.upd (fun x' h => ⟨x, hx, fun _ => by rw [← KernelObject.tcb.inj h]; exact hf x⟩)
    (fun _ y' n _ h => by cases h)

/-- Any `threadSet` of `t` itself. -/
theorem threadSetT_ttA (f : Tcb → Tcb) (t : ObjRef) : PresR (TtA t) (threadSet (Z := Unit) f t) := by
  intro σ r hr
  obtain ⟨x, hx, e⟩ := threadSet_memA f t hr
  rw [e]
  exact TtA.upd (fun x' _ => ⟨x, hx, fun ne => absurd rfl ne⟩) (fun _ y' n _ h => by cases h)

theorem updateSc_ttA {t : ObjRef} (p : ObjRef) (f : SchedContext → SchedContext)
    (hf : ∀ sc o, (f sc).scTcb = some o → sc.scTcb = some o ∨ o = t) :
    PresR (TtA t) (updateSchedContext (Z := Unit) p f) := by
  intro σ r hr
  obtain ⟨y1, hy1, h⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := hy1
  cases hk : σ.kheap p with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    cases ko with
    | schedContext sc n =>
      obtain ⟨ko', hko, hr2⟩ := setObject_memA h
      rw [hr2]
      refine TtA.upd (fun x' e => by cases e) (fun _ y' m o e ho => ?_)
      obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj e
      rcases hf sc o ho with h0 | h0
      · exact Or.inl ⟨sc, n, hk, h0⟩
      · exact Or.inr h0
    | _ => exact absurd h (Set.notMem_empty _)

theorem tcbSchedAction_ttA {t : ObjRef} (f : ObjRef → List ObjRef → List ObjRef) (q : ObjRef) :
    PresR (TtA t) (tcbSchedAction (Z := Unit) f q) := by
  intro σ r hr
  obtain ⟨d, pr, e⟩ := tcbSchedAction_anyMemA f q hr
  rw [e]
  exact TtA.ofKheap rfl rfl rfl

theorem resched_ttA {t : ObjRef} : PresR (TtA t) (rescheduleRequired (Z := Unit)) := by
  intro σ r hr
  obtain ⟨Q, e, -⟩ := rescheduleRequired_shapeA hr
  rw [e]
  exact TtA.ofKheap rfl rfl rfl

theorem testReschedule_ttA {t : ObjRef} (q : ObjRef) : PresR (TtA t) (testReschedule (Z := Unit) q) := by
  unfold testReschedule
  repeat' (first
    | exact resched_ttA
    | exact PresR.gets _
    | exact PresR.pure _
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | dsimp only)

theorem tcbReleaseRemove_ttA {t : ObjRef} (q : ObjRef) : PresR (TtA t) (tcbReleaseRemove (Z := Unit) q) := by
  unfold tcbReleaseRemove setReleaseQueue
  repeat' (first
    | exact PresR.modify _ fun σ => TtA.ofKheap rfl rfl rfl
    | exact PresR.gets _
    | exact PresR.pure _
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | dsimp only)

macro "ttres" : tactic => `(tactic|
  repeat' (first
    | exact tt_ofKh (setAction_khA _)
    | exact tcbSchedAction_ttA _ _
    | exact tcbReleaseRemove_ttA _
    | exact resched_ttA
    | exact testReschedule_ttA _
    | exact setReply_ttA _ _
    | exact setEndpoint_ttA _ _
    | exact setNotification_ttA _ _
    | (refine threadSet_ttA _ ?_ _; intro _; exact ⟨rfl, rfl⟩)
    | (refine updateSc_ttA _ _ ?_; intro _ _ h; first | exact Or.inl h | exact Or.inr (Option.some.inj h).symm | cases h)
    | exact tt_ofEq (getReply_eqPresR _)
    | exact tt_ofEq (getEndpoint_eqPresR _)
    | exact tt_ofEq (getNotification_eqPres _)
    | exact tt_ofEq (getSchedContext_eqPres _)
    | exact tt_ofEq (PresR.ofEq' (threadGet_eqPres _ _))
    | exact tt_ofEq (threadGet_eqPres _ _)
    | exact PresR.pure _
    | exact PresR.gets _
    | exact PresR.getsThe _
    | exact PresR.assertOpt _
    | exact PresR.assert _
    | exact PresR.fail
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | dsimp only
    | split))

/-- `t` is `Inactive` (if it is a TCB). -/
def InaA (t : ObjRef) (σ : State Unit) : Prop := ∀ x', σ.kheap t = some (.tcb x') → x'.tcbState = .inactive

/-- The whole operation is a `TtA t` step ending with `t` `Inactive`. -/
def FinTt (t : ObjRef) {α : Type} (m : SMonad Unit α) : Prop :=
  ∀ σ r, r ∈ (m σ).1 → TtA t σ r.2 ∧ InaA t r.2

theorem FinTt.bind {t : ObjRef} {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (hm : PresR (TtA t) m)
    (hf : ∀ a, FinTt t (f a)) : FinTt t (NonDet.bind m f) := by
  intro σ r hr
  obtain ⟨y, hy, h⟩ := hr
  obtain ⟨k, i⟩ := hf y.1 y.2 r h
  exact ⟨PreO.trans (hm σ y hy) k, i⟩

theorem setInactive_finTt (t : ObjRef) : FinTt t (setThreadState (Z := Unit) t .inactive) := by
  intro σ r hr
  unfold setThreadState at hr
  obtain ⟨a, ha, h2⟩ := mem_bindA.1 hr
  obtain ⟨x, hx, ea⟩ := threadSet_memA _ t ha
  have k : PresR KhA (setThreadStateAct (Z := Unit) t) := by
    unfold setThreadStateAct
    repeat' (first
      | exact setAction_khA _
      | exact PresR.gets _
      | exact PresR.pure _
      | refine PresR.bind ?_ (fun _ => ?_)
      | refine PresR.when ?_
      | dsimp only)
  have hk := k a.2 r h2
  refine ⟨PreO.trans (threadSetT_ttA _ t σ a ha) hk.tt, fun x' hx' => ?_⟩
  rw [hk.1, ea] at hx'
  change Function.update σ.kheap t _ t = _ at hx'
  rw [Function.update_self] at hx'
  exact (congrArg Tcb.tcbState (KernelObject.tcb.inj (Option.some.inj hx'))).symm

theorem replyUnlinkTcb_finTt (t r : ObjRef) : FinTt t (replyUnlinkTcb (Z := Unit) t r) := by
  unfold replyUnlinkTcb setReplyObjRef updateSkObjRef getThreadState
  refine FinTt.bind (tt_ofEq (getReply_eqPresR _)) fun _ => FinTt.bind (PresR.assert _) fun _ =>
    FinTt.bind (tt_ofEq (threadGet_eqPres _ _)) fun _ => FinTt.bind (PresR.assert _) fun _ =>
      FinTt.bind ?_ fun _ => setInactive_finTt _
  exact PresR.bind (tt_ofEq (getReply_eqPresR _)) fun _ => setReply_ttA _ _

theorem schedContextDonate_ttA (p t : ObjRef) : PresR (TtA t) (schedContextDonate (Z := Unit) p t) := by
  unfold schedContextDonate getScObjRef
  refine PresR.bind ?_ fun o => PresR.bind ?_ fun _ => PresR.bind ?_ fun _ => ?_
  · ttres
  · refine PresR.when ?_
    refine PresR.bind (PresR.assertOpt _) fun f => ?_
    ttres
  · refine updateSc_ttA _ _ ?_
    intro _ o h
    exact Or.inr (Option.some.inj h).symm
  · ttres

theorem replyRemove_finTt (t r : ObjRef) : FinTt t (replyRemove (Z := Unit) t r) := by
  unfold replyRemove getTcbObjRef
  refine FinTt.bind (tt_ofEq (getReply_eqPresR _)) fun _ => FinTt.bind (PresR.assert _) fun _ =>
    FinTt.bind (PresR.gets _) fun o => ?_
  cases o with
  | none => dsimp only; exact replyUnlinkTcb_finTt _ _
  | some p =>
    dsimp only
    have un : PresR (TtA t) (replyUnlinkSc (Z := Unit) p r) := by
      unfold replyUnlinkSc setReplyObjRef updateSkObjRef
      dsimp only [NonDet.liftM]
      ttres
    refine FinTt.bind ?_ fun _ => FinTt.bind ?_ fun _ => FinTt.bind un fun _ =>
      FinTt.bind (PresR.when (schedContextDonate_ttA _ _)) fun _ => replyUnlinkTcb_finTt _ _
    · dsimp only [NonDet.liftM]; ttres
    · ttres

theorem tcbEpDequeue_ttA {t : ObjRef} (q e : ObjRef) : PresR (TtA t) (tcbEpDequeue (Z := Unit) q e) := by
  unfold tcbEpDequeue
  ttres

theorem tcbNtfnDequeue_ttA {t : ObjRef} (q e : ObjRef) : PresR (TtA t) (tcbNtfnDequeue (Z := Unit) q e) := by
  unfold tcbNtfnDequeue
  ttres

theorem replyRemoveTcb_finTt (t r : ObjRef) : FinTt t (replyRemoveTcb (Z := Unit) t r) := by
  unfold replyRemoveTcb getThreadState setReplyObjRef updateSkObjRef getReplyObjRef
  try unfold getSkObjRef
  refine FinTt.bind (tt_ofEq (threadGet_eqPres _ _)) fun _ => FinTt.bind (PresR.assert _) fun _ =>
    FinTt.bind (PresR.gets _) fun o => ?_
  cases o with
  | none => dsimp only; exact replyUnlinkTcb_finTt _ _
  | some p =>
    dsimp only
    refine FinTt.bind ?_ fun _ => FinTt.bind ?_ fun _ => FinTt.bind ?_ fun _ => FinTt.bind ?_ fun _ =>
      FinTt.bind ?_ fun _ => replyUnlinkTcb_finTt _ _
    all_goals (try dsimp only [NonDet.liftM])
    all_goals ttres

theorem blockedCancelIpc_finTt (s : ThreadState) (t : ObjRef) (o : Option ObjRef) :
    FinTt t (blockedCancelIpc (Z := Unit) s t o) := by
  unfold blockedCancelIpc getBlockingObject
  refine FinTt.bind (PresR.assertOpt _) fun e => FinTt.bind (tcbEpDequeue_ttA _ _) fun _ => ?_
  cases o with
  | none => dsimp only; exact setInactive_finTt _
  | some r =>
    dsimp only
    exact FinTt.bind (fun σ x hx => (replyUnlinkTcb_finTt t r σ x hx).1) fun _ => setInactive_finTt _

theorem cancelSignal_finTt (t n : ObjRef) : FinTt t (cancelSignal (Z := Unit) t n) := by
  unfold cancelSignal
  exact FinTt.bind (tcbNtfnDequeue_ttA _ _) fun _ => setInactive_finTt _

/-- `TtA` with `t` made `Inactive` is a `ChKA` step. -/
theorem ChKA.ofTt {t : ObjRef} {σ σ' : State Unit} (K : TtA t σ σ') (hin : InaA t σ') : ChKA σ σ' := by
  refine ⟨K.cur, K.csc, fun p x' hx' => ?_, fun y' n o hy ho => ?_⟩
  · obtain ⟨x, hx, c⟩ := K.tcb p x' hx'
    by_cases e : p = t
    · subst e
      have hi := hin x' hx'
      exact ⟨x, hx, fun h => by rw [hi] at h; simp [inClassRSc, runnable] at h,
        fun h => by rw [hi] at h; cases h⟩
    · obtain ⟨c1, c2⟩ := c e
      exact ⟨x, hx, by rw [c1, c2]; exact id, by rw [c1]; exact id⟩
  · rcases K.bind y' n o hy ho with h | e
    · exact Or.inl h
    · subst e
      exact Or.inr fun x' hx' h => by rw [hin x' hx'] at h; simp [inClassRSc, runnable] at h

theorem replyRemove_chA {c r : ObjRef} {σ σ' : State Unit} (h : ((), σ') ∈ (replyRemove (Z := Unit) c r σ).1) :
    ChKA σ σ' :=
  let k := replyRemove_finTt c r σ _ h
  ChKA.ofTt k.1 k.2

/-- The state read by `getThreadState`. -/
theorem getThreadState_ttmA {σ σ1 : State Unit} {t : ObjRef} {s0 : ThreadState}
    (h : (s0, σ1) ∈ (getThreadState (Z := Unit) t σ).1) :
    σ1 = σ ∧ ∃ y, σ.kheap t = some (.tcb y) ∧ y.tcbState = s0 := by
  have e : σ = σ1 := threadGet_eqPres _ _ σ _ (show (s0, σ1) ∈ (threadGet (Z := Unit) Tcb.tcbState t σ).1 from h)
  subst e
  refine ⟨rfl, ?_⟩
  unfold getThreadState threadGet at h
  obtain ⟨x, hx, h2⟩ := mem_bindA.1 h
  change x ∈ (NonDet.assertOpt (getTcb t σ) σ).1 at hx
  cases hg : getTcb t σ with
  | none => rw [hg] at hx; exact absurd hx (Set.notMem_empty _)
  | some tcb =>
    rw [hg] at hx
    obtain rfl : x = (tcb, σ) := hx
    have e : (s0, σ) = (tcb.tcbState, σ) := h2
    refine ⟨tcb, ?_, (Prod.mk.inj e).1.symm⟩
    unfold getTcb readObject at hg
    cases hkh : σ.kheap t with
    | none => rw [hkh] at hg; cases hg
    | some ko => rw [hkh] at hg; cases ko <;> simp at hg; rw [hg]

/-- A state change of one TCB that keeps its state and does not bring it into the classes. -/
theorem ChKA.ofTcbUpd {σ : State Unit} {t : ObjRef} {x x' : Tcb} (hx : σ.kheap t = some (.tcb x))
    (hs : x'.tcbState = x.tcbState) (hc : inClassRSc x'.tcbState x'.tcbFault → inClassRSc x.tcbState x.tcbFault) :
    ChKA σ { σ with kheap := Function.update σ.kheap t (some (.tcb x')) } := by
  refine ⟨rfl, rfl, fun p y hy => ?_, fun y' n o hy ho => ?_⟩
  · change Function.update σ.kheap t _ p = _ at hy
    by_cases e : p = t
    · subst e
      rw [Function.update_self] at hy
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
      exact ⟨x, hx, hc, fun h => by rw [hs] at h; exact h⟩
    · rw [Function.update_of_ne e] at hy
      exact ⟨y, hy, id, id⟩
  · change Function.update σ.kheap t _ σ.curSc = _ at hy
    have ne : σ.curSc ≠ t := fun e => by rw [e, Function.update_self] at hy; cases hy
    rw [Function.update_of_ne ne] at hy
    exact Or.inl ⟨y', n, hy, ho⟩

theorem inClassRSc_fault {ts : ThreadState} {f f' : Option Fault} (hn : ∀ e d, ts ≠ .blockedOnSend e d)
    (h : inClassRSc ts f') : inClassRSc ts f := by
  rcases h with h | h | ⟨e, d, h, -⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd h (hn e d)
  · exact Or.inr (Or.inr (Or.inr h))

/-- **`cancel_ipc` keeps `ChKA`.** -/
theorem cancelIpc_chA {t : ObjRef} {σ σ' : State Unit} (h : ((), σ') ∈ (cancelIpc (Z := Unit) t σ).1) :
    ChKA σ σ' := by
  unfold cancelIpc at h
  obtain ⟨⟨s, σ1⟩, h1, h'⟩ := mem_bindA.1 h
  obtain ⟨e1, x, hx, es⟩ := getThreadState_ttmA h1
  rw [e1] at h'
  obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 h'
  obtain ⟨x2, hx2, e2⟩ := threadSet_memA _ t h2
  have T : TtA t σ σ2 := threadSetT_ttA _ t σ _ h2
  have fin : ∀ {m : SMonad Unit Unit}, FinTt t m → ((), σ') ∈ (m σ2).1 → ChKA σ σ' := fun hm hr =>
    let k := hm σ2 _ hr
    ChKA.ofTt (PreO.trans T k.1) k.2
  cases s with
  | blockedOnSend a b => exact fin (blockedCancelIpc_finTt _ _ _) h3
  | blockedOnReceive a b c => exact fin (blockedCancelIpc_finTt _ _ _) h3
  | blockedOnNotification n =>
    exact fin (cancelSignal_finTt _ _) h3
  | blockedOnReply r => exact fin (replyRemoveTcb_finTt _ _) h3
  | _ =>
    obtain rfl : σ' = σ2 := (Prod.mk.inj h3).2
    obtain rfl := KernelObject.tcb.inj (Option.some.inj (hx2.symm.trans hx))
    rw [show σ' = _ from e2]
    refine ChKA.ofTcbUpd hx rfl fun hc => inClassRSc_fault (fun e d hd => ?_) hc
    rw [es] at hd; cases hd

end

end Fl4ProofsA64.P3.Sched
