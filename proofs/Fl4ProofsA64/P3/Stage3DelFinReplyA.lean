/-
P3 (AArch64, A64-P3 DelBodyA slice 1): **the spec finaliser's body frame, reply** (`finBodySpec_replyA`).

`RvA`: time fields, current thread / SC and consumed time kept; the release queue only shrinks; the current SC keeps
refills / max and its thread, or names only threads outside the release queue; the action is kept or
`choose_new_thread`; a resuming current thread keeps its state. It is a preorder. `reply_remove`'s donation rewrites the
SC's thread to the caller, which is `BlockedOnReply`, hence outside the release queue (`RlsRunA`); `Rv'A tp` carries
that.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3DelFinIpcA
import Fl4ProofsA64.P3.SInvXA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Classical

noncomputable section

/-- **The reply frame** (module docstring). -/
structure RvA (σ σ' : State Unit) : Prop where
  time : σ'.curTime = σ.curTime
  last : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  cur : σ'.curThread = σ.curThread
  csc : σ'.curSc = σ.curSc
  cons : σ'.consumedTime = σ.consumedTime
  rel : ∀ t ∈ σ'.releaseQueue, t ∈ σ.releaseQueue
  sc : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → ∃ y', σ'.kheap σ.curSc = some (.schedContext y' k) ∧
    y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧
    (y'.scTcb = y.scTcb ∨ ∀ o, y'.scTcb = some o → o ∉ σ'.releaseQueue)
  act : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread
  st : σ'.schedulerAction = .resumeCurThread → ∀ x', σ'.kheap σ.curThread = some (.tcb x') →
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧ x'.tcbState = x.tcbState
  off : CtOffA σ.curThread σ → CtOffA σ.curThread σ'
  ctSc : CtScKA σ.curThread σ σ'

instance : PreO RvA where
  refl σ := ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun y k h => ⟨y, h, rfl, rfl, Or.inl rfl⟩, Or.inl rfl,
    fun _ x h => ⟨x, h, rfl⟩, id, CtScKA.refl _ _⟩
  trans {a b c} h1 h2 := by
    refine ⟨h2.time.trans h1.time, h2.last.trans h1.last, h2.cur.trans h1.cur, h2.csc.trans h1.csc,
      h2.cons.trans h1.cons, fun t h => h1.rel _ (h2.rel _ h), fun y k hy => ?_, ?_, fun e x hx => ?_,
      CtOffA.trans h1.cur h1.off h2.off, h1.ctSc.trans (h1.cur ▸ h2.ctSc)⟩
    · obtain ⟨y1, k1, e1, e2, e3⟩ := h1.sc y k hy
      obtain ⟨y2, k2, f1, f2, f3⟩ := h2.sc y1 k (by rw [h1.csc]; exact k1)
      rw [h1.csc] at k2
      refine ⟨y2, k2, f1.trans e1, f2.trans e2, ?_⟩
      rcases f3 with f3 | f3
      · rcases e3 with e3 | e3
        · exact Or.inl (f3.trans e3)
        · exact Or.inr fun o ho hm => e3 o (f3 ▸ ho) (h2.rel _ hm)
      · exact Or.inr f3
    · rcases h2.act with f | f
      · rw [f]; exact h1.act
      · exact Or.inr f
    · have eb : b.schedulerAction = .resumeCurThread := by
        rcases h2.act with f | f
        · exact f.symm.trans e
        · rw [f] at e; cases e
      obtain ⟨x1, hx1, s1⟩ := h2.st e x (by rw [h1.cur]; exact hx)
      rw [h1.cur] at hx1
      obtain ⟨x0, hx0, s0⟩ := h1.st eb x1 hx1
      exact ⟨x0, hx0, s1.trans s0⟩

theorem DSkA.rv {σ σ' : State Unit} (h : DSkA σ σ') : RvA σ σ' :=
  ⟨h.time, h.last, h.cur, h.csc, h.cons, fun _ m => h.rel ▸ m, fun y k hy => by
    obtain ⟨y', a, b, c, d⟩ := h.sc y k hy
    exact ⟨y', a, b, c, Or.inl d⟩, Or.inl h.act, fun _ x hx => h.tcb _ _ hx, h.off, h.ctSc⟩

/-- A reply-frame step is a `DelStepA` step. -/
theorem RvA.step {σ σ' : State Unit} (h : CurScA σ) (K : RvA σ σ') : DelStepA σ σ' := by
  refine ⟨K.cur, K.time, K.last, K.csc, K.cons, K.rel, fun y' k hy => ?_, K.act, K.st, K.off, K.ctSc⟩
  obtain ⟨y, j, hyj⟩ := h
  obtain ⟨y2, h2, e1, e2, e3⟩ := K.sc y j hyj
  rw [h2] at hy
  obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj hy)
  refine ⟨y, hyj, ?_⟩
  rcases e3 with e3 | e3
  · exact Or.inl ⟨e1, e2, e3⟩
  · exact Or.inr (Or.inr ⟨e1, e2, e3⟩)

abbrev RPresA {α : Type} (m : SMonad Unit α) : Prop := PresR RvA m

theorem rv_ofSk {α : Type} {m : SMonad Unit α} (h : PresR DSkA m) : RPresA m := PresR.monoR h fun _ _ => DSkA.rv
theorem rv_ofEq {α : Type} {m : SMonad Unit α} (h : PresR (@Eq (State Unit)) m) : RPresA m := PresR.ofEq' h

theorem setReply_skA (p : ObjRef) (a : Reply) : PresR DSkA (setReply (Z := Unit) p a) := by
  intro σ r hr
  obtain ⟨y, hk, hr2⟩ := setSimpleKo_memA KernelObject.reply p a hr
  rw [hr2]
  exact DSkA.upd hk (fun y k h => by cases h) (fun y k h => by cases h) (fun x' h => by cases h)

theorem setEndpoint_skA (p : ObjRef) (a : Endpoint) : PresR DSkA (setEndpoint (Z := Unit) p a) := by
  intro σ r hr
  obtain ⟨y, hk, hr2⟩ := setSimpleKo_memA KernelObject.endpoint p a hr
  rw [hr2]
  exact DSkA.upd hk (fun y k h => by cases h) (fun y k h => by cases h) (fun x' h => by cases h)

theorem getReply_eqPresR (p : ObjRef) : PresR (@Eq (State Unit)) (getReply (Z := Unit) p) := by
  unfold getReply getSimpleKo
  refine PresR.bind (getObject_eqPres p) (fun _ => ?_)
  eqpres

theorem getEndpoint_eqPresR (p : ObjRef) : PresR (@Eq (State Unit)) (getEndpoint (Z := Unit) p) := by
  unfold getEndpoint getSimpleKo
  refine PresR.bind (getObject_eqPres p) (fun _ => ?_)
  eqpres

theorem setSchedulerAction_rvA : RPresA (setSchedulerAction (Z := Unit) .chooseNewThread) := by
  unfold setSchedulerAction
  refine PresR.modify _ fun σ => ?_
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun y k h => ⟨y, h, rfl, rfl, Or.inl rfl⟩, Or.inr rfl,
    fun e => (by cases e), CtOffA.keep rfl (Or.inr fun _ h => by cases h), CtScKA.ofEq rfl⟩

theorem tcbSchedDequeue_rvA (t : ObjRef) : RPresA (tcbSchedAction (Z := Unit) tcbSchedDequeue t) := by
  intro σ r hr
  unfold tcbSchedAction getTcbQueue setTcbQueue at hr
  obtain ⟨d, h1, hr⟩ := mem_bindA.1 hr
  have e1 : σ = d.2 := threadGet_eqPres _ _ σ d h1
  obtain ⟨pr, h2, hr⟩ := mem_bindA.1 hr
  have e2 : d.2 = pr.2 := threadGet_eqPres _ _ d.2 pr h2
  rw [← e2, ← e1] at hr
  obtain ⟨q, hq, hr⟩ := mem_bindA.1 hr
  obtain ⟨q0, hq0, hq⟩ := mem_bindA.1 hq
  obtain rfl : q0 = (σ.readyQueues, σ) := hq0
  obtain rfl : q = (σ.readyQueues d.1 pr.1, σ) := hq
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  obtain rfl : u = (tcbSchedDequeue t (σ.readyQueues d.1 pr.1), σ) := hu
  obtain rfl : r = ((), _) := hr
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun y k h => ⟨y, h, rfl, rfl, Or.inl rfl⟩, Or.inl rfl,
    fun _ x h => ⟨x, h, rfl⟩, fun h => ⟨fun d' p' hm => ?_, h.2⟩, CtScKA.ofEq rfl⟩
  dsimp only at hm
  split at hm
  · rename_i c
    obtain ⟨rfl, rfl⟩ := c
    exact h.1 _ _ (List.mem_of_mem_filter hm)
  · exact h.1 _ _ hm

theorem tcbReleaseRemove_rvA (t : ObjRef) : RPresA (tcbReleaseRemove (Z := Unit) t) := by
  unfold tcbReleaseRemove setReleaseQueue
  intro σ r hr
  obtain ⟨q, hq, hr⟩ := mem_bindA.1 hr
  obtain rfl : q = (σ.releaseQueue, σ) := hq
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  have k : RvA σ u.2 ∧ u.2.releaseQueue = σ.releaseQueue := by
    unfold NonDet.when at hu
    split at hu
    · obtain rfl : u = ((), _) := hu
      exact ⟨DSkA.rv (DSkA.of_kheap ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl), rfl⟩
    · obtain rfl : u = ((), σ) := hu
      exact ⟨PreO.refl σ, rfl⟩
  obtain ⟨w, hw, hr⟩ := mem_bindA.1 hr
  obtain rfl : w = (tcbSchedDequeue t σ.releaseQueue, u.2) := hw
  obtain rfl : r = ((), _) := hr
  refine PreO.trans k.1 ⟨rfl, rfl, rfl, rfl, rfl, fun x hx => ?_, fun y j h => ⟨y, h, rfl, rfl, Or.inl rfl⟩,
    Or.inl rfl, fun _ x h => ⟨x, h, rfl⟩, CtOffA.keep rfl (Or.inl rfl), CtScKA.ofEq rfl⟩
  change x ∈ tcbSchedDequeue t σ.releaseQueue at hx
  rw [k.2]
  unfold tcbSchedDequeue at hx
  exact List.mem_of_mem_filter hx

macro "rvres" : tactic => `(tactic|
  repeat' (first
    | exact setSchedulerAction_rvA
    | exact tcbSchedDequeue_rvA _
    | exact tcbReleaseRemove_rvA _
    | exact rv_ofSk (setReply_skA _ _)
    | exact rv_ofSk (setEndpoint_skA _ _)
    | exact rv_ofSk (setNotification_skA _ _)
    | (refine rv_ofSk ?_; apply threadSet_skA <;> intro _ <;> first | rfl | exact Or.inl rfl)
    | exact rv_ofSk (updateSchedContext_skA _ _ (fun _ => ⟨rfl, rfl, rfl⟩))
    | exact rv_ofEq (getReply_eqPresR _)
    | exact rv_ofEq (getEndpoint_eqPresR _)
    | exact rv_ofEq (getNotification_eqPres _)
    | exact rv_ofEq (getSchedContext_eqPres _)
    | exact rv_ofEq (threadGet_eqPres _ _)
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

theorem rescheduleRequired_rvA : RPresA (rescheduleRequired (Z := Unit)) := by
  intro σ r hr
  obtain ⟨Q, e, m⟩ := rescheduleRequired_shapeA hr
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun y k h => ⟨y, h, rfl, rfl, Or.inl rfl⟩, Or.inr rfl,
    fun h => (by cases h), CtOffA.resched m, CtScKA.ofEq rfl⟩

/-- Setting a thread `Inactive`. -/
theorem setInactive_rvA (t : ObjRef) : RPresA (setThreadState (Z := Unit) t .inactive) := by
  intro σ r hr
  unfold setThreadState at hr
  obtain ⟨a, ha, h2⟩ := mem_bindA.1 hr
  obtain ⟨x, hx, ea⟩ := threadSet_memA _ t ha
  unfold setThreadStateAct at h2
  obtain ⟨c, hc, h2⟩ := mem_bindA.1 h2
  obtain rfl : c = (a.2.curThread, a.2) := hc
  obtain ⟨d, hd, h2⟩ := mem_bindA.1 h2
  obtain rfl : d = (a.2.schedulerAction, a.2) := hd
  obtain ⟨e, he, h2⟩ := mem_bindA.1 h2
  obtain rfl : e = (schedulable t a.2, a.2) := he
  have hk : a.2.kheap = Function.update σ.kheap t (some (.tcb { x with tcbState := .inactive })) := by rw [ea]
  have hs : schedulable t a.2 = false := by
    unfold schedulable
    rw [decide_eq_false_iff_not]
    rintro ⟨h, -⟩
    have et : tcbsOf a.2 t = some { x with tcbState := .inactive } := by
      simp [tcbsOfKh, optMap, tcbOf, hk]
    simp [optPred, optMapSome, optMap, et, runnable] at h
  have base : ∀ τ : State Unit, τ.kheap = a.2.kheap → τ.curTime = σ.curTime →
      τ.machineState.lastMachineTime = σ.machineState.lastMachineTime → τ.curThread = σ.curThread →
      τ.curSc = σ.curSc → τ.consumedTime = σ.consumedTime → τ.releaseQueue = σ.releaseQueue →
      (τ.schedulerAction = σ.schedulerAction ∨ τ.schedulerAction = .chooseNewThread) →
      (τ.schedulerAction = .resumeCurThread → t ≠ σ.curThread) → τ.readyQueues = σ.readyQueues → RvA σ τ := by
    intro τ e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
    refine ⟨e1, e2, e3, e4, e5, fun _ h => e6 ▸ h, fun y k hy => ?_, e7, fun er x' hx' => ?_,
      CtOffA.keep e9 (e7.imp id fun c u h => by rw [c] at h; cases h),
      CtScKA.ofUpd (o' := .tcb { x with tcbState := .inactive }) (p := t) (e0.trans hk)
        (fun z e _ => ⟨x, hx, Or.inl (by rw [← KernelObject.tcb.inj e])⟩)⟩
    · have ne : σ.curSc ≠ t := fun h => by rw [h, hx] at hy; cases hy
      exact ⟨y, by rw [e0, hk, Function.update_of_ne ne]; exact hy, rfl, rfl, Or.inl rfl⟩
    · rw [e0, hk, Function.update_of_ne (e8 er).symm] at hx'
      exact ⟨x', hx', rfl⟩
  unfold NonDet.when at h2
  split at h2
  · unfold setSchedulerAction at h2
    obtain rfl : r = ((), _) := h2
    exact base _ rfl (by rw [ea]) (by rw [ea]) (by rw [ea]) (by rw [ea]) (by rw [ea]) (by rw [ea]) (Or.inr rfl)
      (fun h => by cases h) (by rw [ea])
  · rename_i hn
    obtain rfl : r = ((), a.2) := h2
    refine base _ rfl (by rw [ea]) (by rw [ea]) (by rw [ea]) (by rw [ea]) (by rw [ea]) (by rw [ea])
      (Or.inl (by rw [ea])) (fun h e => hn ?_) (by rw [ea])
    exact ⟨e.trans (by rw [ea]), h, by simp [hs]⟩

theorem testReschedule_rvA (t : ObjRef) : RPresA (testReschedule (Z := Unit) t) := by
  unfold testReschedule
  repeat' (first
    | exact rescheduleRequired_rvA
    | exact PresR.gets _
    | exact PresR.pure _
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | dsimp only)

theorem replyUnlinkTcb_rvA (t r : ObjRef) : RPresA (replyUnlinkTcb (Z := Unit) t r) := by
  unfold replyUnlinkTcb setReplyObjRef updateSkObjRef getThreadState
  refine PresR.bind (rv_ofEq (getReply_eqPresR _)) fun _ => PresR.bind (PresR.assert _) fun _ =>
    PresR.bind (rv_ofEq (threadGet_eqPres _ _)) fun _ => PresR.bind (PresR.assert _) fun _ =>
      PresR.bind ?_ fun _ => setInactive_rvA _
  exact PresR.bind (rv_ofEq (getReply_eqPresR _)) fun _ => rv_ofSk (setReply_skA _ _)

theorem tcbEpDequeue_rvA (t e : ObjRef) : RPresA (tcbEpDequeue (Z := Unit) t e) := by
  unfold tcbEpDequeue
  rvres

theorem tcbNtfnDequeue_rvA (t n : ObjRef) : RPresA (tcbNtfnDequeue (Z := Unit) t n) := by
  unfold tcbNtfnDequeue
  rvres

theorem replyRemoveTcb_rvA (t r : ObjRef) : RPresA (replyRemoveTcb (Z := Unit) t r) := by
  unfold replyRemoveTcb getThreadState setReplyObjRef updateSkObjRef getReplyObjRef
  repeat' (first
    | exact replyUnlinkTcb_rvA _ _
    | exact rv_ofSk (setReply_skA _ _)
    | exact rv_ofSk (updateSchedContext_skA _ _ (fun _ => ⟨rfl, rfl, rfl⟩))
    | exact rv_ofEq (getReply_eqPresR _)
    | exact rv_ofEq (getSchedContext_eqPres _)
    | exact rv_ofEq (threadGet_eqPres _ _)
    | exact PresR.pure _
    | exact PresR.gets _
    | exact PresR.assert _
    | refine PresR.bind ?_ (fun _ => ?_)
    | dsimp only [NonDet.liftM]
    | unfold getSkObjRef
    | split)

theorem cancelIpc_rvA (t : ObjRef) : RPresA (cancelIpc (Z := Unit) t) := by
  unfold cancelIpc getThreadState
  refine PresR.bind (rv_ofEq (threadGet_eqPres _ _)) fun s =>
    PresR.bind (rv_ofSk (threadSet_skA (fun x => { x with tcbFault := none }) (fun _ => rfl) (fun _ => Or.inl rfl) _)) fun _ => ?_
  have bc : ∀ s o, RPresA (blockedCancelIpc (Z := Unit) s t o) := fun s o => by
    unfold blockedCancelIpc getBlockingObject
    refine PresR.bind (PresR.assertOpt _) fun _ => PresR.bind (tcbEpDequeue_rvA _ _) fun _ => ?_
    cases o with
    | none =>
      dsimp only
      first | exact setInactive_rvA _ | exact PresR.bind (PresR.pure _) fun _ => setInactive_rvA _
    | some r =>
      dsimp only
      exact PresR.bind (replyUnlinkTcb_rvA _ _) fun _ => setInactive_rvA _
  cases s with
  | blockedOnSend a b => exact bc _ _
  | blockedOnReceive a b c => exact bc _ _
  | blockedOnNotification n =>
    unfold cancelSignal
    exact PresR.bind (tcbNtfnDequeue_rvA _ _) fun _ => setInactive_rvA _
  | blockedOnReply r => exact replyRemoveTcb_rvA _ _
  | _ => exact PresR.pure _

/-- The reply frame from states with `tp` outside the release queue and not the current thread. -/
def Rv'A (tp : ObjRef) (σ σ' : State Unit) : Prop := tp ∉ σ.releaseQueue → tp ≠ σ.curThread → RvA σ σ'

instance (tp : ObjRef) : PreO (Rv'A tp) where
  refl σ := fun _ _ => PreO.refl σ
  trans h1 h2 := fun n c => PreO.trans (h1 n c) (h2 (fun m => n ((h1 n c).rel _ m)) (by rw [(h1 n c).cur]; exact c))

theorem rv'_of {α : Type} {tp : ObjRef} {m : SMonad Unit α} (h : RPresA m) : PresR (Rv'A tp) m :=
  PresR.monoR h fun _ _ k _ _ => k

/-- The donation's write of the receiver's SC pointer. -/
theorem setTcbSc_rvA (tp p : ObjRef) :
    PresR (Rv'A tp) (threadSet (Z := Unit) (tcbSchedContextUpdate fun _ => some p) tp) := by
  intro σ r hr _ hc
  obtain ⟨x, hx, hr2⟩ := threadSet_memA _ tp hr
  rw [hr2]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun y k hy => ?_, Or.inl rfl, fun _ x' hx' => ?_, id,
    CtScKA.ofUpd (p := tp) rfl (fun _ _ e => absurd e.symm hc)⟩
  · have ne : σ.curSc ≠ tp := fun e => by rw [e, hx] at hy; cases hy
    exact ⟨y, by show Function.update σ.kheap tp _ σ.curSc = _; rw [Function.update_of_ne ne]; exact hy,
      rfl, rfl, Or.inl rfl⟩
  · change Function.update σ.kheap tp _ σ.curThread = _ at hx'
    rw [Function.update_of_ne hc.symm] at hx'
    exact ⟨x', hx', rfl⟩

theorem setScTcb_rvA (tp p : ObjRef) : PresR (Rv'A tp) (setScObjRef (Z := Unit) scTcbUpdate p (some tp)) := by
  intro σ r hr hn _
  unfold setScObjRef updateSchedContext at hr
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
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun z k hz => ?_, Or.inl rfl, fun _ x' hx' => ?_, id,
        CtScKA.ofUpd (p := p) rfl (fun x' e _ => by cases e)⟩
      · by_cases e : σ.curSc = p
        · rw [e, hk] at hz
          obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
          refine ⟨scTcbUpdate (fun _ => some tp) sc, by
            show Function.update σ.kheap p _ σ.curSc = _; rw [e, Function.update_self], rfl, rfl, Or.inr fun o ho => ?_⟩
          obtain rfl : tp = o := Option.some.inj ho
          exact hn
        · exact ⟨z, by show Function.update σ.kheap p _ σ.curSc = _; rw [Function.update_of_ne e]; exact hz,
            rfl, rfl, Or.inl rfl⟩
      · change Function.update σ.kheap p _ σ.curThread = _ at hx'
        by_cases e : σ.curThread = p
        · rw [e, Function.update_self] at hx'; cases hx'
        · rw [Function.update_of_ne e] at hx'; exact ⟨x', hx', rfl⟩
    | _ => exact absurd h (Set.notMem_empty _)

theorem schedContextDonate_rvA (p tp : ObjRef) : PresR (Rv'A tp) (schedContextDonate (Z := Unit) p tp) := by
  unfold schedContextDonate getScObjRef
  refine PresR.bind (rv'_of ?_) fun o => PresR.bind (rv'_of ?_) fun _ =>
    PresR.bind (setScTcb_rvA _ _) fun _ => setTcbSc_rvA _ _
  · rvres
  · refine PresR.when (PresR.bind (PresR.assertOpt _) fun f => PresR.bind (tcbSchedDequeue_rvA _) fun _ =>
      PresR.bind (tcbReleaseRemove_rvA _) fun _ => PresR.bind (rv_ofSk (threadSet_skA (tcbSchedContextUpdate fun _ => none) (fun _ => rfl) (fun _ => Or.inr rfl) _)) fun _ =>
        testReschedule_rvA _)

theorem replyRemove_rvA (c r : ObjRef) : PresR (Rv'A c) (replyRemove (Z := Unit) c r) := by
  have un : ∀ p, RPresA (replyUnlinkSc (Z := Unit) p r) := fun p => by
    unfold replyUnlinkSc setReplyObjRef updateSkObjRef
    dsimp only [NonDet.liftM]
    rvres
  unfold replyRemove getTcbObjRef
  refine PresR.bind (rv'_of (rv_ofEq (getReply_eqPresR _))) fun _ => PresR.bind (rv'_of (PresR.assert _)) fun _ =>
    PresR.bind (rv'_of (PresR.gets _)) fun o => ?_
  cases o with
  | none =>
    dsimp only
    exact rv'_of (replyUnlinkTcb_rvA _ _)
  | some p =>
    dsimp only
    have g : RPresA (NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) p)) := by
      dsimp only [NonDet.liftM]
      rvres
    exact PresR.bind (rv'_of g) fun _ => PresR.bind (rv'_of (rv_ofEq (threadGet_eqPres _ _))) fun _ =>
      PresR.bind (rv'_of (un _)) fun _ => PresR.bind (PresR.when (schedContextDonate_rvA _ _)) fun _ =>
        rv'_of (replyUnlinkTcb_rvA _ _)

theorem finBodySpec_replyA {ct : ObjRef} {m : McState} :
    FinBodySpecA fl4FinaliseCap .reply ct m (fun σ => CurScA σ ∧ RlsRunA σ ∧ SActA σ) := by
  intro c ac d σ x σ' _ hP hk hac hmem
  have ea : ∃ r b, ac = .replyCap r b := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, (show absCapA _ = ac from hac).symm⟩
  obtain ⟨r, b, rfl⟩ := ea
  change (x, σ') ∈ (NonDet.liftM (fun _ => (Cap.nullCap, Cap.nullCap))
    (NonDet.when (d = true) (do
      let tptr ← getReplyTcb (Z := Unit) r
      match tptr with
      | none => return ()
      | some tp => do
        let state ← getThreadState tp
        match state with
        | .blockedOnReply r => replyRemove tp r
        | _ => cancelIpc tp)) σ).1 at hmem
  obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 hmem
  have e3 : σ' = σ2 := (Prod.mk.inj h3).2
  subst e3
  refine RvA.step hP.1 ?_
  unfold NonDet.when at h2
  split at h2
  · obtain ⟨a1, ha1, h2⟩ := mem_bindA.1 h2
    have g : PresR (@Eq (State Unit)) (getReplyTcb (Z := Unit) r) := by
      unfold getReplyTcb
      dsimp only [NonDet.liftM]
      refine PresR.bind (getReply_eqPresR _) (fun _ => ?_)
      eqpres
    have e1 : σ = a1.2 := g σ a1 ha1
    rw [← e1] at h2
    obtain ⟨o, s1⟩ := a1
    cases o with
    | none =>
      have e : σ' = σ := (Prod.mk.inj h2).2
      rw [e]; exact PreO.refl σ
    | some tp =>
      obtain ⟨a2, ha2, h2⟩ := mem_bindA.1 h2
      have e2 : σ = a2.2 := threadGet_eqPres _ _ σ a2 ha2
      rw [← e2] at h2
      have hst : ∃ y, σ.kheap tp = some (.tcb y) ∧ a2.1 = y.tcbState := by
        unfold getThreadState threadGet at ha2
        obtain ⟨z, hz, ha3⟩ := mem_bindA.1 ha2
        change z ∈ (NonDet.assertOpt (getTcb (Z := Unit) tp σ) σ).1 at hz
        cases hg : getTcb (Z := Unit) tp σ with
        | none => rw [hg] at hz; exact absurd hz (Set.notMem_empty _)
        | some y =>
          rw [hg] at hz
          obtain rfl : z = (y, σ) := hz
          refine ⟨y, ?_, (Prod.mk.inj ha3).1⟩
          unfold getTcb readObject at hg
          cases hkh : σ.kheap tp with
          | none => rw [hkh] at hg; cases hg
          | some ko => rw [hkh] at hg; cases ko <;> simp at hg; rw [hg]
      obtain ⟨y, hy, es⟩ := hst
      obtain ⟨st, s2⟩ := a2
      dsimp only at es h2
      cases st with
      | blockedOnReply r' =>
        refine replyRemove_rvA tp r' σ _ h2 (fun hm => ?_) (fun ec => ?_)
        rotate_left
        · obtain ⟨z, hz, hc⟩ := hP.2.2.f2
          rw [← ec, hy] at hz
          obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
          rw [← es] at hc
          rcases hc with h | h | h | h <;> cases h
        obtain ⟨z, hz, hr⟩ := hP.2.1 tp hm
        rw [hy] at hz
        obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
        rw [← es] at hr; cases hr
      | _ => exact cancelIpc_rvA tp σ _ h2
  · have e : σ' = σ := (Prod.mk.inj h2).2
    rw [e]; exact PreO.refl σ

end

end Fl4ProofsA64.P3.Sched
