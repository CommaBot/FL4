/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **the spec side of Resume of a stopped thread** (`fl4TcbRestart`: `cancel_ipc`,
`Restart`, the sporadic unblock check, `sched_context_resume`, `possible_switch_to`).

* `SvKA`: what `cancel_ipc` and a non-blocked state write keep of the data `SchedValidA` and `RqDomPrio` read;
  `cancelIpc_svkA`.
* `TailSA`: what the tail keeps of the heap (everything but SC refills); `tail_tailSA`.
* `restart_sstepA`, `restart_blkOthA`: `SStepA` and `BlkOthA` of the whole `fl4TcbRestart`.
* `restart_invA`: `SInvXA` / `SIdleA` across `fl4TcbRestart` (`LoopInvA`), and `SwA` after it (dispatch restore).
* `restart_validA`: `SchedValidA` across `fl4TcbRestart`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelThrSusA
import Fl4ProofsA64.P3.Stage3WakeInvA
import Fl4ProofsA64.P3.Stage3SigSchedValidA
import Fl4ProofsA64.P3.Stage3QKeepPresA
import Fl4ProofsA64.P3.Stage3McsFrA
import Fl4ProofsA64.P3.Stage3DelXSchedValidA
import Fl4ProofsA64.P3.Stage3ScNtfnA
import Fl4ProofsA64.P3.Stage3ExitAtA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp

noncomputable section

/-! ## `cancel_ipc` and the data of `SchedValidA` -/

/-- Module docstring. -/
structure SvKA (σ σ' : State Unit) : Prop where
  rq : σ'.readyQueues = σ.readyQueues
  rls : σ'.releaseQueue = σ.releaseQueue
  cur : σ'.curThread = σ.curThread
  idle : σ'.idleThread = σ.idleThread
  act : σ'.schedulerAction = .resumeCurThread → σ.schedulerAction = .resumeCurThread
  tcb : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧
    y.tcbSchedContext = x.tcbSchedContext ∧ y.tcbPriority = x.tcbPriority ∧ y.tcbDomain = x.tcbDomain ∧
    (y.tcbState = x.tcbState ∨ BlockedTsA y.tcbState = false) ∧ (x.tcbFault = none → y.tcbFault = none)
  tcbB : ∀ p y, σ'.kheap p = some (.tcb y) → ∃ x, σ.kheap p = some (.tcb x)
  sc : ∀ p x n, σ.kheap p = some (.schedContext x n) → ∃ y, σ'.kheap p = some (.schedContext y n) ∧
    (scActive x = true → scActive y = true) ∧ y.scTcb = x.scTcb
  /-- (item 11, integration round 2) The current SC and the consumed time are kept. -/
  csc : σ'.curSc = σ.curSc
  cons : σ'.consumedTime = σ.consumedTime

instance : PreO SvKA :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl, id, fun _ x h => ⟨x, h, rfl, rfl, rfl, Or.inl rfl, id⟩, fun _ y h => ⟨y, h⟩,
    fun _ x _ h => ⟨x, h, id, rfl⟩, rfl, rfl⟩, fun {a b c} h1 h2 => by
    refine ⟨h2.rq.trans h1.rq, h2.rls.trans h1.rls, h2.cur.trans h1.cur, h2.idle.trans h1.idle,
      fun e => h1.act (h2.act e), fun p x h => ?_, fun p z h => ?_, fun p x n h => ?_, h2.csc.trans h1.csc, h2.cons.trans h1.cons⟩
    · obtain ⟨y, hy, s1, p1, d1, t1, f1⟩ := h1.tcb p x h
      obtain ⟨z, hz, s2, p2, d2, t2, f2⟩ := h2.tcb p y hy
      refine ⟨z, hz, s2.trans s1, p2.trans p1, d2.trans d1, ?_, fun e => f2 (f1 e)⟩
      rcases t2 with t2 | t2
      · rcases t1 with t1 | t1
        · exact Or.inl (t2.trans t1)
        · exact Or.inr (by rw [t2]; exact t1)
      · exact Or.inr t2
    · obtain ⟨y, hy⟩ := h2.tcbB p z h
      exact h1.tcbB p y hy
    · obtain ⟨y, hy, a1, l1⟩ := h1.sc p x n h
      obtain ⟨z, hz, a2, l2⟩ := h2.sc p y n hy
      exact ⟨z, hz, fun e => a2 (a1 e), l2.trans l1⟩⟩

/-- Replacing one object by one `SvKA` accepts. -/
theorem SvKA.upd {σ : State Unit} {p : ObjRef} {o o' : KernelObject} (hp : σ.kheap p = some o)
    (ht : ∀ x, o = .tcb x → ∃ y, o' = .tcb y ∧ y.tcbSchedContext = x.tcbSchedContext ∧
      y.tcbPriority = x.tcbPriority ∧ y.tcbDomain = x.tcbDomain ∧
      (y.tcbState = x.tcbState ∨ BlockedTsA y.tcbState = false) ∧ (x.tcbFault = none → y.tcbFault = none))
    (htb : ∀ y, o' = .tcb y → ∃ x, o = .tcb x)
    (hs : ∀ x n, o = .schedContext x n → ∃ y, o' = .schedContext y n ∧ (scActive x = true → scActive y = true) ∧
      y.scTcb = x.scTcb) :
    SvKA σ { σ with kheap := Function.update σ.kheap p (some o') } := by
  refine ⟨rfl, rfl, rfl, rfl, id, fun q x h => ?_, fun q y h => ?_, fun q x n h => ?_, rfl, rfl⟩
  · by_cases e : q = p
    · subst e; rw [hp] at h
      obtain ⟨y, rfl, r⟩ := ht x (Option.some.inj h)
      exact ⟨y, Function.update_self _ _ _, r⟩
    · exact ⟨x, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne e]; exact h, rfl, rfl, rfl,
        Or.inl rfl, id⟩
  · change Function.update σ.kheap p (some o') q = _ at h
    by_cases e : q = p
    · subst e; rw [Function.update_self] at h
      obtain ⟨x, rfl⟩ := htb y (Option.some.inj h)
      exact ⟨x, hp⟩
    · rw [Function.update_of_ne e] at h; exact ⟨y, h⟩
  · by_cases e : q = p
    · subst e; rw [hp] at h
      obtain ⟨y, rfl, r⟩ := hs x n (Option.some.inj h)
      exact ⟨y, Function.update_self _ _ _, r⟩
    · exact ⟨x, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne e]; exact h, id, rfl⟩

theorem eq_svkA {α : Type} {m : NonDet (State Unit) α} (h : PresR (@Eq (State Unit)) m) : PresR SvKA m :=
  fun σ r hr => by rw [← h σ r hr]; exact PreO.refl σ

theorem threadSet_svkA (f : Tcb → Tcb) (t : ObjRef)
    (hf : ∀ x, (f x).tcbSchedContext = x.tcbSchedContext ∧ (f x).tcbPriority = x.tcbPriority ∧
      (f x).tcbDomain = x.tcbDomain ∧ ((f x).tcbState = x.tcbState ∨ BlockedTsA (f x).tcbState = false) ∧
      (x.tcbFault = none → (f x).tcbFault = none)) :
    PresR SvKA (threadSet (Z := Unit) f t) := fun σ r hr => by
  obtain ⟨x, hx, e⟩ := threadSet_memA f t hr
  rw [e]
  exact SvKA.upd hx (fun z hz => by cases hz; exact ⟨_, rfl, hf x⟩) (fun _ _ => ⟨x, rfl⟩) (fun _ _ h => by cases h)

theorem setThreadState_svkA (t : ObjRef) (ts : ThreadState) (hts : BlockedTsA ts = false) :
    PresR SvKA (setThreadState (Z := Unit) t ts) := by
  unfold setThreadState
  refine PresR.bind (threadSet_svkA _ t fun _ => ⟨rfl, rfl, rfl, Or.inr hts, id⟩) (fun _ σ r hr => ?_)
  rw [setThreadStateAct_eq] at hr
  have e : r = ((), stsAct σ t) := hr
  rw [e]
  show SvKA σ (stsAct σ t)
  unfold stsAct
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, (fun h => nomatch h), fun _ x h => ⟨x, h, rfl, rfl, rfl, Or.inl rfl, id⟩,
      fun _ y h => ⟨y, h⟩, fun _ x _ h => ⟨x, h, id, rfl⟩, rfl, rfl⟩
  · exact PreO.refl _

theorem updateSchedContext_svkA (p : ObjRef) (f : SchedContext → SchedContext)
    (hf : ∀ x, (scActive x = true → scActive (f x) = true) ∧ (f x).scTcb = x.scTcb) : PresR SvKA (updateSchedContext (Z := Unit) p f) :=
  fun σ r hr => by
  obtain ⟨y, n, hy, e⟩ := updateSchedContext_memA p f hr
  rw [e]
  exact SvKA.upd hy (fun _ h => by cases h) (fun _ h => by cases h)
    (fun x k h => by cases h; exact ⟨_, rfl, hf y⟩)

theorem setSimpleKo_svkA {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) (v : α)
    (ht : ∀ a x, C a ≠ .tcb x) (hs : ∀ a x n, C a ≠ .schedContext x n) :
    PresR SvKA (setSimpleKo (Z := Unit) C p v) := fun σ r hr => by
  unfold setSimpleKo at hr
  obtain ⟨o, ho, hr⟩ := eqPres_mem (getObject_eqPres p) hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨_, hpi, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨ko, -, e⟩ := setObject_memA hr
  have hgo : σ.kheap p = some o := by
    have ho' : (o, σ) ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := ho
    cases hk : σ.kheap p with
    | none => rw [hk] at ho'; exact absurd ho' (Set.notMem_empty _)
    | some o' =>
      rw [hk] at ho'
      have := congrArg Prod.fst (show (o, σ) = (o', σ) from ho')
      exact congrArg some this.symm
  have hn : ∃ a, C a = o := by
    have h1 := hpi.1
    unfold partialInv at h1
    split_ifs at h1 with hu
    · obtain ⟨a, ha, -⟩ := hu
      exact ⟨a, ha⟩
    · exact absurd rfl h1
  obtain ⟨a, ea⟩ := hn
  rw [e]
  exact SvKA.upd hgo (fun x h => absurd (ea.trans h) (ht a x)) (fun y h => absurd h (ht _ y))
    (fun x n h => absurd (ea.trans h) (hs a x n))

theorem getSimpleKo_svkA {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) :
    PresR SvKA (getSimpleKo (Z := Unit) C p) := by
  refine eq_svkA ?_
  unfold getSimpleKo
  refine PresR.bind (getObject_eqPres p) (fun _ => ?_)
  eqpres

theorem getThreadState_svkA (t : ObjRef) : PresR SvKA (getThreadState (Z := Unit) t) := by
  unfold getThreadState
  exact eq_svkA (threadGet_eqPres _ t)

theorem replyUnlinkTcb_svkA (t rp : ObjRef) : PresR SvKA (replyUnlinkTcb (Z := Unit) t rp) := by
  unfold replyUnlinkTcb
  refine PresR.bind (eq_svkA (getReply_eqPres rp)) (fun _ => ?_)
  refine PresR.bind (eq_svkA (PresR.assert _)) (fun _ => ?_)
  refine PresR.bind (getThreadState_svkA t) (fun _ => ?_)
  refine PresR.bind (eq_svkA (PresR.assert _)) (fun _ => ?_)
  refine PresR.bind ?_ (fun _ => setThreadState_svkA _ _ rfl)
  unfold setReplyObjRef updateSkObjRef
  exact PresR.bind (getSimpleKo_svkA _ _) (fun _ =>
    setSimpleKo_svkA _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h))

theorem tcbEpDequeue_svkA (t p : ObjRef) : PresR SvKA (tcbEpDequeue (Z := Unit) t p) := by
  unfold tcbEpDequeue
  refine PresR.bind (getSimpleKo_svkA _ _) (fun _ => ?_)
  refine PresR.bind (eq_svkA (PresR.pure _)) (fun _ => ?_)
  refine PresR.bind (eq_svkA (PresR.assert _)) (fun _ => ?_)
  refine PresR.bind (eq_svkA (PresR.pure _)) (fun _ => ?_)
  refine PresR.bind (eq_svkA (PresR.pure _)) (fun _ => ?_)
  exact setSimpleKo_svkA _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)

theorem tcbNtfnDequeue_svkA (t p : ObjRef) : PresR SvKA (tcbNtfnDequeue (Z := Unit) t p) := by
  unfold tcbNtfnDequeue
  refine PresR.bind (getSimpleKo_svkA _ _) (fun _ => ?_)
  refine PresR.bind (eq_svkA (PresR.pure _)) (fun _ => ?_)
  refine PresR.bind (eq_svkA (PresR.assert _)) (fun _ => ?_)
  refine PresR.bind (eq_svkA (PresR.pure _)) (fun _ => ?_)
  refine PresR.bind (eq_svkA (PresR.pure _)) (fun _ => ?_)
  exact setSimpleKo_svkA _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)

theorem replyRemoveTcb_svkA (t rp : ObjRef) : PresR SvKA (replyRemoveTcb (Z := Unit) t rp) := by
  unfold replyRemoveTcb
  refine PresR.bind (getThreadState_svkA t) (fun _ => ?_)
  refine PresR.bind (eq_svkA (PresR.assert _)) (fun _ => ?_)
  refine PresR.bind (eq_svkA (PresR.gets _)) (fun so => ?_)
  cases so with
  | none => exact replyUnlinkTcb_svkA _ _
  | some p =>
    dsimp only
    refine PresR.bind (eq_svkA ?_) (fun _ => ?_)
    · unfold NonDet.liftM
      refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
      eqpres
    refine PresR.bind (eq_svkA ?_) (fun _ => ?_)
    · unfold getReplyObjRef getSkObjRef getSimpleKo
      refine PresR.bind (PresR.bind (getObject_eqPres _) (fun _ => by eqpres)) (fun _ => ?_)
      eqpres
    refine PresR.bind (eq_svkA (PresR.assert _)) (fun _ => ?_)
    refine PresR.bind (updateSchedContext_svkA _ _ fun x => ⟨id, rfl⟩) (fun _ => ?_)
    refine PresR.bind ?_ (fun _ => replyUnlinkTcb_svkA _ _)
    unfold setReplyObjRef updateSkObjRef
    exact PresR.bind (getSimpleKo_svkA _ _) (fun _ =>
      setSimpleKo_svkA _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h))

theorem blockedCancelIpc_svkA (t : ObjRef) (ts : ThreadState) (ro : Option ObjRef) :
    PresR SvKA (blockedCancelIpc (Z := Unit) ts t ro) := by
  unfold blockedCancelIpc getBlockingObject
  refine PresR.bind (eq_svkA (PresR.assertOpt _)) (fun _ => ?_)
  refine PresR.bind (tcbEpDequeue_svkA _ _) (fun _ => ?_)
  cases ro with
  | none =>
    show PresR SvKA (setThreadState t .inactive)
    exact setThreadState_svkA _ _ rfl
  | some r =>
    show PresR SvKA (replyUnlinkTcb t r >>= fun _ => setThreadState t .inactive)
    exact PresR.bind (replyUnlinkTcb_svkA _ _) (fun _ => setThreadState_svkA _ _ rfl)

theorem cancelIpc_svkA (t : ObjRef) : PresR SvKA (cancelIpc (Z := Unit) t) := by
  unfold cancelIpc
  refine PresR.bind (getThreadState_svkA t) (fun ts => ?_)
  refine PresR.bind (threadSet_svkA _ t fun _ => ⟨rfl, rfl, rfl, Or.inl rfl, fun _ => rfl⟩) (fun _ => ?_)
  cases ts <;> dsimp only <;> try exact PresR.pure _
  all_goals first
    | exact blockedCancelIpc_svkA _ _ _
    | exact replyRemoveTcb_svkA _ _
    | exact PresR.bind (tcbNtfnDequeue_svkA _ _) (fun _ => setThreadState_svkA _ _ rfl)

/-- (ruling 14:18Z item 3) **`cancel_ipc` clears the thread's fault** (`threadSet tcbFault := none` runs before the
`match`, `ipc.rs:242-245`), and the rest keeps it none (`SvKA.tcb`). -/
theorem cancelIpc_faultNoneA {σ σ' : State Unit} (t : ObjRef) (hr : ((), σ') ∈ (cancelIpc (Z := Unit) t σ).1) :
    ∀ y, σ'.kheap t = some (.tcb y) → y.tcbFault = none := by
  unfold cancelIpc at hr
  obtain ⟨ts, -, hr⟩ := eqPres_mem (by unfold getThreadState; exact threadGet_eqPres _ t) hr
  obtain ⟨⟨⟨⟩, σ1⟩, h1, h2⟩ := mem_bindA.1 hr
  obtain ⟨x, -, e1⟩ := threadSet_memA _ t h1
  have hk1 : σ1.kheap t = some (.tcb { x with tcbFault := none }) := by
    rw [show σ1 = _ from e1]; exact Function.update_self _ _ _
  have fin : ∀ {m : NonDet (State Unit) Unit}, PresR SvKA m → ((), σ') ∈ (m σ1).1 →
      ∀ y, σ'.kheap t = some (.tcb y) → y.tcbFault = none := fun hm hm1 y hy => by
    obtain ⟨y', hy', -, -, -, -, hf⟩ := (hm σ1 _ hm1).tcb t _ hk1
    rw [hy] at hy'; cases hy'; exact hf rfl
  cases ts <;> dsimp only at h2
  all_goals first
    | exact fin (PresR.pure _) h2
    | exact fin (blockedCancelIpc_svkA _ _ _) h2
    | exact fin (replyRemoveTcb_svkA _ _) h2
    | exact fin (PresR.bind (tcbNtfnDequeue_svkA _ _) (fun _ => setThreadState_svkA _ _ rfl)) h2

theorem SchedValidA.svkA {σ σ' : State Unit} (h : SchedValidA σ) (k : SvKA σ σ') : SchedValidA σ' := by
  have act : ∀ p, ScActiveAtA σ p → ScActiveAtA σ' p := fun p ⟨y, n, e, a⟩ => by
    obtain ⟨z, hz, f, -⟩ := k.sc p y n e
    exact ⟨z, n, hz, f a⟩
  have tc : ∀ t x sc, σ.kheap t = some (.tcb x) → x.tcbSchedContext = some sc → ScActiveAtA σ sc →
      ∃ y sc', σ'.kheap t = some (.tcb y) ∧ y.tcbSchedContext = some sc' ∧ ScActiveAtA σ' sc' :=
    fun t x sc e es a => by
      obtain ⟨y, hy, s, -⟩ := k.tcb t x e
      exact ⟨y, sc, hy, s.trans es, act _ a⟩
  refine ⟨fun d p t hm => ?_, fun e1 e2 => ?_, fun t y sc e1 e2 e3 => ?_, fun t ht => ?_⟩
  · rw [k.rq] at hm
    obtain ⟨⟨x, sc, e, es, a⟩, n⟩ := h.rq d p t hm
    exact ⟨tc t x sc e es a, by rw [k.rls]; exact n⟩
  · rw [k.cur, k.idle] at e2
    obtain ⟨⟨x, sc, e, es, a⟩, n⟩ := h.act (k.act e1) e2
    rw [k.cur, k.rls]
    exact ⟨tc _ x sc e es a, n⟩
  · obtain ⟨x, hx⟩ := k.tcbB t y e1
    obtain ⟨y', hy', s, -, -, st, -⟩ := k.tcb t x hx
    rw [e1] at hy'; cases hy'
    rcases st with st | st
    · exact act _ (h.blk t x sc hx (st ▸ e2) (s ▸ e3))
    · rw [st] at e2; cases e2
  · rw [k.rls] at ht
    obtain ⟨x, sc, e, es, a⟩ := h.rls t ht
    exact tc t x sc e es a

theorem RqDomPrio.svkA {σ σ' : State Unit} (h : RqDomPrio σ) (k : SvKA σ σ') : RqDomPrio σ' := by
  intro f d p x hx hm
  rw [k.rq] at hm
  obtain ⟨y, hy⟩ := k.tcbB _ x hx
  obtain ⟨x', hx', -, pr, dm, -⟩ := k.tcb _ y hy
  rw [hx] at hx'; cases hx'
  have := h f d p y hy hm
  exact ⟨this.1.trans dm.symm, this.2.trans pr.symm⟩

/-! ## The tail: only SC refills change -/

/-- Module docstring. -/
structure TailSA (σ σ' : State Unit) : Prop where
  idle : σ'.idleThread = σ.idleThread
  obj : ∀ p o, σ.kheap p = some o → (∀ y n, o ≠ .schedContext y n) → σ'.kheap p = some o
  sc : ∀ p x n, σ.kheap p = some (.schedContext x n) → ∃ y, σ'.kheap p = some (.schedContext y n) ∧
    y.scReplies = x.scReplies ∧ scActive y = scActive x ∧ y.scTcb = x.scTcb

instance : PreO TailSA :=
  ⟨fun _ => ⟨rfl, fun _ _ h _ => h, fun _ x _ h => ⟨x, h, rfl, rfl, rfl⟩⟩, fun {a b c} h1 h2 => by
    refine ⟨h2.idle.trans h1.idle, fun p o h n => h2.obj p o (h1.obj p o h n) n, fun p x n h => ?_⟩
    obtain ⟨y, hy, r1, a1, l1⟩ := h1.sc p x n h
    obtain ⟨z, hz, r2, a2, l2⟩ := h2.sc p y n hy
    exact ⟨z, hz, r2.trans r1, a2.trans a1, l2.trans l1⟩⟩

theorem TailSA.of_kheap {σ σ' : State Unit} (hi : σ'.idleThread = σ.idleThread) (hk : σ'.kheap = σ.kheap) :
    TailSA σ σ' :=
  ⟨hi, fun _ _ h _ => by rw [hk]; exact h, fun _ x _ h => ⟨x, by rw [hk]; exact h, rfl, rfl, rfl⟩⟩

theorem TailSA.sstepA {σ σ' : State Unit} (h : TailSA σ σ') : SStepA σ σ' := by
  refine ⟨h.idle, fun p x e => ⟨x, h.obj p _ e (fun _ _ c => by cases c), ⟨rfl, rfl⟩, id⟩, fun p x n e => ?_⟩
  obtain ⟨y, hy, r, -, -⟩ := h.sc p x n e
  exact ⟨y, hy, fun q hq => r ▸ hq⟩

theorem TailSA.blkOthA {σ σ' : State Unit} (t : ObjRef) (h : TailSA σ σ') : BlkOthA t σ σ' :=
  ⟨fun _ x _ e => ⟨x, h.obj _ _ e (fun _ _ c => by cases c), rfl⟩,
    fun _ x _ e => h.obj _ _ e (fun _ _ c => by cases c),
    fun _ y _ _ e m => ⟨y, h.obj _ _ e (fun _ _ c => by cases c), m⟩,
    fun _ y q _ _ e w m => ⟨y, q, h.obj _ _ e (fun _ _ c => by cases c), w, m⟩⟩

theorem eq_tailSA {α : Type} {m : NonDet (State Unit) α} (h : PresR (@Eq (State Unit)) m) : PresR TailSA m :=
  fun σ r hr => by rw [← h σ r hr]; exact PreO.refl σ

theorem updateSchedContext_tailSA (p : ObjRef) (f : SchedContext → SchedContext)
    (hf : ∀ x, (f x).scReplies = x.scReplies ∧ scActive (f x) = scActive x ∧ (f x).scTcb = x.scTcb) :
    PresR TailSA (updateSchedContext (Z := Unit) p f) := fun σ r hr => by
  obtain ⟨y, n, hy, e⟩ := updateSchedContext_memA p f hr
  rw [e]
  refine ⟨rfl, fun q o h ns => ?_, fun q x k h => ?_⟩
  · have c : q ≠ p := fun c => by rw [c, hy] at h; exact ns y n (Option.some.inj h).symm
    show Function.update σ.kheap p _ q = _
    rw [Function.update_of_ne c]; exact h
  · by_cases c : q = p
    · subst c; rw [hy] at h; cases h
      exact ⟨f y, Function.update_self _ _ _, hf y⟩
    · exact ⟨x, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne c]; exact h, rfl, rfl, rfl⟩

theorem updateRefillHd_tailSA (p : ObjRef) (f : Refill → Refill) :
    PresR TailSA (updateRefillHd (Z := Unit) p f) := by
  unfold updateRefillHd
  exact updateSchedContext_tailSA _ _ fun _ => ⟨rfl, rfl, rfl⟩

theorem mergeOverlappingRefills_tailSA (p : ObjRef) : PresR TailSA (mergeOverlappingRefills (Z := Unit) p) := by
  unfold mergeOverlappingRefills refillPopHead
  refine PresR.bind (PresR.bind (eq_tailSA ?_) (fun _ => PresR.bind (updateSchedContext_tailSA _ _ fun _ => ⟨rfl, rfl, rfl⟩)
    (fun _ => PresR.pure _))) (fun _ => updateRefillHd_tailSA _ _)
  unfold getRefillHead; exact PresR.getsThe _

theorem refillUnblockCheck_tailSA (p : ObjRef) : PresR TailSA (refillUnblockCheck (Z := Unit) p) := by
  unfold refillUnblockCheck
  refine PresR.bind (eq_tailSA ?_) (fun _ => PresR.bind (eq_tailSA (getScRefillReady_eqPres p)) (fun _ => ?_))
  · unfold isRoundRobin
    exact PresR.bind (getSchedContext_eqPres p) (fun _ => PresR.pure _)
  refine PresR.when ?_
  refine PresR.bind (PresR.gets _) (fun _ => PresR.bind (updateRefillHd_tailSA _ _) (fun _ => ?_))
  refine PresR.bind (PresR.modify _ (fun σ => TailSA.of_kheap rfl rfl)) (fun _ => ?_)
  unfold refillHeadOverlappingLoop
  exact PresR.whileLoop (fun _ => mergeOverlappingRefills_tailSA p) _

theorem ifCondRefillUnblockCheck_tailSA (o : Option ObjRef) (a b : Option Bool) :
    PresR TailSA (ifCondRefillUnblockCheck (Z := Unit) o a b) := by
  unfold ifCondRefillUnblockCheck
  cases o with
  | none => exact PresR.pure _
  | some p =>
    show PresR TailSA (_ >>= _)
    refine PresR.bind (eq_tailSA (getSchedContext_eqPres p)) (fun _ => ?_)
    refine PresR.bind (PresR.gets _) (fun _ => PresR.bind (PresR.pure _) (fun _ => ?_))
    exact PresR.when (PresR.when (refillUnblockCheck_tailSA p))

theorem tcbSchedAction_tailSA (f : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) :
    PresR TailSA (tcbSchedAction (Z := Unit) f t) := by
  unfold tcbSchedAction
  refine PresR.bind (eq_tailSA (threadGet_eqPres _ t)) (fun d => ?_)
  refine PresR.bind (eq_tailSA (threadGet_eqPres _ t)) (fun p => ?_)
  refine PresR.bind (eq_tailSA (by unfold getTcbQueue; eqpres)) (fun q => ?_)
  refine PresR.bind (eq_tailSA (PresR.pure _)) (fun _ σ r hr => ?_)
  have e : r = ((), _) := hr
  rw [e]
  exact TailSA.of_kheap rfl rfl

theorem possibleSwitchTo_tailSA (t : ObjRef) : PresR TailSA (possibleSwitchTo (Z := Unit) t) := fun σ r hr => by
  obtain ⟨q, -⟩ := possibleSwitchTo_memA t hr
  rw [q.1]
  exact TailSA.of_kheap rfl rfl

theorem postpone_tailSA (p : ObjRef) : PresR TailSA (postpone (Z := Unit) p) := by
  unfold postpone getScObjRef
  refine PresR.bind (eq_tailSA (PresR.bind (getSchedContext_eqPres p) (fun _ => by eqpres))) (fun _ => ?_)
  refine PresR.bind (eq_tailSA (PresR.assertOpt _)) (fun t => ?_)
  refine PresR.bind (tcbSchedAction_tailSA _ t) (fun _ => ?_)
  refine PresR.bind ?_ (fun _ => PresR.modify _ (fun σ => TailSA.of_kheap rfl rfl))
  unfold tcbReleaseEnqueue readyTimesAppend
  refine PresR.bind (PresR.gets _) (fun _ => ?_)
  refine PresR.bind (eq_tailSA ?_) (fun _ => ?_)
  · intro σ r hr
    exact (orderedInsert_spec _ _ _ _ hr).1.symm
  refine PresR.bind (PresR.modify _ (fun σ => TailSA.of_kheap rfl rfl)) (fun _ => ?_)
  exact PresR.when (PresR.modify _ (fun σ => TailSA.of_kheap rfl rfl))

theorem fl4GetScRefillSufficient_eqPresA (p : ObjRef) (u : Ticks) :
    PresR (@Eq (State Unit)) (fl4GetScRefillSufficient (Z := Unit) p u) := by
  unfold fl4GetScRefillSufficient; exact PresR.getsThe _

theorem fl4SchedContextResume_tailSA (p : ObjRef) : PresR TailSA (fl4SchedContextResume (Z := Unit) p) := by
  unfold fl4SchedContextResume
  refine PresR.bind (eq_tailSA (getSchedContext_eqPres p)) (fun _ => ?_)
  refine PresR.bind (eq_tailSA (PresR.assertOpt _)) (fun t => ?_)
  refine PresR.bind (PresR.gets _) (fun _ => PresR.when ?_)
  refine PresR.bind (eq_tailSA (threadGet_eqPres _ t)) (fun _ => ?_)
  refine PresR.bind (eq_tailSA (getScRefillReady_eqPres p)) (fun _ => ?_)
  refine PresR.bind (eq_tailSA (fl4GetScRefillSufficient_eqPresA p 0)) (fun _ => PresR.when ?_)
  refine PresR.bind (eq_tailSA (threadGet_eqPres _ t)) (fun d => ?_)
  refine PresR.bind (eq_tailSA (threadGet_eqPres _ t)) (fun q => ?_)
  refine PresR.bind (eq_tailSA (by unfold getTcbQueue; eqpres)) (fun _ => ?_)
  exact PresR.bind (eq_tailSA (PresR.assert _)) (fun _ => postpone_tailSA p)

theorem testPossibleSwitchTo_tailSA (t : ObjRef) : PresR TailSA (testPossibleSwitchTo (Z := Unit) t) := by
  unfold testPossibleSwitchTo
  exact PresR.bind (PresR.gets _) (fun _ => PresR.when (possibleSwitchTo_tailSA t))

/-- The tail of `fl4TcbRestart` after the `Restart` write. -/
theorem restartTail_tailSA (t : ObjRef) :
    PresR TailSA (do
      let sc ← getTcbObjRef Tcb.tcbSchedContext t
      ifSporadicCurScTestRefillUnblockCheck sc
      NonDet.maybeM fl4SchedContextResume sc
      testPossibleSwitchTo (Z := Unit) t) := by
  refine PresR.bind (eq_tailSA (by unfold getTcbObjRef; exact threadGet_eqPres _ t)) (fun sc => ?_)
  refine PresR.bind (ifCondRefillUnblockCheck_tailSA _ _ _) (fun _ => ?_)
  refine PresR.bind ?_ (fun _ => testPossibleSwitchTo_tailSA t)
  cases sc with
  | none => exact PresR.pure _
  | some p => exact fl4SchedContextResume_tailSA p

/-! ## The whole of `fl4TcbRestart` -/

/-- `fl4TcbRestart` of a stopped thread, as its three parts. -/
theorem restart_stoppedEqA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hs : ¬ runnable x.tcbState = true ∧ ¬ idle x.tcbState) :
    fl4TcbRestart (Z := Unit) t σ = (do
      cancelIpc (Z := Unit) t
      setThreadState t .restart
      let sc ← getTcbObjRef Tcb.tcbSchedContext t
      ifSporadicCurScTestRefillUnblockCheck sc
      NonDet.maybeM fl4SchedContextResume sc
      testPossibleSwitchTo t : SMonad Unit Unit) σ := by
  unfold fl4TcbRestart
  rw [nd_bind_oneSc (Notif.getThreadState_eq hk)]
  unfold Fl4Spec.NonDet.when
  rw [if_pos hs]

/-- The parts of a run of `fl4TcbRestart` of a stopped thread. -/
theorem restart_partsA {σ σ' : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hs : ¬ runnable x.tcbState = true ∧ ¬ idle x.tcbState) (hr : ((), σ') ∈ (fl4TcbRestart (Z := Unit) t σ).1) :
    ∃ σ1 σ2, ((), σ1) ∈ (cancelIpc (Z := Unit) t σ).1 ∧ ((), σ2) ∈ (setThreadState (Z := Unit) t .restart σ1).1 ∧
      ((), σ') ∈ ((do
        let sc ← getTcbObjRef Tcb.tcbSchedContext t
        ifSporadicCurScTestRefillUnblockCheck sc
        NonDet.maybeM fl4SchedContextResume sc
        testPossibleSwitchTo (Z := Unit) t : SMonad Unit Unit) σ2).1 := by
  rw [restart_stoppedEqA hk hs] at hr
  obtain ⟨⟨⟨⟩, σ1⟩, h1, hr⟩ := mem_bindA.1 hr
  obtain ⟨⟨⟨⟩, σ2⟩, h2, hr⟩ := mem_bindA.1 hr
  exact ⟨σ1, σ2, h1, h2, hr⟩

theorem restart_sstepA {σ σ' : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hs : ¬ runnable x.tcbState = true ∧ ¬ idle x.tcbState) (hr : ((), σ') ∈ (fl4TcbRestart (Z := Unit) t σ).1) :
    SStepA σ σ' := by
  obtain ⟨σ1, σ2, h1, h2, h3⟩ := restart_partsA hk hs hr
  exact PreO.trans (cancelIpc_sstepA t _ _ h1)
    (PreO.trans (setThreadState_sstepA t _ _ _ h2) (restartTail_tailSA t _ _ h3).sstepA)

theorem restart_blkOthA {σ σ' : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hs : ¬ runnable x.tcbState = true ∧ ¬ idle x.tcbState)
    (hE : ∀ e', epBlocked x.tcbState = some e' → ∃ z, σ.kheap e' = some (.endpoint z) ∧ t ∈ z.epQueue)
    (hN : ∀ n', x.tcbState = .blockedOnNotification n' → ∃ z, σ.kheap n' = some (.notification z))
    (hr : ((), σ') ∈ (fl4TcbRestart (Z := Unit) t σ).1) : BlkOthA t σ σ' := by
  obtain ⟨σ1, σ2, h1, h2, h3⟩ := restart_partsA hk hs hr
  exact PreO.trans (cancelIpc_blkOthA hk hE hN h1)
    (PreO.trans (setThreadState_blkOthA t _ _ _ h2) ((restartTail_tailSA t _ _ h3).blkOthA t))

/-- Setting a thread that is not current or idle `Restart`. -/
theorem setRestart_invA {σ σ' : State Unit} {m : McState} {n : Nat} {t : ObjRef} {x : Tcb}
    (h : LoopInvA σ m n) (hk : σ.kheap t = some (.tcb x)) (htc : t ≠ σ.curThread) (hti : t ≠ σ.idleThread)
    (hidles : ∀ c < n, m.idleThreadOf c ≠ t) (hfn : x.tcbFault = none)
    (hr : ((), σ') ∈ (setThreadState (Z := Unit) t .restart σ).1) :
    LoopInvA σ' m n ∧ σ' = stUpdA σ t x .restart := by
  rw [setThreadState_eq _ hk] at hr
  have e : σ' = stsAct (updK σ t (.tcb { x with tcbState := .restart })) t := congrArg Prod.snd hr
  have e' : stsAct (updK σ t (.tcb { x with tcbState := .restart })) t = stUpdA σ t x .restart := by
    unfold stsAct
    rw [if_neg (fun c => htc c.1)]
    rfl
  rw [e'] at e
  subst e
  refine ⟨{ sinv := h.sinv.stateA hk hti (Or.inl rfl) (Or.inl rfl) (fun c => by cases c) (fun hf => absurd hfn hf)
            sidle := h.sidle.stUpdA hk hidles
            sact := { f1 := fun u c => h.sact.f1 u c
                      f2 := by
                        obtain ⟨z, hz, hz'⟩ := h.sact.f2
                        exact ⟨z, (Function.update_of_ne htc.symm _ _).trans hz, hz'⟩ } }, rfl⟩

/-- **`sched_context_resume` (FL4's)** keeps the loop invariants. -/
theorem fl4SchedContextResume_stepA {m : McState} {n : Nat} (p : ObjRef) {σ : State Unit} (h : LoopInvA σ m n)
    (hz : ∀ y k t' x', σ.kheap p = some (.schedContext y k) → y.scTcb = some t' → σ.kheap t' = some (.tcb x') →
      x'.tcbSchedContext = some σ.curSc → σ.consumedTime = 0)
    {r : Unit × State Unit} (hr : r ∈ (fl4SchedContextResume (Z := Unit) p σ).1) : RStepA m n σ r.2 := by
  unfold fl4SchedContextResume at hr
  obtain ⟨sc, hsc, hr⟩ := eqPres_mem (getSchedContext_eqPres p) hr
  obtain ⟨-, k, hk⟩ := getSchedContext_mem hsc
  obtain ⟨tp, htp, hr⟩ := eqPres_mem (PresR.assertOpt sc.scTcb) hr
  have etp : sc.scTcb = some tp := by
    have : (tp, σ) ∈ (NonDet.assertOpt sc.scTcb σ).1 := htp
    cases e : sc.scTcb with
    | none => rw [e] at this; exact absurd this (Set.notMem_empty _)
    | some a =>
      rw [e] at this
      exact congrArg some (congrArg Prod.fst (show (tp, σ) = (a, σ) from this)).symm
  obtain ⟨sched, hs, hr⟩ := eqPres_mem (PresR.gets _) hr
  have es : sched = schedulable tp σ := congrArg Prod.fst (show (sched, σ) = (schedulable tp σ, σ) from hs)
  have refl : r = ((), σ) → RStepA m n σ r.2 := fun e => by rw [e]; exact RStepA.refl h
  unfold NonDet.when at hr
  split_ifs at hr with hsch
  · obtain ⟨ts, -, hr⟩ := eqPres_mem (threadGet_eqPres _ tp) hr
    obtain ⟨ready, -, hr⟩ := eqPres_mem (getScRefillReady_eqPres p) hr
    obtain ⟨suff, -, hr⟩ := eqPres_mem (fl4GetScRefillSufficient_eqPresA p 0) hr
    split_ifs at hr with hc
    · obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ tp) hr
      obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ tp) hr
      obtain ⟨q, -, hr⟩ := eqPres_mem (by unfold getTcbQueue; eqpres : PresR (@Eq (State Unit))
        (getTcbQueue (Z := Unit) d pr)) hr
      obtain ⟨-, -, hr⟩ := eqPres_mem (PresR.assert _) hr
      refine postpone_stepA p h (fun y k' t' hy ht' => ?_) hr
      rw [hk] at hy
      cases hy
      rw [etp] at ht'
      cases ht'
      obtain ⟨-, -, x1, hx1, hrun1⟩ := schedulable_actA (by rw [← es]; exact hsch)
      exact ⟨x1, hx1, hrun1, fun e => hz _ k _ x1 hk etp hx1 e⟩
    · exact refl hr
  · exact refl hr

/-- **`SInvXA ∧ SIdleA` across `fl4TcbRestart` of a stopped thread** (module docstring). -/
theorem restart_invA {σ σ' : State Unit} {m : McState} {n : Nat} {t : ObjRef} {x : Tcb}
    (h : LoopInvA σ m n) (ns : NoSwA σ) (hk : σ.kheap t = some (.tcb x))
    (hs : ¬ runnable x.tcbState = true ∧ ¬ idle x.tcbState)
    (hE : ∀ e', epBlocked x.tcbState = some e' → ∃ z, σ.kheap e' = some (.endpoint z) ∧ t ∈ z.epQueue)
    (hN : ∀ n', x.tcbState = .blockedOnNotification n' → ∃ z, σ.kheap n' = some (.notification z))
    (hrep : RepOKA σ t) (htc : t ≠ σ.curThread) (hti : t ≠ σ.idleThread) (hidles : ∀ c < n, m.idleThreadOf c ≠ t)
    (hlink : ∀ p, x.tcbSchedContext = some p → ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y.scTcb = some t)
    (hzc : x.tcbSchedContext = some σ.curSc → σ.consumedTime = 0)
    (hr : ((), σ') ∈ (fl4TcbRestart (Z := Unit) t σ).1) : LoopInvA σ' m n ∧ Sched.SwA σ' := by
  obtain ⟨σ1, σ2, h1, h2, h3⟩ := restart_partsA hk hs hr
  obtain ⟨I1, N1⟩ := cancelIpc_invA h ns hk hE hN hrep h1
  have S1 := cancelIpc_svkA t _ _ h1
  obtain ⟨y, hy, -⟩ := S1.tcb _ _ hk
  obtain ⟨I2, e2⟩ := setRestart_invA I1 hy (by rw [S1.cur]; exact htc) (by rw [S1.idle]; exact hti) hidles
    (cancelIpc_faultNoneA t h1 y hy) h2
  have c2 : σ2.curThread = σ.curThread := by rw [e2]; exact S1.cur
  have N2 : NoSwA σ2 := fun u => by rw [e2]; exact N1 u
  have i2 : σ2.idleThread = σ.idleThread := by rw [e2]; exact S1.idle
  have S2 : SvKA σ σ2 := PreO.trans S1 (setThreadState_svkA t .restart rfl _ _ h2)
  obtain ⟨y2, hy2, ysc2, -⟩ := S2.tcb _ _ hk
  obtain ⟨sc, hsc, h3⟩ := eqPres_mem (by unfold getTcbObjRef; exact threadGet_eqPres _ t) h3
  have esc : sc = x.tcbSchedContext := by
    have e : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t σ2 = ({(y2.tcbSchedContext, σ2)}, False) :=
      threadGet_eqSc _ hy2
    rw [e] at hsc
    exact (congrArg Prod.fst (show (sc, σ2) = (y2.tcbSchedContext, σ2) from hsc)).trans ysc2
  obtain ⟨⟨⟨⟩, σ3⟩, h4, h3⟩ := mem_bindA.1 h3
  have R3 : RefK σ2 σ3 := ifCondRefillUnblockCheck_refK _ _ _ _ _ h4
  have I3 := I2.refK R3
  have c3 : σ3.curThread = σ2.curThread := by rw [R3.1]
  have i3 : σ3.idleThread = σ2.idleThread := by rw [R3.1]
  obtain ⟨⟨⟨⟩, σ4⟩, h5, h3⟩ := mem_bindA.1 h3
  have R4 : RStepA m n σ3 σ4 := by
    cases sc with
    | none =>
      have e : ((), σ4) = ((), σ3) := h5
      cases e; exact RStepA.refl I3
    | some p =>
      refine fl4SchedContextResume_stepA p I3 (fun y' k' t' x' hy' ht' hx' hxs => ?_) h5
      obtain ⟨w, k, hw, l⟩ := hlink p esc.symm
      obtain ⟨w2, hw2, -, l2⟩ := S2.sc p w k hw
      obtain ⟨w3, hw3, g3⟩ := (R3.2.1 p).scF hw2
      rw [hw3] at hy'
      cases hy'
      have et : t' = t := Option.some.inj (ht'.symm.trans (g3.1.trans (l2.trans l)))
      subst et
      obtain ⟨xb, hxb, g⟩ := (R3.2.1 t').tcbB hx'
      rw [hy2] at hxb
      cases hxb
      have e1 : x'.tcbSchedContext = x.tcbSchedContext := g.2.1.trans ysc2
      have hc3 : σ3.curSc = σ.curSc := by rw [R3.1]; exact S2.csc
      rw [hc3, e1] at hxs
      have hn3 : σ3.consumedTime = σ.consumedTime := by rw [R3.1]; exact S2.cons
      rw [hn3]
      exact hzc hxs
  unfold testPossibleSwitchTo at h3
  obtain ⟨b, hb, h3⟩ := eqPres_mem (PresR.gets _) h3
  have eb : b = schedulable t σ4 := congrArg Prod.fst (show (b, σ4) = (schedulable t σ4, σ4) from hb)
  unfold NonDet.when at h3
  split_ifs at h3 with hsch
  · have hsc : schedulable t σ4 = true := by rw [← eb]; exact hsch
    obtain ⟨z, hz⟩ := schedulable_tcbA hsc
    have hz' : runnable z.tcbState = true := by
      have h2t : σ2.kheap t = some (.tcb { y with tcbState := .restart }) := by
        rw [e2]; exact Function.update_self _ _ _
      obtain ⟨w, hw, ew⟩ := (R3.2.1 t).tcbF h2t
      obtain ⟨v, hv, ev⟩ := R4.st t w hw
      rw [hz] at hv; cases hv
      rw [ev, ew.1]; rfl
    have c4 : σ4.curThread = σ.curThread := R4.cur.trans (c3.trans c2)
    have i4 : σ4.idleThread = σ.idleThread := R4.idle.trans (i3.trans i2)
    have N4 : NoSwA σ4 := R4.ns (R3.noSwA N2)
    exact ⟨(R4.inv.possibleSwitch ⟨by rw [c4]; exact htc, hidles, z, hz, hz'⟩ (by rw [i4]; exact hti) h3).1,
      Sched.possibleSwitchTo_swa t σ4 ⟨fun u e => absurd e (N4 u), hsc⟩ _ h3⟩
  · have e : ((), σ') = ((), σ4) := h3
    cases e; exact ⟨R4.inv, fun u e => absurd e (R4.ns (R3.noSwA N2) u)⟩

/-- **`sched_context_resume` (FL4's) keeps `FIA`** when its thread is not the current one and `t`'s bound SC is
active before it; `BoundActive t` is kept. -/
theorem fl4SchedContextResume_fiaA (p t : ObjRef) {σ : State Unit} (h : FIA σ) (D : RqDomPrio σ)
    (B : BoundActive t σ) (hne : ScThCurNe p σ) {r : Unit × State Unit}
    (hr : r ∈ (fl4SchedContextResume (Z := Unit) p σ).1) : FIA r.2 ∧ BoundActive t r.2 := by
  unfold fl4SchedContextResume at hr
  obtain ⟨sc, hsc, hr⟩ := eqPres_mem (getSchedContext_eqPres p) hr
  obtain ⟨-, k, hk⟩ := getSchedContext_mem hsc
  obtain ⟨tp, htp, hr⟩ := eqPres_mem (PresR.assertOpt sc.scTcb) hr
  have etp : sc.scTcb = some tp := by
    have : (tp, σ) ∈ (NonDet.assertOpt sc.scTcb σ).1 := htp
    cases e : sc.scTcb with
    | none => rw [e] at this; exact absurd this (Set.notMem_empty _)
    | some a =>
      rw [e] at this
      exact congrArg some (congrArg Prod.fst (show (tp, σ) = (a, σ) from this)).symm
  obtain ⟨sched, hs, hr⟩ := eqPres_mem (PresR.gets _) hr
  have es : sched = schedulable tp σ := congrArg Prod.fst (show (sched, σ) = (schedulable tp σ, σ) from hs)
  have refl : r = ((), σ) → FIA r.2 ∧ BoundActive t r.2 := fun e => by rw [e]; exact ⟨h, B⟩
  unfold NonDet.when at hr
  split_ifs at hr with hsch
  · obtain ⟨ts, -, hr⟩ := eqPres_mem (threadGet_eqPres _ tp) hr
    obtain ⟨ready, -, hr⟩ := eqPres_mem (getScRefillReady_eqPres p) hr
    obtain ⟨suff, -, hr⟩ := eqPres_mem (fl4GetScRefillSufficient_eqPresA p 0) hr
    split_ifs at hr with hc
    · obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ tp) hr
      obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ tp) hr
      obtain ⟨q, -, hr⟩ := eqPres_mem (by unfold getTcbQueue; eqpres : PresR (@Eq (State Unit))
        (getTcbQueue (Z := Unit) d pr)) hr
      obtain ⟨-, -, hr⟩ := eqPres_mem (PresR.assert _) hr
      have ha := (schedulable_actA (by rw [← es]; exact hsch)).1
      refine postpone_fia p (BoundActive t)
        (fun τ τ' hk' _ b x s e es' => ?_) σ ⟨h, D, B, fun y k' t' hy ht' => ?_, hne⟩ r hr
      · rw [hk'] at e
        obtain ⟨x0, s0, e0, es0, y0, k0, ey0, a0⟩ := b x s e es'
        exact ⟨x0, s0, by rw [hk']; exact e0, es0, y0, k0, by rw [hk']; exact ey0, a0⟩
      · rw [hk] at hy; cases hy
        rw [etp] at ht'; cases ht'
        exact ha
    · exact refl hr
  · exact refl hr

/-- **`SchedValidA` across `fl4TcbRestart` of a stopped thread** (module docstring): the thread's bound SC is active
and names it back. -/
theorem restart_validA {σ σ' : State Unit} {t : ObjRef} {x : Tcb} (h : SchedValidA σ) (D : RqDomPrio σ)
    (hk : σ.kheap t = some (.tcb x)) (hs : ¬ runnable x.tcbState = true ∧ ¬ idle x.tcbState) (htc : t ≠ σ.curThread)
    (hact : ∀ p y k, x.tcbSchedContext = some p → σ.kheap p = some (.schedContext y k) → scActive y = true)
    (hlink : ∀ p, x.tcbSchedContext = some p → ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y.scTcb = some t)
    (hr : ((), σ') ∈ (fl4TcbRestart (Z := Unit) t σ).1) : SchedValidA σ' := by
  obtain ⟨σ1, σ2, h1, h2, h3⟩ := restart_partsA hk hs hr
  have S2 : SvKA σ σ2 := PreO.trans (cancelIpc_svkA t _ _ h1) (setThreadState_svkA t .restart rfl _ _ h2)
  have V2 := h.svkA S2
  have D2 : RqDomPrio σ2 := RqDomPrio.svkA D S2
  obtain ⟨y, hy, ysc, -⟩ := S2.tcb _ _ hk
  obtain ⟨sc, hsc, h3⟩ := eqPres_mem (by unfold getTcbObjRef; exact threadGet_eqPres _ t) h3
  have esc : sc = x.tcbSchedContext := by
    have e : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t σ2 = ({(y.tcbSchedContext, σ2)}, False) :=
      threadGet_eqSc _ hy
    rw [e] at hsc
    exact (congrArg Prod.fst (show (sc, σ2) = (y.tcbSchedContext, σ2) from hsc)).trans ysc
  obtain ⟨⟨⟨⟩, σ3⟩, h4, h3⟩ := mem_bindA.1 h3
  have R3 : RefK σ2 σ3 := ifCondRefillUnblockCheck_refK _ _ _ _ _ h4
  have T3 : TailSA σ2 σ3 := ifCondRefillUnblockCheck_tailSA _ _ _ _ _ h4
  have V3 := V2.refKA R3
  have D3 : RqDomPrio σ3 := fun f d p z hz hm => by
    rw [show σ3.readyQueues = σ2.readyQueues by rw [R3.1]] at hm
    obtain ⟨w, hw, -⟩ := (R3.2.1 f).tcbB hz
    have e := T3.obj f _ hw (fun _ _ c => by cases c)
    rw [hz] at e; cases e
    exact D2 f d p z hw hm
  have link3 : ∀ p, x.tcbSchedContext = some p → ∃ w k, σ3.kheap p = some (.schedContext w k) ∧
      w.scTcb = some t ∧ scActive w = true := fun p ex => by
    obtain ⟨w, k, hw, l⟩ := hlink p ex
    obtain ⟨w2, hw2, a2, l2⟩ := S2.sc p w k hw
    obtain ⟨w3, hw3, -, a3, l3⟩ := T3.sc p w2 k hw2
    exact ⟨w3, k, hw3, l3.trans (l2.trans l), a3.trans (a2 (hact p w k ex hw))⟩
  have B3 : BoundActive t σ3 := fun z p ez es => by
    have e := T3.obj t _ hy (fun _ _ c => by cases c)
    rw [ez] at e
    have ez' : z = y := KernelObject.tcb.inj (Option.some.inj e)
    subst ez'
    obtain ⟨w, k, hw, -, a⟩ := link3 p (ysc ▸ es)
    exact ⟨z, p, ez, es, w, k, hw, a⟩
  obtain ⟨⟨⟨⟩, σ4⟩, h5, h3⟩ := mem_bindA.1 h3
  have F4 : FIA σ4 ∧ BoundActive t σ4 := by
    cases sc with
    | none =>
      have e : ((), σ4) = ((), σ3) := h5
      cases e; exact ⟨Sched.FIA.ofValid V3, B3⟩
    | some p =>
      refine fl4SchedContextResume_fiaA p t (Sched.FIA.ofValid V3) D3 B3 (fun w k t' hw ht' => Or.inl ?_) h5
      obtain ⟨v, kv, hv, l, -⟩ := link3 p esc.symm
      rw [hv] at hw; cases hw
      rw [l] at ht'
      rw [← Option.some.inj ht', show σ3.curThread = σ2.curThread by rw [R3.1], S2.cur]
      exact htc.symm
  unfold testPossibleSwitchTo at h3
  obtain ⟨b, -, h3⟩ := eqPres_mem (PresR.gets _) h3
  unfold NonDet.when at h3
  split_ifs at h3
  · exact (possibleSwitchTo_fia' t (fun _ => True) (fun _ _ h => h) (fun _ _ h => h) σ4
      ⟨F4.1, F4.2, trivial⟩ _ h3).1.toValid
  · have e : ((), σ') = ((), σ4) := h3
    cases e; exact F4.1.toValid

end

end Fl4ProofsA64.P3
