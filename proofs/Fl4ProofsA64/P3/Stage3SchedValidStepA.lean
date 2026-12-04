/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8): **F8 across the schedule exit, template, step 1: the leaves, `awaken`,
`checkDomainTime`**.

`FIA σ` is `SchedValidA σ` split as `SchedValidB σ` and F8(d) (every release-queue thread has
an active SC; `SchedValidA.rls` since record edit #6). Hoare triples (`P3/Stage3SchedHoareA`) show that `FIA` is kept by the queue primitives and by the first
steps of `fl4Schedule`:

* `HT.tcbSchedAction_ready`: a ready-queue write adds only a thread with an active SC outside the release queue
  (`tcbSchedEnqueue`: the enqueued thread, from a pre-condition; `tcbSchedDequeue`: nothing);
* `tcbReleaseRemove_fia`; `rescheduleRequired_fia` (its enqueue is under `schedulable`); `possibleSwitchTo_fia` (its
  guard leaves the release queue and the SC is `schedulable`-free: the caller supplies `ActTcbA`);
* `tcbReleaseDequeue_fia`, `awaken_fia` (the loop), `checkDomainTime_fia`.

Named premises: the active SC of a `possibleSwitchTo` target is a hypothesis of the
caller (F8(c) captured before the state write for the IPC lines; F8(d) for the release queue).
-/
import Fl4ProofsA64.P3.Stage3SchedHoareA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Classical

noncomputable section

/-- **F8 stated on the current thread's own SC** (an invariant across the schedule's intermediate states, where
`σ.curSc` lags the current thread): `SchedValidA` with `act` about `cur`'s bound SC. At the end of the schedule
`curSc` is that SC. `SchedValidB.toA` gives the record's form. -/
structure SchedValidB (σ : State Unit) : Prop where
  rq : ∀ d p t, t ∈ σ.readyQueues d p → ActTcbA σ t ∧ t ∉ σ.releaseQueue
  act : σ.schedulerAction = .resumeCurThread → σ.curThread ≠ σ.idleThread →
    ActTcbA σ σ.curThread ∧ σ.curThread ∉ σ.releaseQueue
  blk : ∀ t x sc, σ.kheap t = some (.tcb x) → BlockedTsA x.tcbState = true → x.tcbSchedContext = some sc →
    ScActiveAtA σ sc

/-- **F8 with F8(d)**. -/
def FIA (σ : State Unit) : Prop := SchedValidB σ ∧ ∀ t ∈ σ.releaseQueue, ActTcbA σ t

/-- `SchedValidB` with the release-queue clause (F8(d), `FIA`'s second part) is the record's F8 (`SchedValidA`,
record edit #6: `act` is on the current thread's own SC). -/
theorem SchedValidB.toA {σ : State Unit} (h : SchedValidB σ) (hr : ∀ t ∈ σ.releaseQueue, ActTcbA σ t) :
    SchedValidA σ :=
  ⟨h.rq, h.act, h.blk, hr⟩

/-- **The record's F8 gives `FIA`** (the converse of `SchedValidB.toA`): `exit_spec`'s start premise from
`JStage3A.schedValid`. -/
theorem SchedValidA.toFIA {σ : State Unit} (h : SchedValidA σ) : FIA σ :=
  ⟨⟨h.rq, h.act, h.blk⟩, h.rls⟩

theorem ActTcbA.ofKh {σ σ' : State Unit} {t : ObjRef} (hk : σ'.kheap = σ.kheap) (h : ActTcbA σ t) : ActTcbA σ' t :=
  let ⟨x, sc, e1, e2, y, k, e3, e4⟩ := h
  ⟨x, sc, by rw [hk]; exact e1, e2, y, k, by rw [hk]; exact e3, e4⟩

/-- `SchedValidA` across a state update that keeps the heap, the ready queues, the action, the current thread / SC and
shrinks the release queue. -/
theorem SchedValidB.ofRelSub {σ σ' : State Unit} (h : SchedValidB σ) (hk : σ'.kheap = σ.kheap)
    (hq : σ'.readyQueues = σ.readyQueues) (hr : ∀ t ∈ σ'.releaseQueue, t ∈ σ.releaseQueue)
    (ha : σ'.schedulerAction = σ.schedulerAction) (hc : σ'.curThread = σ.curThread)
    (hi : σ'.idleThread = σ.idleThread) (hs : σ'.curSc = σ.curSc) : SchedValidB σ' := by
  have act : ∀ p, ScActiveAtA σ p → ScActiveAtA σ' p := fun p ⟨y, k, e, a⟩ => ⟨y, k, by rw [hk]; exact e, a⟩
  refine ⟨fun d p t hm => ?_, fun e1 e2 => ?_, fun t x sc e1 e2 e3 => ?_⟩
  · rw [hq] at hm
    obtain ⟨⟨x, sc, e, es, a⟩, n⟩ := h.rq d p t hm
    exact ⟨⟨x, sc, by rw [hk]; exact e, es, act _ a⟩, fun hm' => n (hr t hm')⟩
  · rw [ha] at e1
    rw [hc, hi] at e2
    obtain ⟨a, n⟩ := h.act e1 e2
    rw [hc]
    exact ⟨a.ofKh hk, fun hm' => n (hr _ hm')⟩
  · rw [hk] at e1
    exact act _ (h.blk t x sc e1 e2 e3)

theorem FIA.ofRelSub {σ σ' : State Unit} (h : FIA σ) (hk : σ'.kheap = σ.kheap)
    (hq : σ'.readyQueues = σ.readyQueues) (hr : ∀ t ∈ σ'.releaseQueue, t ∈ σ.releaseQueue)
    (ha : σ'.schedulerAction = σ.schedulerAction) (hc : σ'.curThread = σ.curThread)
    (hi : σ'.idleThread = σ.idleThread) (hs : σ'.curSc = σ.curSc) : FIA σ' :=
  ⟨h.1.ofRelSub hk hq hr ha hc hi hs, fun t ht => (h.2 t (hr t ht)).ofKh hk⟩

/-- A scalar-field update (`reprogramTimer`, `curSc`-free ones): `FIA` is kept. -/
theorem FIA.ofSame {σ σ' : State Unit} (h : FIA σ) (hk : σ'.kheap = σ.kheap)
    (hq : σ'.readyQueues = σ.readyQueues) (hr : σ'.releaseQueue = σ.releaseQueue)
    (ha : σ'.schedulerAction = σ.schedulerAction) (hc : σ'.curThread = σ.curThread)
    (hi : σ'.idleThread = σ.idleThread) (hs : σ'.curSc = σ.curSc) : FIA σ' :=
  h.ofRelSub hk hq (fun t ht => by rw [hr] at ht; exact ht) ha hc hi hs

/-- The ready queues replaced by a family whose threads are old members or have an active SC outside the release
queue. -/
theorem FIA.updRq {σ : State Unit} (h : FIA σ) (f : Domain → Priority → List ObjRef)
    (hmem : ∀ d p t, t ∈ f d p → t ∈ σ.readyQueues d p ∨ (ActTcbA σ t ∧ t ∉ σ.releaseQueue)) :
    FIA { σ with readyQueues := f } := by
  refine ⟨⟨fun d p t hm => ?_, h.1.act, h.1.blk⟩, h.2⟩
  rcases hmem d p t hm with m | ⟨⟨x, sc, e, es, a⟩, n⟩
  · exact h.1.rq d p t m
  · exact ⟨⟨x, sc, e, es, a⟩, n⟩

namespace HT

theorem setTcbQueue {P : State Unit → Prop} (R : State Unit → Prop)
    (hR : ∀ σ f, R σ → R { σ with readyQueues := f }) (d : Domain) (p : Priority) (q : ReadyQueue)
    (h : ∀ σ, P σ → FIA σ ∧ R σ ∧ ∀ t ∈ q, t ∈ σ.readyQueues d p ∨ (ActTcbA σ t ∧ t ∉ σ.releaseQueue)) :
    HT P (setTcbQueue (Z := Unit) d p q) (fun _ σ => FIA σ ∧ R σ) := by
  unfold Fl4SpecA64.setTcbQueue
  refine HT.modify _ fun σ hσ => ?_
  obtain ⟨hI, hr, hq⟩ := h σ hσ
  refine ⟨hI.updRq _ fun d' p' t hm => ?_, hR σ _ hr⟩
  by_cases e : d' = d ∧ p' = p
  · rw [if_pos e] at hm
    rw [e.1, e.2]; exact hq t hm
  · rw [if_neg e] at hm; exact Or.inl hm

theorem schedAction {P : State Unit → Prop} (R : State Unit → Prop)
    (hR : ∀ σ f, R σ → R { σ with readyQueues := f }) (action : ObjRef → List ObjRef → List ObjRef) (t : ObjRef)
    (h : ∀ σ, P σ → FIA σ ∧ R σ ∧ ∀ q, ∀ t' ∈ action t q, t' ∈ q ∨ (ActTcbA σ t' ∧ t' ∉ σ.releaseQueue)) :
    HT P (tcbSchedAction (Z := Unit) action t) (fun _ σ => FIA σ ∧ R σ) := by
  unfold Fl4SpecA64.tcbSchedAction
  refine HT.bind (Q := fun _ σ => P σ) (HT.threadGet _ t fun σ hσ x hx => hσ) fun d => ?_
  refine HT.bind (Q := fun _ σ => P σ) (HT.threadGet _ t fun σ hσ x hx => hσ) fun p => ?_
  unfold Fl4SpecA64.getTcbQueue
  refine HT.bind (Q := fun q σ => P σ ∧ q = σ.readyQueues d p)
    (HT.bind (Q := fun qs σ => P σ ∧ qs = σ.readyQueues) (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun qs =>
      HT.pure _ fun σ hσ => ⟨hσ.1, by rw [hσ.2]⟩) fun queue => ?_
  refine HT.bind (Q := fun q' σ => P σ ∧ queue = σ.readyQueues d p ∧ q' = action t queue)
    (HT.pure _ fun σ hσ => ⟨hσ.1, hσ.2, rfl⟩) fun queue' => ?_
  refine HT.setTcbQueue (P := fun σ => P σ ∧ queue = σ.readyQueues d p ∧ queue' = action t queue) R hR d p queue'
    fun σ hσ => ?_
  obtain ⟨hP, hq, hq'⟩ := hσ
  obtain ⟨hI, hr, ha⟩ := h σ hP
  refine ⟨hI, hr, fun t' ht' => ?_⟩
  rw [hq'] at ht'
  rcases ha queue t' ht' with m | m
  · rw [hq] at m; exact Or.inl m
  · exact Or.inr m

theorem enq (t : ObjRef) (R : State Unit → Prop) (hR : ∀ σ f, R σ → R { σ with readyQueues := f }) :
    HT (fun σ => FIA σ ∧ R σ ∧ ActTcbA σ t ∧ t ∉ σ.releaseQueue) (tcbSchedAction (Z := Unit) tcbSchedEnqueue t)
      (fun _ σ => FIA σ ∧ R σ) :=
  HT.schedAction R hR _ t fun σ hσ => ⟨hσ.1, hσ.2.1, fun q t' ht' => by
    unfold tcbSchedEnqueue at ht'
    by_cases hm : t ∉ q
    · rw [if_pos hm] at ht'
      rcases List.mem_cons.1 ht' with e | m
      · rw [e]; exact Or.inr ⟨hσ.2.2.1, hσ.2.2.2⟩
      · exact Or.inl m
    · rw [if_neg hm] at ht'; exact Or.inl ht'⟩

theorem app (t : ObjRef) (R : State Unit → Prop) (hR : ∀ σ f, R σ → R { σ with readyQueues := f }) :
    HT (fun σ => FIA σ ∧ R σ ∧ ActTcbA σ t ∧ t ∉ σ.releaseQueue) (tcbSchedAction (Z := Unit) tcbSchedAppend t)
      (fun _ σ => FIA σ ∧ R σ) :=
  HT.schedAction R hR _ t fun σ hσ => ⟨hσ.1, hσ.2.1, fun q t' ht' => by
    unfold tcbSchedAppend at ht'
    by_cases hm : t ∉ q
    · rw [if_pos hm] at ht'
      rcases List.mem_append.1 ht' with m | e
      · exact Or.inl m
      · rw [List.mem_singleton.1 e]; exact Or.inr ⟨hσ.2.2.1, hσ.2.2.2⟩
    · rw [if_neg hm] at ht'; exact Or.inl ht'⟩

theorem deq (t : ObjRef) (R : State Unit → Prop) (hR : ∀ σ f, R σ → R { σ with readyQueues := f }) :
    HT (fun σ => FIA σ ∧ R σ) (tcbSchedAction (Z := Unit) tcbSchedDequeue t) (fun _ σ => FIA σ ∧ R σ) :=
  HT.schedAction R hR _ t fun σ hσ => ⟨hσ.1, hσ.2, fun q t' ht' => Or.inl (List.mem_filter.1 ht').1⟩

theorem tcbReleaseRemove (t : ObjRef) (R : State Unit → Prop) (hr : ∀ σ f, R σ → R { σ with releaseQueue := f })
    (hp : ∀ σ b, R σ → R { σ with reprogramTimer := b }) :
    HT (fun σ => FIA σ ∧ R σ) (tcbReleaseRemove (Z := Unit) t) (fun _ σ => FIA σ ∧ R σ) := by
  unfold Fl4SpecA64.tcbReleaseRemove
  refine HT.bind (Q := fun qs σ => (FIA σ ∧ R σ) ∧ qs = σ.releaseQueue) (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun qs => ?_
  refine HT.bind (Q := fun _ σ => (FIA σ ∧ R σ) ∧ qs = σ.releaseQueue)
    (HT.when (fun _ => HT.modify _ fun σ hσ =>
      ⟨⟨hσ.1.1.ofSame rfl rfl rfl rfl rfl rfl rfl, hp σ true hσ.1.2⟩, hσ.2⟩) (fun _ σ hσ => hσ)) fun _ => ?_
  refine HT.bind (Q := fun qs' σ => (FIA σ ∧ R σ) ∧ qs = σ.releaseQueue ∧ qs' = tcbSchedDequeue t qs)
    (HT.pure _ fun σ hσ => ⟨hσ.1, hσ.2, rfl⟩) fun qs' => ?_
  refine HT.modify _ fun σ hσ => ?_
  obtain ⟨⟨hI, hR⟩, hq, hq'⟩ := hσ
  refine ⟨hI.ofRelSub rfl rfl (fun t' ht' => ?_) rfl rfl rfl rfl, hr σ _ hR⟩
  have ht'' : t' ∈ qs' := ht'
  rw [hq'] at ht''
  rw [← hq]
  exact (List.mem_filter.1 ht'').1

theorem setAct (a : SchedulerAction) (ha : a ≠ .resumeCurThread) (R : State Unit → Prop)
    (hR : ∀ σ a, R σ → R { σ with schedulerAction := a }) :
    HT (fun σ => FIA σ ∧ R σ) (setSchedulerAction (Z := Unit) a) (fun _ σ => FIA σ ∧ R σ) := by
  unfold Fl4SpecA64.setSchedulerAction
  exact HT.modify _ fun σ hσ => ⟨⟨⟨hσ.1.1.rq, fun e1 => absurd e1 ha, hσ.1.1.blk⟩, hσ.1.2⟩, hR σ a hσ.2⟩

theorem whileLoop {α : Type} {C : α → State Unit → Prop} {B : α → SMonad Unit α} (I : State Unit → Prop) (r : α)
    (hB : ∀ a, HT I (B a) (fun _ σ => I σ)) : HT I (NonDet.whileLoop C B r) (fun _ σ => I σ) := by
  intro s hs x hx
  have key : ∀ r s x, NonDet.WhileResults C B r s x → I s → I x.2 := by
    intro r s x h
    induction h with
    | done _ => exact id
    | step hC hb _ ih => exact fun hI => ih (hB _ _ hI _ hb)
  exact key r s x hx hs

end HT

/-- The target's active SC and absence from the release queue (preserved by ready-queue and action writes). -/
def TgtA (t : ObjRef) (σ : State Unit) : Prop := ActTcbA σ t ∧ t ∉ σ.releaseQueue

theorem TgtA.rq {t : ObjRef} {σ : State Unit} (h : TgtA t σ) (f : Domain → Priority → List ObjRef) :
    TgtA t { σ with readyQueues := f } := h

theorem TgtA.act {t : ObjRef} {σ : State Unit} (h : TgtA t σ) (a : SchedulerAction) :
    TgtA t { σ with schedulerAction := a } := h

/-- **`rescheduleRequired` keeps `FIA`** (its enqueue is under `schedulable`); and any predicate preserved by ready-queue
and action writes. -/
theorem resched_fia (R : State Unit → Prop) (hq : ∀ σ f, R σ → R { σ with readyQueues := f })
    (ha : ∀ σ a, R σ → R { σ with schedulerAction := a }) :
    HT (fun σ => FIA σ ∧ R σ) (rescheduleRequired (Z := Unit)) (fun _ σ => FIA σ ∧ R σ) := by
  unfold Fl4SpecA64.rescheduleRequired
  refine HT.bind (Q := fun a σ => (FIA σ ∧ R σ) ∧ a = σ.schedulerAction) (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun action => ?_
  have fin : HT (fun σ => FIA σ ∧ R σ) (setSchedulerAction (Z := Unit) .chooseNewThread) (fun _ σ => FIA σ ∧ R σ) :=
    HT.setAct .chooseNewThread (by intro e; cases e) R ha
  cases action with
  | switchThread t =>
    dsimp only
    refine HT.bind (Q := fun b σ => (FIA σ ∧ R σ) ∧ b = schedulable t σ) (HT.gets _ fun σ hσ => ⟨hσ.1, rfl⟩) fun sched => ?_
    refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) ?_ fun _ => fin
    refine HT.when (fun hs => ?_) (fun _ σ hσ => hσ.1)
    refine HT.mono (P := fun σ => (FIA σ ∧ R σ) ∧ schedulable t σ = true) ?_
      (fun σ hσ => ⟨hσ.1, by rw [← hσ.2]; exact hs⟩) (fun _ _ h => h)
    refine HT.bind (Q := fun _ σ => (FIA σ ∧ R σ) ∧ schedulable t σ = true) (HT.threadGet _ t fun σ hσ x hx => hσ) fun scOpt => ?_
    refine HT.bind (Q := fun _ σ => (FIA σ ∧ R σ) ∧ schedulable t σ = true) (HT.assertOpt _ fun a _ σ hσ => hσ) fun scp => ?_
    refine HT.bind (Q := fun _ σ => (FIA σ ∧ R σ) ∧ schedulable t σ = true) (HT.getsThe _ fun σ hσ a _ => hσ) fun suf => ?_
    refine HT.bind (Q := fun _ σ => (FIA σ ∧ R σ) ∧ schedulable t σ = true) (HT.getsThe _ fun σ hσ a _ => hσ) fun rdy => ?_
    refine HT.bind (Q := fun _ σ => (FIA σ ∧ R σ) ∧ schedulable t σ = true) (HT.assert fun _ σ hσ => hσ) fun _ => ?_
    refine HT.mono (HT.enq t R hq) (fun σ hσ => ?_) (fun _ _ h => h)
    obtain ⟨a, n, -⟩ := schedulable_actA hσ.2
    exact ⟨hσ.1.1, hσ.1.2, a, n⟩
  | resumeCurThread =>
    dsimp only
    exact HT.mono fin (fun σ hσ => hσ.1) (fun _ _ h => h)
  | chooseNewThread =>
    dsimp only
    exact HT.mono fin (fun σ hσ => hσ.1) (fun _ _ h => h)

/-- **`possibleSwitchTo` keeps `FIA`**, given the target's active SC (the caller's obligation: F8(c) captured before the
state write, F8(d), or a `schedulable` guard). Its guard leaves the release queue. -/
theorem possibleSwitchTo_fia (target : ObjRef) :
    HT (fun σ => FIA σ ∧ ActTcbA σ target) (possibleSwitchTo (Z := Unit) target) (fun _ σ => FIA σ) := by
  unfold Fl4SpecA64.possibleSwitchTo Fl4SpecA64.getTcbObjRef
  refine HT.bind (Q := fun _ σ => FIA σ ∧ ActTcbA σ target) (HT.threadGet _ target fun σ hσ x hx => hσ) fun scOpt => ?_
  refine HT.bind (Q := fun inq σ => (FIA σ ∧ ActTcbA σ target) ∧ inq = inReleaseQueue target σ)
    (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun inq => ?_
  refine HT.when (fun hc => ?_) (fun _ σ hσ => hσ.1.1)
  refine HT.mono (P := fun σ => FIA σ ∧ TgtA target σ) ?_
    (fun σ hσ => ⟨hσ.1.1, hσ.1.2, fun m => hc.2 (by rw [hσ.2]; simp [inReleaseQueue, m])⟩) (fun _ _ h => h)
  refine HT.bind (Q := fun _ σ => FIA σ ∧ TgtA target σ) (HT.gets _ fun σ hσ => hσ) fun curDom => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ TgtA target σ) (HT.threadGet _ target fun σ hσ x hx => hσ) fun targetDom => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ TgtA target σ) (HT.gets _ fun σ hσ => hσ) fun action => ?_
  have enqT : HT (fun σ => FIA σ ∧ TgtA target σ) (tcbSchedAction (Z := Unit) tcbSchedEnqueue target)
      (fun _ σ => FIA σ ∧ TgtA target σ) :=
    HT.mono (HT.enq target (TgtA target) (fun σ f h => h)) (fun σ hσ => ⟨hσ.1, hσ.2, hσ.2.1, hσ.2.2⟩) (fun _ _ h => h)
  refine HT.mono (Q := fun _ σ => FIA σ ∧ TgtA target σ) ?_ (fun σ hσ => hσ) (fun _ σ h => h.1)
  refine HT.ite (fun _ => enqT) (fun _ => ?_)
  refine HT.ite (fun _ => ?_) (fun _ => ?_)
  · exact HT.bind (Q := fun _ σ => FIA σ ∧ TgtA target σ)
      (resched_fia (TgtA target) (fun σ f h => h) (fun σ a h => h)) fun _ => enqT
  · exact HT.setAct (.switchThread target) (by intro e; cases e) (TgtA target) (fun σ a h => h)

theorem tcbReleaseDequeue_fia : HT FIA (tcbReleaseDequeue (Z := Unit)) (fun _ σ => FIA σ) := by
  unfold Fl4SpecA64.tcbReleaseDequeue
  refine HT.bind (Q := fun rq σ => FIA σ ∧ rq = σ.releaseQueue) (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun rq => ?_
  refine HT.bind (Q := fun _ σ => (FIA σ ∧ rq = σ.releaseQueue) ∧ rq ≠ [])
    (HT.assert fun hne σ hσ => ⟨hσ, hne⟩) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ ActTcbA σ (the rq.head?)) ?_ fun _ => possibleSwitchTo_fia _
  refine HT.mono (HT.tcbReleaseRemove (the rq.head?) (fun σ => ActTcbA σ (the rq.head?))
    (fun σ f h => h) (fun σ b h => h)) (fun σ hσ => ?_) (fun _ σ h => h)
  obtain ⟨⟨hI, hq⟩, hne⟩ := hσ
  refine ⟨hI, hI.2 _ ?_⟩
  rw [← hq]
  cases rq with
  | nil => exact absurd rfl hne
  | cons a l => exact List.mem_cons_self

theorem awaken_fia : HT FIA (awaken (Z := Unit)) (fun _ σ => FIA σ) := by
  unfold Fl4SpecA64.awaken
  exact HT.whileLoop FIA () fun _ => tcbReleaseDequeue_fia

theorem checkDomainTime_fia : HT FIA (checkDomainTime (Z := Unit)) (fun _ σ => FIA σ) := by
  unfold Fl4SpecA64.checkDomainTime
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.gets _ fun σ hσ => hσ) fun exp => ?_
  refine HT.when (fun _ => ?_) (fun _ σ hσ => hσ)
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.modify _ fun σ hσ => hσ.ofSame rfl rfl rfl rfl rfl rfl rfl) fun _ => ?_
  exact HT.mono (resched_fia (fun _ => True) (fun _ _ h => h) (fun _ _ h => h)) (fun σ hσ => ⟨hσ, trivial⟩)
    (fun _ σ h => h.1)

end

end Fl4ProofsA64.P3.Sched
