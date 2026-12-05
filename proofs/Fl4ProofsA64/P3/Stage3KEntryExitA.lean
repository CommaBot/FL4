/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, Plan A, item 2): **`JStage3EntryA`'s facts at the schedule
exit**.

* `RunS k σ`: the queued threads, the release-queue threads and a pending switch target are runnable in the heap `k`,
  and when resuming the current thread is the idle thread or runnable. It holds through `awaken`, `checkDomainTime`
  and `fl4SelectThread` (`schedTail_ctRunA`): after the tail the current thread is idle or runnable.
* `fl4SwitchSchedContext_usedA`: after the context switch the consumed time is zero, or the current SC, its heap and the
  consumed time are those before it.
* **`JStage3A.scheduleExitA`**: the whole `schedule` from the body's state: record and facts at the exit.
* **`exitFactsA`**: from the record at the post-fire state `σ1` with `BodyExitA σ1`, and the record at the exit `τ`:
  `CurInvA`, `OffOKA`, `OffReadyA`, `ActIdleA`, the non-idle current SC, `ValidMachineTimeA` and an activatable current
  thread.

Named premises: [J] `BodyExitA σ` at the body's state (`fire_budgetA` carries it to `σ1`); the idle SC's ready head at
`τ` is the record's (`JStage3A.idleGapA`, record edit #8b `SIdleA.f7`); [S] `numNodes = 1` (the only idle thread is this core's); `scheduleExitA` keeps `hSig` [J], `hSched` [J] and `ArRootKeepA` [P].

New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryBudgetA
import Fl4ProofsA64.P3.Stage3SchedExitFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Classical

noncomputable section

/-- A runnable TCB of the heap `k`. -/
def RunK (k : ObjRef → Option KernelObject) (t : ObjRef) : Prop :=
  ∃ x, k t = some (.tcb x) ∧ runnable x.tcbState = true

/-- Queued, released and pending threads are runnable, and a resumed current thread is idle or runnable (module
docstring). -/
structure RunS (k : ObjRef → Option KernelObject) (σ : State Unit) : Prop where
  rq : ∀ d p t, t ∈ σ.readyQueues d p → RunK k t
  rel : ∀ t ∈ σ.releaseQueue, RunK k t
  sw : ∀ t, σ.schedulerAction = .switchThread t → RunK k t
  ct : σ.schedulerAction = .resumeCurThread → σ.curThread = σ.idleThread ∨ RunK k σ.curThread

/-- The current thread is idle or runnable. -/
def CtRunK (k : ObjRef → Option KernelObject) (σ : State Unit) : Prop :=
  σ.curThread = σ.idleThread ∨ RunK k σ.curThread

section
variable {k : ObjRef → Option KernelObject}

/-- A ready-queue write that only adds the runnable `t`. -/
theorem tcbSchedAction_runA (f : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) (ht : RunK k t)
    (hf : ∀ q u, u ∈ f t q → u = t ∨ u ∈ q) :
    HT (RunS k) (tcbSchedAction (Z := Unit) f t) (fun _ σ => RunS k σ) := by
  intro σ hσ r hr
  unfold Fl4SpecA64.tcbSchedAction Fl4SpecA64.getTcbQueue Fl4SpecA64.setTcbQueue at hr
  obtain ⟨⟨d, σ1⟩, h1, hr⟩ := mem_bindA.1 hr
  have e1 : σ1 = σ := (HT.threadGet (P := fun s => s = σ) (Q := fun _ s => s = σ) Tcb.tcbDomain t
    (fun _ h _ _ => h)) σ rfl _ h1
  rw [e1] at hr
  obtain ⟨⟨p, σ2⟩, h2, hr⟩ := mem_bindA.1 hr
  have e2 : σ2 = σ := (HT.threadGet (P := fun s => s = σ) (Q := fun _ s => s = σ) Tcb.tcbPriority t
    (fun _ h _ _ => h)) σ rfl _ h2
  rw [e2] at hr
  obtain ⟨⟨q, σ3⟩, h3, hr⟩ := mem_bindA.1 hr
  obtain ⟨⟨qs, σ4⟩, h4, h5⟩ := mem_bindA.1 h3
  have e4 : (qs, σ4) = (σ.readyQueues, σ) := h4
  cases e4
  have e5 : (q, σ3) = (σ.readyQueues d p, σ) := h5
  cases e5
  obtain ⟨⟨q', σ5⟩, h6, hr⟩ := mem_bindA.1 hr
  have e6 : (q', σ5) = (f t (σ.readyQueues d p), σ) := h6
  cases e6
  have e7 : r = ((), _) := hr
  rw [e7]
  refine ⟨fun d' p' u hu => ?_, hσ.rel, hσ.sw, hσ.ct⟩
  dsimp only at hu
  split at hu
  · rcases hf _ _ hu with rfl | h
    · exact ht
    · exact hσ.rq _ _ _ h
  · exact hσ.rq _ _ _ hu

theorem enq_memA (q : List ObjRef) (t u : ObjRef) (h : u ∈ tcbSchedEnqueue t q) : u = t ∨ u ∈ q := by
  unfold Fl4SpecA64.tcbSchedEnqueue at h
  split at h
  · exact List.mem_cons.1 h
  · exact Or.inr h

theorem app_memA (q : List ObjRef) (t u : ObjRef) (h : u ∈ tcbSchedAppend t q) : u = t ∨ u ∈ q := by
  unfold Fl4SpecA64.tcbSchedAppend at h
  split at h
  · rcases List.mem_append.1 h with h | h
    · exact Or.inr h
    · exact Or.inl (List.mem_singleton.1 h)
  · exact Or.inr h

theorem deq_memA (q : List ObjRef) (t u : ObjRef) (h : u ∈ tcbSchedDequeue t q) : u = t ∨ u ∈ q :=
  Or.inr (List.mem_filter.1 h).1

theorem RunS.setNe {σ : State Unit} (h : RunS k σ) (a : SchedulerAction) (ne : a ≠ .resumeCurThread)
    (hs : ∀ t, a = .switchThread t → RunK k t) : RunS k { σ with schedulerAction := a } :=
  ⟨h.rq, h.rel, fun t e => hs t e, fun e => absurd e ne⟩

theorem setAct_runA (a : SchedulerAction) (ne : a ≠ .resumeCurThread) (hs : ∀ t, a = .switchThread t → RunK k t) :
    HT (RunS k) (setSchedulerAction (Z := Unit) a) (fun _ σ => RunS k σ) := by
  unfold Fl4SpecA64.setSchedulerAction
  exact HT.modify _ fun σ h => h.setNe a ne hs

theorem resched_runA : HT (RunS k) (rescheduleRequired (Z := Unit)) (fun _ σ => RunS k σ) := by
  have fin : HT (RunS k) (setSchedulerAction (Z := Unit) .chooseNewThread) (fun _ σ => RunS k σ) :=
    setAct_runA _ (by intro e; cases e) (by intro t e; cases e)
  unfold Fl4SpecA64.rescheduleRequired
  refine HT.bind (Q := fun a σ => RunS k σ ∧ σ.schedulerAction = a) (HT.gets _ fun σ h => ⟨h, rfl⟩) fun a => ?_
  cases a with
  | resumeCurThread => dsimp only; exact HT.mono fin (fun _ h => h.1) (fun _ _ h => h)
  | chooseNewThread => dsimp only; exact HT.mono fin (fun _ h => h.1) (fun _ _ h => h)
  | switchThread t =>
    dsimp only
    refine HT.mono (P := fun σ => RunS k σ ∧ RunK k t) ?_ (fun σ h => ⟨h.1, h.1.sw t h.2⟩) (fun _ _ h => h)
    refine HT.bind (Q := fun _ σ => RunS k σ ∧ RunK k t) (HT.gets _ fun σ h => h) fun sched => ?_
    refine HT.bind (Q := fun _ σ => RunS k σ) ?_ fun _ => fin
    refine HT.when (fun _ => ?_) (fun _ σ h => h.1)
    refine HT.bind (Q := fun _ σ => RunS k σ ∧ RunK k t) (HT.threadGet _ t fun σ h _ _ => h) fun scOpt => ?_
    refine HT.bind (Q := fun _ σ => RunS k σ ∧ RunK k t) (HT.assertOpt _ fun _ _ σ h => h) fun scp => ?_
    refine HT.bind (Q := fun _ σ => RunS k σ ∧ RunK k t)
      (by unfold Fl4SpecA64.getScRefillSufficient; exact HT.getsThe _ fun σ h _ _ => h) fun _ => ?_
    refine HT.bind (Q := fun _ σ => RunS k σ ∧ RunK k t)
      (by unfold Fl4SpecA64.getScRefillReady; exact HT.getsThe _ fun σ h _ _ => h) fun _ => ?_
    refine HT.bind (Q := fun _ σ => RunS k σ ∧ RunK k t) (HT.assert fun _ σ h => h) fun _ => ?_
    intro σ h r hr
    exact tcbSchedAction_runA _ t h.2 (fun q u hu => enq_memA q t u hu) σ h.1 r hr

theorem possibleSwitchTo_runA (t : ObjRef) (ht : RunK k t) :
    HT (RunS k) (possibleSwitchTo (Z := Unit) t) (fun _ σ => RunS k σ) := by
  unfold Fl4SpecA64.possibleSwitchTo Fl4SpecA64.getTcbObjRef
  refine HT.bind (Q := fun _ σ => RunS k σ) (HT.threadGet _ t fun σ h _ _ => h) fun scOpt => ?_
  refine HT.bind (Q := fun _ σ => RunS k σ) (HT.gets _ fun σ h => h) fun inq => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => h)
  refine HT.bind (Q := fun _ σ => RunS k σ) (HT.gets _ fun σ h => h) fun curDom => ?_
  refine HT.bind (Q := fun _ σ => RunS k σ) (HT.threadGet _ t fun σ h _ _ => h) fun targetDom => ?_
  refine HT.bind (Q := fun _ σ => RunS k σ) (HT.gets _ fun σ h => h) fun action => ?_
  have enq := tcbSchedAction_runA (k := k) tcbSchedEnqueue t ht (fun q u hu => enq_memA q t u hu)
  refine HT.ite (fun _ => enq) (fun _ => HT.ite (fun _ => HT.bind resched_runA fun _ => enq) (fun _ => ?_))
  exact setAct_runA _ (by intro e; cases e) (fun u e => by injection e with e; subst e; exact ht)

theorem tcbReleaseDequeue_runA : HT (RunS k) (tcbReleaseDequeue (Z := Unit)) (fun _ σ => RunS k σ) := by
  unfold Fl4SpecA64.tcbReleaseDequeue
  refine HT.bind (Q := fun rq σ => RunS k σ ∧ rq = σ.releaseQueue) (HT.gets _ fun σ h => ⟨h, rfl⟩) fun rq => ?_
  refine HT.bind (Q := fun _ σ => RunS k σ ∧ (rq ≠ [] → RunK k (the rq.head?)) ∧ rq ≠ [])
    (HT.assert fun hne σ h => ⟨h.1, fun _ => h.1.rel _ (by
      rw [← h.2]
      cases rq with
      | nil => exact absurd rfl hne
      | cons a l => exact List.mem_cons_self), hne⟩) fun _ => ?_
  refine HT.mono (P := fun σ => RunS k σ ∧ RunK k (the rq.head?)) ?_ (fun σ h => ⟨h.1, h.2.1 h.2.2⟩) (fun _ _ h => h)
  intro σ h r hr
  obtain ⟨⟨u, σ1⟩, h1, h2⟩ := mem_bindA.1 hr
  have T : HT (RunS k) (tcbReleaseRemove (Z := Unit) (the rq.head?)) (fun _ σ => RunS k σ) := by
    unfold Fl4SpecA64.tcbReleaseRemove
    refine HT.bind (Q := fun qs σ => RunS k σ ∧ ∀ u ∈ qs, RunK k u) (HT.gets _ fun σ h => ⟨h, h.rel⟩) fun qs => ?_
    refine HT.bind (Q := fun _ σ => RunS k σ ∧ ∀ u ∈ qs, RunK k u)
      (HT.when (fun _ => HT.modify _ fun σ h => ⟨⟨h.1.rq, h.1.rel, h.1.sw, h.1.ct⟩, h.2⟩) (fun _ σ h => h)) fun _ => ?_
    refine HT.bind (Q := fun qs' σ => RunS k σ ∧ ∀ u ∈ qs', RunK k u)
      (HT.pure _ fun σ h => ⟨h.1, fun u hu => h.2 u (List.mem_filter.1 hu).1⟩) fun qs' => ?_
    exact HT.modify _ fun σ h => ⟨h.1.rq, h.2, h.1.sw, h.1.ct⟩
  have R1 := T σ h.1 _ h1
  exact possibleSwitchTo_runA _ h.2 σ1 R1 r h2

theorem awaken_runA : HT (RunS k) (awaken (Z := Unit)) (fun _ σ => RunS k σ) := by
  unfold Fl4SpecA64.awaken
  exact HT.whileLoop (RunS k) () fun _ => tcbReleaseDequeue_runA

theorem checkDomainTime_runA : HT (RunS k) (checkDomainTime (Z := Unit)) (fun _ σ => RunS k σ) := by
  unfold Fl4SpecA64.checkDomainTime
  refine HT.bind (Q := fun _ σ => RunS k σ) (HT.gets _ fun σ h => h) fun exp => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => h)
  refine HT.bind (Q := fun _ σ => RunS k σ) (HT.modify _ fun σ h => ⟨h.rq, h.rel, h.sw, h.ct⟩) fun _ => ?_
  exact resched_runA

theorem switchTo_runA (t : ObjRef) (ht : RunK k t) :
    HT (RunS k) (fl4SwitchToThread (Z := Unit) t) (fun _ σ => RunS k σ ∧ CtRunK k σ) := by
  unfold Fl4SpecA64.fl4SwitchToThread
  refine HT.bind (Q := fun _ σ => RunS k σ) (tcbSchedAction_runA _ t ht (fun q u hu => deq_memA q t u hu)) fun _ => ?_
  exact HT.modify _ fun σ h => ⟨⟨h.rq, h.rel, h.sw, fun _ => Or.inr ht⟩, Or.inr ht⟩

theorem chooseNew_runA (limit : Nat) :
    HT (RunS k) (fl4ChooseNewThread (Z := Unit) limit) (fun _ σ => RunS k σ ∧ CtRunK k σ) := by
  unfold Fl4SpecA64.fl4ChooseNewThread
  refine HT.bind (Q := fun _ σ => RunS k σ) (HT.gets _ fun σ h => h) fun domTime => ?_
  refine HT.bind (Q := fun _ σ => RunS k σ) (HT.when (fun _ => ?_) (fun _ σ h => h)) fun _ => ?_
  · intro σ h r hr
    have q := (by
      unfold Fl4SpecA64.fl4NextDomain
      refine HT.bind (Q := fun _ σ => RunS k σ) (HT.modify _ fun σ h => ⟨h.rq, h.rel, h.sw, h.ct⟩) fun _ => ?_
      intro σ h r hr
      unfold Fl4SpecA64.doExtendedOp at hr
      obtain ⟨⟨ex, a⟩, h1, hr⟩ := mem_bindA.1 hr
      have e1 : (ex, a) = (σ, σ) := h1
      cases e1
      obtain ⟨⟨v, b⟩, h2, hr⟩ := mem_bindA.1 hr
      have e2 : b = σ := h2.2
      rw [e2] at hr
      have e3 : r = ((), _) := hr
      rw [e3]
      exact ⟨h.rq, h.rel, h.sw, h.ct⟩ : HT (RunS k) (fl4NextDomain (Z := Unit) limit) (fun _ σ => RunS k σ))
    exact q σ h r hr
  unfold Fl4SpecA64.fl4ChooseThread
  refine HT.bind (Q := fun s σ => RunS k σ ∧ s = σ) (HT.get fun σ h => ⟨h, rfl⟩) fun s => ?_
  refine HT.ite (fun _ => ?_) (fun hq => ?_)
  · exact HT.modify _ fun σ h => by
      have e : s.idleThread = σ.idleThread := by rw [h.2]
      exact ⟨⟨h.1.rq, h.1.rel, h.1.sw, fun _ => Or.inl e⟩, Or.inl e⟩
  · intro σ h r hr
    obtain ⟨p, hp, hm⟩ := maxNonEmptyQueue_mem (s.readyQueues s.curDomain) hq
    have hmem : the (maxNonEmptyQueue (s.readyQueues s.curDomain)).head? ∈ s.readyQueues s.curDomain p := by
      rw [hm]
      cases hl : s.readyQueues s.curDomain p with
      | nil => exact absurd hl hp
      | cons a l => exact List.mem_cons_self
    rw [h.2] at hmem
    have := h.1.rq _ _ _ hmem
    rw [← h.2] at this
    exact switchTo_runA _ this σ h.1 r hr

theorem selectCandidate_runA (limit : Nat) (cand cur idle : ObjRef) (dom : Domain) (wr : Bool) (hc : RunK k cand) :
    HT (RunS k) (fl4SelectCandidate (Z := Unit) limit cand cur idle dom wr) (fun _ σ => RunS k σ ∧ CtRunK k σ) := by
  unfold Fl4SpecA64.fl4SelectCandidate
  refine HT.bind (Q := fun _ σ => RunS k σ) (HT.threadGet _ cand fun σ h _ _ => h) fun prio => ?_
  have chain : ∀ f : ObjRef → List ObjRef → List ObjRef, (∀ q u, u ∈ f cand q → u = cand ∨ u ∈ q) →
      HT (RunS k) (do
        tcbSchedAction (Z := Unit) f cand
        setSchedulerAction .chooseNewThread
        fl4ChooseNewThread limit) (fun _ σ => RunS k σ ∧ CtRunK k σ) := fun f hf =>
    HT.bind (tcbSchedAction_runA f cand hc hf) fun _ =>
      HT.bind (setAct_runA _ (by intro e; cases e) (by intro t e; cases e)) fun _ => chooseNew_runA limit
  have tail : ∀ cp : Priority, HT (RunS k) (show SMonad Unit Unit from do
        let highest ← NonDet.gets (isHighestPrio dom prio)
        if (cur = idle ∨ prio < cp) ∧ ¬highest then
          (do tcbSchedAction (Z := Unit) tcbSchedEnqueue cand
              setSchedulerAction .chooseNewThread
              fl4ChooseNewThread limit)
        else if wr = true ∧ prio = cp then
          (do tcbSchedAction (Z := Unit) tcbSchedAppend cand
              setSchedulerAction .chooseNewThread
              fl4ChooseNewThread limit)
        else fl4SwitchToThread cand) (fun _ σ => RunS k σ ∧ CtRunK k σ) := fun cp => by
    refine HT.bind (Q := fun _ σ => RunS k σ) (HT.gets _ fun σ h => h) fun highest => ?_
    exact HT.ite (fun _ => chain _ (fun q u hu => enq_memA q cand u hu))
      (fun _ => HT.ite (fun _ => chain _ (fun q u hu => app_memA q cand u hu)) (fun _ => switchTo_runA cand hc))
  dsimp only
  exact HT.ite (fun _ => HT.bind (Q := fun _ σ => RunS k σ) (HT.pure _ fun σ h => h) tail)
    (fun _ => HT.bind (Q := fun _ σ => RunS k σ) (HT.threadGet _ cur fun σ h _ _ => h) tail)

theorem selectThread_runA (limit : Nat) :
    HT (fun σ => RunS k σ ∧ σ.kheap = k) (fl4SelectThread (Z := Unit) limit) (fun _ σ => CtRunK k σ) := by
  unfold Fl4SpecA64.fl4SelectThread Fl4SpecA64.setSchedulerAction
  refine HT.bind (Q := fun _ σ => CtRunK k σ) ?_ fun _ => HT.modify _ fun σ h => h
  unfold Fl4SpecA64.fl4SelectAction
  refine HT.bind (Q := fun s σ => (RunS k σ ∧ σ.kheap = k) ∧ s = σ) (HT.get fun σ h => ⟨h, rfl⟩) fun s => ?_
  refine HT.when (fun hne => ?_) (fun hn σ h => h.1.1.ct (by rw [← h.2]; exact not_not.1 hn))
  dsimp only
  refine HT.bind (Q := fun _ σ => RunS k σ ∧ (∀ t, s.schedulerAction = .switchThread t → RunK k t))
    (HT.when (fun hw => ?_) (fun _ σ h => ⟨h.1.1, fun t e => h.1.1.sw t (by rw [← h.2]; exact e)⟩)) fun _ => ?_
  · intro σ h r hr
    have hs : s = σ := h.2
    obtain ⟨-, -, x, ex, hrun⟩ := schedulable_actA hw
    have rc : RunK k s.curThread := ⟨x, by rw [← h.1.2, ← hs]; exact ex, hrun⟩
    have sw : ∀ t, s.schedulerAction = .switchThread t → RunK k t := fun t e => h.1.1.sw t (by rw [← hs]; exact e)
    exact ⟨tcbSchedAction_runA _ _ rc (fun q u hu => enq_memA q _ u hu) σ h.1.1 r hr, sw⟩
  cases hA : s.schedulerAction with
  | resumeCurThread => exact absurd hA hne
  | chooseNewThread =>
    exact HT.mono (chooseNew_runA limit) (fun _ h => h.1) (fun _ _ h => h.2)
  | switchThread c =>
    intro σ h r hr
    exact (selectCandidate_runA limit c _ _ _ _ (h.2 c rfl) σ h.1 r hr).2

end

/-! ## The context switch and the consumed time -/

theorem fl4CommitTime_zeroA : HT (fun _ => True) (fl4CommitTime (Z := Unit)) (fun _ σ => σ.consumedTime = 0) := by
  unfold Fl4SpecA64.fl4CommitTime
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  exact HT.modify _ fun _ _ => rfl

/-- After the context switch the consumed time is zero, or the current SC, the heap and the consumed time are kept. -/
theorem fl4SwitchSchedContext_usedA (σ0 : State Unit) :
    HT (fun σ => σ = σ0) (fl4SwitchSchedContext (Z := Unit))
      (fun _ σ => σ.consumedTime = 0 ∨
        (σ.curSc = σ0.curSc ∧ σ.kheap = σ0.kheap ∧ σ.consumedTime = σ0.consumedTime)) := by
  unfold Fl4SpecA64.fl4SwitchSchedContext
  refine HT.bind (Q := fun s σ => σ = σ0 ∧ s = σ0) (HT.get fun σ h => ⟨h, h⟩) fun s => ?_
  refine HT.bind (Q := fun _ σ => σ = σ0 ∧ s = σ0) ?_ fun target => ?_
  · refine HT.bind (Q := fun _ σ => σ = σ0 ∧ s = σ0)
      (show HT _ (threadGet (Z := Unit) Tcb.tcbSchedContext s.curThread) _ from
        HT.threadGet _ _ fun σ h _ _ => h) fun o => HT.assertOpt _ fun _ _ σ h => h
  refine HT.bind (Q := fun _ σ => σ.reprogramTimer = true ∨ (σ = σ0 ∧ target = σ0.curSc))
    (HT.when (fun _ => ?_) (fun hn σ h => Or.inr ⟨h.1, by rw [← h.2]; exact not_not.1 hn⟩)) fun _ => ?_
  · refine HT.bind (Q := fun _ σ => σ.reprogramTimer = true) (HT.modify _ fun _ _ => rfl) fun _ => ?_
    intro σ h r hr
    have P : TmPresA (ifConstantBandwidthRefillUnblockCheck (Z := Unit) (some target)) :=
      (inferInstance : TmInst (ifCondRefillUnblockCheck (Z := Unit) (some target) none none)).pres
    exact Or.inl ((P σ r hr).rep h)
  refine HT.bind (Q := fun rp σ => (σ.reprogramTimer = true ∨ (σ = σ0 ∧ target = σ0.curSc)) ∧ rp = σ.reprogramTimer)
    (HT.gets _ fun σ h => ⟨h, rfl⟩) fun rp => ?_
  refine HT.bind (Q := fun _ σ => σ.consumedTime = 0 ∨ (σ = σ0 ∧ target = σ0.curSc))
    (HT.when (fun _ => HT.mono fl4CommitTime_zeroA (fun _ _ => trivial) (fun _ _ h => Or.inl h))
      (fun hn σ h => Or.inr (h.1.resolve_left (by rw [← h.2]; exact hn)))) fun _ => ?_
  refine HT.modify _ fun σ h => ?_
  rcases h with h | ⟨e, t⟩
  · exact Or.inl h
  · subst e; exact Or.inr ⟨t, rfl, rfl⟩

/-! ## The exit facts -/

/-- **The idle facts of record edit #8b (`SIdleA`) at the record's own state**: the idle thread's slot-1 cap is null and
it has no VCPU; the idle SC is active and its head refill is ready. -/
theorem _root_.Fl4ProofsA64.P3.JStage3A.idleGapA {S A : Type} {st : machine.Store S} [L : LawfulStore st]
    {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes J5 J7 s a σ m) :
    vtCapA σ σ.idleThread = some .nullCap ∧ vcpuOfA σ σ.idleThread = none ∧
      ∀ y k, σ.kheap idleScPtr = some (.schedContext y k) →
        scActive y = true ∧ refillReady σ.curTime (refillHd y) = true := by
  have hc : m.curCore < fl4A64Platform.numNodes := J.sinv.mc.curCore_lt
  have v : σ.idleThread = m.idleThreadOf m.curCore := J.sinv.view
  refine ⟨by rw [v]; exact J.sidle.idleSlot _ hc, by rw [v]; exact J.sidle.idleBound _ hc, fun y k hy => ?_⟩
  obtain ⟨ha, hr⟩ := J.sidle.f7 y k hy
  refine ⟨ha, ?_⟩
  have h0 : (refillHd y).rTime + (0 : Ticks) = (refillHd y).rTime := by bv_omega
  show decide ((refillHd y).rTime + (0 : Ticks) ≤ σ.curTime) = true
  rw [h0]; exact decide_eq_true hr

/-- **`JStage3EntryA`'s facts at the schedule exit** (module docstring). -/
theorem exitFactsA {S A : Type} {st : machine.Store S} [L : LawfulStore st] {AR : A → HwRootA → Prop}
    {Z Z' : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {J5 J7 : JSlotA S}
    {s1 s' : S} {a1 a' : A} {σ1 τ : State Unit} {m : McState} {limit : Nat} {view : State Unit → Fl4TimerView}
    (h1 : fl4A64Platform.numNodes = 1)
    (J1 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes J5 J7 s1 a1 σ1 m)
    (J2 : JStage3A st AR Z' H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes J5 J7 s' a' τ m)
    (R1 : FireRecA σ1) (B1 : BodyExitA σ1) (tail : ((), τ) ∈ (SchedTail limit view σ1).1) :
    CurInvA τ ∧ OffOKA τ ∧ OffReadyA τ ∧ ActIdleA τ ∧ (τ.curSc ≠ idleScPtr → NotIdleScA m τ.curSc) ∧
      ValidMachineTimeA τ ∧ τ.schedulerAction = .resumeCurThread ∧
      (∀ x, τ.kheap τ.curThread = some (.tcb x) → ActivateStateOKA x.tcbState) := by
  have full := tail
  obtain ⟨⟨⟨⟩, σ2⟩, h21, h⟩ := mem_bindA.1 tail
  obtain ⟨⟨⟨⟩, σ3⟩, h31, h⟩ := mem_bindA.1 h
  obtain ⟨⟨⟨⟩, σ4⟩, h41, h5⟩ := mem_bindA.1 h
  have q2 : SfKeepA σ1 σ2 := awaken_qkA σ1 _ h21
  have q3 : SfKeepA σ2 σ3 := checkDomainTime_qkA σ2 _ h31
  have q4 : SfKeepA σ3 σ4 := fl4SelectThread_qkA limit σ3 _ h41
  have q : SfKeepA σ1 σ4 := PreO.trans q2 (PreO.trans q3 q4)
  have r1 : RunS σ1.kheap σ1 := by
    refine ⟨fun d p t ht => J1.sr.run.1 d p t ht, J1.sr.run.2, fun t e => ?_, fun e => ?_⟩
    · obtain ⟨-, -, x, ex, hr⟩ := schedulable_actA (R1.2.2.1 t e)
      exact ⟨x, ex, hr⟩
    · obtain ⟨x, hx⟩ := J1.sinv.curTcb
      have ok0 := B1.ctAct e x hx
      -- [S] one core: the only idle thread is this core's
      have own : x.tcbState = .idleThreadState → σ1.curThread = σ1.idleThread := fun h => by
        obtain ⟨c, hc, ec⟩ := J1.sinv.onlyIdle _ x hx h
        have : c = m.curCore := by
          have lt : m.curCore < fl4A64Platform.numNodes := J1.sinv.mc.curCore_lt
          exact (Nat.lt_one_iff.1 (lt_of_lt_of_eq hc h1)).trans (Nat.lt_one_iff.1 (lt_of_lt_of_eq lt h1)).symm
        rw [ec, this]; exact J1.sinv.view.symm
      rcases ok0 with h | h | h | h
      · exact Or.inr ⟨x, hx, by rw [h]; rfl⟩
      · exact Or.inr ⟨x, hx, by rw [h]; rfl⟩
      · exact Or.inl (own h)
      · exact Or.inr ⟨x, hx, by rw [h]; rfl⟩
  have r3 := checkDomainTime_runA σ2 (awaken_runA σ1 r1 _ h21) _ h31
  have c4 := selectThread_runA limit σ3 ⟨r3, q3.kh.trans q2.kh⟩ _ h41
  have act4 : σ4.schedulerAction = .resumeCurThread := by
    unfold fl4SelectThread setSchedulerAction at h41
    obtain ⟨y, -, h⟩ := mem_bindA.1 h41
    have : (((), σ4) : Unit × State Unit) = ((), { y.2 with schedulerAction := .resumeCurThread }) := h
    rw [(Prod.mk.inj this).2]
  have K : ActKeepA σ4 τ := (fl4ScAndTimer_apres view) σ4 _ h5
  have act : τ.schedulerAction = .resumeCurThread := K.1.trans act4
  have tcb : ∀ p x, τ.kheap p = some (.tcb x) ↔ σ1.kheap p = some (.tcb x) := fun p x => by
    rw [K.2.2.2.1, q.kh]
  have ctR : τ.curThread = τ.idleThread ∨ RunK σ1.kheap τ.curThread := by
    rw [K.2.1, K.2.2.2.2.2.1]; exact c4
  have hc : HcA τ := fl4ScAndTimer_hc view σ4 trivial _ h5
  -- the current thread
  obtain ⟨xc, hxc⟩ := J2.sinv.curTcb
  have hsc : xc.tcbSchedContext = some τ.curSc := hc xc hxc
  obtain ⟨xi, hxi, sti⟩ := J2.sinv.idleTcb
  have idleNR : τ.idleThread ∉ τ.releaseQueue := fun hm => by
    obtain ⟨y, hy, hr⟩ := J2.sr.run.2 _ hm
    rw [hxi] at hy
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
    rw [sti] at hr
    cases hr
  have idleSc : τ.curThread = τ.idleThread → τ.curSc = idleScPtr := fun e => by
    obtain ⟨x, y, k, hx, es, -⟩ := J2.sinv.idleSc
    rw [e, hx] at hxc
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hxc)
    rw [es] at hsc
    exact (Option.some.inj hsc).symm
  have run : τ.curThread ≠ τ.idleThread → runnable xc.tcbState = true := fun ne => by
    obtain ⟨x, hx, hr⟩ := ctR.resolve_left ne
    rw [← tcb, hxc] at hx
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
    exact hr
  have state : (τ.curThread = τ.idleThread ∧ xc.tcbState = .idleThreadState) ∨
      (τ.curThread ≠ τ.idleThread ∧ runnable xc.tcbState = true) := by
    by_cases e : τ.curThread = τ.idleThread
    · rw [e, hxi] at hxc
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hxc)
      exact Or.inl ⟨e, sti⟩
    · exact Or.inr ⟨e, run e⟩
  have ok : ActivateStateOKA xc.tcbState ∧ ipcQueuedThreadState xc.tcbState = false := by
    rcases state with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]; exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · revert h
      unfold ActivateStateOKA
      cases xc.tcbState with
      | running => exact fun _ => ⟨Or.inl rfl, rfl⟩
      | restart => exact fun _ => ⟨Or.inr (Or.inl rfl), rfl⟩
      | ext v => cases v; exact fun _ => ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      | _ => intro h; cases h
  have active : τ.curSc ≠ idleScPtr → τ.curThread ≠ τ.idleThread ∧
      (∀ y k, τ.kheap τ.curSc = some (.schedContext y k) → scActive y = true) ∧ τ.curThread ∉ τ.releaseQueue := by
    intro ni
    have ne : τ.curThread ≠ τ.idleThread := fun e => ni (idleSc e)
    obtain ⟨⟨x, sc, hx, es, y0, k0, h0, a0⟩, nr⟩ := J2.schedValid.act act ne
    rw [hxc] at hx
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
    rw [hsc] at es
    obtain rfl := Option.some.inj es
    refine ⟨ne, fun y k hy => ?_, nr⟩
    rw [h0] at hy
    have := Option.some.inj hy
    injection this with e1 e2
    rw [← e1]; exact a0
  have notRel : τ.curThread ∉ τ.releaseQueue := by
    by_cases e : τ.curThread = τ.idleThread
    · rw [e]; exact idleNR
    · exact (J2.schedValid.act act e).2
  have curInv : CurInvA τ :=
    ⟨⟨xc, hxc, hsc, ok.2⟩, J2.sinv.curSc, fun ni => (active ni).2.1, notRel⟩
  have actIdle : ActIdleA τ := by
    refine ⟨fun t e => (by rw [act] at e; cases e), ?_⟩
    obtain ⟨x, y, k, hx, es, -⟩ := J2.sinv.idleSc
    rw [hxi] at hx
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
    exact ⟨xi, hxi, es, sti, idleNR⟩
  have notIdle : τ.curSc ≠ idleScPtr → NotIdleScA m τ.curSc := by
    intro ni
    have ne := (active ni).1
    refine ⟨ni, fun c hcn e => ?_⟩
    have nt : ∀ c < fl4A64Platform.numNodes, τ.curThread ≠ m.idleThreadOf c := fun c hc' e' => by
      obtain ⟨y, hy, hs⟩ := J2.sidle.f3 c hc'
      rw [← e', hxc] at hy
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
      have := run ne
      rw [hs] at this
      cases this
    have := J2.sr.inv.tcbScNotIdle _ xc _ hxc hsc nt
    exact this.2 c hcn e
  -- the context switch
  have full5 := h5
  unfold fl4ScAndTimer at h5
  obtain ⟨⟨⟨⟩, σ5⟩, h51, h⟩ := mem_bindA.1 h5
  have tm : TmKeepA σ4 σ5 := fl4SwitchSchedContext_tmA σ4 _ h51
  have used := fl4SwitchSchedContext_usedA σ4 σ4 rfl _ h51
  have after : SfKeepA σ5 τ := by
    have P : SfPresA (do
        let reprogram ← NonDet.gets fun s : State Unit => s.reprogramTimer
        NonDet.when reprogram do
          fl4SetNextInterrupt (Z := Unit) view
          NonDet.modify fun s => { s with reprogramTimer := false }) := by sfkres
    exact P σ5 _ h
  have time : τ.curTime = σ1.curTime := after.time.trans (tm.time.trans q.time)
  have valid : ValidMachineTimeA τ := by
    unfold ValidMachineTimeA
    rw [time, after.lmt, tm.lmt, q.lmt]
    exact B1.validTime
  have off : OffOKA τ ∧ OffReadyA τ := by
    have unused : τ.consumedTime = 0 → OffOKA τ ∧ OffReadyA τ := fun z' => by
      refine ⟨fun h => ?_, fun y k hy => ?_⟩
      · rw [z'] at h; exact (BitVec.lt_irrefl _ h).elim
      · have rdy : refillReady τ.curTime (refillHd y) = true := by
          by_cases ni : τ.curSc = idleScPtr
          · rw [ni] at hy; exact (J2.idleGapA.2.2 y k hy).2
          · obtain ⟨ne, ac, nr⟩ := active ni
            exact (J2.sr.rd τ.curThread xc hxc (Or.inl (run ne)) xc τ.curSc y k hxc hsc hy (ac y k hy) nr).1
        have h0 : (refillHd y).rTime + (0 : Ticks) = (refillHd y).rTime := by bv_omega
        change decide ((refillHd y).rTime + (0 : Ticks) ≤ τ.curTime) = true at rdy
        rw [h0] at rdy
        have := of_decide_eq_true rdy
        rw [BitVec.le_def] at this
        rw [z']
        simpa using this
    rcases used with z | ⟨ecs, ek, eu⟩
    · exact unused (after.used.trans z)
    by_cases hz : σ1.consumedTime = 0
    · exact unused (after.used.trans (eu.trans (q.used.trans hz)))
    · have csc : τ.curSc = σ1.curSc := after.csc.trans (ecs.trans q.csc)
      have kh : τ.kheap = σ1.kheap := after.kh.trans (ek.trans q.kh)
      have us : τ.consumedTime = σ1.consumedTime := after.used.trans (eu.trans q.used)
      have bud : σ1.consumedTime ≠ 0 → ∀ y k, τ.kheap τ.curSc = some (.schedContext y k) → OffReadyA σ1 ∧ OffOKA σ1 :=
          fun hne y k hy => by
        have c : τ.curSc = idleScPtr ∨ scActive y = true := by
          by_cases ni : τ.curSc = idleScPtr
          · exact Or.inl ni
          · exact Or.inr ((active ni).2.1 y k hy)
        rw [csc] at c
        rw [kh, csc] at hy
        exact B1.budget y k hy c (Or.inl hne)
      refine ⟨fun hu y k hy _ => ?_, fun y k hy => ?_⟩
      · obtain ⟨-, O⟩ := bud hz y k hy
        rw [us] at hu ⊢
        rw [time]
        rw [kh, csc] at hy
        refine O hu y k hy fun ne => ?_
        have ne' : τ.curSc ≠ idleScPtr := by rw [csc]; exact ne
        exact (active ne').2.1 y k (by rw [kh, csc]; exact hy)
      · obtain ⟨R, -⟩ := bud hz y k hy
        rw [us, time]
        rw [kh, csc] at hy
        exact R y k hy
  refine ⟨curInv, off.1, off.2, actIdle, notIdle, valid, act, fun x hx => ?_⟩
  rw [hxc] at hx
  rw [← KernelObject.tcb.inj (Option.some.inj hx)]
  exact ok.1

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

set_option maxHeartbeats 1000000 in
/-- **The scheduler at the record, with the entry facts of the exit**: from the record, `SwA` and `BodyExitA` at the
body's state, `schedule` returns with the record at the spec's `fl4Schedule` outcome `τ`, and `exitFactsA`'s facts. -/
theorem JStage3A.scheduleExitA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hSw : SwA σ) (B : BodyExitA σ)
    (hSig : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64),
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
      SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
          JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
            fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ⦄)
    (hSched : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
        fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ⦄ →
      ScheduleInputsA (st := st) Z m κ s a σ ar tm view AR)
    (arK : ArRootKeepA ar AR) :
    sched.schedule st ar s a ⦃ r => ∃ (τ : State Unit) (Q : U64 → U64 → List U64) (Rl : U64 → List U64)
      (Tcur Ccur : Fl4SpecA64.CoreId → ObjRef) (hw : HwRootA),
      ((), τ) ∈ (fl4Schedule kLimitA view σ).1 ∧
      JStage3A st AR { Z with Q := Q, R := Rl, curOf := Tcur, curScOf := Ccur, hw := hw } H OS U Ac Pp Tb Lv ia ie
        N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 τ m ∧
      CurInvA τ ∧ OffOKA τ ∧ OffReadyA τ ∧ ActIdleA τ ∧ (τ.curSc ≠ idleScPtr → NotIdleScA m τ.curSc) ∧
      ValidMachineTimeA τ ∧ τ.schedulerAction = .resumeCurThread ∧
      (∀ x, τ.kheap τ.curThread = some (.tcb x) → ActivateStateOKA x.tcbState) ⦄ := by
  have hcore : m.curCore < fl4A64Platform.numNodes := by
    rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
  refine WP.spec_mono (JStage3A.scheduleRecFA hA hPl arch hCs J
    (JStage3A.fire_budgetA hA hPl J hcore hSw B hSig) hSched arK) ?_
  rintro r ⟨f, σ1, τ, Qf, Rf, Q, Rl, Tcur, Ccur, hw, -, J1, R1, B1, -, tail, sch, -, J2⟩
  exact ⟨τ, Q, Rl, Tcur, Ccur, hw, sch, J2, exitFactsA h1 J1 J2 R1 B1 tail⟩

end

end

end Fl4ProofsA64.P3.Sched
