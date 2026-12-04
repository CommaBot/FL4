/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, Plan A): **`ct_not_in_q` across the schedule tail**.

* `CtW σ`: when resuming, the current thread is in no ready queue and not in the release queue (the record's weakened
  `ct_not_in_q`, with the release-queue part `FIA` / `RelRun` give).
* `OwnQ σ`: the current thread is the idle thread, or is not in the ready queue of its own domain and priority. After
  `fl4SelectThread` and `fl4ScAndTimer` this holds (`schedTail_ownQ`); with the concrete queue relation at the exit
  state it gives `ct_not_in_q` (`P3/Stage3KEntrySchedA`).

No premise; new module.
-/
import Fl4ProofsA64.P3.Stage3ExitAtA
import Fl4ProofsA64.P3.Stage3SchedSelectA
import Fl4ProofsA64.P3.Stage3SchedActResA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Classical

noncomputable section

/-- Resuming: the current thread is in no ready queue and not in the release queue. -/
def CtW (σ : State Unit) : Prop :=
  σ.schedulerAction = .resumeCurThread → (∀ d p, σ.curThread ∉ σ.readyQueues d p) ∧ σ.curThread ∉ σ.releaseQueue

/-- The current thread is idle, or not queued at its own domain and priority. -/
def OwnQ (σ : State Unit) : Prop :=
  σ.curThread = σ.idleThread ∨
    ∀ x, σ.kheap σ.curThread = some (.tcb x) → σ.curThread ∉ σ.readyQueues x.tcbDomain x.tcbPriority

theorem CtW.ofNe {σ : State Unit} (h : σ.schedulerAction ≠ .resumeCurThread) : CtW σ := fun e => absurd e h

theorem CtW.ownQ {σ : State Unit} (h : CtW σ) (e : σ.schedulerAction = .resumeCurThread) : OwnQ σ :=
  Or.inr fun _ _ => (h e).1 _ _

/-- `ct` is kept out of the queues by an enqueue / append / dequeue of another thread. -/
theorem tcbSchedAction_other (f : ObjRef → List ObjRef → List ObjRef) (t : ObjRef)
    (hf : ∀ q c, c ≠ t → c ∉ q → c ∉ f t q) :
    HT (fun σ => σ.schedulerAction = .resumeCurThread →
        ((∀ d p, σ.curThread ∉ σ.readyQueues d p) ∧ σ.curThread ∉ σ.releaseQueue) ∧ σ.curThread ≠ t)
      (tcbSchedAction (Z := Unit) f t) (fun _ σ => CtW σ) := by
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
  intro ha
  obtain ⟨⟨hq, hn⟩, hne⟩ := hσ ha
  refine ⟨fun d' p' => ?_, hn⟩
  dsimp only
  split
  · exact hf _ _ hne (hq _ _)
  · exact hq _ _

/-- `possibleSwitchTo` keeps `CtW` for a target that, when resuming, is not the current thread. -/
theorem possibleSwitchTo_ctw (t : ObjRef) :
    HT (fun σ => CtW σ ∧ (σ.schedulerAction = .resumeCurThread → t ≠ σ.curThread))
      (possibleSwitchTo (Z := Unit) t) (fun _ σ => CtW σ) := by
  let P : State Unit → Prop := fun σ => CtW σ ∧ (σ.schedulerAction = .resumeCurThread → t ≠ σ.curThread)
  unfold Fl4SpecA64.possibleSwitchTo Fl4SpecA64.getTcbObjRef
  refine HT.bind (Q := fun _ σ => P σ) (HT.threadGet _ t fun σ hσ x hx => hσ) fun scOpt => ?_
  refine HT.bind (Q := fun _ σ => P σ) (HT.gets _ fun σ hσ => hσ) fun inq => ?_
  refine HT.when (fun hc => ?_) (fun _ σ hσ => hσ.1)
  refine HT.bind (Q := fun _ σ => P σ) (HT.gets _ fun σ hσ => hσ) fun curDom => ?_
  refine HT.bind (Q := fun _ σ => P σ) (HT.threadGet _ t fun σ hσ x hx => hσ) fun targetDom => ?_
  refine HT.bind (Q := fun a σ => P σ ∧ σ.schedulerAction = a) (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun action => ?_
  refine HT.ite (fun _ => ?_) (fun _ => HT.ite (fun hne => ?_) (fun _ => ?_))
  · refine HT.mono (tcbSchedAction_other tcbSchedEnqueue t (fun q c hc hn => ?_)) (fun σ h e => ?_) (fun _ _ h => h)
    · unfold Fl4SpecA64.tcbSchedEnqueue
      split
      · simp [hc, hn]
      · exact hn
    · exact ⟨h.1.1 e, (h.1.2 e).symm⟩
  · refine HT.bind (Q := fun _ σ => σ.schedulerAction = .chooseNewThread)
      (HT.mono resched_choose (fun _ _ => trivial) (fun _ _ h => h)) fun _ => ?_
    refine HT.mono (tcbSchedAction_keep tcbSchedEnqueue t (fun σ => σ.schedulerAction = .chooseNewThread)
      (fun _ _ h => h)) (fun _ h => h) (fun _ σ h => CtW.ofNe (by rw [h]; intro e; cases e))
  · unfold Fl4SpecA64.setSchedulerAction
    exact HT.modify _ fun σ _ => CtW.ofNe (by intro e; cases e)

theorem tcbReleaseDequeue_ctw :
    HT CtW (tcbReleaseDequeue (Z := Unit)) (fun _ σ => CtW σ) := by
  unfold Fl4SpecA64.tcbReleaseDequeue
  refine HT.bind (Q := fun rq σ => CtW σ ∧ rq = σ.releaseQueue) (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun rq => ?_
  refine HT.bind (Q := fun _ σ => (CtW σ ∧ rq = σ.releaseQueue) ∧ rq ≠ [])
    (HT.assert fun hne σ hσ => ⟨hσ, hne⟩) fun _ => ?_
  refine HT.bind (Q := fun _ σ => CtW σ ∧ (σ.schedulerAction = .resumeCurThread → the rq.head? ≠ σ.curThread))
    ?_ fun _ => possibleSwitchTo_ctw _
  refine HT.mono (P := fun σ => CtW σ ∧ (σ.schedulerAction = .resumeCurThread → the rq.head? ≠ σ.curThread))
    ?_ (fun σ hσ => ?_) (fun _ _ h => h)
  · unfold Fl4SpecA64.tcbReleaseRemove
    let t := the rq.head?
    let P : State Unit → Prop := fun σ => CtW σ ∧ (σ.schedulerAction = .resumeCurThread → t ≠ σ.curThread)
    refine HT.bind (Q := fun qs σ => P σ ∧ qs = σ.releaseQueue) (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun qs => ?_
    refine HT.bind (Q := fun _ σ => P σ ∧ qs = σ.releaseQueue)
      (HT.when (fun _ => HT.modify _ fun σ hσ => hσ) (fun _ σ hσ => hσ)) fun _ => ?_
    refine HT.bind (Q := fun qs' σ => (P σ ∧ qs = σ.releaseQueue) ∧ qs' = tcbSchedDequeue t qs)
      (HT.pure _ fun σ hσ => ⟨hσ, rfl⟩) fun qs' => ?_
    refine HT.modify _ fun σ hσ => ⟨fun e => ⟨(hσ.1.1.1 e).1, fun hm => ?_⟩, hσ.1.1.2⟩
    have hm' : σ.curThread ∈ qs' := hm
    rw [hσ.2] at hm'
    exact (hσ.1.1.1 e).2 (hσ.1.2 ▸ (List.mem_filter.1 hm').1)
  · refine ⟨hσ.1.1, fun e he => (hσ.1.1 e).2 ?_⟩
    rw [← hσ.1.2, ← he]
    cases h : rq with
    | nil => exact absurd h hσ.2
    | cons a l => exact List.mem_cons_self

theorem awaken_ctw : HT CtW (awaken (Z := Unit)) (fun _ σ => CtW σ) := by
  unfold Fl4SpecA64.awaken
  exact HT.whileLoop CtW () fun _ => tcbReleaseDequeue_ctw

theorem checkDomainTime_ctw : HT CtW (checkDomainTime (Z := Unit)) (fun _ σ => CtW σ) := by
  unfold Fl4SpecA64.checkDomainTime
  refine HT.bind (Q := fun _ σ => CtW σ) (HT.gets _ fun σ hσ => hσ) fun exp => ?_
  refine HT.when (fun _ => ?_) (fun _ σ hσ => hσ)
  refine HT.bind (Q := fun _ σ => CtW σ) (HT.modify _ fun σ hσ => hσ) fun _ => ?_
  exact HT.mono resched_choose (fun _ _ => trivial) (fun _ σ h => CtW.ofNe (by rw [h]; intro e; cases e))

theorem switchTo_ownQ (t : ObjRef) :
    HT (fun _ => True) (fl4SwitchToThread (Z := Unit) t) (fun _ σ => OwnQ σ) := by
  unfold Fl4SpecA64.fl4SwitchToThread
  refine HT.bind (Q := fun _ σ => ∀ x, σ.kheap t = some (.tcb x) → t ∉ σ.readyQueues x.tcbDomain x.tcbPriority)
    ?_ fun _ => HT.modify _ fun σ hσ => Or.inr hσ
  intro σ _ r hr
  unfold Fl4SpecA64.tcbSchedAction Fl4SpecA64.getTcbQueue Fl4SpecA64.setTcbQueue at hr
  obtain ⟨⟨d, σ1⟩, h1, hr⟩ := mem_bindA.1 hr
  have g1 : σ1 = σ ∧ ∀ x, σ.kheap t = some (.tcb x) → x.tcbDomain = d :=
    (HT.threadGet (P := fun s => s = σ) (Q := fun d s => s = σ ∧ ∀ x, σ.kheap t = some (.tcb x) → x.tcbDomain = d)
      Tcb.tcbDomain t (fun s h x hx => ⟨h, fun y hy => by
        rw [h, hy] at hx; have := KernelObject.tcb.inj (Option.some.inj hx); rw [this]⟩)) σ rfl _ h1
  rw [g1.1] at hr
  obtain ⟨⟨p, σ2⟩, h2, hr⟩ := mem_bindA.1 hr
  have g2 : σ2 = σ ∧ ∀ x, σ.kheap t = some (.tcb x) → x.tcbPriority = p :=
    (HT.threadGet (P := fun s => s = σ) (Q := fun p s => s = σ ∧ ∀ x, σ.kheap t = some (.tcb x) → x.tcbPriority = p)
      Tcb.tcbPriority t (fun s h x hx => ⟨h, fun y hy => by
        rw [h, hy] at hx; have := KernelObject.tcb.inj (Option.some.inj hx); rw [this]⟩)) σ rfl _ h2
  rw [g2.1] at hr
  obtain ⟨⟨q, σ3⟩, h3, hr⟩ := mem_bindA.1 hr
  obtain ⟨⟨qs, σ4⟩, h4, h5⟩ := mem_bindA.1 h3
  have e4 : (qs, σ4) = (σ.readyQueues, σ) := h4
  cases e4
  have e5 : (q, σ3) = (σ.readyQueues d p, σ) := h5
  cases e5
  obtain ⟨⟨q', σ5⟩, h6, hr⟩ := mem_bindA.1 hr
  have e6 : (q', σ5) = (tcbSchedDequeue t (σ.readyQueues d p), σ) := h6
  cases e6
  have e7 : r = ((), _) := hr
  rw [e7]
  intro x hx
  dsimp only at hx ⊢
  rw [g1.2 x hx, g2.2 x hx, if_pos ⟨rfl, rfl⟩]
  unfold Fl4SpecA64.tcbSchedDequeue
  intro hm
  exact (by simpa using (List.mem_filter.1 hm).2 : False)

theorem chooseThread_ownQ : HT (fun _ => True) (fl4ChooseThread (Z := Unit)) (fun _ σ => OwnQ σ) := by
  unfold Fl4SpecA64.fl4ChooseThread
  refine HT.bind (Q := fun s σ => s = σ) (HT.get fun σ _ => rfl) fun s => ?_
  refine HT.ite (fun _ => ?_) (fun _ => HT.mono (switchTo_ownQ _) (fun _ _ => trivial) (fun _ _ h => h))
  exact HT.modify _ fun σ hσ => Or.inl (by rw [hσ])

theorem chooseNewThread_ownQ (limit : Nat) :
    HT (fun _ => True) (fl4ChooseNewThread (Z := Unit) limit) (fun _ σ => OwnQ σ) := by
  unfold Fl4SpecA64.fl4ChooseNewThread
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  exact chooseThread_ownQ

theorem selectCandidate_ownQ (limit : Nat) (cand cur idle : ObjRef) (dom : Domain) (wr : Bool) :
    HT (fun _ => True) (fl4SelectCandidate (Z := Unit) limit cand cur idle dom wr) (fun _ σ => OwnQ σ) := by
  unfold Fl4SpecA64.fl4SelectCandidate
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun prio => ?_
  have any : ∀ {α : Type} (m : SMonad Unit α), HT (fun _ => True) m (fun _ _ => True) :=
    fun _ _ _ _ _ => trivial
  have chain : ∀ f : ObjRef → List ObjRef → List ObjRef, HT (fun _ => True) (do
        tcbSchedAction (Z := Unit) f cand
        setSchedulerAction .chooseNewThread
        fl4ChooseNewThread limit) (fun _ σ => OwnQ σ) := fun f =>
    HT.bind (any _) fun _ => HT.bind (any _) fun _ => chooseNewThread_ownQ limit
  have tail : ∀ cp : Priority, HT (fun _ => True) (show SMonad Unit Unit from do
        let highest ← NonDet.gets (isHighestPrio dom prio)
        if (cur = idle ∨ prio < cp) ∧ ¬highest then
          (do tcbSchedAction (Z := Unit) tcbSchedEnqueue cand
              setSchedulerAction .chooseNewThread
              fl4ChooseNewThread limit)
        else if wr = true ∧ prio = cp then
          (do tcbSchedAction (Z := Unit) tcbSchedAppend cand
              setSchedulerAction .chooseNewThread
              fl4ChooseNewThread limit)
        else fl4SwitchToThread cand) (fun _ σ => OwnQ σ) := fun cp =>
    HT.bind (any _) fun _ => HT.ite (fun _ => chain _) (fun _ => HT.ite (fun _ => chain _) (fun _ => switchTo_ownQ cand))
  dsimp only
  exact HT.ite (fun _ => HT.bind (any _) tail) (fun _ => HT.bind (any _) tail)

theorem selectThread_ownQ (limit : Nat) :
    HT CtW (fl4SelectThread (Z := Unit) limit) (fun _ σ => OwnQ σ) := by
  unfold Fl4SpecA64.fl4SelectThread Fl4SpecA64.setSchedulerAction
  refine HT.bind (Q := fun _ σ => OwnQ σ) ?_ fun _ => HT.modify _ fun σ hσ => hσ
  unfold Fl4SpecA64.fl4SelectAction
  refine HT.bind (Q := fun s σ => CtW σ ∧ s = σ) (HT.get fun σ hσ => ⟨hσ, rfl⟩) fun s => ?_
  refine HT.when (fun hne => ?_) (fun hn σ hσ => hσ.1.ownQ (by rw [← hσ.2]; exact not_not.1 hn))
  dsimp only
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  cases hA : s.schedulerAction with
  | resumeCurThread => exact absurd hA hne
  | chooseNewThread => exact chooseNewThread_ownQ limit
  | switchThread c => exact selectCandidate_ownQ limit c _ _ _ _

theorem scAndTimer_ownQ (timer : State Unit → Fl4TimerView) :
    HT OwnQ (fl4ScAndTimer (Z := Unit) timer) (fun _ σ => OwnQ σ) := by
  have P : APres (fl4ScAndTimer (Z := Unit) timer) := (inferInstance : APresInst (fl4ScAndTimer (Z := Unit) timer)).pres
  refine HT.ofAP P OwnQ fun σ σ' k h => ?_
  obtain ⟨-, c, -, tcb, rq, i, -⟩ := k
  unfold OwnQ at h ⊢
  rw [c, i, rq]
  exact h.imp_right fun h x hx => h x ((tcb _ x).1 hx)

/-- **The schedule tail**: from the record's facts at the post-fire state, the FIA of the exit and `OwnQ`. -/
theorem schedTail_ctQ (limit : Nat) (timer : State Unit → Fl4TimerView) {σ1 τ : State Unit}
    (hR : FireRecA σ1) (hC : σ1.schedulerAction = .resumeCurThread → ∀ d p, σ1.curThread ∉ σ1.readyQueues d p)
    (h : ((), τ) ∈ (SchedTail limit timer σ1).1) : FIA τ ∧ OwnQ τ := by
  obtain ⟨hF, hI, hS, hRR⟩ := hR
  have c1 : CtW σ1 := fun e => ⟨hC e, fun hm => by
    by_cases ci : σ1.curThread = σ1.idleThread
    · obtain ⟨x, ex, hr⟩ := hRR _ hm
      rw [ci] at ex
      rw [hI x ex] at hr
      cases hr
    · exact ((SchedValidB.toA hF.1 hF.2).act e ci).2 hm⟩
  obtain ⟨⟨⟨⟩, σ2⟩, h21, h⟩ := mem_bindA.1 h
  have f2 := awaken_fia σ1 hF _ h21
  have c2 := awaken_ctw σ1 c1 _ h21
  obtain ⟨⟨⟨⟩, σ3⟩, h31, h⟩ := mem_bindA.1 h
  have f3 := checkDomainTime_fia σ2 f2 _ h31
  have c3 := checkDomainTime_ctw σ2 c2 _ h31
  have sw := hSw_of hF hS hRR h21 h31
  obtain ⟨⟨⟨⟩, σ4⟩, h41, h⟩ := mem_bindA.1 h
  have f4 := selectThread_fia limit σ3 ⟨f3, sw⟩ _ h41
  have o4 := selectThread_ownQ limit σ3 c3 _ h41
  exact ⟨scAndTimer_fia timer σ4 f4 _ h, scAndTimer_ownQ timer σ4 o4 _ h⟩

end

end Fl4ProofsA64.P3.Sched
