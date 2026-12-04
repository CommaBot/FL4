/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8, queue item 2 and the restated exit): **`hSw` across `awaken` and
`checkDomainTime`, and `exit_spec` at the one post-fire state `σ1` of the actual schedule**.

* `RelRun σ`: every release-queue thread is runnable (`SchedSRN.run`, `J.sr.run.2`).
* `hSw_of`: from `FIA σ1`, `SwA σ1` and `RelRun σ1`, a pending switch target is `schedulable` after `awaken` and
  `checkDomainTime` (`awaken`'s `possibleSwitchTo` makes the release-queue head the target, which is `schedulable` once
  removed from the release queue: runnable by `RelRun`, active SC by F8(d)). `checkDomainTime` ends in
  `rescheduleRequired`, which makes the action `chooseNewThread`.
* `FireRecA σ1` := `FIA σ1 ∧ IdleSt σ1 ∧ SwA σ1 ∧ RelRun σ1`: **the one named hypothesis** of the restated exit
  theorems. It is "the record holds at `σ1` after the timer fires, with `YieldQueueRelA`": `FIA` is `schedValid`
  (`JStage3A.schedValid`), `IdleSt` is `SInvXA.idleTcb`, `SwA` is `ActIdleA.1`, `RelRun` is `SchedSRN.run` (`sr.run`).
  **Intended owner: the kernel-entry composition on entry**, which proves the record-level loop over `fl4TimerFires`
  (Lift 2a's signal arms); `sendSignal_fia` (`P3/Stage3SigSchedValidA`) is the F8 and `IdleSt` part of one signal arm.
  Not done here: `SwA` (`ActIdleA.1`) kept by one `sendSignal`. It needs the release-queue insertion of `postpone`
  (the woken thread is not the pending target: it was blocked) and `possibleSwitchTo_swa` (below) for the `schedulable`
  guard; it is the owner's part of the record-level signal arm, with `FireRecA`'s `SwA σ1` as its output.
* `exit_spec_at`, `JSyscallA.ofSchedExitAt`: `exit_spec` and `ofSchedExit` with `FireRecA σ1` at the actual `σ1`
  (and the schedule split as the fires, then `schedTail`) instead of the universally quantified `hAwk`/`hSw`/`hidle`.

Named premises: `FireRecA σ1` (above), the exit's non-idle current thread and the activation's `legal` / `hn`.

No other premise; new module.
-/
import Fl4ProofsA64.P3.Stage3ExitHcA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3EntryProjA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Classical

noncomputable section

/-- Every release-queue thread is runnable. -/
def RelRun (σ : State Unit) : Prop :=
  ∀ t ∈ σ.releaseQueue, ∃ x, σ.kheap t = some (.tcb x) ∧ runnable x.tcbState = true

theorem HT.and {α : Type} {m : SMonad Unit α} {P : State Unit → Prop} {Q1 Q2 : α → State Unit → Prop}
    (h1 : HT P m Q1) (h2 : HT P m Q2) : HT P m (fun a σ => Q1 a σ ∧ Q2 a σ) :=
  fun σ hσ r hr => ⟨h1 σ hσ r hr, h2 σ hσ r hr⟩

theorem swa_of_choose {σ : State Unit} (h : σ.schedulerAction = .chooseNewThread) : SwA σ :=
  fun t e => by rw [h] at e; cases e

theorem schedulable_transfer {σ σ' : State Unit} {u : ObjRef} (h : schedulable u σ = true)
    (hk : σ'.kheap = σ.kheap) (hr : ∀ x ∈ σ'.releaseQueue, x ∈ σ.releaseQueue) : schedulable u σ' = true := by
  obtain ⟨a, n, x, ex, hrun⟩ := schedulable_actA h
  exact schedulable_of_act (a.ofKh hk) (fun m => n (hr _ m)) ⟨x, by rw [hk]; exact ex, hrun⟩

theorem tcbSchedAction_keep (f : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) (R : State Unit → Prop)
    (hR : ∀ σ g, R σ → R { σ with readyQueues := g }) :
    HT R (tcbSchedAction (Z := Unit) f t) (fun _ σ => R σ) := by
  unfold Fl4SpecA64.tcbSchedAction
  refine HT.bind (Q := fun _ σ => R σ) (HT.threadGet _ t fun σ hσ x hx => hσ) fun d => ?_
  refine HT.bind (Q := fun _ σ => R σ) (HT.threadGet _ t fun σ hσ x hx => hσ) fun p => ?_
  unfold Fl4SpecA64.getTcbQueue
  refine HT.bind (Q := fun _ σ => R σ)
    (HT.bind (Q := fun _ σ => R σ) (HT.gets _ fun σ hσ => hσ) fun qs => HT.pure _ fun σ hσ => hσ) fun queue => ?_
  refine HT.bind (Q := fun _ σ => R σ) (HT.pure _ fun σ hσ => hσ) fun queue' => ?_
  unfold Fl4SpecA64.setTcbQueue
  exact HT.modify _ fun σ hσ => hR σ _ hσ

/-- `rescheduleRequired` ends with the action `chooseNewThread`. -/
theorem resched_choose :
    HT (fun _ => True) (rescheduleRequired (Z := Unit)) (fun _ σ => σ.schedulerAction = .chooseNewThread) := by
  unfold Fl4SpecA64.rescheduleRequired
  have fin : HT (fun _ => True) (setSchedulerAction (Z := Unit) .chooseNewThread)
      (fun _ σ => σ.schedulerAction = .chooseNewThread) := by
    unfold Fl4SpecA64.setSchedulerAction
    exact HT.modify _ fun _ _ => rfl
  refine HT.bind (Q := fun _ _ => True) (HT.gets _ fun σ _ => trivial) fun action => ?_
  cases action with
  | switchThread t =>
    dsimp only
    refine HT.bind (Q := fun _ _ => True) (HT.gets _ fun σ _ => trivial) fun sched => ?_
    exact HT.bind (Q := fun _ _ => True) (HT.when (fun _ σ _ r hr => trivial) (fun _ σ _ => trivial)) fun _ => fin
  | resumeCurThread => dsimp only; exact fin
  | chooseNewThread => dsimp only; exact fin

/-- **`possibleSwitchTo` keeps `SwA`** when its target is `schedulable` (the only branch that makes it the pending
target). -/
theorem possibleSwitchTo_swa (target : ObjRef) :
    HT (fun σ => SwA σ ∧ schedulable target σ = true) (possibleSwitchTo (Z := Unit) target)
      (fun _ σ => SwA σ) := by
  unfold Fl4SpecA64.possibleSwitchTo Fl4SpecA64.getTcbObjRef
  refine HT.bind (Q := fun _ σ => SwA σ ∧ schedulable target σ = true) (HT.threadGet _ target fun σ hσ x hx => hσ)
    fun scOpt => ?_
  refine HT.bind (Q := fun _ σ => SwA σ ∧ schedulable target σ = true) (HT.gets _ fun σ hσ => hσ) fun inq => ?_
  refine HT.when (fun hc => ?_) (fun _ σ hσ => hσ.1)
  refine HT.bind (Q := fun _ σ => SwA σ ∧ schedulable target σ = true) (HT.gets _ fun σ hσ => hσ) fun curDom => ?_
  refine HT.bind (Q := fun _ σ => SwA σ ∧ schedulable target σ = true)
    (HT.threadGet _ target fun σ hσ x hx => hσ) fun targetDom => ?_
  refine HT.bind (Q := fun _ σ => SwA σ ∧ schedulable target σ = true) (HT.gets _ fun σ hσ => hσ) fun action => ?_
  have enqT : HT (fun σ => SwA σ) (tcbSchedAction (Z := Unit) tcbSchedEnqueue target) (fun _ σ => SwA σ) :=
    tcbSchedAction_keep _ target (fun σ => SwA σ) (fun σ g h => h)
  refine HT.mono (Q := fun _ σ => SwA σ) ?_ (fun σ hσ => hσ) (fun _ σ h => h)
  refine HT.mono (P := fun σ => SwA σ ∧ schedulable target σ = true) ?_ (fun σ hσ => hσ) (fun _ σ h => h)
  refine HT.ite (fun _ => HT.mono enqT (fun σ h => h.1) (fun _ _ h => h)) (fun _ => ?_)
  refine HT.ite (fun _ => ?_) (fun _ => ?_)
  · exact HT.bind (Q := fun _ σ => SwA σ)
      (HT.mono resched_choose (fun _ _ => trivial) (fun _ σ h => swa_of_choose h)) fun _ => enqT
  · unfold Fl4SpecA64.setSchedulerAction
    exact HT.modify _ fun σ hσ t h => by
      injection h with e
      subst e
      exact hσ.2

/-- The thread's TCB (if any) is runnable. -/
def RunT (t : ObjRef) (σ : State Unit) : Prop := ∀ x, σ.kheap t = some (.tcb x) → runnable x.tcbState = true

/-- Release-queue removal keeps `FIA`, `SwA` and `RelRun`; a thread with an active SC and a runnable TCB is
`schedulable` once removed. -/
theorem relRemove_inv (t : ObjRef) :
    HT (fun σ => (FIA σ ∧ SwA σ ∧ RelRun σ) ∧ ActTcbA σ t ∧ RunT t σ) (tcbReleaseRemove (Z := Unit) t)
      (fun _ σ => (FIA σ ∧ SwA σ ∧ RelRun σ) ∧ schedulable t σ = true) := by
  unfold Fl4SpecA64.tcbReleaseRemove
  refine HT.bind (Q := fun qs σ => ((FIA σ ∧ SwA σ ∧ RelRun σ) ∧ ActTcbA σ t ∧ RunT t σ) ∧ qs = σ.releaseQueue)
    (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun qs => ?_
  refine HT.bind (Q := fun _ σ => ((FIA σ ∧ SwA σ ∧ RelRun σ) ∧ ActTcbA σ t ∧ RunT t σ) ∧ qs = σ.releaseQueue)
    (HT.when (fun _ => HT.modify _ fun σ hσ =>
      ⟨⟨⟨hσ.1.1.1.ofSame rfl rfl rfl rfl rfl rfl rfl, hσ.1.1.2.1, hσ.1.1.2.2⟩, hσ.1.2⟩, hσ.2⟩)
      (fun _ σ hσ => hσ)) fun _ => ?_
  refine HT.bind (Q := fun qs' σ => (((FIA σ ∧ SwA σ ∧ RelRun σ) ∧ ActTcbA σ t ∧ RunT t σ) ∧ qs = σ.releaseQueue) ∧
      qs' = tcbSchedDequeue t qs) (HT.pure _ fun σ hσ => ⟨hσ, rfl⟩) fun qs' => ?_
  refine HT.modify _ fun σ hσ => ?_
  obtain ⟨⟨⟨⟨hI, hS, hR⟩, hA, hRun⟩, hq⟩, hq'⟩ := hσ
  have sub : ∀ x ∈ qs', x ∈ σ.releaseQueue := fun x hx => by
    rw [hq'] at hx
    rw [← hq]
    exact (List.mem_filter.1 hx).1
  have hn : t ∉ qs' := fun hm => by
    rw [hq'] at hm
    exact (by simpa using (List.mem_filter.1 hm).2 : False)
  refine ⟨⟨hI.ofRelSub rfl rfl sub rfl rfl rfl rfl, fun u hu => schedulable_transfer (hS u hu) rfl sub,
    fun u hu => hR u (sub u hu)⟩, ?_⟩
  exact schedulable_of_act (hA.ofKh rfl) hn (by obtain ⟨x, sc, ex, -⟩ := hA; exact ⟨x, ex, hRun x ex⟩)

/-- One `awaken` iteration keeps `FIA`, `SwA` and `RelRun`. -/
theorem tcbReleaseDequeue_swa :
    HT (fun σ => FIA σ ∧ SwA σ ∧ RelRun σ) (tcbReleaseDequeue (Z := Unit))
      (fun _ σ => FIA σ ∧ SwA σ ∧ RelRun σ) := by
  unfold Fl4SpecA64.tcbReleaseDequeue
  refine HT.bind (Q := fun rq σ => (FIA σ ∧ SwA σ ∧ RelRun σ) ∧ rq = σ.releaseQueue)
    (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun rq => ?_
  refine HT.bind (Q := fun _ σ => ((FIA σ ∧ SwA σ ∧ RelRun σ) ∧ rq = σ.releaseQueue) ∧ rq ≠ [])
    (HT.assert fun hne σ hσ => ⟨hσ, hne⟩) fun _ => ?_
  refine HT.bind (Q := fun _ σ => (FIA σ ∧ SwA σ ∧ RelRun σ) ∧ schedulable (the rq.head?) σ = true) ?_ fun _ => ?_
  · refine HT.mono (relRemove_inv (the rq.head?)) (fun σ hσ => ?_) (fun _ _ h => h)
    obtain ⟨⟨⟨hI, hS, hR⟩, hq⟩, hne⟩ := hσ
    have hmem : the rq.head? ∈ σ.releaseQueue := by
      rw [← hq]
      cases rq with
      | nil => exact absurd rfl hne
      | cons a l => exact List.mem_cons_self
    obtain ⟨x, ex, hrun⟩ := hR _ hmem
    refine ⟨⟨hI, hS, hR⟩, hI.2 _ hmem, fun y hy => ?_⟩
    rw [ex] at hy
    have := KernelObject.tcb.inj (Option.some.inj hy)
    subst this
    exact hrun
  · refine HT.mono (HT.and (P := fun σ => (FIA σ ∧ SwA σ ∧ RelRun σ) ∧ schedulable (the rq.head?) σ = true)
      (HT.mono (possibleSwitchTo_fia' (the rq.head?) RelRun (fun σ f h => h) (fun σ a h => h))
        (fun σ h => ⟨h.1.1, BoundActive.ofAct (schedulable_actA h.2).1, h.1.2.2⟩) (fun _ _ h => h))
      (HT.mono (possibleSwitchTo_swa (the rq.head?)) (fun σ h => ⟨h.1.2.1, h.2⟩) (fun _ _ h => h)))
      (fun σ h => h) (fun _ σ h => ⟨h.1.1, h.2, h.1.2⟩)

theorem awaken_swa : HT (fun σ => FIA σ ∧ SwA σ ∧ RelRun σ) (awaken (Z := Unit))
    (fun _ σ => FIA σ ∧ SwA σ ∧ RelRun σ) := by
  unfold Fl4SpecA64.awaken
  exact HT.whileLoop (fun σ => FIA σ ∧ SwA σ ∧ RelRun σ) () fun _ => tcbReleaseDequeue_swa

theorem checkDomainTime_swa : HT (fun σ => SwA σ) (checkDomainTime (Z := Unit)) (fun _ σ => SwA σ) := by
  unfold Fl4SpecA64.checkDomainTime
  refine HT.bind (Q := fun _ σ => SwA σ) (HT.gets _ fun σ hσ => hσ) fun exp => ?_
  refine HT.when (fun _ => ?_) (fun _ σ hσ => hσ)
  refine HT.bind (Q := fun _ σ => SwA σ) (HT.modify _ fun σ hσ => hσ) fun _ => ?_
  exact HT.mono resched_choose (fun _ _ => trivial) (fun _ σ h => swa_of_choose h)

/-- **`hSw`** at the one post-fire state `σ1`: a pending switch target is `schedulable` after `awaken` and
`checkDomainTime`. -/
theorem hSw_of {σ1 σ2 σ3 : State Unit} (hF : FIA σ1) (hS : SwA σ1) (hR : RelRun σ1)
    (h2 : ((), σ2) ∈ (awaken (Z := Unit) σ1).1) (h3 : ((), σ3) ∈ (checkDomainTime (Z := Unit) σ2).1) : SwA σ3 :=
  checkDomainTime_swa σ2 (awaken_swa σ1 ⟨hF, hS, hR⟩ _ h2).2.1 _ h3

/-- **The record at the post-fire state** (module docstring): the one named hypothesis of the restated exit. -/
def FireRecA (σ1 : State Unit) : Prop := FIA σ1 ∧ IdleSt σ1 ∧ SwA σ1 ∧ RelRun σ1

/-- The schedule after the timer pass. -/
abbrev SchedTail (limit : Nat) (timer : State Unit → Fl4TimerView) : SMonad Unit Unit :=
  (do awaken (Z := Unit)
      checkDomainTime
      fl4SelectThread limit
      fl4ScAndTimer timer)

theorem fl4Schedule_of_tail (limit : Nat) (timer : State Unit → Fl4TimerView) {σ0 σ1 τ : State Unit}
    (hf : fl4TimerFires σ0 σ1) (h : ((), τ) ∈ (SchedTail limit timer σ1).1) :
    ((), τ) ∈ (fl4Schedule (Z := Unit) limit timer σ0).1 := by
  unfold fl4Schedule
  exact mem_bindA.2 ⟨((), σ1), mem_fl4Awaken.2 hf, h⟩

/-- **`exit_spec` at the actual post-fire state**: `schedule`'s tail from `σ1` (the record holding there) then
`activate_thread` leave an `FIA` state at `resumeCurThread`, with the idle TCB in `idleThreadState` after the tail. -/
theorem exit_spec_at (limit : Nat) (timer : State Unit → Fl4TimerView) {σ0 σ1 τ1 τ2 : State Unit}
    (hf : fl4TimerFires σ0 σ1) (hR : FireRecA σ1) (h1 : ((), τ1) ∈ (SchedTail limit timer σ1).1)
    (h2 : ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1) :
    FIA τ2 ∧ τ2.schedulerAction = .resumeCurThread ∧ IdleSt τ1 := by
  have hidle : IdleSt τ1 := hR.2.1.ofCells (schedTail_cells limit timer σ1 _ h1)
  obtain ⟨⟨⟨⟩, σ2⟩, h21, h⟩ := mem_bindA.1 h1
  have f2 := awaken_fia σ1 hR.1 _ h21
  obtain ⟨⟨⟨⟩, σ3⟩, h31, h⟩ := mem_bindA.1 h
  have f3 := checkDomainTime_fia σ2 f2 _ h31
  have sw := hSw_of hR.1 hR.2.2.1 hR.2.2.2 h21 h31
  obtain ⟨⟨⟨⟩, σ4⟩, h41, h⟩ := mem_bindA.1 h
  have f4 := selectThread_fia limit σ3 ⟨f3, sw⟩ _ h41
  have F1 := scAndTimer_fia timer σ4 f4 _ h
  have A1 := fl4Schedule_actA limit timer (fl4Schedule_of_tail limit timer hf h1)
  refine ⟨?_, ?_, hidle⟩
  all_goals
    have := activate_act τ1 A1 (fun x hx hrs => ?_) τ1 ⟨rfl, F1⟩ _ h2
    first | exact this.1 | exact this.2
  all_goals
    have hne : τ1.curThread ≠ τ1.idleThread := fun e => by
      rw [e] at hx
      rw [hidle x hx] at hrs
      cases hrs
    exact F1.1.act A1 hne

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`JSyscallA` at the state a kernel exit leaves, at the actual post-fire state `σ1`**: `ofSchedExit` with the one
hypothesis `FireRecA σ1` (module docstring) instead of `hAwk`/`hSw`/`hidle`, and `running`/`curSc`/`cur` derived from
the exit relation (`exit_fields_rel`). Remaining hypotheses: `FireRecA σ1` (owner: the entry composition), `hC0`
(`Z.C` has no null SC: the entry's), `hnid`, `legal`, `hn` (the exit's non-idle current thread and the activation's
state: the entry's). -/
theorem JSyscallA.ofSchedExitAt {A : Type} {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {m : McState}
    (limit : Nat) (timer : State Unit → Fl4TimerView) {σ0 σ1 τ1 τ2 : State Unit}
    (hf : fl4TimerFires σ0 σ1) (hR : FireRecA σ1) (h1 : ((), τ1) ∈ (SchedTail limit timer σ1).1)
    (h2 : ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1)
    (J : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a τ2 m)
    (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64) (hnid : τ2.curThread ≠ τ2.idleThread)
    (legal : ∀ y, τ1.kheap τ1.curThread = some (.tcb y) → ActivateStateOKA y.tcbState)
    (hn : ∀ y, τ1.kheap τ1.curThread = some (.tcb y) → y.tcbState ≠ .idleThreadState) :
    JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a τ2 m := by
  have E := exit_spec_at limit timer hf hR h1 h2
  have F := exit_fields_rel limit timer (fl4Schedule_of_tail limit timer hf h1) h2 J.toJStage3A.yieldQueueA hC0 J.schedValid E.2.1
    hnid legal hn
  exact JSyscallA.ofExit J E.2.1 F.1 F.2.1 F.2.2

end

end

end Fl4ProofsA64.P3.Sched
