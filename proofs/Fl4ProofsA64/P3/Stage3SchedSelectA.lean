/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8): **F8 across the schedule exit, template step 2: thread selection**
(`fl4SelectThread`).

On `FIA` (`P3/Stage3SchedValidStepA`: F8 stated on the current thread's own SC, with the temporary F8(d)):

* `maxNonEmptyQueue_mem`: with a non-empty ready queue, `maxNonEmptyQueue` is one of them (`setMax` on the finite
  priority set);
* `switchTo_fia`, `chooseThread_fia`, `chooseNewThread_fia`: choosing a thread keeps `FIA` and leaves a current
  thread with an active SC outside the release queue (`CurOKA`): the new thread is a ready-queue member (F8(a)) or
  the idle thread;
* `selectCandidate_fia`, `selectAction_fia`: the pending switch target is `schedulable` (`SwA`, `ActIdleA.1`), the
  outgoing thread is enqueued under `schedulable`;
* `selectThread_fia`: after the final `setSchedulerAction .resumeCurThread` the current thread's `act` clause holds
  (`CurOKA`).

Named premises: the temporary F8(d) inside `FIA`; `SwA` (the record's `ActIdleA.1` at the start).
-/
import Fl4ProofsA64.P3.Stage3SchedValidStepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Classical

noncomputable section

/-- The current thread, if not idle, has an active SC and is outside the release queue. -/
def CurOKA (σ : State Unit) : Prop := σ.curThread ≠ σ.idleThread → TgtA σ.curThread σ

/-- A pending switch target is `schedulable` (`ActIdleA.1`). -/
def SwA (σ : State Unit) : Prop := ∀ t, σ.schedulerAction = .switchThread t → schedulable t σ = true

theorem maxNonEmptyQueue_mem (q : Priority → ReadyQueue) (h : ¬ ∀ p, q p = []) :
    ∃ p, q p ≠ [] ∧ maxNonEmptyQueue q = q p := by
  have hex : ∃! m : Priority, m ∈ {p | q p ≠ []} ∧ ∀ x ∈ {p | q p ≠ []}, x ≤ m := by
    obtain ⟨p0, hp0⟩ := not_forall.1 h
    let T : Finset Nat := (Finset.range 256).filter (fun n => ∃ p : Priority, p.toNat = n ∧ q p ≠ [])
    have memT : ∀ x : Priority, q x ≠ [] → x.toNat ∈ T := fun x hx =>
      Finset.mem_filter.2 ⟨Finset.mem_range.2 x.isLt, x, rfl, hx⟩
    have hT : T.Nonempty := ⟨p0.toNat, memT p0 hp0⟩
    obtain ⟨pm, hpm, hqm⟩ := (Finset.mem_filter.1 (Finset.max'_mem T hT)).2
    refine ⟨pm, ⟨hqm, fun x hx => ?_⟩, fun y ⟨hy, hy2⟩ => ?_⟩
    · rw [BitVec.le_def, hpm]; exact Finset.le_max' T x.toNat (memT x hx)
    · have h1 := hy2 pm hqm
      rw [BitVec.le_def] at h1
      have h2 : y.toNat ≤ T.max' hT := Finset.le_max' T y.toNat (memT y hy)
      rw [← hpm] at h2
      exact BitVec.eq_of_toNat_eq (le_antisymm h2 h1)
  refine ⟨Classical.choose hex, (Classical.choose_spec hex).1.1, ?_⟩
  unfold maxNonEmptyQueue setMax The
  rw [dif_pos hex]

namespace HT
variable {P : State Unit → Prop}

theorem get {Q : State Unit → State Unit → Prop} (h : ∀ σ, P σ → Q σ σ) :
    HT P (NonDet.get : SMonad Unit (State Unit)) Q := fun σ hσ r hr => by
  have e : r = (σ, σ) := hr
  rw [e]; exact h σ hσ

theorem selectF {α : Type} (S : Set α × Prop) {Q : α → State Unit → Prop} (h : ∀ σ, P σ → ∀ a, Q a σ) :
    HT P (NonDet.selectF S : SMonad Unit α) Q := fun σ hσ r hr => by
  have e : r.2 = σ := hr.2
  rw [e]; exact h σ hσ r.1

end HT

theorem doExtendedOp_fia (eop : DetExtMonad Unit) : HT FIA (doExtendedOp (Z := Unit) eop) (fun _ σ => FIA σ) := by
  unfold Fl4SpecA64.doExtendedOp
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.get fun σ hσ => hσ) fun ex => ?_
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.selectF _ fun σ hσ a => hσ) fun r => ?_
  exact HT.modify _ fun σ hσ => hσ.ofSame rfl rfl rfl rfl rfl rfl rfl

theorem nextDomain_fia (limit : Nat) : HT FIA (fl4NextDomain (Z := Unit) limit) (fun _ σ => FIA σ) := by
  unfold Fl4SpecA64.fl4NextDomain
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.modify _ fun σ hσ => hσ.ofSame rfl rfl rfl rfl rfl rfl rfl) fun _ => ?_
  exact doExtendedOp_fia _

theorem switchTo_fia (t : ObjRef) :
    HT (fun σ => FIA σ ∧ TgtA t σ) (fl4SwitchToThread (Z := Unit) t) (fun _ σ => FIA σ ∧ CurOKA σ) := by
  unfold Fl4SpecA64.fl4SwitchToThread
  refine HT.bind (Q := fun _ σ => FIA σ ∧ TgtA t σ)
    (HT.mono (HT.deq t (TgtA t) (fun σ f h => h)) (fun σ hσ => hσ) (fun _ σ h => h)) fun _ => ?_
  exact HT.modify _ fun σ hσ => ⟨⟨⟨hσ.1.1.rq, fun _ _ => hσ.2, hσ.1.1.blk⟩, hσ.1.2⟩, fun _ => hσ.2⟩

theorem chooseThread_fia : HT FIA (fl4ChooseThread (Z := Unit)) (fun _ σ => FIA σ ∧ CurOKA σ) := by
  unfold Fl4SpecA64.fl4ChooseThread
  refine HT.bind (Q := fun s σ => FIA σ ∧ s = σ) (HT.get fun σ hσ => ⟨hσ, rfl⟩) fun s => ?_
  refine HT.ite (fun hq => ?_) (fun hq => ?_)
  · exact HT.modify _ fun σ hσ => by
      obtain ⟨hI, hs⟩ := hσ
      subst hs
      exact ⟨⟨⟨hI.1.rq, fun _ h => absurd rfl h, hI.1.blk⟩, hI.2⟩, fun h => absurd rfl h⟩
  · refine HT.mono (P := fun σ => FIA σ ∧ TgtA (the (maxNonEmptyQueue (s.readyQueues s.curDomain)).head?) σ ∧ s = σ)
      (HT.mono (switchTo_fia _) (fun σ hσ => ⟨hσ.1, hσ.2.1⟩) (fun _ σ h => h)) ?_ (fun _ _ h => h)
    intro σ hσ
    obtain ⟨hI, hs⟩ := hσ
    subst hs
    obtain ⟨p, hp, hm⟩ := maxNonEmptyQueue_mem (s.readyQueues s.curDomain) hq
    have hmem : the (maxNonEmptyQueue (s.readyQueues s.curDomain)).head? ∈ s.readyQueues s.curDomain p := by
      rw [hm]
      cases hl : s.readyQueues s.curDomain p with
      | nil => exact absurd hl hp
      | cons a l => exact List.mem_cons_self
    exact ⟨hI, hI.1.rq _ _ _ hmem, rfl⟩

theorem chooseNewThread_fia (limit : Nat) :
    HT FIA (fl4ChooseNewThread (Z := Unit) limit) (fun _ σ => FIA σ ∧ CurOKA σ) := by
  unfold Fl4SpecA64.fl4ChooseNewThread
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.gets _ fun σ hσ => hσ) fun domTime => ?_
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.when (fun _ => nextDomain_fia limit) (fun _ σ hσ => hσ)) fun _ => ?_
  exact chooseThread_fia

theorem selectCandidate_fia (limit : Nat) (cand cur idle : ObjRef) (dom : Domain) (wr : Bool) :
    HT (fun σ => FIA σ ∧ TgtA cand σ) (fl4SelectCandidate (Z := Unit) limit cand cur idle dom wr)
      (fun _ σ => FIA σ ∧ CurOKA σ) := by
  unfold Fl4SpecA64.fl4SelectCandidate
  refine HT.bind (Q := fun _ σ => FIA σ ∧ TgtA cand σ) (HT.threadGet _ cand fun σ hσ x hx => hσ) fun prio => ?_
  have chain : HT (fun σ => FIA σ ∧ TgtA cand σ) (do
        tcbSchedAction (Z := Unit) tcbSchedEnqueue cand
        setSchedulerAction .chooseNewThread
        fl4ChooseNewThread limit) (fun _ σ => FIA σ ∧ CurOKA σ) := by
    refine HT.bind (Q := fun _ σ => FIA σ ∧ TgtA cand σ)
      (HT.mono (HT.enq cand (TgtA cand) (fun σ f h => h)) (fun σ hσ => ⟨hσ.1, hσ.2, hσ.2.1, hσ.2.2⟩)
        (fun _ _ h => h)) fun _ => ?_
    refine HT.bind (Q := fun _ σ => FIA σ ∧ TgtA cand σ)
      (HT.setAct .chooseNewThread (by intro e; cases e) (TgtA cand) (fun σ a h => h)) fun _ => ?_
    exact HT.mono (chooseNewThread_fia limit) (fun σ hσ => hσ.1) (fun _ _ h => h)
  have chain2 : HT (fun σ => FIA σ ∧ TgtA cand σ) (do
        tcbSchedAction (Z := Unit) tcbSchedAppend cand
        setSchedulerAction .chooseNewThread
        fl4ChooseNewThread limit) (fun _ σ => FIA σ ∧ CurOKA σ) := by
    refine HT.bind (Q := fun _ σ => FIA σ ∧ TgtA cand σ)
      (HT.mono (HT.app cand (TgtA cand) (fun σ f h => h)) (fun σ hσ => ⟨hσ.1, hσ.2, hσ.2.1, hσ.2.2⟩)
        (fun _ _ h => h)) fun _ => ?_
    refine HT.bind (Q := fun _ σ => FIA σ ∧ TgtA cand σ)
      (HT.setAct .chooseNewThread (by intro e; cases e) (TgtA cand) (fun σ a h => h)) fun _ => ?_
    exact HT.mono (chooseNewThread_fia limit) (fun σ hσ => hσ.1) (fun _ _ h => h)
  have tail : ∀ cp : Priority, HT (fun σ => FIA σ ∧ TgtA cand σ) (show SMonad Unit Unit from do
        let highest ← NonDet.gets (isHighestPrio dom prio)
        if (cur = idle ∨ prio < cp) ∧ ¬highest then
          (do tcbSchedAction (Z := Unit) tcbSchedEnqueue cand
              setSchedulerAction .chooseNewThread
              fl4ChooseNewThread limit)
        else if wr = true ∧ prio = cp then
          (do tcbSchedAction (Z := Unit) tcbSchedAppend cand
              setSchedulerAction .chooseNewThread
              fl4ChooseNewThread limit)
        else fl4SwitchToThread cand) (fun _ σ => FIA σ ∧ CurOKA σ) := fun cp => by
    refine HT.bind (Q := fun _ σ => FIA σ ∧ TgtA cand σ) (HT.gets _ fun σ hσ => hσ) fun highest => ?_
    refine HT.ite (fun _ => chain) (fun _ => ?_)
    exact HT.ite (fun _ => chain2) (fun _ => switchTo_fia cand)
  dsimp only
  exact HT.ite (fun _ => HT.bind (Q := fun _ σ => FIA σ ∧ TgtA cand σ) (HT.pure _ fun σ hσ => hσ) tail)
    (fun _ => HT.bind (Q := fun _ σ => FIA σ ∧ TgtA cand σ) (HT.threadGet _ cur fun σ hσ x hx => hσ) tail)

end

end Fl4ProofsA64.P3.Sched
