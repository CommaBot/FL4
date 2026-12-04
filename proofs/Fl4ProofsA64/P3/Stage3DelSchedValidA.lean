/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8, delete hooks): **F8 across the leaves of the cancel hooks**
(`cancel_all_ipc`, `cancel_all_signals`, `cancel_badged_sends`, `reply_remove`), shared pieces.

On `FIA` (`P3/Stage3SchedValidStepA`: F8 on the current thread's own SC, with the temporary F8(d)):

* `BoundActive t σ`: if `t`'s TCB has a bound SC, the SC is active (`ActTcbA`). For a woken waiter it is F8(c)'s
  `blk` captured before the state write.
* `possibleSwitchTo_fia'`: `possibleSwitchTo` keeps `FIA` from `BoundActive` of its target (a target without SC does
  nothing: the guard).
* `FIA.setNS`: a heap write that replaces a non-TCB, non-SC object by one keeps `FIA` (endpoint, notification, reply).
* `setThreadState_fia`: `setThreadState r ts` for a non-blocked `ts` keeps `FIA` and any predicate `R` preserved by
  a TCB replacement with the same SC and by action writes (`BoundActive t0`, ...).

No premise; new module.
-/
import Fl4ProofsA64.P3.Stage3SchedActivateA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Classical

noncomputable section

/-- A bound SC of `t`'s TCB is active. -/
def BoundActive (t : ObjRef) (σ : State Unit) : Prop :=
  ∀ x sc, σ.kheap t = some (.tcb x) → x.tcbSchedContext = some sc → ActTcbA σ t

theorem BoundActive.ofAct {t : ObjRef} {σ : State Unit} (h : ActTcbA σ t) : BoundActive t σ := fun _ _ _ _ => h

/-- `possibleSwitchTo` keeps `FIA` when its target's bound SC (if any) is active. -/
theorem possibleSwitchTo_fia' (target : ObjRef) :
    HT (fun σ => FIA σ ∧ BoundActive target σ) (possibleSwitchTo (Z := Unit) target) (fun _ σ => FIA σ) := by
  unfold Fl4SpecA64.possibleSwitchTo Fl4SpecA64.getTcbObjRef
  refine HT.bind (Q := fun scOpt σ => FIA σ ∧ (scOpt ≠ none → ActTcbA σ target))
    (HT.threadGet _ target fun σ hσ x hx => ⟨hσ.1, fun hne => ?_⟩) fun scOpt => ?_
  · cases hs : x.tcbSchedContext with
    | none => exact absurd hs hne
    | some sc => exact hσ.2 x sc hx hs
  refine HT.bind (Q := fun inq σ => (FIA σ ∧ (scOpt ≠ none → ActTcbA σ target)) ∧ inq = inReleaseQueue target σ)
    (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun inq => ?_
  refine HT.when (fun hc => ?_) (fun _ σ hσ => hσ.1.1)
  refine HT.mono (P := fun σ => FIA σ ∧ TgtA target σ) ?_
    (fun σ hσ => ⟨hσ.1.1, hσ.1.2 hc.1, fun m => hc.2 (by rw [hσ.2]; simp [inReleaseQueue, m])⟩) (fun _ _ h => h)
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

/-- A heap object that is neither a TCB nor an SC. -/
def NSKo (ko : KernelObject) : Prop := (∀ x, ko ≠ .tcb x) ∧ ∀ y n, ko ≠ .schedContext y n

theorem setNS_tkeep {σ : State Unit} {p : ObjRef} {ko o : KernelObject} (hp : σ.kheap p = some ko)
    (hko : NSKo ko) (ho : NSKo o) :
    TKeepA σ { σ with kheap := Function.update σ.kheap p (some o) } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun q y' hq => ?_, fun q y hq => ?_, ⟨fun q y k hq => ?_, rfl⟩⟩
  · by_cases e : q = p
    · subst e
      have hq' : o = .tcb y' := by simpa using hq
      exact absurd hq' (ho.1 y')
    · exact ⟨y', by simpa [Function.update_of_ne e] using hq, rfl, rfl⟩
  · by_cases e : q = p
    · subst e; rw [hp] at hq
      have hq' : ko = .tcb y := Option.some.inj hq
      exact absurd hq' (hko.1 y)
    · exact ⟨y, by simpa [Function.update_of_ne e] using hq, rfl⟩
  · by_cases e : q = p
    · subst e; rw [hp] at hq
      have hq' : ko = .schedContext y k := Option.some.inj hq
      exact absurd hq' (hko.2 y k)
    · exact ⟨y, by simpa [Function.update_of_ne e] using hq, rfl⟩

theorem FIA.setNS {σ : State Unit} {p : ObjRef} {ko o : KernelObject} (h : FIA σ) (hp : σ.kheap p = some ko)
    (hko : NSKo ko) (ho : NSKo o) : FIA { σ with kheap := Function.update σ.kheap p (some o) } :=
  h.ofTKeep (setNS_tkeep hp hko ho)

/-- **`setThreadState r ts` (a non-blocked `ts`) keeps `FIA` and any frame predicate `R`** preserved by a TCB
replacement with the same SC and by action writes. -/
theorem setThreadState_fia (r : ObjRef) (ts : ThreadState) (hts : BlockedTsA ts = false) (R : State Unit → Prop)
    (hT : ∀ σ p x x', σ.kheap p = some (.tcb x) → x'.tcbSchedContext = x.tcbSchedContext → R σ →
      R { σ with kheap := Function.update σ.kheap p (some (.tcb x')) })
    (hA : ∀ σ a, R σ → R { σ with schedulerAction := a }) :
    HT (fun σ => FIA σ ∧ R σ) (setThreadState (Z := Unit) r ts) (fun _ σ => FIA σ ∧ R σ) := by
  unfold Fl4SpecA64.setThreadState Fl4SpecA64.setThreadStateAct
  refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) ?_ fun _ => ?_
  · intro σ hσ r' hr
    unfold Fl4SpecA64.threadSet at hr
    obtain ⟨y1, hy1, h⟩ := mem_bindA.1 hr
    change y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) r σ) σ).1 at hy1
    cases hg : getTcb (Z := Unit) r σ with
    | none => rw [hg] at hy1; exact absurd hy1 (Set.notMem_empty _)
    | some x =>
      rw [hg] at hy1
      have e1 : y1 = (x, σ) := hy1
      subst e1
      obtain ⟨ko, hko, hr2⟩ := setObject_memA h
      rw [hr2]
      have hx := getTcb_kheapA hg
      exact ⟨hσ.1.ofTcbUpd hx (x' := { x with tcbState := ts }) rfl (fun hb => by rw [hts] at hb; cases hb),
        hT σ r x { x with tcbState := ts } hx rfl hσ.2⟩
  · refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) (HT.gets _ fun σ hσ => hσ) fun cur => ?_
    refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) (HT.gets _ fun σ hσ => hσ) fun act => ?_
    refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) (HT.gets _ fun σ hσ => hσ) fun sched => ?_
    exact HT.when (fun _ => HT.setAct .chooseNewThread (by intro e; cases e) R hA) (fun _ σ hσ => hσ)

end

end Fl4ProofsA64.P3.Sched
