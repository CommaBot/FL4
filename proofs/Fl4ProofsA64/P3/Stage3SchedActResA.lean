/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b slice 1): **the scheduler spec functions keep the scheduler action**.

`APres m` (`PresR ActKeepA m`): every result state of the spec computation `m` has the start state's
`schedulerAction`. A parallel of `SPresA` (`P3/SpecFrameCalcA`) over the leaves of `fl4ScAndTimer`: the class
`APresInst`, the writing primitives (`threadSet`, `updateSchedContext`, `doMachineOp`), the refill functions and the
timer tail. The footprint argument ("those leaves never write the action word") is exactly this: they write the heap,
the refills, the machine state, `reprogramTimer` and `curSc` only.

* **`fl4ScAndTimer_apres`**.
* **`actOfA_resume`**, **`YieldQueueRelA.actionW_zero`**: a related state at `resumeCurThread` has action word `0`.
* **`fl4Schedule_actA`**: every outcome of `fl4Schedule` has `schedulerAction = .resumeCurThread` (its
  `fl4SelectThread` ends with `setSchedulerAction .resumeCurThread`, then `fl4ScAndTimer` keeps it).

No premise; new module.
-/
import Fl4ProofsA64.P3.SpecFrameSchedA
import Fl4ProofsA64.P3.SpecFrA
import Fl4ProofsA64.P3.ScYieldQueueA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

/-- The scheduler action is kept. -/
def ActKeepA (σ σ' : Fl4SpecA64.State Unit) : Prop := σ'.schedulerAction = σ.schedulerAction

instance : PreO ActKeepA where
  refl _ := rfl
  trans h1 h2 := h2.trans h1

/-- Scheduler-action preservation of a spec computation. -/
abbrev APres {α : Type} (m : SMonad Unit α) : Prop := PresR ActKeepA m

class APresInst {α : Type} (m : SMonad Unit α) : Prop where
  pres : APres m

instance {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : APresInst m]
    [hf : ∀ a, APresInst (f a)] : APresInst (m >>= f) :=
  ⟨PresR.bind hm.pres fun a => (hf a).pres⟩
instance {α : Type} (a : α) : APresInst (pure a : SMonad Unit α) := ⟨PresR.pure a⟩
instance {α : Type} (f : State Unit → α) : APresInst (NonDet.gets f : SMonad Unit α) := ⟨PresR.gets f⟩
instance : APresInst (NonDet.get : SMonad Unit (State Unit)) := ⟨PresR.get⟩
instance {α : Type} (f : State Unit → Option α) : APresInst (NonDet.getsThe f : SMonad Unit α) :=
  ⟨PresR.getsThe f⟩
instance {α : Type} (o : Option α) : APresInst (NonDet.assertOpt o : SMonad Unit α) := ⟨PresR.assertOpt o⟩
instance (P : Prop) : APresInst (NonDet.assert P : SMonad Unit Unit) := ⟨PresR.assert P⟩
instance {α : Type} : APresInst (NonDet.fail : SMonad Unit α) := ⟨PresR.fail⟩
instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : APresInst m] :
    APresInst (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩
instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : APresInst m] :
    APresInst (@NonDet.unless (State Unit) P d m) := ⟨PresR.unless' h.pres⟩
instance {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : APresInst a] [hb : APresInst b] :
    APresInst (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩
instance {β γ : Type} {f : γ → SMonad Unit β} [hf : ∀ a, APresInst (f a)] (l : List γ) :
    APresInst (NonDet.mapM f l) := ⟨PresR.mapM (fun a => (hf a).pres) l⟩
instance {α : Type} {C : α → State Unit → Prop} {B : α → SMonad Unit α} [hB : ∀ a, APresInst (B a)] (r : α) :
    APresInst (NonDet.whileLoop C B r) := ⟨PresR.whileLoop (fun a => (hB a).pres) r⟩
instance {α : Type} (S : Set α × Prop) : APresInst (NonDet.selectF S : SMonad Unit α) := ⟨PresR.selectF S⟩
instance {α : Type} {f : α → SMonad Unit Unit} [hf : ∀ a, APresInst (f a)] (o : Option α) :
    APresInst (NonDet.maybeM f o) := by
  cases o
  · exact ⟨PresR.pure _⟩
  · exact hf _

/-- A state modification off the scheduler action. -/
theorem APres.modify_fix (f : State Unit → State Unit) (h : ∀ σ, (f σ).schedulerAction = σ.schedulerAction) :
    APres (NonDet.modify f : SMonad Unit Unit) := PresR.modify f h

macro "apres" : tactic => `(tactic|
  repeat' (first
    | exact APresInst.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | (refine APres.modify_fix _ (fun _ => rfl))
    | dsimp only
    | split))

/-! ## The writing primitives -/

theorem threadSet_apres (f : Fl4SpecA64.Tcb → Fl4SpecA64.Tcb) (t : Fl4SpecA64.ObjRef) :
    APres (threadSet (Z := Unit) f t) := by
  intro σ r hr
  obtain ⟨y1, hy1, h⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨ko, hko, hr2⟩ := setObject_memA h
    rw [hr2]
    rfl

instance (f : Fl4SpecA64.Tcb → Fl4SpecA64.Tcb) (t : Fl4SpecA64.ObjRef) : APresInst (threadSet (Z := Unit) f t) :=
  ⟨threadSet_apres f t⟩

theorem updateSchedContext_apres (f : Fl4SpecA64.SchedContext → Fl4SpecA64.SchedContext) (p : Fl4SpecA64.ObjRef) :
    APres (updateSchedContext (Z := Unit) p f) := by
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
      rfl
    | _ => exact absurd h (Set.notMem_empty _)

instance (p : Fl4SpecA64.ObjRef) (f : Fl4SpecA64.SchedContext → Fl4SpecA64.SchedContext) :
    APresInst (updateSchedContext (Z := Unit) p f) := ⟨updateSchedContext_apres f p⟩

theorem doMachineOp_apres {α : Type} (mop : NonDet MachineState α) : APres (doMachineOp (Z := Unit) mop) := by
  intro σ r hr
  obtain ⟨y1, hy1, hr⟩ := hr
  have e1 : y1 = (σ.machineState, σ) := hy1
  subst e1
  obtain ⟨⟨⟨a, ms'⟩, s2⟩, hy2, hr⟩ := hr
  have e2 : s2 = σ := hy2.2
  subst e2
  obtain ⟨y3, hy3, hr⟩ := hr
  have e3 : y3 = ((), { s2 with machineState := ms' }) := hy3
  subst e3
  have e4 : r = (a, { s2 with machineState := ms' }) := hr
  rw [e4]
  rfl

instance {α : Type} (mop : NonDet MachineState α) : APresInst (doMachineOp (Z := Unit) mop) :=
  ⟨doMachineOp_apres mop⟩

/-! ## Readers and small writers -/

instance {α : Type} (f : Tcb → α) (t : ObjRef) : APresInst (threadGet (Z := Unit) f t) :=
  ⟨by unfold threadGet; apres⟩
instance (f : Tcb → Option ObjRef) (r : ObjRef) : APresInst (getTcbObjRef (Z := Unit) f r) :=
  ⟨by unfold getTcbObjRef; apres⟩
instance (r : ObjRef) : APresInst (getThreadState (Z := Unit) r) := ⟨by unfold getThreadState; apres⟩
instance (d : Domain) (p : Priority) : APresInst (getTcbQueue (Z := Unit) d p) := ⟨by unfold getTcbQueue; apres⟩
instance (d : Domain) (p : Priority) (q : ReadyQueue) : APresInst (setTcbQueue (Z := Unit) d p q) :=
  ⟨by unfold setTcbQueue; apres⟩
instance (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) : APresInst (tcbSchedAction (Z := Unit) a t) :=
  ⟨by unfold tcbSchedAction; apres⟩
instance (t : ObjRef) : APresInst (tcbReleaseRemove (Z := Unit) t) := ⟨by unfold tcbReleaseRemove; apres⟩

instance (p : ObjRef) : APresInst (getObject (Z := Unit) p) := ⟨by unfold getObject; apres⟩
instance (p : ObjRef) : APresInst (getSchedContext (Z := Unit) p) := ⟨by unfold getSchedContext; apres⟩
instance (f : SchedContext → Option ObjRef) (p : ObjRef) : APresInst (getScObjRef (Z := Unit) f p) :=
  ⟨by unfold getScObjRef; apres⟩
instance (p : ObjRef) : APresInst (getRefills (Z := Unit) p) := ⟨by unfold getRefills; apres⟩
instance (p : ObjRef) : APresInst (getRefillHead (Z := Unit) p) := ⟨by unfold getRefillHead; apres⟩
instance (p : ObjRef) : APresInst (getRefillTail (Z := Unit) p) := ⟨by unfold getRefillTail; apres⟩
instance (p : ObjRef) : APresInst (getScRefillReady (Z := Unit) p) := ⟨by unfold getScRefillReady; apres⟩
instance (p : ObjRef) (u : Ticks) : APresInst (getScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold getScRefillSufficient; apres⟩
instance (p : ObjRef) (u : Ticks) : APresInst (fl4GetScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold fl4GetScRefillSufficient; apres⟩
instance (p : ObjRef) : APresInst (getScActive (Z := Unit) p) := ⟨by unfold getScActive; apres⟩
instance (p : ObjRef) : APresInst (isRoundRobin (Z := Unit) p) := ⟨by unfold isRoundRobin; apres⟩

/-! ### Refills -/

instance (p : ObjRef) (f : Refill → Refill) : APresInst (updateRefillHd (Z := Unit) p f) :=
  ⟨by unfold updateRefillHd; apres⟩
instance (p : ObjRef) (f : Refill → Refill) : APresInst (updateRefillTl (Z := Unit) p f) :=
  ⟨by unfold updateRefillTl; apres⟩
instance (p : ObjRef) (r : Refill) : APresInst (refillAddTail (Z := Unit) p r) := ⟨by unfold refillAddTail; apres⟩
instance (p : ObjRef) : APresInst (refillPopHead (Z := Unit) p) := ⟨by unfold refillPopHead; apres⟩
instance (p : ObjRef) : APresInst (refillSize (Z := Unit) p) := ⟨by unfold refillSize; apres⟩
instance (p : ObjRef) : APresInst (refillSingle (Z := Unit) p) := ⟨by unfold refillSingle; apres⟩
instance (p : ObjRef) : APresInst (refillFull (Z := Unit) p) := ⟨by unfold refillFull; apres⟩
instance (p : ObjRef) (r : Refill) : APresInst (scheduleUsed (Z := Unit) p r) := ⟨by unfold scheduleUsed; apres⟩
instance (p : ObjRef) : APresInst (mergeOverlappingRefills (Z := Unit) p) := ⟨by unfold mergeOverlappingRefills; apres⟩
instance (p : ObjRef) : APresInst (refillHeadOverlappingLoop (Z := Unit) p) :=
  ⟨by unfold refillHeadOverlappingLoop; apres⟩
instance (p : ObjRef) : APresInst (refillUnblockCheck (Z := Unit) p) := ⟨by unfold refillUnblockCheck; apres⟩
instance (o : Option ObjRef) (a b : Option Bool) : APresInst (ifCondRefillUnblockCheck (Z := Unit) o a b) :=
  ⟨by unfold ifCondRefillUnblockCheck; apres⟩
instance (p : ObjRef) : APresInst (mergeNonoverlappingHeadRefill (Z := Unit) p) :=
  ⟨by unfold mergeNonoverlappingHeadRefill; apres⟩
instance (m : Ticks) (p : ObjRef) : APresInst (headInsufficientLoopWith (Z := Unit) m p) :=
  ⟨by unfold headInsufficientLoopWith; apres⟩
instance (p : ObjRef) (u : Ticks) : APresInst (chargeEntireHeadRefill (Z := Unit) p u) :=
  ⟨by unfold chargeEntireHeadRefill; apres⟩
instance (l : Ticks) (p : ObjRef) (u : Ticks) : APresInst (handleOverrunWith (Z := Unit) l p u) :=
  ⟨by unfold handleOverrunWith; apres⟩
instance (l m u : Ticks) : APresInst (refillBudgetCheckWith (Z := Unit) l m u) :=
  ⟨by unfold refillBudgetCheckWith; apres⟩
instance (u : Ticks) : APresInst (fl4RefillBudgetCheck (Z := Unit) u) := ⟨by unfold fl4RefillBudgetCheck; apres⟩
instance (u : Ticks) : APresInst (refillBudgetCheckRoundRobin (Z := Unit) u) :=
  ⟨by unfold refillBudgetCheckRoundRobin; apres⟩
instance : APresInst (fl4CommitTime (Z := Unit)) := ⟨by unfold fl4CommitTime; apres⟩

/-! ### Switch, timer, awaken, domain -/

instance : APresInst (fl4SwitchSchedContext (Z := Unit)) := ⟨by unfold fl4SwitchSchedContext; apres⟩

instance (q : List ObjRef) : APresInst (fl4ReleaseDeadline (Z := Unit) q) := ⟨by unfold fl4ReleaseDeadline; apres⟩
instance (timer : State Unit → Fl4TimerView) : APresInst (fl4SetNextInterrupt (Z := Unit) timer) :=
  ⟨by unfold fl4SetNextInterrupt; apres⟩
instance (timer : State Unit → Fl4TimerView) : APresInst (fl4ScAndTimer (Z := Unit) timer) :=
  ⟨by unfold fl4ScAndTimer; apres⟩


theorem fl4ScAndTimer_apres (timer : State Unit → Fl4TimerView) : APres (fl4ScAndTimer (Z := Unit) timer) :=
  (inferInstance : APresInst (fl4ScAndTimer (Z := Unit) timer)).pres

/-- **Every outcome of `fl4Schedule` has `schedulerAction = .resumeCurThread`.** -/
theorem fl4Schedule_actA (limit : Nat) (timer : State Unit → Fl4TimerView) {σ τ : State Unit}
    (h : ((), τ) ∈ (fl4Schedule (Z := Unit) limit timer σ).1) : τ.schedulerAction = .resumeCurThread := by
  unfold fl4Schedule at h
  obtain ⟨y1, -, h⟩ := mem_bindA.1 h
  obtain ⟨y2, -, h⟩ := mem_bindA.1 h
  obtain ⟨y3, -, h⟩ := mem_bindA.1 h
  obtain ⟨y4, h4, h⟩ := mem_bindA.1 h
  have hk : y4.2.schedulerAction = .resumeCurThread := by
    unfold fl4SelectThread at h4
    obtain ⟨y5, -, h5⟩ := mem_bindA.1 h4
    have e : y4 = ((), { y5.2 with schedulerAction := .resumeCurThread }) := h5
    rw [e]
  have := fl4ScAndTimer_apres timer y4.2 ((), τ) h
  exact this.trans hk

theorem actOfA_resume {w : U64} (h : actOfA w = .resumeCurThread) : w = 0#u64 := by
  unfold actOfA at h
  by_cases h0 : w = 0#u64
  · exact h0
  · rw [if_neg h0] at h
    by_cases h1 : w = 1#u64
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h; cases h

/-- **A related state at `resumeCurThread` has action word `0`** (`SchedRelA.act`). -/
theorem YieldQueueRelA.actionW_zero {S : Type} {st : machine.Store S} [L : LawfulStore st] {Z : XSetsA}
    {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (h : σ.schedulerAction = .resumeCurThread) :
    L.actionW s = 0#u64 := by
  have e := H.sched.sch.act
  rw [h] at e
  exact actOfA_resume e.symm

end

end Fl4ProofsA64.P3.Sched
