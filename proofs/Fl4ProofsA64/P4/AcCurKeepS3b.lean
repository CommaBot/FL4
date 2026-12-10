/-
P4 (DESIGN.md §9), S3b, AArch64: **the scheduler functions of the budget path keep the current thread** (`IsCT`).
`IsCT m`: every outcome of `m` has the `curThread` of the start state. A parallel to `IsFC` (`P4/AcSchedBase`) for the
functions `fl4ChargeBudget` / `fl4EndTimeslice` run on the way to the timeout fault: with it `Carry.of_frameC`
applies after a charge. Also discharges S2c's `hrescur` hook (`schedContextResume` keeps the current thread).
No premises.
-/
import Fl4ProofsA64.P4.AcSched4
import Fl4ProofsA64.P4.AcIpcCarry

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- Every outcome of `m` has the start state's current thread. -/
class IsCT {α : Type} (m : SMonad Z α) : Prop where
  ct : ∀ σ : State Z, ∀ x ∈ (m σ).1, x.2.curThread = σ.curThread

section
variable {α β : Type}

instance ctPure (a : α) : IsCT (Pure.pure a : SMonad Z α) :=
  ⟨fun s x hx => by have : x = (a, s) := hx; subst this; rfl⟩
instance ctPure' (a : α) : IsCT (NonDet.pure a : SMonad Z α) :=
  ⟨fun s x hx => by have : x = (a, s) := hx; subst this; rfl⟩
instance ctGets (f : State Z → α) : IsCT (NonDet.gets f : SMonad Z α) :=
  ⟨fun s x hx => by have : x = (f s, s) := hx; subst this; rfl⟩
instance ctGet : IsCT (NonDet.get : SMonad Z (State Z)) :=
  ⟨fun s x hx => by have : x = (s, s) := hx; subst this; rfl⟩
instance ctFail : IsCT (NonDet.fail : SMonad Z α) := ⟨fun _ x hx => absurd hx (by simp [NonDet.fail])⟩
instance ctGetsThe (f : State Z → Option α) : IsCT (NonDet.getsThe f : SMonad Z α) :=
  ⟨fun s x hx => by
    unfold NonDet.getsThe at hx
    cases hf : f s with
    | none => simp [hf, NonDet.assertOpt, NonDet.fail] at hx
    | some a =>
      simp only [hf, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff] at hx
      subst hx; rfl⟩
instance ctAssert (P : Prop) : IsCT (NonDet.assert P : SMonad Z Unit) :=
  ⟨fun s x hx => by obtain ⟨_, rfl⟩ := hx; rfl⟩
instance ctAssertOpt (o : Option α) : IsCT (NonDet.assertOpt o : SMonad Z α) := by
  cases o with
  | none => exact ⟨fun _ x hx => absurd hx (by simp [NonDet.assertOpt, NonDet.fail])⟩
  | some a => exact ⟨fun s x hx => by simp only [NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff] at hx; subst hx; rfl⟩
instance ctBind (m : SMonad Z α) (f : α → SMonad Z β) [h1 : IsCT m] [h2 : ∀ a, IsCT (f a)] : IsCT (m >>= f) :=
  ⟨fun s x hx => by
    obtain ⟨y, hy, hx'⟩ := hx
    exact ((h2 y.1).ct y.2 x hx').trans (h1.ct s y hy)⟩
instance ctIte (c : Prop) (d : Decidable c) (m1 m2 : SMonad Z α) [h1 : IsCT m1] [h2 : IsCT m2] :
    IsCT (@ite _ c d m1 m2) := ⟨by
  intro s x hx
  by_cases hc : c
  · rw [if_pos hc] at hx; exact h1.ct s x hx
  · rw [if_neg hc] at hx; exact h2.ct s x hx⟩
instance ctWhen (c : Prop) (d : Decidable c) (m : SMonad Z Unit) [h : IsCT m] : IsCT (@NonDet.when _ c d m) := by
  unfold NonDet.when; infer_instance
instance ctUnless (c : Prop) (d : Decidable c) (m : SMonad Z Unit) [h : IsCT m] : IsCT (@NonDet.unless _ c d m) := by
  unfold NonDet.unless; infer_instance
instance ctMaybeM {α : Type} (f : α → SMonad Z Unit) (o : Option α) [h : ∀ a, IsCT (f a)] :
    IsCT (NonDet.maybeM f o) := by
  cases o <;> simp only [NonDet.maybeM] <;> infer_instance

theorem ctWhileLoop {C : α → State Z → Prop} {B : α → SMonad Z α} (h : ∀ r, IsCT (B r)) (r : α) :
    IsCT (NonDet.whileLoop C B r) := ⟨by
  intro s x hx
  have key : ∀ r s x, NonDet.WhileResults C B r s x → x.2.curThread = s.curThread := by
    intro r s x hw
    induction hw with
    | done _ => rfl
    | step _ hb _ ih => exact ih.trans ((h _).ct _ _ hb)
  exact key r s x hx⟩
instance ctWhileLoop' (C : α → State Z → Prop) (B : α → SMonad Z α) (r : α) [h : ∀ r, IsCT (B r)] :
    IsCT (NonDet.whileLoop C B r) := ctWhileLoop h r

instance ctMapM {γ : Type} (f : γ → SMonad Z β) (l : List γ) [h : ∀ c, IsCT (f c)] : IsCT (NonDet.mapM f l) := by
  induction l with
  | nil => unfold NonDet.mapM; infer_instance
  | cons a tl ih =>
    unfold NonDet.mapM
    haveI := ih
    show IsCT ((f a) >>= fun b => (NonDet.mapM f tl) >>= fun bs => (NonDet.pure (b :: bs) : SMonad Z (List β)))
    infer_instance

/-- A `modify` that keeps the current thread. -/
theorem ctModify (f : State Z → State Z) (h : ∀ s, (f s).curThread = s.curThread) :
    IsCT (NonDet.modify f : SMonad Z Unit) := ⟨fun s x hx => by have : x = ((), f s) := hx; subst this; exact h s⟩

end

/-! ### Leaves -/

instance ctDoMachineOp {α : Type} (mop : NonDet MachineState α) : IsCT (doMachineOp mop : SMonad Z α) :=
  ⟨fun s x hx => by
    obtain ⟨y, hy, hx1⟩ := hx
    have hy' : y = (s.machineState, s) := hy
    subst hy'
    obtain ⟨z, hz, hx2⟩ := hx1
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨w, hw, hx3⟩ := hx2
    have hw' : w = ((), { s with machineState := z.1.2 }) := by
      have : z.2 = s := hz2
      simpa [NonDet.modify, this] using hw
    subst hw'
    have hx3' : x = (z.1.1, { s with machineState := z.1.2 }) := hx3
    subst hx3'
    rfl⟩

instance (v : State Z → Bool) : IsCT (NonDet.modify (fun s : State Z => { s with reprogramTimer := v s }) : SMonad Z Unit) :=
  ctModify _ fun _ => rfl
instance (v : State Z → Ticks) : IsCT (NonDet.modify (fun s : State Z => { s with consumedTime := v s }) : SMonad Z Unit) :=
  ctModify _ fun _ => rfl
instance (v : State Z → ObjRef) : IsCT (NonDet.modify (fun s : State Z => { s with curSc := v s }) : SMonad Z Unit) :=
  ctModify _ fun _ => rfl
instance (a : SchedulerAction) : IsCT (setSchedulerAction a : SMonad Z Unit) := by
  unfold setSchedulerAction; exact ctModify _ fun _ => rfl
instance (q : List ObjRef) : IsCT (setReleaseQueue q : SMonad Z Unit) := by
  unfold setReleaseQueue; exact ctModify _ fun _ => rfl
instance (d : Domain) (p : Priority) (q : ReadyQueue) : IsCT (setTcbQueue d p q : SMonad Z Unit) := by
  unfold setTcbQueue; exact ctModify _ fun _ => rfl

theorem updateSchedContext_ct (ptr : ObjRef) (f : SchedContext → SchedContext) :
    IsCT (Fl4SpecA64.updateSchedContext ptr f : SMonad Z Unit) := ⟨by
  intro s x hx
  unfold Fl4SpecA64.updateSchedContext at hx
  obtain ⟨⟨ko, s1⟩, hy, hx1⟩ := hx
  obtain ⟨hk, hs1⟩ := getObject_mem hy
  simp only at hk hs1
  subst hs1
  cases ko with
  | schedContext sc n =>
    obtain ⟨_, e⟩ := setObject_mem hx1
    subst e
    rfl
  | _ => simp [NonDet.fail] at hx1⟩

instance (ptr : ObjRef) (f : SchedContext → SchedContext) : IsCT (updateSchedContext ptr f : SMonad Z Unit) :=
  updateSchedContext_ct ptr f

/-! ### Readers -/

instance (p : ObjRef) : IsCT (getObject p : SMonad Z KernelObject) := by unfold getObject; infer_instance
instance {α : Type} (f : Tcb → α) (p : ObjRef) : IsCT (threadGet f p : SMonad Z α) := by
  unfold threadGet; infer_instance
instance (p : ObjRef) : IsCT (getThreadState p : SMonad Z ThreadState) := by unfold getThreadState; infer_instance
instance (f : Tcb → Option ObjRef) (p : ObjRef) : IsCT (getTcbObjRef f p : SMonad Z (Option ObjRef)) := by
  unfold getTcbObjRef; infer_instance
instance (p : ObjRef) : IsCT (getSchedContext p : SMonad Z SchedContext) := by
  unfold getSchedContext
  refine ⟨fun s x hx => ?_⟩
  obtain ⟨y, hy, hx'⟩ := hx
  have e1 := ((inferInstance : IsCT (getObject (Z := Z) p)).ct s y hy)
  cases hko : y.1 <;> rw [hko] at hx' <;>
    first
      | (have e2 := ((inferInstance : IsCT (NonDet.fail : SMonad Z SchedContext)).ct _ x hx'); exact e2.trans e1)
      | (have e2 := ((inferInstance : IsCT (Pure.pure _ : SMonad Z SchedContext)).ct _ x hx'); exact e2.trans e1)
instance (f : SchedContext → Option ObjRef) (p : ObjRef) : IsCT (getScObjRef f p : SMonad Z (Option ObjRef)) := by
  unfold getScObjRef; infer_instance
instance (p : ObjRef) : IsCT (getRefills p : SMonad Z (List Refill)) := by unfold getRefills; infer_instance
instance (p : ObjRef) : IsCT (getRefillHead p : SMonad Z Refill) := by unfold getRefillHead; infer_instance
instance (p : ObjRef) : IsCT (getRefillTail p : SMonad Z Refill) := by unfold getRefillTail; infer_instance
instance (p : ObjRef) : IsCT (isRoundRobin p : SMonad Z Bool) := by unfold isRoundRobin; infer_instance
instance (p : ObjRef) : IsCT (getScActive p : SMonad Z Bool) := by unfold getScActive; infer_instance
instance (p : ObjRef) : IsCT (getScRefillReady p : SMonad Z Bool) := by unfold getScRefillReady; infer_instance
instance (p : ObjRef) (u : Ticks) : IsCT (fl4GetScRefillSufficient p u : SMonad Z Bool) := by
  unfold fl4GetScRefillSufficient; infer_instance
instance (d : Domain) (p : Priority) : IsCT (getTcbQueue d p : SMonad Z ReadyQueue) := by
  unfold getTcbQueue; infer_instance
instance (act : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) : IsCT (tcbSchedAction act t : SMonad Z Unit) := by
  unfold tcbSchedAction; infer_instance
instance (t : ObjRef) : IsCT (tcbReleaseRemove t : SMonad Z Unit) := by
  unfold tcbReleaseRemove; infer_instance

/-! ### Refills -/

instance (p : ObjRef) : IsCT (refillPopHead p : SMonad Z Refill) := by unfold refillPopHead; infer_instance
instance (p : ObjRef) (f : Refill → Refill) : IsCT (updateRefillHd p f : SMonad Z Unit) := by
  unfold updateRefillHd; infer_instance
instance (p : ObjRef) (f : Refill → Refill) : IsCT (updateRefillTl p f : SMonad Z Unit) := by
  unfold updateRefillTl; infer_instance
instance (p : ObjRef) (r : Refill) : IsCT (refillAddTail p r : SMonad Z Unit) := by
  unfold refillAddTail; infer_instance
instance (p : ObjRef) : IsCT (refillSize p : SMonad Z Nat) := by unfold refillSize; infer_instance
instance (p : ObjRef) : IsCT (refillSingle p : SMonad Z Bool) := by unfold refillSingle; infer_instance
instance (p : ObjRef) : IsCT (refillFull p : SMonad Z Bool) := by unfold refillFull; infer_instance
instance (p : ObjRef) : IsCT (mergeOverlappingRefills p : SMonad Z Unit) := by
  unfold mergeOverlappingRefills; infer_instance
instance (p : ObjRef) : IsCT (refillHeadOverlappingLoop p : SMonad Z Unit) := by
  unfold refillHeadOverlappingLoop; infer_instance
instance (p : ObjRef) : IsCT (mergeNonoverlappingHeadRefill p : SMonad Z Unit) := by
  unfold mergeNonoverlappingHeadRefill; infer_instance
instance (m : Ticks) (p : ObjRef) : IsCT (headInsufficientLoopWith m p : SMonad Z Unit) := by
  unfold headInsufficientLoopWith; infer_instance
instance (p : ObjRef) (r : Refill) : IsCT (scheduleUsed p r : SMonad Z Unit) := by
  unfold scheduleUsed; infer_instance
instance (p : ObjRef) (u : Ticks) : IsCT (chargeEntireHeadRefill p u : SMonad Z Ticks) := by
  unfold chargeEntireHeadRefill; simp only [letFun]; infer_instance
instance (l : Ticks) (p : ObjRef) (u : Ticks) : IsCT (handleOverrunWith l p u : SMonad Z Ticks) := by
  unfold handleOverrunWith; infer_instance
instance (l m u : Ticks) : IsCT (refillBudgetCheckWith l m u : SMonad Z Unit) := by
  unfold refillBudgetCheckWith; infer_instance
instance (u : Ticks) : IsCT (fl4RefillBudgetCheck u : SMonad Z Unit) := by unfold fl4RefillBudgetCheck; infer_instance
instance (p : ObjRef) : IsCT (refillResetRr p : SMonad Z Unit) := by unfold refillResetRr; infer_instance

instance {α β : Type} [Nonempty β] (t : α) (ts : List α) (f : α → RMonad Z β) (R : β → β → Prop) :
    IsCT (orderedInsert t ts f R : SMonad Z (List α)) := by unfold orderedInsert; infer_instance
instance (t : ObjRef) (qs : List ObjRef) : IsCT (readyTimesAppend t qs : SMonad Z (List ObjRef)) := by
  unfold readyTimesAppend; infer_instance

macro "ctInst" f:ident : tactic =>
  `(tactic| (unfold $f; (try simp only [letFun]); (try split) <;> infer_instance))

instance (t : ObjRef) : IsCT (tcbReleaseEnqueue t : SMonad Z Unit) := by ctInst tcbReleaseEnqueue
instance (p : ObjRef) : IsCT (postpone p : SMonad Z Unit) := by ctInst postpone
instance (p : ObjRef) (u : Ticks) : IsCT (getScRefillSufficient p u : SMonad Z Bool) := by
  unfold getScRefillSufficient; infer_instance
instance : IsCT (rescheduleRequired : SMonad Z Unit) := by
  unfold rescheduleRequired
  try simp only [letFun]
  exact ctBind _ _ (h2 := fun action => by cases action <;> infer_instance)
instance (t : ObjRef) : IsCT (possibleSwitchTo t : SMonad Z Unit) := by ctInst possibleSwitchTo

end

end Fl4ProofsA64.P4
