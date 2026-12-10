/-
P4 (DESIGN.md §9), X2 W4, x86: **the preemption path keeps the signal invariant** (`preemptionPath_sig`): a preempted invocation runs
`preemptionPath` (`Fl4Spec/Syscall.lean`): charge the budget (`checkBudget` when the current thread is schedulable, `chargeBudget` or a
reset of the consumed time otherwise) and poll the in-kernel interrupt (`maybeHandleInterrupt true`). The budget steps are charge-frame
steps (`IsFC`: scheduling-context accounting only), so `SigInv` and `NodesIn` carry over (`SigInv.of_frameC`, `NodesIn.of_frameC`);
the poll is `maybeHandleInterrupt_sig`. Premise: [S] `BudgetSuff` at the state the schedulable branch runs `checkBudget` on.
Replaces the A64 `AcPreemptS3b` (which carried `BudP`/`NoVirt`: the x86 interrupt poll has no virtualisation line).
-/
import Fl4Proofs.P4.AcIrqTop
import Fl4Proofs.P4.AcWake2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {S : Set ObjRef}

theorem NodesIn.of_frameC {σ σ' : State Unit} (h : NodesIn S σ) (f : FrameC σ σ') : NodesIn S σ' := by
  intro irq hirq cap hc hn
  rw [capsOfState_frameC f, f.irqNode] at hc
  exact h irq hirq cap hc hn

/-- A charge-frame step keeps the signal invariant. -/
theorem ivFC_sig (hm : aag.mayEditReadyQueues) {α : Type} {m : SMonad Unit α} (h : FCOp m) :
    IV aag (fun s => SigInv aag S s ∧ NodesIn S s) m (fun _ s => SigInv aag S s ∧ NodesIn S s) :=
  fun σ hs x hx => ⟨Integrity.of_frameC (h σ x hx) hm, hs.1.of_frameC (h σ x hx), hs.2.of_frameC (h σ x hx)⟩

instance (c : Ticks) : Fact (∀ sc : SchedContext, ChargeEq sc { sc with scConsumed := sc.scConsumed + c }) :=
  ⟨fun sc => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

instance (slot : CslotPtr) : IsFC (getCap slot : SMonad Unit Cap) :=
  ⟨fun σ x hx => by
    have := (inferInstance : IsRO (getCap slot : SMonad Unit Cap)).ro σ x hx
    rw [this]; exact FrameC.refl _⟩

instance (t : ObjRef) : IsFC (isValidTimeoutHandler t : SMonad Unit Bool) := by
  unfold isValidTimeoutHandler
  try simp only [letFun]
  (try split) <;> infer_instance

macro "fcAll" : tactic => `(tactic| repeat' (first
  | exact (inferInstance : IsFC _).fc
  | refine FCOp.bind ?_ (fun _ => ?_)
  | refine FCOp.ite _ ?_ ?_
  | refine FCOp.when _ ?_
  | intro _))

/-- `endTimeslice false` never sends the timeout fault: it only requeues or postpones the current thread. -/
instance : IsFC (endTimeslice false : SMonad Unit Unit) := by
  refine ⟨?_⟩
  unfold endTimeslice
  simp only [Bool.false_eq_true, false_and, ite_false]
  fcAll

instance (c : Ticks) : IsFC (chargeBudget c false : SMonad Unit Unit) := by
  refine ⟨?_⟩
  unfold chargeBudget
  fcAll

theorem IV.bindFC (hm : aag.mayEditReadyQueues) {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β}
    {Q : β → State Unit → Prop} (h : FCOp m)
    (hf : ∀ a, IV aag (fun s => SigInv aag S s ∧ NodesIn S s) (f a) Q) :
    IV aag (fun s => SigInv aag S s ∧ NodesIn S s) (m >>= f) Q :=
  IV.bind (Q' := fun _ s => SigInv aag S s ∧ NodesIn S s) (ivFC_sig (S := S) hm h) hf

theorem preemptionPath_sig [X86HwP] (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs) :
    IV aag (fun s => (SigInv aag S s ∧ NodesIn S s) ∧ (schedulable s.curThread s = true → BudgetSuff s))
      (preemptionPath : SMonad Unit Unit) (fun _ s => SigInv aag S s) := by
  unfold preemptionPath
  dsimp only
  refine IV.bind (aag := aag) (Q' := fun ct s => ((SigInv aag S s ∧ NodesIn S s) ∧
    (schedulable s.curThread s = true → BudgetSuff s)) ∧ ct = s.curThread) (IV.gets _ fun s hs => ⟨hs, rfl⟩) fun ct => ?_
  refine IV.bind (aag := aag) (Q' := fun sch s => (SigInv aag S s ∧ NodesIn S s) ∧ (sch = true → BudgetSuff s))
    (IV.gets _ fun s hs => ?_) fun sch => ?_
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    subst h3
    exact ⟨h1, h2⟩
  by_cases hc : sch = true
  · rw [if_pos hc]
    refine IV.bind (aag := aag) (Q' := fun _ s => SigInv aag S s ∧ NodesIn S s)
      (IV.conseq (fl4CheckBudget_suff_iv (fun s => SigInv aag S s ∧ NodesIn S s)) (fun s hs => ⟨hs.1, hs.2 hc⟩)
        fun _ _ h => h) fun _ => ?_
    exact IV.conseq (maybeHandleInterrupt_sig true hm hsend) (fun s hs => hs) fun _ _ h => h
  · rw [if_neg hc]
    refine IV.conseq (IV.bindFC (S := S) hm (inferInstance : IsFC (NonDet.gets fun s : State Unit => s.curSc)).fc
      fun csc => ?_) (fun s hs => hs.1) fun _ _ h => h
    refine IV.bindFC (S := S) hm (inferInstance : IsFC (getScActive csc)).fc fun active => ?_
    refine IV.ite (active = true) (fun _ => ?_) (fun _ => ?_)
    · refine IV.bindFC (S := S) hm (inferInstance : IsFC (NonDet.gets fun s : State Unit => s.consumedTime)).fc
        fun c => IV.bindFC (S := S) hm (inferInstance : IsFC (chargeBudget c false)).fc fun _ => ?_
      exact IV.conseq (maybeHandleInterrupt_sig true hm hsend) (fun s hs => hs) fun _ _ h => h
    · refine IV.bindFC (S := S) hm (inferInstance : IsFC (NonDet.modify
        fun s : State Unit => { s with consumedTime := 0 })).fc fun _ => ?_
      exact IV.conseq (maybeHandleInterrupt_sig true hm hsend) (fun s hs => hs) fun _ _ h => h

end

end Fl4Proofs.P4
