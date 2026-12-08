/-
P4 (DESIGN.md §9), X2 W4, x86: **the syscall entries' common half** (`callKernel_event_integrity`): `fl4CallKernel` of an event whose handler is
a `PMonad` (it may be preempted). `handleE_preempt_sig`: every outcome of `handleE m (preemption path)` is an outcome of `m` or `m`'s
preempted state followed by the preemption path (`preemptionPath_sig`). Hypothesis on `m` (per entry, W8): each outcome keeps
`Integrity` and `SigInv`, and a preempted outcome also gives `NodesIn` and the budget fact the path asks (`schedulable → BudgetSuff`).
No other premise; `[X86HwP]`.
-/
import Fl4Proofs.P4.AcKernelExit
import Fl4Proofs.P4.AcPreemptPath
import Fl4Proofs.P4.AcCsLookup

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {Sg : Set ObjRef}

/-- A preemptible handler's outcomes, with the preemption path run on the preempted ones. -/
theorem handleE_preempt_sig [X86HwP] (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs) {m : PMonad Unit Unit}
    {σ : State Unit}
    (h : ∀ y ∈ (m σ).1, Integrity aag σ y.2 ∧ SigInv aag Sg y.2 ∧
      (∀ e, y.1 = Except.error e → NodesIn Sg y.2 ∧ (schedulable y.2.curThread y.2 = true → BudgetSuff y.2))) :
    ∀ x ∈ ((ExceptT.run (NonDetE.handleE m (fun _ => withoutPreemption preemptionPath) : PMonad Unit Unit) : SMonad Unit
      (Except Unit Unit)) σ).1, Integrity aag σ x.2 ∧ SigInv aag Sg x.2 := by
  intro x hx
  unfold NonDetE.handleE at hx
  rw [ExceptT.run_mk] at hx
  obtain ⟨⟨r, s1⟩, hr, h2⟩ := bind_mem hx
  obtain ⟨I1, S1, hq⟩ := h (r, s1) hr
  cases r with
  | ok a =>
    have e : x = (Except.ok a, s1) := pure_mem h2
    rw [e]; exact ⟨I1, S1⟩
  | error e0 =>
    obtain ⟨hN, hB⟩ := hq e0 rfl
    have h2' : x ∈ ((withoutPreemption preemptionPath : PMonad Unit Unit) s1).1 := h2
    obtain ⟨a, s', hp, ex⟩ := liftE_mem h2'
    have P := preemptionPath_sig (S := Sg) (aag := aag) hm hsend s1 ⟨⟨S1, hN⟩, hB⟩ (a, s') hp
    rw [ex]
    exact ⟨Integrity.trans I1 P.1, P.2⟩

/-- **A preemptible event through `callKernel`**. -/
theorem callKernel_event_integrity [X86HwP] (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate)
    (hfire : aag.mayFireTimers) (hsend : aag.maySendIrqs) (rep : Bool) (ev : Event) (P : State Unit → Prop)
    (h : ∀ σ, P σ → ∀ y ∈ ((fl4HandleEvent (Z := Unit) rep ev : PMonad Unit Unit) σ).1, Integrity aag σ y.2 ∧
      SigInv aag Sg y.2 ∧ (∀ e, y.1 = Except.error e → NodesIn Sg y.2 ∧
        (schedulable y.2.curThread y.2 = true → BudgetSuff y.2))) :
    IV aag P (fl4CallKernel rep ev : SMonad Unit Unit) (fun _ s => PasRefined aag s) :=
  callKernel_integrity_of_event (S := Sg) hm hact hfire rep ev P fun σ hσ =>
    handleE_preempt_sig hm hsend (h σ hσ)

end

end Fl4Proofs.P4
