/-
P4 (DESIGN.md §9), S1, AArch64: **the interrupt-entry steps that do not touch objects**: the sufficient branch of
`fl4CheckBudget` ([S] `BudgetSuff`: the current scheduling context's head refill is sufficient for the consumed time,
so the timeout-fault path is not reached; Architect ruling 2026-12-06) and `fl4HandleInterrupt` for an IRQ above
`maxIRQ` or a timer IRQ ([S] the IRQ is not a signal or reserved IRQ; the signal branch is `P4/AcIrqSignal`).
-/
import Fl4ProofsA64.P4.AcIrqBase

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-! ### Machine-operation keeps through `bind` -/

theorem MachineKeep.trans {a b c : MachineState} (h1 : MachineKeep a b) (h2 : MachineKeep b c) : MachineKeep a c :=
  ⟨h2.mem.trans h1.mem, h2.dev.trans h1.dev, h2.vcpu.trans h1.vcpu, h2.fpu.trans h1.fpu⟩

/-- The machine operation keeps the integrity-visible machine state. -/
def KeepOp {α : Type} (mop : NonDet MachineState α) : Prop :=
  ∀ ms a ms', (a, ms') ∈ (mop ms).1 → MachineKeep ms ms'

theorem KeepOp.bind {α β : Type} {m : NonDet MachineState α} {f : α → NonDet MachineState β} (h1 : KeepOp m)
    (h2 : ∀ a, KeepOp (f a)) : KeepOp (m >>= f) := by
  intro ms b ms'' h
  obtain ⟨⟨a, ms'⟩, h1', h2'⟩ := h
  exact (h1 ms a ms' h1').trans (h2 a ms' b ms'' h2')

theorem KeepOp.mask (m : Bool) (irq : Irq) : KeepOp (maskInterrupt m irq) :=
  fun ms _ _ h => maskInterrupt_keep m irq ms h
theorem KeepOp.ack (irq : Irq) : KeepOp (ackInterrupt irq) := fun ms _ _ h => ackInterrupt_keep irq ms h
theorem KeepOp.ackDeadline : KeepOp ackDeadlineIRQ := fun ms _ _ h => ackDeadlineIRQ_keep ms h

theorem IV.doMachineOp' {α : Type} {P : State Z → Prop} {Q : α → State Z → Prop} (mop : NonDet MachineState α)
    (hk : KeepOp mop)
    (hQ : ∀ a s ms', P s → (a, ms') ∈ (mop s.machineState).1 → Q a { s with machineState := ms' }) :
    IV aag P (Fl4SpecA64.doMachineOp mop : SMonad Z α) Q := IV.doMachineOp mop hk hQ

/-! ### Readers -/

theorem getsThe_mem {α : Type} (f : State Z → Option α) {s : State Z} {a : α} (h : f s = some a) :
    (a, s) ∈ (NonDet.getsThe f s).1 := by
  simp [NonDet.getsThe, h, NonDet.assertOpt, NonDet.pure]

theorem IV.getsThe {α : Type} {P : State Z → Prop} {Q : α → State Z → Prop} (f : State Z → Option α)
    (hQ : ∀ s a, P s → f s = some a → Q a s) : IV aag P (NonDet.getsThe f : SMonad Z α) Q := by
  intro s hs x hx
  unfold NonDet.getsThe at hx
  cases hf : f s with
  | none => simp [hf, NonDet.assertOpt, NonDet.fail] at hx
  | some a =>
    simp only [hf, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨Integrity.refl _ _, hQ s a hs hf⟩

/-! ### `fl4CheckBudget`, sufficient branch -/

/-- [S] The current scheduling context's refill is sufficient for the consumed time: `fl4CheckBudget` takes its
first branch. -/
def BudgetSuff (σ : State Z) : Prop :=
  ∀ x ∈ (fl4GetScRefillSufficient (Z := Z) σ.curSc σ.consumedTime σ).1, x.1 = true

theorem fl4CheckBudget_suff_iv :
    IV aag (fun s => PasRefined aag s ∧ BudgetSuff s) (fl4CheckBudget : SMonad Z Bool)
      (fun _ s => PasRefined aag s) := by
  unfold fl4CheckBudget
  refine IV.bind (Q' := fun c s => (PasRefined aag s ∧ BudgetSuff s) ∧ c = s.curSc)
    (IV.gets _ fun s hs => ⟨hs, rfl⟩) fun csc => ?_
  refine IV.bind (Q' := fun c s => (PasRefined aag s ∧ BudgetSuff s) ∧ csc = s.curSc ∧ c = s.consumedTime)
    (IV.gets _ fun s hs => ⟨hs.1, hs.2, rfl⟩) fun consumed => ?_
  refine IV.bind (Q' := fun suf s => PasRefined aag s ∧ suf = true) ?_ fun suf => ?_
  · unfold fl4GetScRefillSufficient
    refine IV.getsThe _ fun s a hs hf => ⟨hs.1.1, ?_⟩
    obtain ⟨hc, hc'⟩ := hs.2
    subst hc hc'
    exact hs.1.2 (a, s) (getsThe_mem _ hf)
  · refine IV.ite (suf = true) (fun _ => ?_) (fun hn => fun s hs => absurd hs.2 hn)
    refine IV.bind (Q' := fun _ s => PasRefined aag s) (IV.gets _ fun s hs => hs.1) fun _ => ?_
    exact IV.pure _ fun s hs => hs

/-! ### `fl4HandleInterrupt`, non-signal branches -/

theorem fl4HandleInterrupt_nonSignal_iv (irq : Irq) :
    IV aag (fun s => PasRefined aag s ∧ (irq > maxIRQ ∨ s.interruptStates irq = .irqTimer))
      (fl4HandleInterrupt irq : SMonad Z Unit) (fun _ s => PasRefined aag s) := by
  unfold fl4HandleInterrupt
  refine IV.ite (irq > maxIRQ) (fun hc => ?_) (fun hc => ?_)
  · exact IV.doMachineOp' _ ((KeepOp.mask true irq).bind fun _ => KeepOp.ack irq)
      fun a s ms' hs _ => PasRefined.of_frame hs.1 rfl rfl rfl rfl
  · refine IV.conseq (P := fun s => PasRefined aag s ∧ s.interruptStates irq = .irqTimer) ?_
      (fun s hs => ⟨hs.1, hs.2.resolve_left hc⟩) (fun _ _ h => h)
    refine IV.bind (Q' := fun st s => PasRefined aag s ∧ st = .irqTimer) (IV.gets _ fun s hs => hs) fun st => ?_
    by_cases h : st = .irqTimer
    · subst h
      show IV aag _ (doMachineOp ackDeadlineIRQ >>= fun _ =>
        (NonDet.modify fun s : State Z => { s with reprogramTimer := true }) >>= fun _ =>
          doMachineOp (ackInterrupt irq)) _
      refine IV.bind (Q' := fun _ s => PasRefined aag s) ?_ fun _ => ?_
      · exact IV.doMachineOp' _ KeepOp.ackDeadline fun a s ms' hs _ => PasRefined.of_frame hs.1 rfl rfl rfl rfl
      · refine IV.bind (Q' := fun _ s => PasRefined aag s) ?_ fun _ => ?_
        · exact IV.modify_frame _ (fun s _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩)
            fun s hs => PasRefined.of_frame hs rfl rfl rfl rfl
        · exact IV.doMachineOp' _ (KeepOp.ack irq) fun a s ms' hs _ => PasRefined.of_frame hs rfl rfl rfl rfl
    · exact fun s hs => absurd hs.2 h

end

end Fl4ProofsA64.P4
