/-
P4 (DESIGN.md §9), S1, AArch64: **integrity of the interrupt entry.** The timestamp, the budget check ([S] sufficient
refill), the interrupt's dispatch, then `fl4Finish` (TCB timers, schedule, activate, VCPU check).
-/
import Fl4ProofsA64.P4.AcIrqSignal
import Fl4ProofsA64.P4.AcTimer

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L} {S : Set ObjRef}

theorem IV.assoc {α β γ : Type} {P : State Z → Prop} {Q : γ → State Z → Prop} {a : SMonad Z α}
    {b : α → SMonad Z β} {f : β → SMonad Z γ} (h : IV aag P (a >>= fun u => b u >>= f) Q) :
    IV aag P ((a >>= b) >>= f) Q := by
  intro σ hs x hx
  obtain ⟨z, ⟨y, hy, hz⟩, hx'⟩ := hx
  exact h σ hs x ⟨y, hy, z, hz, hx'⟩

theorem getActiveIRQ_keep (k : Bool) : KeepOp (getActiveIRQ k) := by
  unfold getActiveIRQ
  refine KeepOp.bind (fun ms a ms' h => ?_) fun masked => ?_
  · have e : (a, ms') = (ms.irqMasks, ms) := h
    cases e; exact MachineKeep.refl _
  refine KeepOp.bind (fun ms a ms' h => ?_) fun _ => ?_
  · have e : (a, ms') = ((), { ms with irqState := ms.irqState + 1 }) := h
    cases e; exact ⟨rfl, rfl, rfl, rfl⟩
  refine KeepOp.bind (fun ms a ms' h => ?_) fun irq => ?_
  · have e : (a, ms') = ((irqOracle ∘ MachineState.irqState) ms, ms) := h
    cases e; exact MachineKeep.refl _
  intro ms a ms' h
  split at h <;>
    · have e : (a, ms') = (_, ms) := h
      cases e; exact MachineKeep.refl _

theorem fl4UpdateTimestamp_sig :
    IV aag (fun s => SigInv aag S s) (fl4UpdateTimestamp : SMonad Z Unit) (fun _ s => SigInv aag S s) := by
  unfold fl4UpdateTimestamp
  refine IV.bind (Q' := fun _ s => SigInv aag S s) ?_ fun now => ?_
  · refine IV.doMachineOp _ (fun ms a ms' h => fl4ReadRawCounter_keep ms h) ?_
    intro a s ms' hs _
    exact hs.keep rfl rfl rfl rfl
  · exact IV.modify_frame _ (fun s _ => fl4TimestampState_frame now s) fun s hs => hs.keep rfl rfl rfl rfl

/-- The finish: TCB timers, the schedule, the activation. -/
theorem fl4Finish_sig (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (limit : Nat) (view : State Z → Fl4TimerView) :
    IV aag (fun s => SigInv aag S s) (fl4Finish limit view : SMonad Z Unit) (fun _ s => PasRefined aag s) := by
  have hrest : IV aag (fun s => SigInv aag S s) (fl4ScheduleRest limit view : SMonad Z Unit) (fun _ s => SigInv aag S s) :=
    fun σ hs x hx =>
      have hf : FrameC σ x.2 := (inferInstance : IsFC (fl4ScheduleRest (Z := Z) limit view)).fc σ x hx
      ⟨Integrity.of_frameC hf hm, hs.of_frameC hf⟩
  have hfin : IV aag (fun s => SigInv aag S s) (fl4FinishAfterSchedule : SMonad Z Unit) (fun _ s => PasRefined aag s) :=
    IV.conseq (fl4FinishAfterSchedule_iv hm hact) (fun s hs => ⟨hs.pas, hs.inv0⟩) fun _ _ h => h.1
  have h : IV aag (fun s => SigInv aag S s)
      (fl4Awaken >>= fun _ => fl4ScheduleRest limit view >>= fun _ => (fl4FinishAfterSchedule : SMonad Z Unit))
      (fun _ s => PasRefined aag s) :=
    IV.bind (fl4Awaken_iv hm hfire) fun _ => IV.bind hrest fun _ => hfin
  intro σ hs x hx
  refine h σ hs x ?_
  unfold fl4Finish fl4Schedule at hx
  unfold fl4ScheduleRest
  obtain ⟨y, ⟨a, ha, b, hb, c, hc, d, hd, e⟩, hx'⟩ := hx
  exact ⟨a, ha, y, ⟨b, hb, c, hc, d, hd, e⟩, hx'⟩

/-- The interrupt dispatch, given the reserved-IRQ branch. -/
theorem fl4HandleInterrupt_sig (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs) (irq : Irq)
    (R : State Z → Prop) (hnode : ∀ s, R s → IrqNtfnIn S irq s)
    (hres : IV aag (fun s => (SigInv aag S s ∧ R s) ∧ ¬ irq > maxIRQ ∧ s.interruptStates irq = .irqReserved)
      (fl4HandleInterrupt irq : SMonad Z Unit) (fun _ s => SigInv aag S s)) :
    IV aag (fun s => SigInv aag S s ∧ R s) (fl4HandleInterrupt irq : SMonad Z Unit) (fun _ s => SigInv aag S s) := by
  intro σ hs x hx
  have hns : (irq > maxIRQ ∨ σ.interruptStates irq = .irqTimer) → Integrity aag σ x.2 ∧ SigInv aag S x.2 :=
    fun h => fl4HandleInterrupt_nonSignal_iv irq (fun s => SigInv aag S s)
      (fun s s' h hk hc hi ha => h.keep hk hc hi ha) σ ⟨hs.1, h⟩ x hx
  by_cases hmax : irq > maxIRQ
  · exact hns (Or.inl hmax)
  cases hst : σ.interruptStates irq with
  | irqTimer => exact hns (Or.inr hst)
  | irqSignal => exact fl4HandleInterrupt_signal_iv hm hsend irq σ ⟨hs.1, hmax, hst, hnode σ hs.2⟩ x hx
  | irqReserved => exact hres σ ⟨hs, hmax, hst⟩ x hx
  | irqInactive =>
    exfalso
    unfold fl4HandleInterrupt at hx
    rw [if_neg hmax] at hx
    obtain ⟨⟨st, s1⟩, h1, h2⟩ := hx
    have e : (st, s1) = (σ.interruptStates irq, σ) := h1
    cases e
    simp only [hst] at h2
    obtain ⟨y, hy, _⟩ := h2
    simp [NonDet.fail] at hy

end

end Fl4ProofsA64.P4
