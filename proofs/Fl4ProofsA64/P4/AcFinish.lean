/-
P4 (DESIGN.md §9), S1 / S1b ①, AArch64: **`fl4FinishAfterSchedule` integrity**: `fl4ActivateThread` (a pending yield-to is
completed under `mayActivate`: `completeYieldToWith_fin`, the delta 6 atoms `tcbCompleteYieldToAct` / `scYieldClear`; no
yield invariant is carried any more) and `fl4VcpuCheck` (the guest check is excluded by the [S] scope `Inv0`: no thread
runs a VCPU). Keeps `PasRefined` and `Inv0`. Policy flags `mayEditReadyQueues`, `mayActivate`.
-/
import Fl4ProofsA64.P4.AcActivate2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- `IV.ite` with the `Decidable` instance taken from the goal. -/
theorem IV.ite' {α : Type} {P : State Z → Prop} {Q : α → State Z → Prop} (c : Prop) (d : Decidable c)
    {m1 m2 : SMonad Z α} (h1 : c → IV aag P m1 Q) (h2 : ¬ c → IV aag P m2 Q) :
    IV aag P (@_root_.ite _ c d m1 m2) Q := by
  by_cases hc : c
  · letI := d; rw [if_pos hc]; exact h1 hc
  · letI := d; rw [if_neg hc]; exact h2 hc

theorem IV.when' {P : State Z → Prop} {Q : Unit → State Z → Prop} (c : Prop) (d : Decidable c) {m : SMonad Z Unit}
    (h : c → IV aag P m Q) (hn : ∀ s, P s → ¬ c → Q () s) : IV aag P (@NonDet.when _ c d m) Q := by
  unfold NonDet.when
  exact IV.ite' c d h fun hc => IV.pure () fun s hs => hn s hs hc

theorem fl4VcpuCheck_iv (t : ObjRef) :
    IV aag (fun σ => PasRefined aag σ ∧ Inv0 σ) (fl4VcpuCheck t : SMonad Z Unit) (fun _ s => PasRefined aag s ∧ Inv0 s) := by
  unfold fl4VcpuCheck
  unfold getThreadState threadGet
  refine IV.bind (Q' := fun st σ => (PasRefined aag σ ∧ Inv0 σ) ∧ st ≠ .ext .runningVM) ?_ fun st => ?_
  · refine IV.bind (Q' := fun tcb σ => (PasRefined aag σ ∧ Inv0 σ) ∧ σ.kheap t = some (.tcb tcb))
      (IV.getsThe (getTcb (Z := Z) t) fun σ tcb hs h => ⟨hs, getTcb_eq.mp h⟩) fun tcb => ?_
    exact IV.pure _ fun σ hs => ⟨hs.1, hs.1.2 t tcb hs.2⟩
  · exact IV.when' (aag := aag) (Z := Z) _ _ (fun hc => fun σ hs => absurd hc hs.2) fun s hs _ => hs.1

end

end Fl4ProofsA64.P4
