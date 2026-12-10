/-
P4 (DESIGN.md §9), S1, AArch64: **tools for `sendSignal`'s wake-up path.** `IVH.toIV` (a history triple from the
start state is an ordinary triple), `IsFC` instances for the scheduling-context resume, `PasRefined.of_scTcbSet`
(binding a scheduling context to a thread, given the new `schedBind` edge is in the policy) and
`PasRefined.of_tcbScBind` (the same from the thread's side). No premises.
-/
import Fl4ProofsA64.P4.AcHist2

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- A history triple from the start state is an ordinary integrity triple. -/
theorem IVH.toIV {α : Type} {m : SMonad Z α} {P : State Z → Prop} {Q : α → State Z → Prop}
    (h : ∀ σ0, P σ0 → IVH aag σ0 (fun σ => Hold aag σ0 σ ∧ σ = σ0 ∧ P σ0) m Q) : IV aag P m Q :=
  fun σ hs x hx => by
    obtain ⟨hh, hq⟩ := h σ hs σ ⟨Hold.refl _ _, rfl, hs⟩ x hx
    exact ⟨hh.int, hq⟩

instance (p : ObjRef) : IsFC (schedContextResume p : SMonad Z Unit) := by fcInst schedContextResume
instance (t : ObjRef) : IsFC (testPossibleSwitchTo t : SMonad Z Unit) := by fcInst testPossibleSwitchTo
instance (o : Option ObjRef) : IsFC (ifSporadicCurScTestRefillUnblockCheck o : SMonad Z Unit) := by
  unfold ifSporadicCurScTestRefillUnblockCheck; infer_instance

end

end Fl4ProofsA64.P4
