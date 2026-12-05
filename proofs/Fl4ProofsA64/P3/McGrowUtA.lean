/-
P3 (aarch64, A64-P3 Stage 4, R1): **Retype's views grow** (`McGrowA`): the TCB a creation adds (`utRtMA`) and the dead
threads a reset forgets (`dropMA`).

Named premises: none. New theorems only.
-/
import Fl4ProofsA64.P3.McGrowA
import Fl4ProofsA64.P3.UtDropA
import Fl4ProofsA64.P3.UtRtSchedA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4SpecA64 Classical

noncomputable section

/-- A TCB created by Retype joins the view at affinity `0`. -/
theorem utRtMA_growA (m : McState) (Tn : Set U64) : McGrowA m (utRtMA m Tn) := by
  refine ⟨rfl, rfl, rfl, fun n h => ⟨h.curCore_lt, h.idleThread_inj, h.idleSc_inj, fun t c hc => ?_⟩⟩
  change (if ∃ x ∈ Tn, specPtr x = t then some 0 else m.tcbAffinity t) = some c at hc
  split_ifs at hc with h0
  · have : 0 = c := Option.some.inj hc
    subst this
    exact lt_of_le_of_lt (Nat.zero_le _) h.curCore_lt
  · exact h.affinity_lt t c hc

/-- The reset forgets the affinities of the dropped threads. -/
theorem dropMA_growA (D : Set ObjRef) (m : McState) : McGrowA m (dropMA D m) := by
  refine ⟨rfl, rfl, rfl, fun n h => ⟨h.curCore_lt, h.idleThread_inj, h.idleSc_inj, fun t c hc => ?_⟩⟩
  change (if t ∈ D then none else m.tcbAffinity t) = some c at hc
  by_cases h0 : t ∈ D
  · simp [h0] at hc
  · simp [h0] at hc
    exact h.affinity_lt t c hc

end

end Fl4ProofsA64.P3
