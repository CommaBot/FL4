/-
P4 (DESIGN.md §9), x86_64 confidentiality **W11 S4: the interrupt entry in lockstep** (`ConfEntryWitClosedX`, over `ConfEntryWitIrqX2`).

The scheduling-context and refill functions of the kernel specification (`refillBudgetCheck`, `commitTime`, `scheduleUsed`, ...) are `Rlt`: lockstep on every
`R`-related pair of states, by unfolding down to the leaves of `ConfEntryWitIrqX2` (`rlt`). No refill value is computed.
Named premises: none. No [J]/[W].
-/
import Fl4Proofs.P4.ConfEntryWitIrqX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ
open Classical

noncomputable section

attribute [local irreducible] getSchedContext updateSchedContext

section
variable {Z : Type} [StateExt Z]

theorem cewxc_Rinv_hins (p : ObjRef) : Rinv (refillHeadInsufficient p : RMonad Z Bool) := by unfold refillHeadInsufficient; rinv
theorem cewxc_Rinv_over (p : ObjRef) (u : Ticks) : Rinv (headRefillOverrun p u : RMonad Z Bool) := by unfold headRefillOverrun; rinv
theorem cewxc_Rinv_overlap (p : ObjRef) : Rinv (refillHeadOverlapping p : RMonad Z Bool) := by unfold refillHeadOverlapping; rinv
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact cewxc_Rinv_hins _)
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact cewxc_Rinv_over _ _)
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact cewxc_Rinv_overlap _)

theorem cewxc_isRR (p : ObjRef) : Rlt (isRoundRobin p : SMonad Z Bool) := by unfold isRoundRobin; rlt
theorem cewxc_popHead (p : ObjRef) : Rlt (refillPopHead p : SMonad Z Refill) := by unfold refillPopHead; rlt
theorem cewxc_updHd (p : ObjRef) (f : Refill → Refill) : Rlt (updateRefillHd p f : SMonad Z Unit) := by unfold updateRefillHd; rlt
theorem cewxc_updTl (p : ObjRef) (f : Refill → Refill) : Rlt (updateRefillTl p f : SMonad Z Unit) := by unfold updateRefillTl; rlt
theorem cewxc_addTail (p : ObjRef) (r : Refill) : Rlt (refillAddTail p r : SMonad Z Unit) := by unfold refillAddTail; rlt
attribute [local irreducible] isRoundRobin refillPopHead updateRefillHd updateRefillTl refillAddTail
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_isRR _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_popHead _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_updHd _ _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_updTl _ _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_addTail _ _)

theorem cewxc_merge (p : ObjRef) : Rlt (mergeNonoverlappingHeadRefill p : SMonad Z Unit) := by unfold mergeNonoverlappingHeadRefill; rlt
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_merge _)
theorem cewxc_hiLoop (p : ObjRef) : Rlt (headInsufficientLoop p : SMonad Z Unit) := by
  unfold headInsufficientLoop
  refine Rlt.while' (C := fun _ s => the (refillHeadInsufficient p s) = true) ?_ (fun _ => cewxc_merge p)
  intro s t hR _
  rw [cewxc_Rinv_hins p s t hR]
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_hiLoop _)

end

end

end Fl4Proofs.P4
