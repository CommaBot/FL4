/-
P3 (aarch64, A64-P3 Lift 1b): **an `Err` of the IRQ control decoder keeps the state and the arch relation**.
`decode_irq_control_msi` calls `msi_map`, which changes the arch state, before it returns an `Err`; every other
`Err` comes with the entry arch state.

Named premises: [P] `ArchTotal`; [P] `hP`: `msi_map` keeps the predicate on the arch state (`MsiKeepA` of
`P3/MachKeepA` at the record's arch relation). New module.
-/
import Fl4ProofsA64.P3.Stage3ErrKeep2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : Fl4ProofsA64.P1.LawfulStore st]

/-- An `Err` other than `Preempted` comes with the entry state and an arch state satisfying `P`. -/
def ErrArchA (s : S) (P : A → Prop) (x : core.result.Result Unit error.Exc × S × A) : Prop :=
  ∀ e, x.1 = .Err e → e ≠ .Preempted → x.2.1 = s ∧ P x.2.2

/-- Close a returned leaf of the IRQ control decoder. -/
macro "errirq_close" : tactic => `(tactic| (
  (try simp only [WP.spec_ok, ErrArchA])
  (try (intro e h _
        first
        | (cases h; done)
        | exact ⟨trivial, by assumption⟩
        | exact ⟨rfl, by assumption⟩))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The MSI path's `Err` returns**, `msi_map`'s three included. -/
theorem interrupt.decode_irq_control_msi.errKA (hA : ArchTotal ar) (s : S) (a : A) (P : A → Prop) (ha : P a)
    (hP : ∀ irq dev ev cpu, ar.msi_map a irq dev ev cpu ⦃ r => P r.2 ⦄)
    (len : U64) (src : obj.Slot) (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) :
    interrupt.decode_irq_control_msi st ar s a len src buf extra ⦃ ErrArchA s P ⦄ := by
  have hS : StoreTotal st := L.total
  unfold interrupt.decode_irq_control_msi
  struct_steps
  all_goals errirq_close
  -- the `?` operator's `from_residual` side goals
  all_goals p0_close

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`decode_irq_control`'s `Err` returns** (module docstring). -/
theorem interrupt.decode_irq_control.errKA (hA : ArchTotal ar) (s : S) (a : A) (P : A → Prop) (ha : P a)
    (hP : ∀ irq dev ev cpu, ar.msi_map a irq dev ev cpu ⦃ r => P r.2 ⦄)
    (lbl len : U64) (src : obj.Slot) (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) :
    interrupt.decode_irq_control st ar s a lbl len src buf extra ⦃ ErrArchA s P ⦄ := by
  have hS : StoreTotal st := L.total
  have h_msi := fun len src buf extra =>
    interrupt.decode_irq_control_msi.errKA (st := st) (ar := ar) hA s a P ha hP len src buf extra
  unfold interrupt.decode_irq_control
  by_cases hmsi : lbl = fl4_abi.label.ARMIRQIssueIRQHandlerMSI
  · rw [if_pos hmsi]
    exact h_msi len src buf extra
  rw [if_neg hmsi]
  -- P0's walk of this function: the `let (edge, index, depth) ← if …` bind is stepped as a whole.
  repeat' (first | step | p0_ite_head | (refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> p0_split) ?_; intro x _; try (rcases x with ⟨_, _, _⟩)) | split | (simp only [bind_tc_ok, bind_ok]) | p0_cases_prod)
  all_goals errirq_close
  -- the `?` operator's `from_residual` side goals
  all_goals p0_close

end

end

end Fl4ProofsA64.P3
