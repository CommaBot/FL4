/-
P1 (aarch64, Wave 22 slot 3, rule R): **the sufficient-budget path of `check_budget`**, below `S1aKsbBase`.
Moved here unchanged from `S1aEntryTop` (same names, namespace and statements) so that `S1aEntryTop` can import the kernel-base-keeping stages
(`S1aKsbD`) and host `syscall.handle_interrupt_entry.chainK`: `BudgetSuff`, `specEx`, `sched.check_budget.suff`.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aEntryStagesB
import Fl4ProofsA64.P1.S1aEntryKeep

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}

variable (st ar) in
/-- **The current SC has sufficient budget for the time consumed** (the non-timeout path of `check_budget`). -/
def BudgetSuff (s : S) (a : A) : Prop :=
  ∃ sc c, sched.cur_sc st s = ok sc ∧ sched.consumed st s = ok c ∧ sporadic.sufficient st ar s a sc c = ok true

theorem specEx {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) : ∃ v, m = ok v ∧ P v := by
  revert h; cases m <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

/-- **`check_budget` on the sufficient-budget path returns the same state and arch state.** -/
theorem sched.check_budget.suff {s : S} {a : A} (h : BudgetSuff st ar s a) :
    sched.check_budget st ar s a ⦃ r => r.2.1 = s ∧ r.2.2 = a ⦄ := by
  obtain ⟨sc, c, h1, h2, h3⟩ := h
  obtain ⟨b1, hb1, -⟩ := specEx (P0.sched.is_cur_domain_expired.p0 st s L.total)
  unfold sched.check_budget
  rw [h1]
  simp only [bind_ok]
  rw [h2]
  simp only [bind_ok]
  rw [h3]
  simp only [bind_ok, if_true, hb1]
  exact (WP.spec_ok _).2 ⟨rfl, rfl⟩

end Fl4ProofsA64.P1.W7.R.ST
