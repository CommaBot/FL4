/-
P1 (aarch64, A64-P1 entry composition, E4): **the interrupt entry's S1a chain** (`syscall.handle_interrupt_entry`).

`handle_interrupt_entry` is `update_timestamp; check_budget; handle_interrupt; finish`. Composed from the chain stages:
`update_timestamp.chainD` (E3) → `check_budget` (on the **sufficient-budget path** `BudgetSuff`: `check_budget` reads and returns the same state, so the chain
state crosses it unchanged) → `handle_interrupt.chainD` (E3) → `syscall.finish.chain` (E2) → `S1aStepEnt.ofChain` (E1).
* `BudgetSuff`, `sched.check_budget.suff`: on a state whose current SC has sufficient budget `check_budget` returns that state.
* **`syscall.handle_interrupt_entry.chain`**: from `S1aChainD` at the entry, the run ends in `∃ Ac' Ub', S1aChain`.
* **`syscall.handle_interrupt_entry.ent`**: `S1aStepEnt` at the end (`UserOK` of the entry's user words kept).
Named premises: [P] `P0.ArchTotal`; per-run [S] (each is stated for the states this very run reaches, as an `= ok` guarded or `⦃ ⦄` fact, never over all
states): `BudgetSuff` after `update_timestamp` (the non-timeout path), `SysPlace` there and `RunVcpuInv` after `update_timestamp` / `handle_interrupt`.
`.ent` additionally: [S] the run keeps `ksb`. No new [J]/[W]. Not here (the VM-exit / timeout / syscall paths): the four terminal handler chains of E3
(`handle_recv`, `complete_run`, `handle_vgic_maintenance`, `handle_vppi_event`) end without `VKeep`, so they cannot be followed by `finish.chain`;
the one remaining gap for connecting them is `RpW → VKeep`.
-/
import Fl4ProofsA64.P1.S1aEntryStagesB
import Fl4ProofsA64.P1.S1aEntryKeep

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st ar) in
/-- **The current SC has sufficient budget for the time consumed** (the non-timeout path of `check_budget`). -/
def BudgetSuff (s : S) (a : A) : Prop :=
  ∃ sc c, sched.cur_sc st s = ok sc ∧ sched.consumed st s = ok c ∧ sporadic.sufficient st ar s a sc c = ok true

/-- **`check_budget` on the sufficient-budget path returns the same state and arch state.** -/
theorem sched.check_budget.suff {s : S} {a : A} (h : BudgetSuff st ar s a) :
    sched.check_budget st ar s a ⦃ r => r.2.1 = s ∧ r.2.2 = a ⦄ := by
  obtain ⟨sc, c, h1, h2, h3⟩ := h
  obtain ⟨b1, hb1, -⟩ := spec_exists (P0.sched.is_cur_domain_expired.p0 st s L.total)
  unfold sched.check_budget
  rw [h1]
  simp only [bind_ok]
  rw [h2]
  simp only [bind_ok]
  rw [h3]
  simp only [bind_ok, if_true, hb1]
  exact (WP.spec_ok _).2 ⟨rfl, rfl⟩

end Fl4ProofsA64.P1.W7.R.ST
