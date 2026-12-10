import Fl4ProofsA64.P1.S1aActIdleExh
import Fl4ProofsA64.P1.BootSysL0

/-!
P1 (aarch64, Wave 32 slot 2): **`IdleSk` at the boot state.** At `bootS` core 0's current thread is its idle thread (`create_idle_thread`
sets `CUR_THREAD = idle`, `CUR_SC = idle_sc`), so `IdleSk` is non-trivial there and holds: the idle `STATE` is `TS_IDLE` (7), not runnable
(`m_st`), and the node's `CUR_SC` is the SC the idle TCB names (`csc_v`, `sc_of`). At any state with `idle ≠ cur` `IdleSk` is trivial.
Satisfiability witness for the `[S]` premise `IdleSk` of `syscall.handle_interrupt_entry.exhI.entD` (S1aActIdleExh); no new premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST.BootWit
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

noncomputable section

variable {kb ib r now mt : U64} {nc : Nat}

/-- **`IdleSk` holds at the boot state** (module docstring). -/
theorem boot_idleSk (P : BootLay kb ib nc) : IdleSk bst (bootS kb ib nc r now mt) := by
  intro _
  refine ⟨?_, ?_⟩
  · rw [m_st P (idle_mem P)]
    rintro (h | h | h)
    · revert h; unfold sched.TS_RUNNING; decide
    · revert h; unfold sched.TS_RESTART; decide
    · revert h; unfold sched.TS_RUNNING_VM; decide
  · obtain ⟨c, hc, e, h⟩ := sc_of (r := r) (now := now) (mt := mt) P (idle_mem P)
    rw [boot_idleV P] at e
    have hc0 : c = 0 := by omega
    subst hc0
    rw [h, csc_v P]
    simp

/-- **`IdleSk` at any state whose current thread is not the idle thread.** -/
theorem idleSk_of_ne {S : Type _} {st : machine.Store S} [L : LawfulStore st] {s : S} (h : L.idleW s ≠ L.curW s) :
    IdleSk st s := fun e => absurd e h

end

end Fl4ProofsA64.P1.W7.R.ST.BootWit
