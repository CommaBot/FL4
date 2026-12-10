import Fl4ProofsA64.P1.S1aActIdleInv
import Fl4ProofsA64.P1.BootSysL0

/-!
P1 (aarch64, Wave 32 slot 2): **`IdleInv` at the boot state** (the satisfiability witness for S1aActIdleInv). Core 0's idle thread is current there
(`create_idle_thread`): its `STATE` is `TS_IDLE` (`m_st`), its `IN_QUEUES` word is 0 (`m_inq`), the node's `IDLE_SC` and `CUR_SC` words and the idle
thread's `SC` field are the same idle SC (`node_s`, `sc_of`). No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST.BootWit
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

noncomputable section

variable {kb ib r now mt : U64} {nc : Nat}

/-- **`IdleInv` holds at the boot state** (module docstring). -/
theorem boot_idleInv (P : BootLay kb ib nc) : IdleInv bst (bootS kb ib nc r now mt) := by
  have hI := idle_mem (r := r) (now := now) (mt := mt) P
  obtain ⟨c, hc, e, h⟩ := sc_of (r := r) (now := now) (mt := mt) P hI
  rw [boot_idleV P] at e
  have hc0 : c = 0 := by omega
  subst hc0
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [m_st P hI]
    rintro (h | h | h)
    · revert h; unfold sched.TS_RUNNING; decide
    · revert h; unfold sched.TS_RESTART; decide
    · revert h; unfold sched.TS_RUNNING_VM; decide
  · rw [m_inq P hI]; simp
  · rw [m_inq P hI]; simp
  · intro _
    rw [h, csc_v P]
    simp

/-- **`IdleScW` holds at the boot state.** -/
theorem boot_idleScW (P : BootLay kb ib nc) : IdleScW bst (bootS kb ib nc r now mt) := by
  have hI := idle_mem (r := r) (now := now) (mt := mt) P
  obtain ⟨c, hc, e, h⟩ := sc_of (r := r) (now := now) (mt := mt) P hI
  rw [boot_idleV P] at e
  have hc0 : c = 0 := by omega
  subst hc0
  unfold IdleScW
  rw [h]
  exact node_s (c := 0#u64) (K := layout.node.IDLE_SC) P (zero_cs P) (k := 32) (by simp [layout.node.IDLE_SC])
    (Or.inr rfl) |>.trans (by simp)

end

end Fl4ProofsA64.P1.W7.R.ST.BootWit
