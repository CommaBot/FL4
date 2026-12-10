import Fl4ProofsA64.P1.S1aActIdleInv
import Fl4ProofsA64.P1.S1aEntryW30S5Ent

/-!
P1 (aarch64, Wave 32 slot 2): **`IdleInv` at `S2`** (the concrete entry state of the witnesses). The idle thread is untouched between the boot state and `S2`
(`stA2`, `inqA2`, `idleW2`: the witness changes nine words, none of the idle TCB's); its `STATE` is `TS_IDLE` and its `IN_QUEUES` word 0 as at boot
(`w1_tI`, `m_st`, `m_inq`); the current thread is the root TCB, not the idle thread (`dp.cb.ni`), so `IdleCsc` holds vacuously.
No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

variable {r mt sl : U64} {uw : U64 → U64}

/-- **`IdleInv` holds at `S2`** (module docstring). -/
theorem s2_idleInv : IdleInv bst (witS r wNow mt sl uw) := by
  have hit0 := idle1_mem (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1
  have hit : bL.idleW (w1S KB IB 1 r wNow mt sl uw) ∈ (w1H KB IB 1).tcbs := w1_idleT lay1 (bootH_tcbs hit0)
  have ni := (s2_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64).2.2.2.2.1
  refine ⟨⟨?_, ?_, ?_⟩, fun h => absurd h ni⟩
  · rw [idleW2, stA2 hit, stA_eq, w1_tI lay1 hit0 (K := 3328#u64) (by simp) (fun _ => by simp), ← stA_eq,
      idle1 lay1, m_st (r := r) (now := wNow) (mt := mt) lay1.w0 (idle_mem lay1.w0)]
    rintro (h | h | h)
    · revert h; unfold sched.TS_RUNNING; decide
    · revert h; unfold sched.TS_RESTART; decide
    · revert h; unfold sched.TS_RUNNING_VM; decide
  · rw [idleW2, inqA2 hit, inqA_eq, w1_tI lay1 hit0 (K := 3592#u64) (by simp) (fun _ => by simp), ← inqA_eq,
      idle1 lay1, m_inq (r := r) (now := wNow) (mt := mt) lay1.w0 (idle_mem lay1.w0)]
    simp
  · rw [idleW2, inqA2 hit, inqA_eq, w1_tI lay1 hit0 (K := 3592#u64) (by simp) (fun _ => by simp), ← inqA_eq,
      idle1 lay1, m_inq (r := r) (now := wNow) (mt := mt) lay1.w0 (idle_mem lay1.w0)]
    simp

end

end Fl4ProofsA64.P3.Wit
