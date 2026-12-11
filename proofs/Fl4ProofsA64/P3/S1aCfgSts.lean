import Fl4ProofsA64.P3.S1aRunStab
import Fl4ProofsA64.P1.S1aSchedSwitchVal

/-!
P3 (aarch64, W36 slot 4): **`set_thread_state … TS_RESTART` of the current thread, at a `RunCtx` state** (`rc_sts_restart`): the decode's first write.

The current thread `c` of a `RunCtx` state, whose SchedContext `sc` is non-null and active (`REFILL_MAX ≠ 0`) and in no release queue (`IN_QUEUES = 0`), is *schedulable* after the state word is set to `Restart`
(`is_runnable` holds for `Restart`), so `schedule_tcb` leaves the action alone: the result is exactly the state with the one `STATE` word written, `wr s (stA c) TS_RESTART`.
Premises: `sc ≠ 0` and `REFILL_MAX sc ≠ 0` (the step's own facts), and that the `REFILL_MAX` word is not the thread's `STATE` word. No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`set_thread_state v` (`v` = `Running` or `Restart`) of the current thread, at any state with these words** (module docstring). -/
theorem sts_cur {T : Set U64} {s : S} {c sc : U64} (np : NodePlaced st T s (L.cpu s)) (hT : c ∈ T) (ta : TcbAddr c)
    (hcur0 : L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) = c)
    (hact0 : L.mem s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) = 0#u64)
    (hscw : L.mem s (scA c) = sc) (hinq : L.mem s (inqA c) = 0#u64)
    (hsc0 : sc ≠ 0#u64) (hr : L.rmax s sc ≠ 0#u64) (hne : maxA sc ≠ stA c) (hal : Aligned (maxA sc))
    {v : U64} (hv : v = sched.TS_RUNNING ∨ v = sched.TS_RESTART) :
    sched.set_thread_state st s c v ⦃ r => r = L.wr s (stA c) v ⦄ := by
  have c5 := ta
  have v3328 : (stA c).val = c.val + 3328 := by rw [stA_eq]; exact tw_val c5.fits (by simp)
  have hstA : Aligned (stA c) := by unfold Aligned; have := c5.align; omega
  have wne : ∀ b, Aligned b → b ≠ stA c → L.mem (L.wr s (stA c) v) b = L.mem s b :=
    fun b hb h => L.mem_wr_ne hstA hb (fun e => h (UScalar.eq_of_val_eq e).symm)
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem (L.wr s (stA c) v) (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8
    refine wne _ (nodeAt_aligned np ho h8) (fun e => ?_)
    have := nodeAt_out np ho hT
    have := congrArg UScalar.val e
    omega
  have tne : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 →
      L.mem (L.wr s (stA c) v) (core.num.U64.wrapping_add c K) = L.mem s (core.num.U64.wrapping_add c K) := by
    intro K hK h8 h3
    have hv := tw_val c5.fits hK
    refine wne _ (by unfold Aligned; have := c5.align; omega) (fun e => ?_)
    have := congrArg UScalar.val e
    omega
  unfold sched.set_thread_state
  step with obj.Tcb.set_state.spec as ⟨s1, h1⟩
  subst h1
  have ncpu : ∀ o, L.nodeAt (L.wr s (stA c) v) (L.cpu (L.wr s (stA c) v)) o =
      L.nodeAt s (L.cpu s) o := fun o => by simp only [LawfulStore.cpu_wr, nodeAt_wr]
  have hcur : L.mem (L.wr s (stA c) v)
      (L.nodeAt (L.wr s (stA c) v) (L.cpu (L.wr s (stA c) v)) layout.node.CUR_THREAD) = c := by
    rw [ncpu]
    exact (nd layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans hcur0
  unfold sched.schedule_tcb
  step with sched.cur_thread.spec as ⟨t1, h2⟩
  rw [hcur] at h2
  rw [h2]
  step with obj.Tcb.eq.spec as ⟨b, hb⟩
  have hbt : b = true := by rw [hb]; simp
  rw [hbt]
  simp only [if_true]
  step with sched.action.spec as ⟨i, hi⟩
  have hi0 : i = sched.ACTION_RESUME_CURRENT := by
    rw [hi]
    unfold LawfulStore.actionW
    rw [ncpu]
    exact (nd layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).trans
      (hact0.trans resume_val.symm)
  rw [if_pos hi0]
  unfold sched.is_schedulable
  step with sched.is_runnable.spec as ⟨b1, hb1⟩
  have hb1t : b1 = true := by rw [hb1, LawfulStore.mem_wr_same hstA]; rcases hv with h | h <;> simp [h]
  rw [hb1t]
  simp only [if_true]
  step with obj.Tcb.sc.spec as ⟨i1, hi1⟩
  have hi1sc : i1 = sc := by
    rw [hi1]; unfold scA
    rw [tne 3464#u64 (by simp) (by simp) (by simp)]
    exact hscw
  rw [hi1sc]
  step with obj.Sc.is_null.spec as ⟨b2, hb2⟩
  have hb2f : b2 = false := by rw [hb2]; simp [hsc0]
  rw [hb2f]
  simp only [Bool.false_eq_true, if_false]
  unfold sporadic.sc_active
  step with obj.Sc.refill_max.spec as ⟨m, hm⟩
  have hrm : L.rmax (L.wr s (stA c) v) sc = L.rmax s sc := by
    unfold LawfulStore.rmax
    exact wne _ hal hne
  have hmpos : m > 0#u64 := by
    rw [hm, hrm, gt_iff_lt, UScalar.lt_equiv]
    have : (L.rmax s sc).val ≠ 0 := fun h => hr (UScalar.eq_of_val_eq (by simpa using h))
    simp
    omega
  simp only [hmpos, decide_true, if_true]
  step with sched.in_release_queue.spec as ⟨b4, hb4⟩
  have hinq : L.mem (L.wr s (stA c) v) (inqA c) = 0#u64 := by
    unfold inqA
    rw [tne 3592#u64 (by simp) (by simp) (by simp)]
    exact hinq
  have hb4f : b4 = false := by rw [hb4, hinq]; simp
  rw [hb4f]
  simp


/-- **`set_thread_state … Restart` of the current thread** (module docstring). -/
theorem rc_sts_restart {T : Set U64} {s : S} {c sc cn ib : U64} (R : RunCtx st T c sc cn ib s)
    (hsc0 : sc ≠ 0#u64) (hr : L.rmax s sc ≠ 0#u64) (hne : maxA sc ≠ stA c) (hal : Aligned (maxA sc)) :
    sched.set_thread_state st s c sched.TS_RESTART ⦃ r => r = L.wr s (stA c) sched.TS_RESTART ⦄ :=
  sts_cur R.placed R.inT R.taddr R.cur R.act R.scw R.inq hsc0 hr hne hal (Or.inr rfl)

end

end Fl4ProofsA64.P3
