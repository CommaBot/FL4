import Fl4ProofsA64.P1.S1aActFaultS2
import Fl4ProofsA64.P1.S1aActNsS2

/-!
P1 (aarch64, Wave 33 slot 4, fault line 3): **the user-exception and VM-fault entries from `S2`** (two of `s2_ns_closed`'s six). Both are **fault branches**.

* **`s2_exception_fault`**: from `S2`, for every exception number / code and every VM-fault address / code, the entry delivers the fault to the root thread, which has no fault handler: the root thread ends **`TS_INACTIVE`** and the **idle thread is current** (and the end is an exit state).

Premises: [P] `Wit2.OpaqueWA`. Closed to the exit state. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

set_option maxHeartbeats 16000000 in
/-- **Fault branches, closed**: a user exception or a VM fault at `S2` leaves the root thread `TS_INACTIVE` and runs the idle thread. -/
theorem s2_exception_fault (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra (bwv (RRb + 64)) (witS r wNow mt sl uw) ∧
      ∀ (number code addr : U64),
        (syscall.handle_user_exception bst AR1 (witS r wNow mt sl uw) a number code ⦃ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ∧
          bL.mem s' (stA (bwv RTb)) = sched.TS_INACTIVE ∧ bL.curW s' = bL.idleW s' ∧ bL.curW s' ≠ bwv RTb ⦄) ∧
        (syscall.handle_vm_fault bst AR1 (witS r wNow mt sl uw) a addr code ⦃ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ∧
          bL.mem s' (stA (bwv RTb)) = sched.TS_INACTIVE ∧ bL.curW s' = bL.idleW s' ∧ bL.curW s' ≠ bwv RTb ⦄) := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  have E := s2_entryState (r := r) (mt := 0#u64) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have T := s2_tsPre (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha
  obtain ⟨a1, hb, -⟩ := wit_budget_id (c0 := WitMsg.copy) (uw := uw) (mt := 0#u64) (r := r) O hsl hr a ha
  have cur : bL.curW (witS r wNow 0#u64 sl uw) = bwv RTb := curW2
  -- both entries are `handle_fault` of the root thread, then `finish`
  have fault : ∀ f : error.Fault,
      (do
        let (s2, a2) ← faults.handle_fault bst AR1 (witS r wNow 0#u64 sl uw) a1 (bwv RTb) f
        syscall.finish bst AR1 s2 a2) ⦃ s' _ => bL.mem s' (stA (bwv RTb)) = sched.TS_INACTIVE ⦄ := fun f => by
    refine WP.spec_bind (s2_fault_finish (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := 0#u64) (sl := sl)
      (uw := uw) a1 f) ?_
    rintro ⟨s3, a2⟩ h
    exact h
  refine ⟨r, 0#u64, sl, uw, a, E, fun number code addr => ⟨?_, ?_⟩⟩
  · have inactive : syscall.handle_user_exception bst AR1 (witS r wNow 0#u64 sl uw) a number code ⦃ s' _ =>
        bL.mem s' (stA (bwv RTb)) = sched.TS_INACTIVE ⦄ := by
      unfold syscall.handle_user_exception
      rw [hb]
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, cur_thread_ok, cur]
      exact fault _
    refine WP.spec_mono (WP.spec_and (syscall.handle_user_exception.exit Wit2.ar1_total a number code E T) inactive)
      fun res h => ?_
    obtain ⟨s', a'⟩ := res
    simp only [WP.uncurry'_pair] at h ⊢
    exact ⟨h.1, h.2, s2_exit_idle h.1 h.2⟩
  · have inactive : syscall.handle_vm_fault bst AR1 (witS r wNow 0#u64 sl uw) a addr code ⦃ s' _ =>
        bL.mem s' (stA (bwv RTb)) = sched.TS_INACTIVE ⦄ := by
      unfold syscall.handle_vm_fault
      rw [hb]
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, cur_thread_ok, cur, Std.bind_assoc]
      step as ⟨i, ei⟩
      simp only [lift, vspace.vm_fault, bind_ok]
      exact fault _
    refine WP.spec_mono (WP.spec_and (syscall.handle_vm_fault.exit Wit2.ar1_total a addr code E T) inactive)
      fun res h => ?_
    obtain ⟨s', a'⟩ := res
    simp only [WP.uncurry'_pair] at h ⊢
    exact ⟨h.1, h.2, s2_exit_idle h.1 h.2⟩

end

end Fl4ProofsA64.P3.Wit
