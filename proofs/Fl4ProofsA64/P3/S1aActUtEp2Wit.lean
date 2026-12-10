import Fl4ProofsA64.P3.S1aActUtEndWit
import Fl4ProofsA64.P1.S1aActUtEp2

/-!
P3 (aarch64, Wave 34 slot 4): **the new endpoint at the Retype witness is idle and root slot `1000` names it** (`ut_freshEp`).

At the end state `q` of the witness's Retype (the success path: the decode returns `Ok`), root slot `1000` holds the new Endpoint cap on `UTb` and the object is idle;
and `set_thread_state` of the current thread to `Running` from `q` keeps both. `finish` is not run here.

Premises (those of `ut_retype_closed`): [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`. No [S], no [V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}

set_option maxHeartbeats 8000000 in
/-- **Closed** (success path): root slot `1000` names the new, idle endpoint at the decode's end and after `set_thread_state` (module docstring). -/
theorem ut_freshEp (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) :
    ∃ (q : BS) (a' : WA),
      untyped.decode bst AR1 (witSu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a') ∧
      FreshEp bst (bwv (RRb + 32 * 1000)) (bwv UTb) q ∧
      sched.set_thread_state bst q (bL.curW (witSu r wNow mt sl uw)) sched.TS_RUNNING ⦃ s3 =>
        FreshEp bst (bwv (RRb + 32 * 1000)) (bwv UTb) s3 ⦄ := by
  obtain ⟨q, a', H', OS1, Ub', Ac', s1, lo, hi, aligned, nt, us, dest, off, win, run, E, two, -, -, -, -⟩ :=
    ut_rtEnd O OU U hsl hr (fun _ => 0) (fun _ => 0) 0#u64 a
  obtain ⟨q1, a1, -, -, -, -, -, -, run1, -, -, null1000, ⟨badge, x, y, z, w, cap⟩, -, -⟩ :=
    ut_retype_closed O OU U hsl hr (fun _ => 0) (fun _ => 0) 0#u64 a
  obtain rfl : q1 = q := (Prod.mk.inj (Prod.mk.inj (ok_inj_ff (run1.symm.trans run))).2).1
  have X := ut_ktOut (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have v1000 : (bwv (RRb + 32 * 1000)).val = RRb + 32 * 1000 := bwv_val (by omega)
  have mem1000 : bwv (RRb + 32 * 1000) ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, v1000⟩
  have rootObj : HK (bwv RRb) = some (.other 18) := X.hg _ _ (w1H_cn vRR)
  have offHole : (bwv (RRb + 32 * 1000)).val + 32 ≤ lo ∨ hi ≤ (bwv (RRb + 32 * 1000)).val := by
    have h := E.rt.creation.hole _ _ rootObj
    rw [vRR, p18] at h
    rw [v1000]
    omega
  have member : bwv (RRb + 32 * 1000) ∈ s1aRtSlots OS1 false nt us aligned win :=
    Or.inl (E.rt.creation.kin _ mem1000 offHole)
  obtain ⟨j, hj, at1000, new⟩ : ∃ j, j < win.val ∧ bwv (RRb + 32 * 1000) = djA dest off j ∧
      (capability.Cap.Endpoint (bwv UTb) badge x y z w) = newCapA nt.val (bjA aligned (zA nt.val us) j) us false := by
    rcases E.rt.capAt member cap (by simp) (by intros; simp) with ⟨-, -, old⟩ | new
    · rw [null1000] at old; cases old
    · exact new
  have base : bwv UTb = bjA aligned (zA nt.val us) j := (newCapA_endpoint new.symm).2
  obtain ⟨_, _, _, D0⟩ := ut_chainK (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
  have cur := D0.ch.blk.1.choose_spec.choose_spec.curT
  refine ⟨_, a', run, ?_, ?_⟩
  · rw [at1000, base]; exact (E.freshEp two hj).2.2
  · rw [at1000, base]; exact E.freshEp_sts two hj cur sched.TS_RUNNING

end

end Fl4ProofsA64.P3.Wit
