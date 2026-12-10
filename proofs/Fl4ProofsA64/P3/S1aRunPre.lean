import Fl4ProofsA64.P3.S1aRunCtx
import Fl4ProofsA64.P3.A64BudgetWordsA
import Fl4ProofsA64.P1.S1aActEntDGen

/-!
P3 (aarch64, W36 slot 4): **the entry prefix of any `RunCtx` state** (`rc_updTs_id`, `rc_prefix`): `s2_prefix` / `wit_budget_id` at any state, from words.

`rc_updTs_id`: `update_timestamp` is the identity when the arch clock reads the core's `CUR_TIME` word (the second half of `budget_ok_true_of_words`' proof). `rc_prefix`: the per-run prefix `S1aPre … Q` of an entry holds at a state
with a `RunCtx` (`FLAGS = 0`) and `EntryFip` (`FAULT_IP = NEXT_IP - 4`), a clock that reads the `CUR_TIME` word (`ClockStill`) and the budget words (`CUR_SC` head amount, `CONSUMED`, `min_budget`), whenever `Q` holds of the state and the clock's arch value.
Premises: none (hypotheses only). No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **`update_timestamp` is the identity when the clock reads the `CUR_TIME` word.** -/
theorem rc_updTs_id {T : Set U64} {s : BS} {a a1 : WA} {n : U64}
    (hN : NodePlaced bst T s (bL.cpu s)) (hn : AR1.now a = ok (n, a1))
    (hT : bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CUR_TIME) = n) :
    sched.update_timestamp bst AR1 s a = ok (s, a1) := by
  subst hT
  have ut := update_timestamp_ok (st := bst) AR1 hN hn
  have e : utW (L := bL) s (bL.mem s (ctA (L := bL) s)) = s := by
    unfold utW
    have hx : (bL.mem s (ctA (L := bL) s)).val < 2 ^ 64 := by
      have := (bL.mem s (ctA (L := bL) s)).hBounds
      simpa [U64.size_def, U64.numBits] using this
    have hy : (bL.mem s (cnA (L := bL) s)).val < 2 ^ 64 := by
      have := (bL.mem s (cnA (L := bL) s)).hBounds
      simpa [U64.size_def, U64.numBits] using this
    have z : core.num.U64.wrapping_sub (bL.mem s (ctA (L := bL) s)) (bL.mem s (ctA (L := bL) s)) = 0#u64 := by
      apply UScalar.eq_of_val_eq
      rw [core.num.U64.wrapping_sub_val_eq]
      simp [U64.size_def, U64.numBits]
      try omega
    have z2 : core.num.U64.wrapping_add (bL.mem s (cnA (L := bL) s)) 0#u64 = bL.mem s (cnA (L := bL) s) := by
      apply UScalar.eq_of_val_eq
      rw [core.num.U64.wrapping_add_val_eq]
      simp [U64.size_def, U64.numBits]
      try omega
    rw [z, z2, bwr_self s (ctA (L := bL) s), bwr_self s (cnA (L := bL) s)]
  rw [ut, e]

/-- **The entry prefix at a `RunCtx` state** (module docstring). -/
theorem rc_prefix {T : Set U64} {s : BS} {a a1 : WA} {c sc cn ib n h amt mb : U64} (R : RunCtx bst T c sc cn ib s) (hf : EntryFip bst c s)
    (hn : AR1.now a = ok (n, a1)) (hT : bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CUR_TIME) = n)
    (hh : bL.mem s (wa sc layout.sc.REFILL_HEAD) = h)
    (ha : bL.mem s (wa (wa (wa sc layout.sc.REFILLS) (core.num.U64.wrapping_mul h layout.sc.REFILL_SIZE)) 8#u64) = amt)
    (hmb : sporadic.min_budget AR1 a1 = ok mb)
    (hle : (bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CONSUMED)).val ≤ amt.val)
    (hge : mb.val ≤ amt.val - (bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CONSUMED)).val)
    (Q : BS → WA → Prop) (hQ : Q s a1) :
    S1aPre bst AR1 s a Q := by
  have hsc : bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CUR_SC) = sc := R.csc
  have bs := budgetW_suff (s := s) (a1 := a1) hsc hh ha hmb hle hge
  have fid : bL.wr s (Endp.regA c layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem s (regWA c layout.reg.NEXT_IP)) 4#u64) = s := by
    rw [← hf]; exact bwr_self s _
  unfold S1aPre
  rw [R.cur, tcb_reg_eqA]
  refine (WP.spec_ok _).2 ?_
  rw [ut_set_regA]
  refine (WP.spec_ok _).2 ?_
  rw [fid, flags_ok]
  refine (WP.spec_ok _).2 ⟨?_, ?_⟩
  · rw [R.flags]; simp
  · rw [rc_updTs_id R.placed hn hT]
    exact (WP.spec_ok _).2 ⟨bs, hQ⟩

end

end Fl4ProofsA64.P3.Wit
