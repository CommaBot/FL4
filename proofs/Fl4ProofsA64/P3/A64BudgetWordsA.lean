import Fl4ProofsA64.P3.A64Wit2EntryA
import Fl4ProofsA64.P1.S1aBudgetSuff

/-!
P3 (aarch64, Wave 35 slot 1): **the budget check at ANY state, from its words** (`budget_ok_true_of_words`).

`syscall.budget_ok = update_timestamp ; check_budget_restart`. At a state `s` with arch state `a` whose clock reads `n` (`AR1.now a = ok (n, a1)`), it returns
**`ok (true, s, a1)`: the state is unchanged and the check is `true`**, provided only these words and values (no witness state, no [S]):

* `CUR_TIME` word of the core `= n` (so `update_timestamp` writes back the same `CUR_TIME` and `CONSUMED`, `used = 0`; `NUM_DOMAINS = 1`, no domain-time word is read or written);
* the core's `CUR_SC` word `= sc`; `sc`'s `REFILL_HEAD` word `= h`; the `amount` word of refill `h` (`sc + REFILLS + 16 h + 8`) `= amt`;
* the numbers: `CONSUMED ≤ amt` and `min_budget ≤ amt − CONSUMED` (`min_budget` is `sporadic.min_budget AR1 a1 = ok mb`, `2 * kernel_wcet_ticks`);
* `NodePlaced` of the core's node (so `CUR_TIME` and `CONSUMED` are two distinct aligned words).

No other word of `s` is read, and none is read at any other address (`cur_cpu`/`ksb` are functions of the state, as everywhere). The conclusion is `budget_ok … = ok (true, s, a1)`: the
arch state after the check is the one the clock reading returned.

Premises: none (hypotheses of the theorem only). No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- `cur_sc` reads the core's `CUR_SC` word. -/
theorem budgetW_curSc (s : BS) :
    sched.cur_sc bst s = ok (bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CUR_SC)) := by
  unfold sched.cur_sc
  rw [LawfulStore.cur_cpu_eq]
  simp only [bind_ok]
  rw [node_get_ok]
  simp only [bind_ok]

/-- `consumed` reads the core's `CONSUMED` word. -/
theorem budgetW_consumed (s : BS) : sched.consumed bst s = ok (bL.mem s (cnA (L := bL) s)) := by
  unfold sched.consumed
  rw [LawfulStore.cur_cpu_eq]
  simp only [bind_ok]
  exact node_get_ok s _ _

/-- **`sporadic.sufficient` from the head's words.** -/
theorem budgetW_sufficient (s : BS) (a : WA) {sc h amt c mb : U64}
    (hh : bL.mem s (wa sc layout.sc.REFILL_HEAD) = h)
    (ha : bL.mem s (wa (wa (wa sc layout.sc.REFILLS) (core.num.U64.wrapping_mul h layout.sc.REFILL_SIZE)) 8#u64) = amt)
    (hmb : sporadic.min_budget AR1 a = ok mb) (hc : c.val ≤ amt.val) (hge : mb.val ≤ amt.val - c.val) :
    sporadic.sufficient bst AR1 s a sc c = ok true := by
  have hr : sporadic.head bst s sc = ok { time := bL.mem s (wa (wa sc layout.sc.REFILLS)
      (core.num.U64.wrapping_mul h layout.sc.REFILL_SIZE)), amount := amt } := by
    unfold sporadic.head sporadic.get obj.Sc.refill_head obj.Sc.r_time obj.Sc.r_amount obj.Sc.refill_addr
    simp only [lift, bind_ok, LawfulStore.read_eq, hh, ha]
  have hnot : ¬ (c > amt) := by
    rw [gt_iff_lt, UScalar.lt_equiv]
    omega
  obtain ⟨d, hd, hdv⟩ := spec_ex_fd (U64.sub_spec (x := amt) (y := c) (by scalar_tac))
  have hdm : d ≥ mb := by
    rw [ge_iff_le, UScalar.le_equiv]
    omega
  unfold sporadic.sufficient sporadic.capacity
  rw [hr]
  simp only [bind_ok, if_neg hnot]
  rw [hd, bind_ok, hmb, bind_ok]
  simp [hdm]

/-- `is_cur_domain_expired` is `false` (one domain). -/
theorem budgetW_notExpired (s : BS) : sched.is_cur_domain_expired bst s = ok false := by
  unfold sched.is_cur_domain_expired
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  rfl

/-- **The budget check at any state, from its words** (module docstring). -/
theorem budget_ok_true_of_words {T : Set U64} {s : BS} {a a1 : WA} {n sc h amt mb : U64}
    (hN : NodePlaced bst T s (bL.cpu s))
    (hn : AR1.now a = ok (n, a1))
    (hT : bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CUR_TIME) = n)
    (hsc : bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CUR_SC) = sc)
    (hh : bL.mem s (wa sc layout.sc.REFILL_HEAD) = h)
    (ha : bL.mem s (wa (wa (wa sc layout.sc.REFILLS) (core.num.U64.wrapping_mul h layout.sc.REFILL_SIZE)) 8#u64) = amt)
    (hmb : sporadic.min_budget AR1 a1 = ok mb)
    (hle : (bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CONSUMED)).val ≤ amt.val)
    (hge : mb.val ≤ amt.val - (bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CONSUMED)).val) :
    syscall.budget_ok bst AR1 s a = ok (true, s, a1) := by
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
  have cb : sched.check_budget bst AR1 s a1 = ok (true, s, a1) := by
    unfold sched.check_budget
    rw [budgetW_curSc, bind_ok, budgetW_consumed, bind_ok, hsc,
      budgetW_sufficient s a1 hh ha hmb hle hge, bind_ok, budgetW_notExpired, bind_ok]
    rfl
  unfold syscall.budget_ok
  rw [ut, bind_ok]
  rw [e]
  show sched.check_budget_restart bst AR1 s a1 = ok (true, s, a1)
  unfold sched.check_budget_restart
  rw [cb, bind_ok]
  simp [cur_thread_ok]

/-- **The same, as `BudgetSuff` of the state after the check** (the check does not change the state). -/
theorem budgetW_suff {s : BS} {a1 : WA} {sc h amt mb : U64}
    (hsc : bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CUR_SC) = sc)
    (hh : bL.mem s (wa sc layout.sc.REFILL_HEAD) = h)
    (ha : bL.mem s (wa (wa (wa sc layout.sc.REFILLS) (core.num.U64.wrapping_mul h layout.sc.REFILL_SIZE)) 8#u64) = amt)
    (hmb : sporadic.min_budget AR1 a1 = ok mb)
    (hle : (bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CONSUMED)).val ≤ amt.val)
    (hge : mb.val ≤ amt.val - (bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CONSUMED)).val) :
    BudgetSuff bst AR1 s a1 :=
  ⟨sc, _, by rw [budgetW_curSc, hsc], budgetW_consumed s, budgetW_sufficient s a1 hh ha hmb hle hge⟩

end

end Fl4ProofsA64.P3.Wit
