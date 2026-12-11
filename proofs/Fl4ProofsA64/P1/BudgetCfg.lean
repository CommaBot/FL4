/-
# W35 S4 (4/5): `refill_new` and `refill_update` establish `BudgetOK`

SchedControl Configure is the only path that sets an SC's budget. Both writers leave the ring summing to exactly the
configured budget and hand `BudgetOK` over:

* `sporadic.refill_new.sum`: one refill `(now, budget)`, plus the empty `(head time, 0)` tail for `period = 0`;
* `sporadic.refill_update.sum`: the head moved to index 0, set to the budget if it already holds that much (plus the
  empty tail for `period = 0`), else a second refill for the difference.

**The one new premise kind (agreed with the Architect, W35 S4 task): `MIN_BUDGET ≤ budget`**, as
`hb : Fl4SpecA64.MIN_BUDGET.toNat ≤ budget.val`. `schedcontext.decode_sched_control` establishes it
(`budget < min_budget a → range error`) given `min_budget a = MIN_BUDGET`, i.e. the platform fact
`hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄` that other P3 theorems (`DelEpHookA` …) already take;
its instances at the witness architectures are in BudgetWit. Here `hb` is a plain hypothesis of the two lemmas, tagged
**[P]**: it is discharged by the Configure decode (not proved in this file).

Premises: [P] `hb` (above). No `[S]`/`[J]`/`[W]`/`[V?]`. New file only.
Not covered: `configure_flags`' own control flow (which writer runs) and the call chain above it.
-/
import Fl4ProofsA64.P1.BudgetUnblock
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
variable {s : S} {sc : obj.Sc} {sb : Nat}

theorem sporadic.maybe_add_empty_tail.sum (hW : RefillsWF st s sc sb)
    (hnf : L.size s sc < (L.rmax s sc).val) :
    sporadic.maybe_add_empty_tail st s sc ⦃ s' => RefillsWF st s' sc sb ∧ L.amtSum s' sc = L.amtSum s sc ∧
      L.rperiod s' sc = L.rperiod s sc ∧ (L.rperiod s sc = 0#u64 → L.size s' sc = L.size s sc + 1) ∧
      (L.rperiod s sc ≠ 0#u64 → L.size s' sc = L.size s sc) ⦄ := by
  unfold sporadic.maybe_add_empty_tail
  step with sporadic.is_round_robin.spec as ⟨b, b_post⟩
  split
  · rename_i hb
    have hr0 : L.rperiod s sc = 0#u64 := by rw [b_post] at hb; simpa using hb
    step with sporadic.head.spec as ⟨r, r_post⟩
    refine WP.spec_mono (sporadic.add_tail.sum _ hW hnf) ?_
    rintro s' ⟨hW', hp', hs', hn'⟩
    refine ⟨hW', ?_, hp', fun _ => hn', fun h0 => absurd hr0 h0⟩
    rw [hs']; exact Nat.add_zero _
  · rename_i hb
    have hr0 : L.rperiod s sc ≠ 0#u64 := by intro h0; apply hb; rw [b_post]; simp [h0]
    rw [WP.spec_ok]
    exact ⟨hW, rfl, rfl, fun h0 => absurd h0 hr0, fun _ => rfl⟩

/-- A configured ring: sums to `nb`, with a round-robin ring of two refills. -/
theorem BudgetOK.cfg {s' : S} {nb : U64} (hW' : RefillsWF st s' sc sb)
    (hb : Fl4SpecA64.MIN_BUDGET.toNat ≤ nb.val) (hsum : L.amtSum s' sc = nb.val)
    (hrr : L.rperiod s' sc = 0#u64 → L.size s' sc = 2) :
    RefillsWF st s' sc sb ∧ BudgetOK st s' sc := by
  refine ⟨hW', ?_, fun h0 e => ?_⟩
  · have : nb.val < 2 ^ 64 := by scalar_tac
    rw [hsum, Nat.mod_eq_of_lt this]; exact hb
  · have h1 := hW'.single_iff.1 e
    have h2 := hrr h0
    omega

/-- **`refill_new` establishes `BudgetOK`** for a budget of at least `MIN_BUDGET` ([P] `hb`). -/
theorem sporadic.refill_new.sum (max_refills budget period : U64) (hP : Placed sc sb)
    (h2 : sporadic.MIN_REFILLS.val ≤ max_refills.val) (hm : max_refills.val ≤ absMax sb)
    (hb : Fl4SpecA64.MIN_BUDGET.toNat ≤ budget.val) :
    sporadic.refill_new st s sc max_refills budget period
      ⦃ s' => RefillsWF st s' sc sb ∧ BudgetOK st s' sc ⦄ := by
  have h2' := h2; simp at h2'
  obtain ⟨h8, hb8, hfit⟩ := hP.bounds h2' hm
  unfold sporadic.refill_new
  step; step; step; step
  have hW : RefillsWF st s4 sc sb := by
    subst s4_post s3_post s2_post s1_post; exact RefillsWF.reset hP h2 hm
  have hh4 : L.rhead s4 sc = 0#u64 := by
    subst s4_post s3_post s2_post s1_post; rw [rhead_wr_max h8, rhead_wr_tail h8, rhead_wr_head h8]
  have hp4 : L.rperiod s4 sc = period := by
    subst s4_post s3_post s2_post s1_post
    rw [rperiod_wr_max h8, rperiod_wr_tail h8, rperiod_wr_head h8, rperiod_wr_period h8]
  have hs4 : L.size s4 sc = 1 := by
    subst s4_post s3_post s2_post s1_post
    simp only [LawfulStore.size, rhead_wr_max h8, rhead_wr_tail h8, rhead_wr_head h8,
      rtail_wr_max h8, rtail_wr_tail h8]; simp [ringN]
  step; step
  have h0 : (0#u64).val < (L.rmax s4 sc).val := by have := hW.min_le; simp at this ⊢; omega
  have hW5 : RefillsWF st s5 sc sb := by subst s5_post; exact hW.putS h0
  have hs5 : L.size s5 sc = 1 := by subst s5_post; rw [hW.size_putS h0, hs4]
  have hp5 : L.rperiod s5 sc = period := by
    subst s5_post; rw [rperiod_putS h8 (by simp; omega), hp4]
  have hsum5 : L.amtSum s5 sc = budget.val := by
    subst s5_post
    unfold LawfulStore.amtSum
    rw [hW.size_putS h0, hs4, Finset.sum_range_one, ← hh4,
      hW.rf_set_head (by have := hW.min_le; simp at this; omega)]
    simp
  have hnf : L.size s5 sc < (L.rmax s5 sc).val := by
    rw [hs5]; have := hW5.min_le; simp at this; omega
  refine WP.spec_mono (sporadic.maybe_add_empty_tail.sum hW5 hnf) ?_
  rintro s' ⟨hW', hS', hP', hsr, -⟩
  exact BudgetOK.cfg hW' hb (by rw [hS', hsum5]) (fun h0 => by rw [hsr (hP'.symm.trans h0), hs5])

/-- **`refill_update` establishes `BudgetOK`** for a budget of at least `MIN_BUDGET` ([P] `hb`), whatever the old ring. -/
theorem sporadic.refill_update.sum (new_period new_budget new_max_refills : U64) (hP : Placed sc sb)
    (h2 : sporadic.MIN_REFILLS.val ≤ new_max_refills.val) (hm : new_max_refills.val ≤ absMax sb)
    (hb : Fl4SpecA64.MIN_BUDGET.toNat ≤ new_budget.val) :
    sporadic.refill_update st s sc new_period new_budget new_max_refills
      ⦃ s' => RefillsWF st s' sc sb ∧ BudgetOK st s' sc ⦄ := by
  have h2' := h2; simp at h2'
  obtain ⟨h8, hb8, hfit⟩ := hP.bounds h2' hm
  unfold sporadic.refill_update
  step; step; step; step; step
  have hW4 : RefillsWF st s4 sc sb := by subst s4_post s3_post s2_post; exact RefillsWF.reset hP h2 hm
  step
  have hW5 : RefillsWF st s5 sc sb := by subst s5_post; exact hW4.wr_period
  have hp5 : L.rperiod s5 sc = new_period := by subst s5_post; rw [rperiod_wr_period h8]
  have hs5 : L.size s5 sc = 1 := by
    subst s5_post s4_post s3_post s2_post
    simp only [LawfulStore.size, rhead_wr_period h8, rhead_wr_max h8, rhead_wr_tail h8, rhead_wr_head h8,
      rtail_wr_period h8, rtail_wr_max h8, rtail_wr_tail h8]; simp [ringN]
  step
  have key : (if b = true then do
        let now ← sporadic.cur_time st s5
        let r ← sporadic.head st s5 sc
        sporadic.set_head st s5 sc { r with time := now }
      else ok s5) ⦃ s6 => RefillsWF st s6 sc sb ∧ L.size s6 sc = 1 ∧ L.rperiod s6 sc = new_period ⦄ := by
    split
    · step; step
      step with sporadic.set_head.eq
      obtain ⟨hW6, hn6, -, -, hp6, -, -⟩ := hW5.sumHead s6_post
      exact ⟨hW6, by rw [hn6, hs5], by rw [hp6, hp5]⟩
    · rw [WP.spec_ok]; exact ⟨hW5, hs5, hp5⟩
  refine WP.spec_bind key ?_
  rintro s6 ⟨hW6, hs6, hp6⟩
  have ehd : L.refill s6 sc (L.rhead s6 sc) = L.rf s6 sc 0 := by rw [LawfulStore.rf, hW6.ix_zero]
  have hS6 : L.amtSum s6 sc = (L.rf s6 sc 0).amount.val := by
    unfold LawfulStore.amtSum; rw [hs6, Finset.sum_range_one]
  have hmin := hW6.min_le; simp at hmin
  step
  rw [ehd] at hd_post
  have hda : hd.amount.val = (L.rf s6 sc 0).amount.val := by rw [hd_post]
  split
  · step with sporadic.set_head.eq
    obtain ⟨hW7, hn7, -, -, hp7, -, hsum7⟩ := hW6.sumHead s7_post
    have hS7 : L.amtSum s7 sc = new_budget.val := by dsimp only at hsum7; omega
    refine WP.spec_mono (sporadic.maybe_add_empty_tail.sum hW7 (by have := hW7.min_le; simp at this; rw [hn7, hs6]; omega)) ?_
    rintro s' ⟨hW', hS', hP', hsr, -⟩
    exact BudgetOK.cfg hW' hb (by rw [hS', hS7])
      (fun h0 => by rw [hsr (hP'.symm.trans h0), hn7, hs6])
  · rename_i hlt
    step; step
    have hnf : L.size s6 sc < (L.rmax s6 sc).val := by rw [hs6]; omega
    refine WP.spec_mono (sporadic.add_tail.sum _ hW6 hnf) ?_
    rintro s' ⟨hW', hP', hS', hn'⟩
    simp only [ge_iff_le, UScalar.le_equiv, not_le] at hlt
    have hi1 : i1.val = new_budget.val - hd.amount.val := by
      first | exact i1_post | simpa using i1_post
    dsimp only at hS'
    exact BudgetOK.cfg hW' hb (by omega) (fun h0 => by rw [hn', hs6])

end

end Fl4ProofsA64.P1
