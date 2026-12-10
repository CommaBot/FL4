/-
# W35 S4 (2/5): the ring sum under `refill_budget_check` and the round-robin transfers

`SumRel s0 s sc sb` (BudgetSum): the ring of `sc` is well formed at `s`, sums to the same residue modulo `2 ^ 64` as at `s0`
and has the same period. Proved here:

* the four ring operations (`set_head`, `set_tail`, `pop_head`, `add_tail`), `schedule_used` (three branches);
* the two loops of `refill_budget_check` (`budget_check_loop0`, the overrun loop; `budget_check_loop1`, the
  merge-below-`MIN_BUDGET` loop) and `refill_budget_check` itself: `sporadic.budget_check.sum`;
* the round-robin transfers of `commit_time` (head `−= c`, tail `+= c`) and of `charge_budget` (head `+= tail`,
  tail `:= 0`) as state-level lemmas `RefillsWF.rrCommit` / `RefillsWF.rrCharge`, with `BudgetOK` preserved
  (`rrCharge` needs `head ≠ tail`, which is `BudgetOK`'s second conjunct for `period = 0`).

No hypothesis beyond `RefillsWF`: every transfer is a wrapping add/sub, so only `amtSum % 2 ^ 64` is conserved
(`wadd_mod` / `wsub_mod`). `budget_check_loop0` etc. work for any usage, overrun included.

Premises: none (`[S]`/`[J]`/`[P]`/`[W]`/`[V?]` none). New file only.
Not covered: the surrounding `commit_time` / `charge_budget` programs (consumed words, `end_timeslice`): the lemmas here
are the ring-writing parts.
-/
import Fl4ProofsA64.P1.BudgetSum
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
variable {s : S} {sc : obj.Sc} {sb : Nat}

/-! ## The ring operations -/

theorem sporadic.set_head.sum (r : sporadic.Refill) (hW : RefillsWF st s sc sb) :
    sporadic.set_head st s sc r ⦃ s' => RefillsWF st s' sc sb ∧ L.size s' sc = L.size s sc ∧
      L.rhead s' sc = L.rhead s sc ∧ L.rtail s' sc = L.rtail s sc ∧ L.rperiod s' sc = L.rperiod s sc ∧
      L.rmax s' sc = L.rmax s sc ∧
      L.amtSum s' sc + (L.rf s sc 0).amount.val = L.amtSum s sc + r.amount.val ⦄ :=
  WP.spec_mono (sporadic.set_head.eq s sc r) fun _ e => hW.sumHead e

theorem sporadic.set_tail.sum (r : sporadic.Refill) (hW : RefillsWF st s sc sb) :
    sporadic.set_tail st s sc r ⦃ s' => RefillsWF st s' sc sb ∧ L.size s' sc = L.size s sc ∧
      L.rhead s' sc = L.rhead s sc ∧ L.rtail s' sc = L.rtail s sc ∧ L.rperiod s' sc = L.rperiod s sc ∧
      L.rmax s' sc = L.rmax s sc ∧
      L.amtSum s' sc + (L.rf s sc (L.size s sc - 1)).amount.val = L.amtSum s sc + r.amount.val ⦄ :=
  WP.spec_mono (sporadic.set_tail.eq s sc r) fun _ e => hW.sumTail e

theorem sporadic.pop_head.sum (hW : RefillsWF st s sc sb) (hne : L.rhead s sc ≠ L.rtail s sc) :
    sporadic.pop_head st s sc ⦃ r s' => r = L.rf s sc 0 ∧ RefillsWF st s' sc sb ∧
      L.size s' sc = L.size s sc - 1 ∧ (∀ k, L.rf s' sc k = L.rf s sc (k + 1)) ∧
      L.rperiod s' sc = L.rperiod s sc ∧ L.rmax s' sc = L.rmax s sc ⦄ := by
  unfold sporadic.pop_head
  step with sporadic.head.spec as ⟨r, r_post⟩
  step with obj.Sc.refill_head.spec as ⟨hd, hd_post⟩
  step with sporadic.next_index.spec as ⟨n, n_post⟩
  step with obj.Sc.set_refill_head.spec as ⟨s1, s1_post⟩
  subst hd_post n_post s1_post
  obtain ⟨hn, hrf, hp, hm⟩ := hW.pop hne rfl
  exact ⟨by rw [r_post, LawfulStore.rf, hW.ix_zero], hW.wr_head (nextIdx_lt hW.head_lt), hn, hrf, hp, hm⟩

theorem sporadic.add_tail.sum (r : sporadic.Refill) (hW : RefillsWF st s sc sb)
    (hnf : L.size s sc < (L.rmax s sc).val) :
    sporadic.add_tail st s sc r ⦃ s' => RefillsWF st s' sc sb ∧ L.rperiod s' sc = L.rperiod s sc ∧
      L.amtSum s' sc = L.amtSum s sc + r.amount.val ∧ L.size s' sc = L.size s sc + 1 ⦄ :=
  WP.spec_mono (sporadic.add_tail.eq s sc r) fun s' e => by
    obtain ⟨hs', hrf, hp', hm'⟩ := hW.add hnf rfl e
    have h1 := hW.wr_tail (v := nextIdx (L.rmax s sc) (L.rtail s sc)) (nextIdx_lt hW.tail_lt)
    obtain ⟨h8, -, -⟩ := hW.bounds
    have hi : (nextIdx (L.rmax s sc) (L.rtail s sc)).val < (L.rmax (L.wr s (tailA sc)
        (nextIdx (L.rmax s sc) (L.rtail s sc))) sc).val := by
      rw [rmax_wr_tail h8]; exact nextIdx_lt hW.tail_lt
    have hW' : RefillsWF st s' sc sb := by subst e; exact h1.putS hi
    exact ⟨hW', hp', amtSum_add hs' (fun k hk => hrf k (by have := hW.size_le; omega)), hs'⟩  -- audit:anon-ok conjunction of facts, not a record

/-! ## `schedule_used` -/

/-- `schedule_used` adds the new refill's amount to the sum (modulo `2 ^ 64`), in each of its three branches. -/
theorem sporadic.schedule_used.sum (new : sporadic.Refill) (hW : RefillsWF st s sc sb) :
    sporadic.schedule_used st s sc new ⦃ s' => RefillsWF st s' sc sb ∧
      L.amtSum s' sc ≡ L.amtSum s sc + new.amount.val [MOD 2 ^ 64] ∧ L.rperiod s' sc = L.rperiod s sc ⦄ := by
  have hn1 := hW.size_pos; have hnle := hW.size_le
  have et : L.refill s sc (L.rtail s sc) = L.rf s sc (L.size s sc - 1) := by rw [LawfulStore.rf, hW.ix_last]
  -- rewriting the tail with an amount that is the old tail's plus the new one's (modulo `2 ^ 64`)
  have tailcase : ∀ r : sporadic.Refill,
      r.amount.val ≡ (L.rf s sc (L.size s sc - 1)).amount.val + new.amount.val [MOD 2 ^ 64] →
      RefillsWF st (L.putS s sc (L.rtail s sc) r) sc sb ∧
        L.amtSum (L.putS s sc (L.rtail s sc) r) sc ≡ L.amtSum s sc + new.amount.val [MOD 2 ^ 64] ∧
        L.rperiod (L.putS s sc (L.rtail s sc) r) sc = L.rperiod s sc := by
    intro r hr
    obtain ⟨hW', -, -, -, hp, -, hsum⟩ := hW.sumTail (r := r) rfl
    refine ⟨hW', ?_, hp⟩
    have h1 : L.amtSum (L.putS s sc (L.rtail s sc) r) sc + (L.rf s sc (L.size s sc - 1)).amount.val ≡
        (L.amtSum s sc + new.amount.val) + (L.rf s sc (L.size s sc - 1)).amount.val [MOD 2 ^ 64] := by
      rw [hsum]
      calc L.amtSum s sc + r.amount.val
          ≡ L.amtSum s sc + ((L.rf s sc (L.size s sc - 1)).amount.val + new.amount.val) [MOD 2 ^ 64] :=
            Nat.ModEq.add_left _ hr
        _ = (L.amtSum s sc + new.amount.val) + (L.rf s sc (L.size s sc - 1)).amount.val := by omega
    exact Nat.ModEq.add_right_cancel' _ h1
  unfold sporadic.schedule_used
  step with sporadic.tail.spec as ⟨t, t_post⟩
  step as ⟨i, i_post⟩
  have ht : t = L.rf s sc (L.size s sc - 1) := by rw [t_post, et]
  split
  · -- merge into the tail
    step as ⟨i1, i1_post⟩
    refine WP.spec_mono (sporadic.set_tail.eq s sc _) ?_
    intro s' e; subst e
    exact tailcase _ (by
      show i1.val ≡ (L.rf s sc (L.size s sc - 1)).amount.val + new.amount.val [MOD 2 ^ 64]
      rw [i1_post, ht]; exact wadd_mod _ _)
  · step with sporadic.full.spec as ⟨b, b_post⟩
    split
    · -- full: move the tail later
      step as ⟨i1, i1_post⟩
      step as ⟨i2, i2_post⟩
      refine WP.spec_mono (sporadic.set_tail.eq s sc _) ?_
      intro s' e; subst e
      exact tailcase _ (by
        show i2.val ≡ (L.rf s sc (L.size s sc - 1)).amount.val + new.amount.val [MOD 2 ^ 64]
        rw [i2_post, ht]; exact wadd_mod _ _)
    · -- not full: add a tail
      rename_i hb
      have hb' : ¬ L.size s sc = (L.rmax s sc).val := by
        intro e; apply hb; rw [b_post]
        simp only [decide_eq_true_eq]
        exact UScalar.eq_of_val_eq (by rw [hW.ringSize_val]; exact e)
      have hnf : L.size s sc < (L.rmax s sc).val := lt_of_le_of_ne hnle hb'
      refine WP.spec_mono (sporadic.add_tail.sum _ hW hnf) ?_
      rintro s' ⟨hW', hp', hs', -⟩
      exact ⟨hW', by rw [hs'], hp'⟩

/-! ## The loops of `refill_budget_check` -/

theorem sporadic.budget_check_loop0.sum (mrt period usage fuel : U64) (hW : RefillsWF st s sc sb) :
    sporadic.budget_check_loop0 st s sc mrt period usage fuel ⦃ s' _ => RefillsWF st s' sc sb ∧
      L.amtSum s' sc ≡ L.amtSum s sc [MOD 2 ^ 64] ∧ L.rperiod s' sc = L.rperiod s sc ⦄ := by
  unfold sporadic.budget_check_loop0
  apply loop.spec_decr_nat (measure := fun x => x.2.2.val)
    (inv := fun x => RefillsWF st x.1 sc sb ∧ L.amtSum x.1 sc ≡ L.amtSum s sc [MOD 2 ^ 64] ∧
      L.rperiod x.1 sc = L.rperiod s sc)
  · rintro ⟨x0, x1, x2⟩ ⟨hx, hS, hP⟩
    simp only at hx hS hP
    unfold sporadic.budget_check_loop0.body
    have e0 : L.refill x0 sc (L.rhead x0 sc) = L.rf x0 sc 0 := by rw [LawfulStore.rf, hx.ix_zero]
    step with sporadic.head.spec as ⟨hd, hd_post⟩
    step*
    refine WP.spec_bind (Pₘ := fun s1 => RefillsWF st s1 sc sb ∧
      L.amtSum s1 sc ≡ L.amtSum x0 sc [MOD 2 ^ 64] ∧ L.rperiod s1 sc = L.rperiod x0 sc) ?_ ?_
    · split
      · -- a single refill: move it a period later
        step as ⟨i1, i1_post⟩
        refine WP.spec_mono (sporadic.set_head.sum _ hx) ?_
        rintro s' ⟨hW', -, -, -, hp', -, hsum⟩
        have hr : hd.amount.val = (L.rf x0 sc 0).amount.val := by rw [hd_post, e0]
        refine ⟨hW', ?_, hp'⟩
        exact modeq_cancel (x := (L.rf x0 sc 0).amount.val) (y := (L.rf x0 sc 0).amount.val)
          (by dsimp only at hsum; omega) (Nat.ModEq.refl _)
      · -- pop the head and schedule it a period later
        have hne : L.rhead x0 sc ≠ L.rtail x0 sc := by intro e; simp_all
        refine WP.spec_bind (sporadic.pop_head.sum hx hne) ?_
        rintro ⟨old, s2⟩ ⟨hold, hW2, hn2, hrf2, hp2, hm2⟩
        have hold' : old = L.rf x0 sc 0 := hold
        have hW2' : RefillsWF st s2 sc sb := hW2
        step as ⟨i1, i1_post⟩
        refine WP.spec_mono (sporadic.schedule_used.sum _ hW2') ?_
        rintro s3 ⟨hW3, hS3, hP3⟩
        have hpop := amtSum_pop (L := L) (s := x0) (s' := s2) hx.size_pos hn2 hrf2
        refine ⟨hW3, ?_, hP3.trans hp2⟩
        calc L.amtSum s3 sc ≡ L.amtSum s2 sc + (L.rf x0 sc 0).amount.val [MOD 2 ^ 64] := by
              rw [← hold']; exact hS3
          _ = L.amtSum x0 sc := hpop
    · rintro s1 ⟨h1, hS1, hP1⟩
      step*
      exact ⟨h1, hS1.trans hS, hP1.trans hP, by omega⟩
  · exact ⟨hW, Nat.ModEq.refl _, rfl⟩

theorem sporadic.budget_check_loop1.sum (mb fuel2 : U64) (hW : RefillsWF st s sc sb) :
    sporadic.budget_check_loop1 st s sc mb fuel2 ⦃ s' => SumRel st s s' sc sb ⦄ := by
  unfold sporadic.budget_check_loop1
  apply loop.spec_decr_nat (measure := fun x => x.2.val)
    (inv := fun x => RefillsWF st x.1 sc sb ∧ L.amtSum x.1 sc ≡ L.amtSum s sc [MOD 2 ^ 64] ∧
      L.rperiod x.1 sc = L.rperiod s sc)
  · rintro ⟨x0, x1⟩ ⟨hW, hS, hP⟩
    dsimp only at hW hS hP
    unfold sporadic.budget_check_loop1.body
    step
    split
    · step
      split
      · simp only [WP.spec_ok]; exact ⟨hW, hS, hP⟩
      · split
        · have hne : L.rhead x0 sc ≠ L.rtail x0 sc := by intro e; simp_all
          step
          step with sporadic.pop_head.eq
          step; step; step; step with sporadic.set_head.eq
          obtain ⟨hW2, hn2, hp2, hh1, hrf⟩ := hW.pop_set hne s1_post s2_post
          have h2 := hW.size_two hne
          have hle := hW.size_le
          have e0 : old = L.rf x0 sc 0 := by rw [old_post, LawfulStore.rf, hW.ix_zero]
          have e1 : h = L.rf x0 sc 1 := by rw [h_post, hh1]
          have hR : ∀ k, k < L.size x0 sc - 1 → L.rf s2 sc k =
              if k = 0 then ({ time := i1, amount := i2 } : sporadic.Refill) else L.rf x0 sc (k + 1) :=
            fun k hk => hrf k (by omega)
          have hsum := amtSum_pop_set (L := L) (s := x0) (s' := s2) (r := { time := i1, amount := i2 }) h2 hn2 hR
          have hmod : i2.val ≡ (L.rf x0 sc 0).amount.val + (L.rf x0 sc 1).amount.val [MOD 2 ^ 64] := by
            rw [i2_post, e1, e0, Nat.add_comm]; exact wadd_mod _ _
          refine ⟨hW2, ?_, by rw [hp2, hP], by omega⟩
          have hs2 : L.amtSum s2 sc ≡ L.amtSum x0 sc [MOD 2 ^ 64] :=
            modeq_cancel (x := (L.rf x0 sc 0).amount.val + (L.rf x0 sc 1).amount.val) (y := i2.val)
              (by dsimp only at hsum; omega) hmod
          exact hs2.trans hS
        · simp only [WP.spec_ok]; exact ⟨hW, hS, hP⟩
    · simp only [WP.spec_ok]; exact ⟨hW, hS, hP⟩
  · exact ⟨hW, Nat.ModEq.refl _, rfl⟩

/-! ## `refill_budget_check` -/

/-- **`refill_budget_check` keeps the ring's sum modulo `2 ^ 64`** (and the period), for any usage (overrun included). -/
theorem sporadic.budget_check.sum {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (a : A)
    (usage : U64) (hW : RefillsWF st s sc sb) (hcur : L.mem s (L.nodeA s layout.node.CUR_SC) = sc) :
    sporadic.budget_check st ar s a usage ⦃ s' => SumRel st s s' sc sb ⦄ := by
  unfold sporadic.budget_check
  step with LawfulStore.cur_cpu_spec as ⟨i, i_post⟩
  step with obj.node_get.spec as ⟨i1, i1_post⟩
  have e : i1 = sc := by subst i_post i1_post; exact hcur
  subst e
  step with sporadic.max_release_time.ok hA as ⟨mrt, _⟩
  step with obj.Sc.period.spec as ⟨period, _⟩
  refine WP.spec_bind (sporadic.budget_check_loop0.sum mrt period usage layout.WALK_FUEL hW) ?_
  rintro ⟨s1, us⟩ ⟨h1, hS1, hP1⟩
  have e1 : L.refill s1 i1 (L.rhead s1 i1) = L.rf s1 i1 0 := by rw [LawfulStore.rf, h1.ix_zero]
  step with sporadic.head.spec as ⟨hd, hd_post⟩
  refine WP.spec_bind (Pₘ := fun s2 => RefillsWF st s2 i1 sb ∧
    L.amtSum s2 i1 ≡ L.amtSum s i1 [MOD 2 ^ 64] ∧ L.rperiod s2 i1 = L.rperiod s i1) ?_ ?_
  · split
    · split
      · split
        · step as ⟨i2, i2_post⟩
          step as ⟨i3, i3_post⟩
          step as ⟨i4, i4_post⟩
          refine WP.spec_bind (sporadic.set_head.sum _ h1) ?_
          rintro s3 ⟨h3, -, -, -, hp3, -, hsum3⟩
          have hsum3' : L.amtSum s3 i1 + (L.rf s1 i1 0).amount.val = L.amtSum s1 i1 + i4.val := hsum3
          refine WP.spec_mono (sporadic.schedule_used.sum _ h3) ?_
          rintro s4 ⟨h4, hS4, hP4⟩
          have hS4' : L.amtSum s4 i1 ≡ L.amtSum s3 i1 + us.val [MOD 2 ^ 64] := hS4
          have hw : i4.val + us.val ≡ (L.rf s1 i1 0).amount.val [MOD 2 ^ 64] := by
            rw [i4_post, hd_post, e1]; exact wsub_mod _ _
          have hc : L.amtSum s4 i1 + (L.rf s1 i1 0).amount.val ≡ L.amtSum s1 i1 + (L.rf s1 i1 0).amount.val
              [MOD 2 ^ 64] :=
            calc L.amtSum s4 i1 + (L.rf s1 i1 0).amount.val
                ≡ (L.amtSum s3 i1 + us.val) + (L.rf s1 i1 0).amount.val [MOD 2 ^ 64] :=
                  Nat.ModEq.add_right _ hS4'
              _ = (L.amtSum s1 i1 + i4.val) + us.val := by omega
              _ = L.amtSum s1 i1 + (i4.val + us.val) := by omega
              _ ≡ L.amtSum s1 i1 + (L.rf s1 i1 0).amount.val [MOD 2 ^ 64] := Nat.ModEq.add_left _ hw
          exact ⟨h4, (Nat.ModEq.add_right_cancel' _ hc).trans hS1, hP4.trans (hp3.trans hP1)⟩
        · simp only [WP.spec_ok]; exact ⟨h1, hS1, hP1⟩
      · simp only [WP.spec_ok]; exact ⟨h1, hS1, hP1⟩
    · simp only [WP.spec_ok]; exact ⟨h1, hS1, hP1⟩
  · rintro s2 ⟨h2, hS2, hP2⟩
    step with sporadic.min_budget.ok hA as ⟨mb, _⟩
    step with obj.Sc.refill_max.spec as ⟨i2, _⟩
    step as ⟨fuel2, _⟩
    exact WP.spec_mono (sporadic.budget_check_loop1.sum mb fuel2 h2) fun s3 ⟨h3, hS3, hP3⟩ =>
      ⟨h3, hS3.trans hS2, hP3.trans hP2⟩

/-! ## The round-robin transfers -/

/-- `commit_time`'s round-robin branch: the head loses `c`, the tail gains it. -/
theorem BudgetOK.rrCommit {s s1 s2 : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb)
    (hB : BudgetOK st s sc) (c : U64)
    (hs1 : s1 = L.putS s sc (L.rhead s sc) { L.refill s sc (L.rhead s sc) with
      amount := core.num.U64.wrapping_sub (L.refill s sc (L.rhead s sc)).amount c })
    (hs2 : s2 = L.putS s1 sc (L.rtail s sc) { L.refill s1 sc (L.rtail s1 sc) with
      amount := core.num.U64.wrapping_add (L.refill s1 sc (L.rtail s1 sc)).amount c }) :
    BudgetOK st s2 sc := by
  have e0 : L.refill s sc (L.rhead s sc) = L.rf s sc 0 := by rw [LawfulStore.rf, hW.ix_zero]
  obtain ⟨-, hS, hP, hh, ht⟩ := hW.sumTwo hs1 hs2 (p := c.val) (q := 0)
    (by dsimp only; rw [e0, Nat.add_zero]; exact wsub_mod _ _)
    (by dsimp only; rw [Nat.add_zero]; exact wadd_mod _ _)
  exact hB.of_modeq hS hP fun _ => ⟨hh.symm, ht.symm⟩

/-- `charge_budget`'s round-robin branch: the head takes the tail's amount, the tail is emptied. Needs the head and the tail
to be different ring entries (`BudgetOK`'s second conjunct). -/
theorem BudgetOK.rrCharge {s s1 s2 : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb)
    (hB : BudgetOK st s sc) (hrr : L.rperiod s sc = 0#u64)
    (hs1 : s1 = L.putS s sc (L.rhead s sc) { L.refill s sc (L.rhead s sc) with
      amount := core.num.U64.wrapping_add (L.refill s sc (L.rhead s sc)).amount (L.refill s sc (L.rtail s sc)).amount })
    (hs2 : s2 = L.putS s1 sc (L.rtail s sc) { L.refill s sc (L.rtail s sc) with amount := 0#u64 }) :
    BudgetOK st s2 sc := by
  have hne : L.rhead s sc ≠ L.rtail s sc := hB.2 hrr
  have hv : ¬ (L.rtail s sc).val = (L.rhead s sc).val := fun e => hne (UScalar.eq_of_val_eq e).symm
  have e0 : L.refill s sc (L.rhead s sc) = L.rf s sc 0 := by rw [LawfulStore.rf, hW.ix_zero]
  have ht1 : L.rtail s1 sc = L.rtail s sc := (hW.sumHead hs1).2.2.2.1
  have hy : L.refill s1 sc (L.rtail s1 sc) = L.refill s sc (L.rtail s sc) := by
    rw [ht1, hs1, hW.refill_putS hW.tail_lt hW.head_lt, if_neg hv]
  obtain ⟨-, hS, hP, hh, ht⟩ := hW.sumTwo hs1 hs2 (p := 0) (q := (L.refill s sc (L.rtail s sc)).amount.val)
    (by dsimp only; rw [e0, Nat.add_zero]; exact wadd_mod _ _)
    (by dsimp only; rw [hy]; simp [Nat.ModEq])
  exact hB.of_modeq hS hP fun _ => ⟨hh.symm, ht.symm⟩

end

end Fl4ProofsA64.P1
