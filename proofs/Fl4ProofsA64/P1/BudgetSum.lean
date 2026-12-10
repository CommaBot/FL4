/-
# W35 S4 (1/5): `BudgetOK` and the algebra of the ring sum modulo `2 ^ 64`

`BudgetOK s sc` is a modular-sum fact about the refill ring (the amounts summed modulo 2^64 are at least `MIN_BUDGET`;
a round-robin SC has distinct head and tail entries). It is not a field of the chain invariant and does not bound the
head refill. It says:

* `MIN_BUDGET ≤ amtSum s sc % 2 ^ 64` (the ring's amounts, summed with the wrapping the kernel uses);
* a round-robin SC (`period = 0`) keeps head and tail apart (`charge_budget`'s round-robin branch adds the tail's
  amount to the head and sets the tail's amount to `0`, which needs two ring entries).

It is meant for an SC with `rmax ≠ 0`; this module defines it for any SC and proves how the ring writes move `amtSum`.
Every kernel transfer is a wrapping add or sub, so the *natural-number* sum `amtSum` is not preserved, only its residue
modulo `2 ^ 64` is (`Nat.ModEq`).

Contents: `BudgetOK`; the sums over `Finset.range` of a replaced / popped / appended list; the same on the ring
(`amtSum_replace`, `amtSum_pop`, `amtSum_pop_set`, `amtSum_add`); the two single writes `sumHead` / `sumTail`; the wrapping
lemmas `wadd_mod` / `wsub_mod`.

Premises: none. No `[S]`/`[J]`/`[P]`/`[W]`/`[V?]`. New file only.
Not covered: the writers (BudgetCharge, BudgetUnblock, BudgetCfg) and the witnesses (BudgetWit).
-/
import Fl4ProofsA64.P1.Refill
import Fl4SpecA64.Structures
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

/-! ## Sums over `Finset.range` -/

theorem sum_replace (f : ℕ → ℕ) {n j : ℕ} (hj : j < n) (v : ℕ) :
    ∑ k ∈ Finset.range n, (if k = j then v else f k) + f j = ∑ k ∈ Finset.range n, f k + v := by
  have h : ∀ k ∈ Finset.range n, (if k = j then v else f k) + (if k = j then f j else 0) =
      f k + (if k = j then v else 0) := by
    intro k _
    by_cases e : k = j
    · subst e; simp [Nat.add_comm]
    · simp [e]
  have h2 := Finset.sum_congr rfl h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  simpa [Finset.sum_ite_eq', hj] using h2

theorem sum_shift_pop (f g : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (hg : ∀ k, k < n - 1 → g k = f (k + 1)) :
    ∑ k ∈ Finset.range (n - 1), g k + f 0 = ∑ k ∈ Finset.range n, f k := by
  rw [sum_range_one f hn]
  have : ∑ k ∈ Finset.range (n - 1), g k = ∑ k ∈ Finset.range (n - 1), f (k + 1) :=
    Finset.sum_congr rfl (fun k hk => hg k (Finset.mem_range.1 hk))
  omega

theorem sum_pop_set (f g : ℕ → ℕ) {n r : ℕ} (hn : 2 ≤ n)
    (hg : ∀ k, k < n - 1 → g k = if k = 0 then r else f (k + 1)) :
    ∑ k ∈ Finset.range (n - 1), g k + f 0 + f 1 = ∑ k ∈ Finset.range n, f k + r := by
  rw [sum_range_two f hn, sum_range_one g (by omega)]
  have h1 : ∑ k ∈ Finset.range (n - 1 - 1), g (k + 1) = ∑ k ∈ Finset.range (n - 2), f (k + 2) := by
    rw [show n - 1 - 1 = n - 2 by omega]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have := Finset.mem_range.1 hk
    rw [hg (k + 1) (by omega)]; simp
  have h0 : g 0 = r := by rw [hg 0 (by omega)]; simp
  omega

theorem sum_append (f g : ℕ → ℕ) {n r : ℕ} (hg : ∀ k, k < n + 1 → g k = if k = n then r else f k) :
    ∑ k ∈ Finset.range (n + 1), g k = ∑ k ∈ Finset.range n, f k + r := by
  rw [Finset.sum_range_succ, hg n (by omega)]
  have : ∑ k ∈ Finset.range n, g k = ∑ k ∈ Finset.range n, f k :=
    Finset.sum_congr rfl (fun k hk => by
      have := Finset.mem_range.1 hk
      rw [hg k (by omega)]; simp [show k ≠ n by omega])
  rw [this]; simp

/-! ## Wrapping arithmetic -/

theorem wadd_mod (x y : U64) :
    (core.num.U64.wrapping_add x y).val ≡ x.val + y.val [MOD 2 ^ 64] := by
  unfold Nat.ModEq
  simp only [core.num.U64.wrapping_add_val_eq, UScalar.size_UScalarTyU64, U64.size_def, U64.numBits,
    UScalarTy.U64_numBits_eq]
  exact Nat.mod_mod _ _

theorem wsub_mod (x y : U64) :
    (core.num.U64.wrapping_sub x y).val + y.val ≡ x.val [MOD 2 ^ 64] := by
  have hx : x.val < 2 ^ 64 := by scalar_tac
  have hy : y.val < 2 ^ 64 := by scalar_tac
  simp only [core.num.U64.wrapping_sub_val_eq, UScalar.size_UScalarTyU64, U64.size_def, U64.numBits,
    UScalarTy.U64_numBits_eq]
  rw [mod_lt2 (by omega)]
  split <;> (unfold Nat.ModEq; omega)

theorem modeq_cancel {a b x y : ℕ} (h : a + x = b + y) (hxy : y ≡ x [MOD 2 ^ 64]) :
    a ≡ b [MOD 2 ^ 64] := by
  have : a + x ≡ b + x [MOD 2 ^ 64] := by rw [h]; exact Nat.ModEq.add_left b hxy
  exact Nat.ModEq.add_right_cancel' x this

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-! ## `BudgetOK` -/

/-- **`BudgetOK`**: the ring of `sc` sums, modulo `2 ^ 64`, to at least `MIN_BUDGET`, and a round-robin SC's head and
tail are different ring entries. (The platform constant is `Fl4SpecA64.MIN_BUDGET`, a 64-bit word.) -/
def BudgetOK (st : machine.Store S) [L : LawfulStore st] (s : S) (sc : obj.Sc) : Prop :=
  Fl4SpecA64.MIN_BUDGET.toNat ≤ L.amtSum s sc % 2 ^ 64 ∧ (L.rperiod s sc = 0#u64 → L.rhead s sc ≠ L.rtail s sc)

/-- `BudgetOK` follows from the sum modulo `2 ^ 64`, the period, and (for a round-robin SC) the head and tail indices. -/
theorem BudgetOK.of_modeq {s s' : S} {sc : obj.Sc} (h : BudgetOK st s sc)
    (hm : L.amtSum s' sc ≡ L.amtSum s sc [MOD 2 ^ 64]) (hp : L.rperiod s' sc = L.rperiod s sc)
    (hht : L.rperiod s sc = 0#u64 → L.rhead s sc = L.rhead s' sc ∧ L.rtail s sc = L.rtail s' sc) :
    BudgetOK st s' sc := by
  refine ⟨?_, fun h0 => ?_⟩
  · have := h.1; unfold Nat.ModEq at hm; omega
  · have h0' : L.rperiod s sc = 0#u64 := hp.symm.trans h0
    obtain ⟨e1, e2⟩ := hht h0'
    rw [← e1, ← e2]; exact h.2 h0'

/-! ## The ring sum under the ring writes -/

/-- Replacing the `j`-th refill. -/
theorem amtSum_replace {s s' : S} {sc : obj.Sc} {j : ℕ} {r : sporadic.Refill}
    (hn : L.size s' sc = L.size s sc) (hj : j < L.size s sc)
    (hR : ∀ k, k < L.size s sc → L.rf s' sc k = if k = j then r else L.rf s sc k) :
    L.amtSum s' sc + (L.rf s sc j).amount.val = L.amtSum s sc + r.amount.val := by
  unfold LawfulStore.amtSum; rw [hn]
  have h := sum_replace (fun k => (L.rf s sc k).amount.val) hj r.amount.val
  have e : ∑ k ∈ Finset.range (L.size s sc), (L.rf s' sc k).amount.val =
      ∑ k ∈ Finset.range (L.size s sc), (if k = j then r.amount.val else (L.rf s sc k).amount.val) :=
    Finset.sum_congr rfl (fun k hk => by rw [hR k (Finset.mem_range.1 hk)]; split <;> rfl)
  rw [e]; exact h

/-- Popping the head. -/
theorem amtSum_pop {s s' : S} {sc : obj.Sc} (hn1 : 1 ≤ L.size s sc)
    (hn : L.size s' sc = L.size s sc - 1) (hR : ∀ k, L.rf s' sc k = L.rf s sc (k + 1)) :
    L.amtSum s' sc + (L.rf s sc 0).amount.val = L.amtSum s sc := by
  unfold LawfulStore.amtSum; rw [hn]
  exact sum_shift_pop (fun k => (L.rf s sc k).amount.val) (fun k => (L.rf s' sc k).amount.val) hn1
    (fun k _ => by simp only [hR k])

/-- Popping the head and replacing the new head by `r` (the merge loops). -/
theorem amtSum_pop_set {s s' : S} {sc : obj.Sc} {r : sporadic.Refill} (h2 : 2 ≤ L.size s sc)
    (hn : L.size s' sc = L.size s sc - 1)
    (hR : ∀ k, k < L.size s sc - 1 → L.rf s' sc k = if k = 0 then r else L.rf s sc (k + 1)) :
    L.amtSum s' sc + (L.rf s sc 0).amount.val + (L.rf s sc 1).amount.val = L.amtSum s sc + r.amount.val := by
  unfold LawfulStore.amtSum; rw [hn]
  refine sum_pop_set (fun k => (L.rf s sc k).amount.val) (fun k => (L.rf s' sc k).amount.val) h2 (fun k hk => ?_)
  rw [hR k hk]; split <;> rfl

/-- Appending a refill. -/
theorem amtSum_add {s s' : S} {sc : obj.Sc} {r : sporadic.Refill}
    (hn : L.size s' sc = L.size s sc + 1)
    (hR : ∀ k, k < L.size s sc + 1 → L.rf s' sc k = if k = L.size s sc then r else L.rf s sc k) :
    L.amtSum s' sc = L.amtSum s sc + r.amount.val := by
  unfold LawfulStore.amtSum; rw [hn]
  refine sum_append (fun k => (L.rf s sc k).amount.val) (fun k => (L.rf s' sc k).amount.val) (fun k hk => ?_)
  rw [hR k hk]; split <;> rfl

/-- The header words are not touched by a refill write inside the ring. -/
theorem RefillsWF.putS_hdr {s : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) {i : U64}
    {r : sporadic.Refill} (hi : i.val < (L.rmax s sc).val) :
    L.rmax (L.putS s sc i r) sc = L.rmax s sc ∧ L.rhead (L.putS s sc i r) sc = L.rhead s sc ∧
      L.rtail (L.putS s sc i r) sc = L.rtail s sc ∧ L.rperiod (L.putS s sc i r) sc = L.rperiod s sc := by
  obtain ⟨h8, hm, hfit⟩ := hW.bounds
  have hi' : sc.val + 96 + 16 * i.val + 16 ≤ 2 ^ 64 := by omega
  exact ⟨rmax_putS h8 hi', rhead_putS h8 hi', rtail_putS h8 hi', rperiod_putS h8 hi'⟩

/-- **Writing the head.** The ring keeps its shape and the sum moves by the new amount minus the old head's. -/
theorem RefillsWF.sumHead {s s' : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) {r : sporadic.Refill}
    (hs' : s' = L.putS s sc (L.rhead s sc) r) :
    RefillsWF st s' sc sb ∧ L.size s' sc = L.size s sc ∧ L.rhead s' sc = L.rhead s sc ∧
      L.rtail s' sc = L.rtail s sc ∧ L.rperiod s' sc = L.rperiod s sc ∧ L.rmax s' sc = L.rmax s sc ∧
      L.amtSum s' sc + (L.rf s sc 0).amount.val = L.amtSum s sc + r.amount.val := by
  have hn := hW.size_putS (r := r) hW.head_lt
  obtain ⟨hm, hh, ht, hp⟩ := hW.putS_hdr (r := r) hW.head_lt
  subst hs'
  have hle := hW.size_le; have hpos := hW.size_pos
  refine ⟨hW.putS hW.head_lt, hn, hh, ht, hp, hm, amtSum_replace (j := 0) hn (by omega) (fun k hk => ?_)⟩  -- audit:anon-ok conjunction of facts, not a record
  exact hW.rf_set_head (by omega)

/-- **Writing the tail.** -/
theorem RefillsWF.sumTail {s s' : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) {r : sporadic.Refill}
    (hs' : s' = L.putS s sc (L.rtail s sc) r) :
    RefillsWF st s' sc sb ∧ L.size s' sc = L.size s sc ∧ L.rhead s' sc = L.rhead s sc ∧
      L.rtail s' sc = L.rtail s sc ∧ L.rperiod s' sc = L.rperiod s sc ∧ L.rmax s' sc = L.rmax s sc ∧
      L.amtSum s' sc + (L.rf s sc (L.size s sc - 1)).amount.val = L.amtSum s sc + r.amount.val := by
  have hn := hW.size_putS (r := r) hW.tail_lt
  obtain ⟨hm, hh, ht, hp⟩ := hW.putS_hdr (r := r) hW.tail_lt
  subst hs'
  have hle := hW.size_le; have hpos := hW.size_pos
  refine ⟨hW.putS hW.tail_lt, hn, hh, ht, hp, hm, amtSum_replace hn (by omega) (fun k hk => ?_)⟩  -- audit:anon-ok conjunction of facts, not a record
  exact hW.rf_set_tail (by omega)


/-- **Two writes: the head, then the tail.** `p` and `q` are what each write moves to the other (a commit moves the
usage `c` from the head to the tail: `p = c`, `q = 0`; the round-robin charge moves the tail's amount to the head:
`p = 0`, `q = tail`). The ring keeps its shape and its sum modulo `2 ^ 64`. -/
theorem RefillsWF.sumTwo {s s1 s2 : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb)
    {r1 r2 : sporadic.Refill} (hs1 : s1 = L.putS s sc (L.rhead s sc) r1)
    (hs2 : s2 = L.putS s1 sc (L.rtail s sc) r2) {p q : ℕ}
    (h1 : r1.amount.val + p ≡ (L.rf s sc 0).amount.val + q [MOD 2 ^ 64])
    (h2 : r2.amount.val + q ≡ (L.refill s1 sc (L.rtail s1 sc)).amount.val + p [MOD 2 ^ 64]) :
    RefillsWF st s2 sc sb ∧ L.amtSum s2 sc ≡ L.amtSum s sc [MOD 2 ^ 64] ∧ L.rperiod s2 sc = L.rperiod s sc ∧
      L.rhead s2 sc = L.rhead s sc ∧ L.rtail s2 sc = L.rtail s sc := by
  obtain ⟨hW1, hn1, hh1, ht1, hp1, -, hsum1⟩ := hW.sumHead hs1
  rw [← ht1] at hs2
  obtain ⟨hW2, hn2, hh2, ht2, hp2, -, hsum2⟩ := hW1.sumTail hs2
  refine ⟨hW2, ?_, hp2.trans hp1, hh2.trans hh1, ht2.trans ht1⟩  -- audit:anon-ok conjunction of facts, not a record
  have e : L.refill s1 sc (L.rtail s1 sc) = L.rf s1 sc (L.size s1 sc - 1) := by rw [LawfulStore.rf, hW1.ix_last]
  rw [e] at h2
  have hm : r1.amount.val + r2.amount.val ≡
      (L.rf s sc 0).amount.val + (L.rf s1 sc (L.size s1 sc - 1)).amount.val [MOD 2 ^ 64] := by
    have h3 := Nat.ModEq.add h1 h2
    have e1 : r1.amount.val + p + (r2.amount.val + q) = (r1.amount.val + r2.amount.val) + (p + q) := by omega
    have e2 : (L.rf s sc 0).amount.val + q + ((L.rf s1 sc (L.size s1 sc - 1)).amount.val + p) =
        ((L.rf s sc 0).amount.val + (L.rf s1 sc (L.size s1 sc - 1)).amount.val) + (p + q) := by omega
    rw [e1, e2] at h3
    exact Nat.ModEq.add_right_cancel' _ h3
  exact modeq_cancel (x := (L.rf s sc 0).amount.val + (L.rf s1 sc (L.size s1 sc - 1)).amount.val)
    (y := r1.amount.val + r2.amount.val) (by omega) hm

/-- Sum, period and the shape of the ring, as a relation between two states. -/
def SumRel (st : machine.Store S) [L : LawfulStore st] (s0 s : S) (sc : obj.Sc) (sb : Nat) : Prop :=
  RefillsWF st s sc sb ∧ L.amtSum s sc ≡ L.amtSum s0 sc [MOD 2 ^ 64] ∧ L.rperiod s sc = L.rperiod s0 sc

end

end Fl4ProofsA64.P1
