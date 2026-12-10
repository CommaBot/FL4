/-
# W35 S4 (5/6): `BudgetOK` at the boot witness `w1`

Boot gives every SC a two-slot round-robin ring: the idle SCs `(now, mt), (now, 0)` (`BootWit.scW`) and the root SC
`(now, sl), (now, 0)` (`rscW`), `period = 0`, head 0, tail 1 (`refill_new` at period 0 + `maybe_add_empty_tail`).

* **`BudgetOK.two`**: a well-formed ring with `rmax = 2`, head 0, tail 1, period 0, first amount `x` and second amount 0
  satisfies `BudgetOK` as soon as `MIN_BUDGET ≤ x`.
* **`w1_budgetOK`**: at `w1`, with `MIN_BUDGET ≤ mt` (the idle SCs' time slice) and `MIN_BUDGET ≤ sl` (the root SC's),
  every SC of `H1` (the idle SCs and the root SC) has `BudgetOK`.

The witness parameters are the ones the other `S2` theorems already take (`MIN_BUDGET ≤ sl.bv`); `MIN_BUDGET ≤ mt` is
the idle SC's analogue. Both are facts about the platform's boot time slices (`boot.rs`: root SC `us_to_ticks(5000)`, idle SC
`max_period`), carried as the witness's hypotheses `hsl` / `hmt` ([V?]: the `S2` theorems that instantiate them state
`hsl`; `hmt` is new here and is used by no earlier theorem).

Premises: `hsl`, `hmt` (witness parameters). No `[S]`/`[J]`/`[P]`/`[W]`. New file only.
-/
import Fl4ProofsA64.P1.BudgetCfg
import Fl4ProofsA64.P1.BootW1Bxi
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

theorem raA_zero {p : obj.Sc} (h : p.val + 128 ≤ 2 ^ 64) : raA p 0#u64 = core.num.U64.wrapping_add p 104#u64 := by
  apply UScalar.eq_of_val_eq
  have hp : p.val < 2 ^ 64 := by scalar_tac
  simp [raA, rtA, layout.sc.REFILLS, layout.sc.REFILL_SIZE, core.num.U64.wrapping_add_val_eq,
    core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits] <;> omega

theorem raA_one {p : obj.Sc} (h : p.val + 128 ≤ 2 ^ 64) : raA p 1#u64 = core.num.U64.wrapping_add p 120#u64 := by
  apply UScalar.eq_of_val_eq
  have hp : p.val < 2 ^ 64 := by scalar_tac
  simp [raA, rtA, layout.sc.REFILLS, layout.sc.REFILL_SIZE, core.num.U64.wrapping_add_val_eq,
    core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits] <;> omega

/-- **A two-slot round-robin ring** (boot's) whose first amount is at least `MIN_BUDGET` and whose second is `0`. -/
theorem BudgetOK.two {s : S} {p : obj.Sc} {sb : Nat} (hW : RefillsWF st s p sb)
    (hm : L.rmax s p = 2#u64) (hh : L.rhead s p = 0#u64) (ht : L.rtail s p = 1#u64)
    (hp : L.rperiod s p = 0#u64) {x : U64} (h0 : L.mem s (raA p 0#u64) = x)
    (h1 : L.mem s (raA p 1#u64) = 0#u64) (hb : Fl4SpecA64.MIN_BUDGET.toNat ≤ x.val) : BudgetOK st s p := by
  have hn : L.size s p = 2 := by simp [LawfulStore.size, hm, hh, ht, ringN]
  have e0 : L.ix s p 0 = 0#u64 := by rw [hW.ix_zero, hh]
  have e1 : L.ix s p 1 = 1#u64 := by
    apply UScalar.eq_of_val_eq
    rw [hW.ix_val, hh, hm]
    first | rfl | simp | decide
  have hsum : L.amtSum s p = x.val := by
    unfold LawfulStore.amtSum
    rw [hn, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [LawfulStore.rf, e0, e1, LawfulStore.refill, h0, h1]
    simp
  refine ⟨?_, fun _ => ?_⟩
  · have : x.val < 2 ^ 64 := by scalar_tac
    rw [hsum, Nat.mod_eq_of_lt this]; exact hb
  · rw [hh, ht]; decide

end

namespace W7
namespace R
namespace ST
namespace BootWit

noncomputable section

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "H1" => w1H kb ib nc

section scw2
variable (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs)
include P hp

theorem w1_period : bL.rperiod S1 p = 0#u64 :=
  sz1 P hp (K := layout.sc.PERIOD) (k := 0) (by simp [layout.sc.PERIOD]) (by omega) (by unfold SZ; decide)
    (by simp [rscW])

/-- The first refill's amount: `mt` at an idle SC, `sl` at the root SC (`MIN_BUDGET ≤` either, given `hsl`, `hmt`). -/
theorem w1_amt0 (hsl : Fl4SpecA64.MIN_BUDGET.toNat ≤ sl.val) (hmt : Fl4SpecA64.MIN_BUDGET.toNat ≤ mt.val) :
    ∃ x : U64, bL.mem S1 (wa p 104#u64) = x ∧ Fl4SpecA64.MIN_BUDGET.toNat ≤ x.val := by
  rcases w1Sc P hp with ⟨h, -⟩ | ⟨rfl, -⟩
  · obtain ⟨c, -, -, e⟩ := sw (r := r) (now := now) (mt := mt) P.w0 h (K := 104#u64) (k := 104) (by simp) (by omega)
    exact ⟨mt, (w1_sI P h (K := 104#u64) (by simp)).trans (e.trans (by simp [scW])), hmt⟩
  · exact ⟨sl, (w1_sR P (K := 104#u64) (by simp)).trans (by simp [rscW]), hsl⟩

theorem w1_amt1 : bL.mem S1 (wa p 120#u64) = 0#u64 := by
  rcases w1Sc P hp with ⟨h, -⟩ | ⟨rfl, -⟩
  · obtain ⟨c, -, -, e⟩ := sw (r := r) (now := now) (mt := mt) P.w0 h (K := 120#u64) (k := 120) (by simp) (by omega)
    exact (w1_sI P h (K := 120#u64) (by simp)).trans (e.trans (by simp [scW]))
  · exact (w1_sR P (K := 120#u64) (by simp)).trans (by simp [rscW])

end scw2

/-- **`BudgetOK` at `w1`**: every SC of the boot heap (the idle SCs and the root SC). -/
theorem w1_budgetOK (P : BootLay1 kb ib nc) (hsl : Fl4SpecA64.MIN_BUDGET.toNat ≤ sl.val)
    (hmt : Fl4SpecA64.MIN_BUDGET.toNat ≤ mt.val) {p : U64} (hp : p ∈ (H1).scs) : BudgetOK bst S1 p := by
  have hW := w1_wf (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp
  obtain ⟨x, hx, hxb⟩ := w1_amt0 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp hsl hmt
  have hrm : bL.rmax S1 p = 2#u64 := m1_rmax (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp
  obtain ⟨h8, hb, hfit⟩ := hW.bounds
  have hr2 : (bL.rmax S1 p).val = 2 := by rw [hrm]; rfl
  have hf : p.val + 128 ≤ 2 ^ 64 := by omega
  exact BudgetOK.two hW hrm (m1_rhead (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp) (m1_rtail (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp) (w1_period (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp) (x := x)
    (by rw [raA_zero hf]; exact hx) (by rw [raA_one hf]; exact w1_amt1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp) hxb

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
