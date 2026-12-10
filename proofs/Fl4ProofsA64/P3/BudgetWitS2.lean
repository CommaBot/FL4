/-
# W35 S4 (6/6): `BudgetOK` at the P3 witness state `S2`, and the Configure premise at the witness arches

* **`s2_budgetOK`**: at the post-`schedule` witness `witSc` (`S2`, A64WitStA), every SC of the boot heap (the idle SCs and the
  root SC) has `BudgetOK` for any message `c0` and any witness parameters with `MIN_BUDGET ≤ mt` and `MIN_BUDGET ≤ sl`.
  `S2` differs from `w1` in nine words, none of them in an SC object (`scW_keep`), so the ring words carry over.
* **`witArA_minBudget`**: `sporadic.min_budget witArA a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄`, the platform fact [P] that
  `BudgetCfg`'s `hb` rests on (`schedcontext.decode_sched_control` rejects `budget < min_budget a`). The same fact for
  `AR1 = w1Ar witArA` is `Wit2.ar1_minBudget` (A64Wit2ArchA, line 216, unchanged); `ar1_minBudget` and `witArA_minBudget` are the two
  instances of the Configure premise at the two witness architectures.

Premises: the witness parameters `hsl : MIN_BUDGET ≤ sl` (already asked by every `S2` theorem) and `hmt : MIN_BUDGET ≤ mt` (new,
the idle SCs' time slice; discharged by the platform's `max_period` / `kernel_wcet` constants, not proved here: **[V?]** until
a theorem instantiates it at the concrete `mt`). No `[S]`/`[J]`/`[W]`. New file only.
-/
import Fl4ProofsA64.P1.BudgetWit
import Fl4ProofsA64.P3.A64WitStA
import Fl4ProofsA64.P3.A64Wit2ArchA
import Fl4ProofsA64.P3.A64WitW1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}

local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "S2" => witSc c0 r now mt sl uw
local notation "H1" => w1H KB IB 1

/-- **`BudgetOK` at `S2`** for every SC of the boot heap. -/
theorem s2_budgetOK (hsl : Fl4SpecA64.MIN_BUDGET.toNat ≤ sl.val) (hmt : Fl4SpecA64.MIN_BUDGET.toNat ≤ mt.val)
    {c : U64} (hc : c ∈ (H1).scs) : BudgetOK bst S2 c := by
  have hW1 := w1_wf (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 hc
  have fM : bL.rmax S2 c = bL.rmax S1 c := scW_keep hc (o := layout.sc.REFILL_MAX) (by simp [layout.sc.REFILL_MAX])
  have fH : bL.rhead S2 c = bL.rhead S1 c := scW_keep hc (o := layout.sc.REFILL_HEAD) (by simp [layout.sc.REFILL_HEAD])
  have fT : bL.rtail S2 c = bL.rtail S1 c := scW_keep hc (o := layout.sc.REFILL_TAIL) (by simp [layout.sc.REFILL_TAIL])
  have fP : bL.rperiod S2 c = bL.rperiod S1 c := scW_keep hc (o := layout.sc.PERIOD) (by simp [layout.sc.PERIOD])
  have hW2 : RefillsWF bst S2 c ((H1).scBits c) :=
    hW1.of_hdr fM (by rw [fH]; exact hW1.head_lt) (by rw [fT]; exact hW1.tail_lt)
  have hrm : bL.rmax S1 c = 2#u64 := m1_rmax (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 hc
  obtain ⟨x, hx, hxb⟩ := w1_amt0 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 hc hsl hmt
  obtain ⟨h8, hb, hfit⟩ := hW1.bounds
  have hr2 : (bL.rmax S1 c).val = 2 := by rw [hrm]; rfl
  have hf : c.val + 128 ≤ 2 ^ 64 := by omega
  refine BudgetOK.two hW2 (fM.trans hrm)
    (fH.trans (m1_rhead (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 hc))
    (fT.trans (m1_rtail (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 hc))
    (fP.trans (w1_period (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 hc)) (x := x) ?_ ?_ hxb
  · rw [raA_zero hf, scW_keep hc (o := 104#u64) (by simp)]; exact hx
  · rw [raA_one hf, scW_keep hc (o := 120#u64) (by simp)]
    exact w1_amt1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 hc

end

end Fl4ProofsA64.P3.Wit

namespace Fl4ProofsA64.P3.Wit2
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

/-- **The Configure premise at the model arch `witArA`**: `min_budget witArA a = MIN_BUDGET` (the platform's `kernel_wcet_ticks`
doubled). The instance at `AR1 = w1Ar witArA` is `ar1_minBudget`. -/
theorem witArA_minBudget (a : WA) : sporadic.min_budget witArA a ⦃ mb => mb.bv = MIN_BUDGET ⦄ := by
  unfold sporadic.min_budget
  show (do let i ← (ok ⟨kernelWCETTicks⟩ : Result U64); ok (core.num.U64.wrapping_mul i 2#u64)) ⦃ _ ⦄
  simp only [bind_ok]
  rw [WP.spec_ok, core.num.U64.wrapping_mul_bv_eq]
  show kernelWCETTicks * 2 = MIN_BUDGET
  exact BitVec.mul_comm _ _

end

end Fl4ProofsA64.P3.Wit2
