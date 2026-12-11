import Fl4ProofsA64.P3.S1aMainOldBoot
import Fl4ProofsA64.P3.S1aCfgPreArch

/-!
P3 (aarch64, Wave 36 slot 1): **two constant premises of the main line, at the boot positions** (`mainBootP`).

* `mainBoot_encWf`: the root CNode cap of `mainBootP` is well formed for the cap codec (`main_seam56`'s `hW0`, `capA_of_enc`).
* `minBudget_le_20000`: the arch minimal budget (`MIN_BUDGET`) is at most `20000`, the `a0` half of step 6's budget premise.

Premises: [P] `Wit2.OpaqueWA` (`minBudget_le_20000` only: `MIN_BUDGET` is built from platform constants). No [S]/[J]/[W]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

/-- **`hW0` of `main_seam56` at `mainBootP`** (module docstring). -/
theorem mainBoot_encWf (t sl : U64) :
    CapRt.EncWf (.CNode (mainBootP t sl).cp (mainBootP t sl).crg (mainBootP t sl).cg (mainBootP t sl).cd) := by
  show CapRt.EncWf (.CNode (bwv RRb) 13#u64 51#u64 0#u64)
  unfold CapRt.EncWf
  refine ⟨?_, by simp, by simp, by simp⟩
  right
  intro j hj h47
  have hv : (bwv RRb : U64).bv.toNat = RRb := vRR
  rw [BitVec.getElem_eq_testBit_toNat, hv]
  interval_cases j <;> decide

/-- **The `a0 = 20000` half of step 6's `hbud`** (module docstring). -/
theorem minBudget_le_20000 (O : Fl4ProofsA64.P3.Wit2.OpaqueWA) :
    ∀ mb : U64, mb.bv = Fl4SpecA64.MIN_BUDGET → mb.val ≤ (20000#u64).val := by
  intro mb hm
  have e : mb = mb0 := by
    cases mb; exact congrArg UScalar.mk hm
  subst e
  exact minBudget_le O

end Fl4ProofsA64.P3
