import Fl4ProofsA64.P3.S1aRunCtx
import Fl4ProofsA64.P3.A64Wit2ArchA

/-!
P3 (aarch64, Wave 36 slot 5): **`BudArchOK`, the arch number of the budget check, with the clock return as its antecedent** (one named predicate for the entry lemmas).

`BudArchOK a s P`: whenever the arch clock returns the `CUR_TIME` word of `s` (state `a1`; `ClockStill`'s equation) and `min_budget` at `a1` is `mb`, the comparison `P mb` holds — the same shape as S4's `CfgArchOK`.
Used by `setSchedParams.entryV` and `configureT.entryV` (`CONSUMED ≤ amt`, `mb ≤ amt − CONSUMED`), `yield.switch_ok` (those two and `mb ≤ head.amount + tail.amount`) and `rc_writeRegsResume` (`mb ≤ amt − CONSUMED`, `mb ≤` the new SC's head amount).
Premises: none (a definition). Not covered: the other arch numbers (`CfgArchOK`'s). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P3.Wit2 (WA AR1)

noncomputable section

/-- **The budget comparison, given the clock's return** (module docstring). -/
def BudArchOK (a : WA) (s : BS) (P : U64 → Prop) : Prop :=
  ∀ a1 : WA, AR1.now a = ok (bL.mem s (bL.nodeA s layout.node.CUR_TIME), a1) →
    ∀ mb : U64, sporadic.min_budget AR1 a1 = ok mb → P mb

end

end Fl4ProofsA64.P3
