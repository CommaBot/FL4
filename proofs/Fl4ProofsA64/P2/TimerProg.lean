/-
# P2 (AArch64): the local timer interrupt's program premise (`IsProg`, `NoZero`) (line p2a64t)

The AArch64 counterpart of the first half of `Fl4Proofs/P2/ProgGenTmLP.lean`, over `Fl4CoreA64`:

* `irqBody`: `localtimer.handle_timer_irq_local` (fl4-sync's `local_timer_irq`) as `E2E.LocalPath.F`
  (x86_64 `P2/FootTimerIrqLP.lean`'s);
* `irq_isProg`: the body is the generated tree `R.localtimer.handle_timer_irq_local irq pl`
  (`P2/ProgGenTm*.lean`, from `xtask/scripts/gen_prog.py --arch aarch64 Tm localtimer.handle_timer_irq_local`
  on top of the `Vf` trees) on every store and Arch instance;
* `irq_noZero`: that tree has no `zero` / `clr` node.

So the `IsProg` [P] and `NoZero` [W] parts of the timer path's program premise hold on AArch64 for
`p := R.localtimer.handle_timer_irq_local irq pl`.

No premises.
-/
import Fl4ProofsA64.P2.ProgGenTmTop
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64

/-- The timer interrupt body as `E2E.LocalPath.F`. -/
abbrev irqBody (S : Type) (irq : U64) (pl : localtimer.TimerIrqPlan) : ∀ {A : Type}, machine.Arch A →
    machine.Store S → S → A → Result (Bool × S × A) :=
  fun ar m s a => localtimer.handle_timer_irq_local m ar s a irq pl

/-- **`IsProg` for the timer interrupt body**: it is the generated tree, on every store and Arch instance. -/
theorem irq_isProg (S : Type) (irq : U64) (pl : localtimer.TimerIrqPlan) :
    IsProg (irqBody S irq pl) (R.localtimer.handle_timer_irq_local irq pl) := by
  intro A ar st
  funext s a
  rw [R.localtimer.handle_timer_irq_local_eq st ar, bind_proj3]

/-- The tree has no `zero` / `clr` node. -/
theorem irq_noZero (irq : U64) (pl : localtimer.TimerIrqPlan) :
    NoZero (R.localtimer.handle_timer_irq_local irq pl) :=
  R.localtimer.handle_timer_irq_local_nz irq pl

end Fl4ProofsA64.P2.PathObl
