/-
# P2 (AArch64): `TCB_SetTimer`'s program premise (`IsProg`, `NoZero`) (line p2a64t)

The AArch64 counterpart of the first half of `Fl4Proofs/P2/ProgGenStLP.lean`, over `Fl4CoreA64`:

* `stBody`: `localtimer.handle_set_timer_local` as `E2E.LocalPath.F` (x86_64 `P2/FootTimerSetLP.lean`'s);
* `st_isProg`: the body is the generated tree `R.localtimer.handle_set_timer_local n target`
  (`P2/ProgGenSt*.lean`, from `xtask/scripts/gen_prog.py --arch aarch64 St localtimer.handle_set_timer_local`
  on top of the `Vf` and `Tm` trees) on every store and Arch instance;
* `st_noZero`: that tree has no `zero` / `clr` node.

No premises.
-/
import Fl4ProofsA64.P2.ProgGenStTop
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64

/-- The `TCB_SetTimer` body as `E2E.LocalPath.F`. -/
abbrev stBody (S : Type) (n : I64) (target : U64) : ∀ {A : Type}, machine.Arch A → machine.Store S → S → A →
    Result (Bool × S × A) :=
  fun ar m s a => localtimer.handle_set_timer_local m ar s a n target

/-- **`IsProg` for the `TCB_SetTimer` body**: it is the generated tree, on every store and Arch instance. -/
theorem st_isProg (S : Type) (n : I64) (target : U64) :
    IsProg (stBody S n target) (R.localtimer.handle_set_timer_local n target) := by
  intro A ar st
  funext s a
  rw [R.localtimer.handle_set_timer_local_eq st ar, bind_proj3]

/-- The tree has no `zero` / `clr` node. -/
theorem st_noZero (n : I64) (target : U64) : NoZero (R.localtimer.handle_set_timer_local n target) :=
  R.localtimer.handle_set_timer_local_nz n target

end Fl4ProofsA64.P2.PathObl
