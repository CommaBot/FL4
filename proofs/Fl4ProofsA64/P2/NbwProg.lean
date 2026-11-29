/-
# P2 (AArch64): the NBWait local path's program premise (`IsProg`, `NoZero`) (line p2a64t)

The AArch64 counterpart of line P2-NBW's `Fl4Proofs/P2/ProgGenNbLP.lean`, over `Fl4CoreA64`:

* `nbwBody`: `syscall.handle_nbwait_local` (fl4-sync's `local_nbwait`) as `E2E.LocalPath.F`;
* `nbw_isProg`: the body is the generated tree `R.syscall.handle_nbwait_local number n`
  (`P2/ProgGenNb*.lean`, from `xtask/scripts/gen_prog.py --arch aarch64 Nb syscall.handle_nbwait_local` on top
  of the `Vf`, `Tm` and `St` trees) on every store and Arch instance;
* `nbw_noZero`: that tree has no `zero` / `clr` node.

No premises.
-/
import Fl4ProofsA64.P2.ProgGenNbTop
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64

/-- The NBWait body as `E2E.LocalPath.F`. -/
abbrev nbwBody (S : Type) (number : I64) (n : U64) : ∀ {A : Type}, machine.Arch A → machine.Store S → S → A →
    Result (Bool × S × A) :=
  fun ar m s a => syscall.handle_nbwait_local m ar s a number n

/-- **`IsProg` for the NBWait body**: it is the generated tree, on every store and Arch instance. -/
theorem nbw_isProg (S : Type) (number : I64) (n : U64) :
    IsProg (nbwBody S number n) (R.syscall.handle_nbwait_local number n) := by
  intro A ar st
  funext s a
  rw [R.syscall.handle_nbwait_local_eq st ar, bind_proj3]

/-- The tree has no `zero` / `clr` node. -/
theorem nbw_noZero (number : I64) (n : U64) : NoZero (R.syscall.handle_nbwait_local number n) :=
  R.syscall.handle_nbwait_local_nz number n

end Fl4ProofsA64.P2.PathObl
