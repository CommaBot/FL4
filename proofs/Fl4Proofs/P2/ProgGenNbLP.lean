/-
# P2: the NBWait local path's program premises discharged (line P2-NBW)

`nbwBody S number n`: `syscall.handle_nbwait_local` (fl4-sync's `local_nbwait`) as `E2E.LocalPath.F`; the
extracted body is already generic in the Store / Arch instances, so it is the body as is (no pruned form: its
call closure, `handle_recv`'s endpoint and notification arms included, has no `zero` / `clr` node).

* `nbw_isProg`: the body is the generated tree `R.syscall.handle_nbwait_local number n`
  (`P2/ProgGenNb*.lean` on top of the `Pm` chain, from `xtask/scripts/gen_prog.py`: 12 functions beyond
  L + Io + Tm + Lv + Cd + Pm, `handle_recv`, `receive_ipc` / `receive_signal` and what they call) on every store
  and Arch instance;
* `nbw_noZero`: that tree has no `zero` / `clr` node.

So the `isProg` field of the NBWait `E2E.LocalPath` holds through `IsProg.on`, and `NoZero` is no premise. No
premises.
-/
import Fl4Proofs.P2.ProgGenNbTop
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2.PathObl
open fl4_core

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

theorem nbw_noZero (number : I64) (n : U64) : NoZero (R.syscall.handle_nbwait_local number n) :=
  R.syscall.handle_nbwait_local_nz number n

end Fl4Proofs.P2.PathObl
