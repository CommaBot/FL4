/-
# P2 (AArch64 local timer): the transfer tool of the declined `TCB_SetTimer` run

The generated AArch64 copy of `P2/FootTimerSetDec.lean` walks the declined run with x86_64
`P2/AccessCSpace.lean`'s transfer tools `tr_bind` / `tr_bind_same` / `tr_ite`. AArch64 has the last two
(`P2/VmDec.lean`, line p2a64); `tr_bind` is here, x86_64's statement and proof.

No named premises.
-/
import Fl4ProofsA64.P2.FootTimerSetOwn
import Fl4ProofsA64.P2.VmDec
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

/-- Transfer along a bind: the first computation answers the same, the continuation then ends the same
(x86_64 `P2/AccessCSpace.lean`). -/
theorem tr_bind {α β : Type _} {m m' : Result α} {k k' : α → Result β} {y : β}
    (h1 : ∀ x, m = ok x → k x = ok y → m' = ok x) (h2 : ∀ x, m = ok x → k x = ok y → k' x = ok y) :
    Std.bind m k = ok y → Std.bind m' k' = ok y := fun h => by
  obtain ⟨x, e, hx⟩ := bind_eq_ok h
  rw [h1 x e hx]; simp only [bind_ok, bind_tc_ok]; exact h2 x e hx

end Fl4ProofsA64.P2.PathObl
