/-
# P2 (AArch64 local timer): an `if` at the top of a walked tree

The generated AArch64 copy of `P2/StOnce.lean` walks `E2E.Once` with x86_64 `P2/OnceWalk.lean`'s steps
(generated too) and `once_ite0` of x86_64 `P2/IoOnce.lean` (the I/O port path's module, not ported). This
module gives `once_ite0`, x86_64's statement and proof, and imports line p2a64's `P2/OnceWithin.lean`
(`bind_shape`, x86_64 `P2/VmOnce.lean`).

No named premises.
-/
import Fl4ProofsA64.P2.OnceWalk
import Fl4ProofsA64.P2.OnceWithin
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.E2E (Once)

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} {Rd User : U64 → Prop}

/-- An `if` on a pure condition at the top of the walked tree (x86_64 `P2/IoOnce.lean`). -/
theorem once_ite0 {X : Type} {c : Prop} [Decidable c] {p q : SProg X} {Wd T : Set U64}
    {s : S} {a : A} {r' : X × S × A} (h : interp st ar (if c then p else q) s a = ok r')
    (hp : c → interp st ar p s a = ok r' → Once st ar Rd User Wd T p s a)
    (hq : ¬ c → interp st ar q s a = ok r' → Once st ar Rd User Wd T q s a) :
    Once st ar Rd User Wd T (if c then p else q) s a := by
  by_cases hc : c
  · rw [if_pos hc] at h ⊢; exact hp hc h
  · rw [if_neg hc] at h ⊢; exact hq hc h

end

end Fl4ProofsA64.P2.PathObl
