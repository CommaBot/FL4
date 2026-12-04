/-
P3 (aarch64, A64-P3 Stage 3, T3 dispatch): **the Untyped dispatch group's slot**, empty. `UtScopeA` has no
constructor until the Untyped line is on record edit #6 and merged; its constructors then carry that line's record
tops (Untyped Retype), each with a case of `sound`. Until then no Untyped invocation is in scope.

Named premises: none.
-/
import Fl4ProofsA64.P3.Stage3DispBaseA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

/-- **The Untyped arms in scope**: none yet (module docstring). Indexed as the other groups. -/
inductive UtScopeA : U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (Fl4SpecA64.State Unit → Prop) → Prop

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- The empty group's `sound`. -/
theorem UtScopeA.sound {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {n : Nat} {Cs : Set U64} {s : S} {a : A}
    {m : Fl4SpecA64.McState} {lbl len slot : U64} {blk call don fp : Bool} {buf : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {Out : Fl4SpecA64.State Unit → Prop}
    (h : UtScopeA lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar nA n Cs s a m lbl len slot blk call don fp buf extra Out := by
  cases h

end

end Fl4ProofsA64.P3
