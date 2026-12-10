import Fl4CoreA64.Funs

/-!
P1 (aarch64, Wave 35 slot 2): **`untyped.retype` of a free-index-0 Untyped is the same with and without the reset** (`untyped.retype.reset0`).

`untyped::reset_untyped` returns `(Ok, s, a)` unchanged when the source `Untyped` cap has `free_index = 0`, so `retype … true …` (reset, then create)
equals `retype … false …` (create). The statement is for every store `st` and arch `ar` (no `LawfulStore`), so it serves every object type's witness.
Used by the leaf that avoids the reset branch's write frame (`RstW ∨ slot ∨ PPW`, which contains `CUR_TIME`/`CONSUMED`) for a fresh Untyped.

Premises: none. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

/-- **`retype` with the reset equals `retype` without it** when the slot holds an `Untyped` with free index `0`. -/
theorem untyped.retype.reset0 {S A : Type _} (st : machine.Store S) (ar : machine.Arch A) (s : S) (a : A)
    (slot : obj.Slot) {p sb : Std.U64} {dev : Bool}
    (hc : obj.Slot.cap st slot s = ok (capability.Cap.Untyped p sb 0#u64 dev))
    (base nt us dest off win : Std.U64) (d : Bool) :
    untyped.retype st ar s a slot true base nt us dest off win d =
      untyped.retype st ar s a slot false base nt us dest off win d := by
  unfold untyped.retype untyped.reset_untyped
  simp only [ite_true, Bool.false_eq_true, ite_false, hc, bind_ok, untyped.as_untyped,
    core.result.Result.Insts.CoreOpsTry.branch]
  simp [hc]

end Fl4ProofsA64.P1.W7.R.ST
