/-
P3 (AArch64): cross-kind separation for live device-backed frame caps.
[J] The Stage-3 typed frame correspondence supplies this predicate from
boot and preserves it through retype and capability operations.
-/
import Fl4ProofsA64.P3.PtrA
import Fl4ProofsA64.P1.MdbA64

open Aeneas Aeneas.Std

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64

/-- A live device-backed frame names no live non-frame object. The P1
heap's `.other` tag also covers CNodes and translation tables, so the
abstract heap identifies data pages among objects tagged `.other`.
The concrete Frame constructor covers both native and Stage-2 caps. -/
def DevFrDisjA {S : Type} (st : machine.Store S) [LawfulStore st]
    (H : Heap) (OS : Set U64) (s : S) (σ : State Unit) : Prop :=
  ∀ y ∈ OS, ∀ p size rights mapped ept asid va,
    capA st s y = .Frame p size rights true mapped ept asid va →
    ∀ k, H p = some k →
      (∃ bits, k = .other bits) ∧
      ∃ dev pg, σ.kheap (specPtr p) = some (.archObj (.dataPage dev pg))

end Fl4ProofsA64.P3
