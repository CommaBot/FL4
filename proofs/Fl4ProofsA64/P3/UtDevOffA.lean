/-
P3 (aarch64, A64-P3 Untyped; D1b-4, approved by the Architect 2026-12-03): **device untyped regions are apart from the
record** (`DevUtOffA`; x86 `JCarry.devApart` / `devSep`).

A used device untyped's reset runs the spec's `delete_objects` over the whole region while FL4 only zeroes the free
index, so nothing the record relates may lie there. A64 P1's untyped facts (`KsOffA`, `A64Layout.idleOff`,
`ValidUntypedA`, `UtCP`'s `RegionIn`) cover RAM untypeds only.

Named premise: [J] `DevUtOffA` itself, until the record carries it (D1b).
-/
import Fl4ProofsA64.P3.Stage3A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

/-- **[J] D1b-4**: device untyped regions are apart from the record (x86 `DevApart` / `DevSep`). -/
structure DevUtOffA {S : Type} (st : machine.Store S) [LawfulStore st] (Z : XSetsA) (H : Heap) (OS : Set U64)
    (ia ie : Nat) (s : S) : Prop where
  obj : ∀ u ∈ OS, ∀ q b fi, capA st s u = .Untyped q b fi true → ∀ p bytes, JointObjectA Z H p bytes →
    p.val + bytes ≤ q.val ∨ q.val + 2 ^ b.val ≤ p.val
  ks : ∀ u ∈ OS, ∀ q b fi, capA st s u = .Untyped q b fi true →
    RegionOffNodes st Z.Cs s q.val (q.val + 2 ^ b.val)
  idle : ∀ u ∈ OS, ∀ q b fi, capA st s u = .Untyped q b fi true → ie ≤ q.val ∨ q.val + 2 ^ b.val ≤ ia
  sep : ∀ u ∈ OS, ∀ q b fi, capA st s u = .Untyped q b fi true → ∀ v ∈ OS, ∀ q' b' fi',
    capA st s v = .Untyped q' b' fi' false → q'.val + 2 ^ b'.val ≤ q.val ∨ q.val + 2 ^ b.val ≤ q'.val

end Fl4ProofsA64.P3
