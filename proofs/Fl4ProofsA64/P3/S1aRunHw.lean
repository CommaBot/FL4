import Fl4ProofsA64.P3.S1aRunUser

/-!
P3 (aarch64, W36 slot 4): **the user-frame facts `hW` of `S1aRunG.next`, for any word of a page object** (`FrBw.ofPage`, `hW_page`).

`S1aRunG.next` takes `hW : ∀ b ∈ W, b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s b` for the user step's frame words `W`. One generic lemma gives `FrBw` for a word `b` of a page object (`H ptr = some (.other z)`, `12 ≤ z`) that no `OS` slot covers
(`HeapOK` makes the page the only object around `b`, so `b ∉ H.frame`), and `hW_page` assembles `hW` for a finite list of words from the page, `Uq`, and a `Frame` cap of an `OS` slot that covers the page.
Premises: hypotheses only. No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`FrBw` of a word of a page object** (module docstring). -/
theorem FrBw.ofPage {H : Heap} {OS : Set U64} {b ptr : U64} {z : Nat} (hH : HeapOK H) (hp : H ptr = some (.other z)) (hz : 12 ≤ z)
    (h1 : ptr.val ≤ b.val) (h2 : b.val < ptr.val + 2 ^ z) (hal : Aligned b)
    (hos : ∀ y ∈ OS, ¬ (y.val ≤ b.val ∧ b.val < y.val + 32)) : FrBw H OS b := by
  refine ⟨⟨⟨hal, ptr, .other z, hp, Or.inr (Or.inr (Or.inl ⟨z, rfl⟩)), h1, h2⟩, ?_⟩, ⟨ptr, z, hp, hz, h1, h2⟩, hos⟩
  rintro ⟨-, q, k, hq, hk, hin⟩
  by_cases e : q = ptr
  · subst e
    rw [hp] at hq
    cases hq
    rcases hk with hk | ⟨y, hk⟩ | ⟨hk, -⟩ <;> cases hk
  · have d := hH.disj q k ptr (.other z) hq hp e
    obtain ⟨i1, i2⟩ := hin
    rcases d with d | d
    · exact absurd (lt_of_lt_of_le i2 (le_trans d h1)) (lt_irrefl _)
    · exact absurd (lt_of_lt_of_le h2 (le_trans d i1)) (lt_irrefl _)

/-- **`hW` for words of a page**: each word `b ∈ W` is in `Uq`, in a page object, off every `OS` slot, aligned, and lies in the page of a `Frame` cap of an `OS` slot (`FrCw`). -/
theorem hW_page {H : Heap} {OS Uq : Set U64} {s : S} {W : Set U64} {ptr : U64} {z : Nat} {y : U64} {size : capability.FrameSize}
    {rights : U64} {x1 x2 : Bool} {x3 x4 : U64} {bits : U64} (hH : HeapOK H) (hp : H ptr = some (.other z)) (hz : 12 ≤ z)
    (hUq : ∀ b ∈ W, b ∈ Uq) (hal : ∀ b ∈ W, Aligned b) (hin : ∀ b ∈ W, ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ z)
    (hos : ∀ b ∈ W, ∀ y ∈ OS, ¬ (y.val ≤ b.val ∧ b.val < y.val + 32))
    (hy : y ∈ OS) (hc : capA st s y = .Frame ptr size rights false x1 x2 x3 x4)
    (hbits : capability.FrameSize.bits size = ok bits) (hb : 2 ^ z ≤ 2 ^ bits.val) :
    ∀ b ∈ W, b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s b := fun b hb' =>
  ⟨hUq b hb', FrBw.ofPage hH hp hz (hin b hb').1 (hin b hb').2 (hal b hb') (hos b hb'),
    ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hbits, (hin b hb').1, lt_of_lt_of_le (hin b hb').2 (Nat.add_le_add_left hb _)⟩⟩

end

end Fl4ProofsA64.P3
