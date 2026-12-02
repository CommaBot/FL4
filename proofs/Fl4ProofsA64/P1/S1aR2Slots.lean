/-
P1 (aarch64): R2 through a relabelling of the capability slots (A64-S1A gen 41).

R2 reads the slots as a family of capabilities: a post that keeps the VSpace words and permutes the
capabilities among the slots of `OS` keeps it. This covers the unchanged-capability post and
`cap_swap_for_delete`. Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Transfer

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s s' : S}

/-- R2 is invariant under a permutation `f` of the slot capabilities that keeps the VSpace words. -/
theorem S1aR2.permute (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (base : L.ksb s' = L.ksb s) (mem : VsKeep st (L.ksb s) Pt s s') (f : U64 → U64)
    (into : ∀ y ∈ OS, f y ∈ OS) (caps : ∀ y ∈ OS, capA st s' y = capA st s (f y))
    (inj : ∀ y ∈ OS, ∀ z ∈ OS, f y = f z → y = z) (onto : ∀ x ∈ OS, ∃ y ∈ OS, f y = x) :
    S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' := by
  refine h.ofImage base mem ⟨fun y hy _ => ⟨f y, into y hy, (caps y hy).symm⟩, fun x hx _ => ?_,
    fun y hy z hz k ky kz empty => ?_⟩
  · obtain ⟨y, hy, e⟩ := onto x hx
    exact ⟨y, hy, by rw [caps y hy, e]⟩
  · rw [caps y hy] at ky empty
    rw [caps z hz] at kz
    exact inj z hz y hy (h.capRefs.unique _ (into y hy) _ (into z hz) k ky kz empty)

end Fl4ProofsA64.P1.W7.R.ST
