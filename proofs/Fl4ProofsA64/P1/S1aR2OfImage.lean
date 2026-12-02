/-
P1 (aarch64): the slot operations that give a slot image (`S1aR2Transfer`): relabellings, swaps, moves and
copies (A64-S1A gen 41). Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Transfer
import Fl4ProofsA64.P1.S1aR2Delete

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {OS : Set U64} {s s' : S}

theorem S1aSlotImage.trans {s'' : S} (I : S1aSlotImage st OS s s') (J : S1aSlotImage st OS s' s'') :
    S1aSlotImage st OS s s'' := by
  refine ⟨fun y hy reads => ?_, fun x hx reads => ?_, J.unique⟩
  · obtain ⟨x, hx, same⟩ := J.back y hy reads
    obtain ⟨w, hw, first⟩ := I.back x hx (same.symm ▸ reads)
    exact ⟨w, hw, first.trans same⟩
  · obtain ⟨y, hy, same⟩ := I.forth x hx reads
    obtain ⟨z, hz, second⟩ := J.forth y hy (same.symm ▸ reads)
    exact ⟨z, hz, second.trans same⟩

/-- A relabelling of the slots up to unread capabilities: swaps, moves and unread writes. -/
theorem S1aSlotImage.perm (refs : S1aRefs st OS s) (σ : Equiv.Perm U64)
    (into : ∀ y ∈ OS, σ y ∈ OS) (onto : ∀ x ∈ OS, σ.symm x ∈ OS)
    (caps : ∀ y ∈ OS, capA st s' y = capA st s (σ y) ∨
      (¬ S1aR2Reads (capA st s (σ y)) ∧ ¬ S1aR2Reads (capA st s' y))) : S1aSlotImage st OS s s' := by
  have old (y : U64) (hy : y ∈ OS) (reads : S1aR2Reads (capA st s' y)) : capA st s' y = capA st s (σ y) :=
    (caps y hy).elim id fun h => absurd reads h.2
  refine ⟨fun y hy reads => ⟨σ y, into y hy, (old y hy reads).symm⟩, fun x hx reads => ⟨σ.symm x, onto x hx, ?_⟩,
    fun y hy z hz k ky kz empty => ?_⟩
  · rcases caps _ (onto x hx) with same | ⟨unread, _⟩
    · rwa [Equiv.apply_symm_apply] at same
    · rw [Equiv.apply_symm_apply] at unread
      exact absurd reads unread
  · have ey := old y hy (s1aTableKey.reads ky)
    have ez := old z hz (s1aTableKey.reads kz)
    rw [ey] at ky empty
    rw [ez] at kz
    exact σ.injective (refs.unique _ (into y hy) _ (into z hz) k ky kz empty)

/-- Slots that keep their capability, or change between capabilities R2 does not read, give the image. -/
theorem S1aSlotImage.ofSame (refs : S1aRefs st OS s) (caps : ∀ y ∈ OS, S1aCapSame st s s' y) :
    S1aSlotImage st OS s s' :=
  .perm refs (Equiv.refl _) (fun _ hy => hy) (fun _ hx => hx) caps

/-- Two slots exchange their capabilities, up to capabilities R2 does not read. -/
theorem S1aSlotImage.swap (refs : S1aRefs st OS s) {x y : U64} (hx : x ∈ OS) (hy : y ∈ OS)
    (first : capA st s' x = capA st s y ∨ (¬ S1aR2Reads (capA st s y) ∧ ¬ S1aR2Reads (capA st s' x)))
    (second : capA st s' y = capA st s x ∨ (¬ S1aR2Reads (capA st s x) ∧ ¬ S1aR2Reads (capA st s' y)))
    (keep : ∀ z ∈ OS, z ≠ x → z ≠ y → capA st s' z = capA st s z) : S1aSlotImage st OS s s' := by
  have into : ∀ z ∈ OS, Equiv.swap x y z ∈ OS := fun z hz => by
    rw [Equiv.swap_apply_def]
    split
    · exact hy
    split
    · exact hx
    exact hz
  refine .perm refs (Equiv.swap x y) into (fun z hz => by rw [Equiv.symm_swap]; exact into z hz) fun z hz => ?_
  by_cases h1 : z = x
  · rw [h1, Equiv.swap_apply_left]
    exact first
  by_cases h2 : z = y
  · rw [h2, Equiv.swap_apply_right]
    exact second
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  exact Or.inl (keep z hz h1 h2)

/-- A copy into an empty slot: the new capability is unread or the source's own, and a copied table
capability is mapped. -/
theorem S1aSlotImage.copy (refs : S1aRefs st OS s) {src dest : U64} {c : capability.Cap}
    (hs : src ∈ OS) (hd : dest ∈ OS) (ne : src ≠ dest) (empty : capA st s dest = .Null)
    (new : capA st s' dest = c) (same : S1aR2Reads c → c = capA st s src)
    (mapped : ∀ k, s1aTableKey c = some k → s1aTableRef c ≠ none) (source : S1aCapSame st s s' src)
    (keep : ∀ z ∈ OS, z ≠ src → z ≠ dest → capA st s' z = capA st s z) : S1aSlotImage st OS s s' := by
  have nothing : ¬ S1aR2Reads (capA st s dest) := by rw [empty]; exact fun h => h
  have other (y : U64) (hy : y ∈ OS) (nd : y ≠ dest) (reads : S1aR2Reads (capA st s' y) ∨ S1aR2Reads (capA st s y)) :
      capA st s' y = capA st s y := by
    by_cases h : y = src
    · subst h
      exact source.elim id fun u => (reads.elim u.2 u.1).elim
    exact keep y hy h nd
  refine ⟨fun y hy reads => ?_, fun x hx reads => ?_, fun y hy z hz k ky kz none => ?_⟩
  · by_cases h : y = dest
    · rw [h, new] at reads ⊢
      exact ⟨src, hs, (same reads).symm⟩
    exact ⟨y, hy, (other y hy h (Or.inl reads)).symm⟩
  · have nd : x ≠ dest := fun e => nothing (e ▸ reads)
    exact ⟨x, hx, other x hx nd (Or.inr reads)⟩
  · have notDest : y ≠ dest := fun e => by
      rw [e, new] at ky none
      exact mapped k ky none
    have ey := other y hy notDest (Or.inl (s1aTableKey.reads ky))
    rw [ey] at ky none
    by_cases h : z = dest
    · rw [h, new] at kz
      have copied := same (s1aTableKey.reads kz)
      have key : s1aTableKey (capA st s src) = some k := copied ▸ kz
      have agree := refs.references y hy src hs k ky key
      exact absurd (copied ▸ agree.symm.trans none) (mapped k kz)
    rw [other z hz h (Or.inl (s1aTableKey.reads kz))] at kz
    exact refs.unique y hy z hz k ky kz none

end Fl4ProofsA64.P1.W7.R.ST
