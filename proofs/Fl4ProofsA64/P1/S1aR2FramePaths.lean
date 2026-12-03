/-
P1 (aarch64): active table paths across a single frame-descriptor write.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapPlacement

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {slot addr word tag asid : U64} {level va : Nat} {cap : capability.Cap}

/-- A leaf or a zero cannot serve as a table edge above the last level. -/
theorem s1aLeafNotTable {word : U64} {level : Nat}
    (leaf : word = 0#u64 ∨ s1aLeafValid word level)
    (above : 12 < level) : (word &&& 3#u64) ≠ 3#u64 := by
  rcases leaf with rfl | (⟨page, _⟩ | ⟨_, block⟩)
  · decide
  · omega
  · rw [block]
    decide

set_option maxHeartbeats 2900000 in
/-- At its exact termination slot a frame write changes no active table edge. -/
theorem S1aMapWrite.framePaths
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (selected : S1aSlotAt st Pp n s tag asid va level addr)
    (oldStop : 12 < level → (L.mem s addr &&& 3#u64) ≠ 3#u64)
    (leaf : word = 0#u64 ∨ s1aLeafValid word level)
    (write : S1aMapWrite st OS Pt s q slot addr word cap) :
    ∀ k a sh b p, S1aPath st Pp n q k a sh b p ↔ S1aPath st Pp n s k a sh b p := by
  have active (a raw : U64) := write.activeAsid h heap kinds ptKs selected (a := a) (raw := raw)
  have high (a raw : U64) (e : ActiveAsidRoot st Pp s a raw) (k : raw &&& 3#u64 = 2#u64) :
      L.mem q (wa (raw &&& ~~~3#u64) 4088#u64) = L.mem s (wa (raw &&& ~~~3#u64) 4088#u64) := by
    obtain ⟨x, hx, cap⟩ := h.core.root.backed a raw e
    rw [k] at cap
    rcases cap with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, cap⟩
    · cases bad
    · cases bad
    have live : raw &&& ~~~3#u64 ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, true, a, cap⟩
    exact write.highHeader h heap kinds selected live 4088#u64 (by decide) (by decide)
  intro k a sh b p
  have equalLevel {k a t o : U64} {ℓ start : Nat} (prior : S1aPath st Pp n s k a ℓ start t)
      (width : o.val < s1aTableWidth k n ℓ) (eq : wa t o = addr) : ℓ = level := by
    obtain ⟨_, _, _, walk, chosenWidth, _, position, _, _, _⟩ := selected.entry
    exact (h.samePathWord heap kinds prior walk width chosenWidth (eq.trans position)).2.2.1
  constructor
  · intro path
    induction path with
    | native e tag => exact .native ((active _ _).1 e) tag
    | stage2 e tag => exact .stage2 ((active _ _).1 e) tag
    | high e tag valid =>
      have old := (active _ _).1 e
      rw [high _ _ old tag] at valid ⊢
      exact .high old tag valid
    | @child k a p o sh b _ depth width al range valid ih =>
      have different : wa p o ≠ addr := by
        intro eq
        have editLevel := equalLevel ih width eq
        rw [eq, write.descriptor] at valid
        exact s1aLeafNotTable leaf (editLevel ▸ depth) valid
      rw [write.memory _ (Or.inl (h.pathWord ih width al)) different] at valid ⊢
      exact .child ih depth width al range valid
  · intro path
    induction path with
    | native e tag => exact .native ((active _ _).2 e) tag
    | stage2 e tag => exact .stage2 ((active _ _).2 e) tag
    | high e tag valid =>
      rw [← high _ _ e tag] at valid ⊢
      exact .high ((active _ _).2 e) tag valid
    | @child k a p o sh b prior depth width al range valid ih =>
      have different : wa p o ≠ addr := by
        intro eq
        have editLevel := equalLevel prior width eq
        rw [eq] at valid
        exact oldStop (editLevel ▸ depth) valid
      rw [← write.memory _ (Or.inl (h.pathWord prior width al)) different] at valid ⊢
      exact .child ih depth width al range valid

end Fl4ProofsA64.P1.W7.R.ST
