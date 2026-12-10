import Fl4ProofsA64.P1.S1aActUtGrow
import Fl4ProofsA64.P1.S1aR2RetypePost

/-!
P1 (aarch64, Wave 32 slot 4, heap growth step 5): **the R2 ghost sets after an Endpoint / Notification creation without a reset are the old ones.**

`S1aRtIn.r2` (S1aR2RetypePost) returns R2 over `s1aRtPt Pt …`, `s1aRtTb Tb Pt …`, `s1aRtTe H' Te …`, `s1aRtLv Lv …`. When the type is an Endpoint or a Notification (`nt = 2 ∨ 3`) nothing is
created in a table set, and when no reset drops an object every table is off the hole, so:
* **`s1aRtPt_en`**, **`s1aRtTb_en`**, **`s1aRtTe_en`**, **`s1aRtLv_en`**: those sets equal `Pt`, `Tb`, `Te`, `Lv`;
* **`PtHG.offHole`**: a footprint page is off any hole that every kept object is off (the hypothesis of the first three).
So the chain after such a retype is stated at the old `Pt Tb Te Lv`, the sets the `DelS` / `DelIn` lemmas of `S1aActUtGrow` talk about. No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {H : Heap} {Pt Tb Te : Set U64} {lo hi : Nat} {aligned nt us win : U64}

/-- A footprint page lies in a kept object, hence off the hole. -/
theorem PtHG.offHole (hg : PtHG H Pt)
    (hole : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ lo ∨ hi ≤ q.val) :
    ∀ p ∈ Pt, p.val + 4096 ≤ lo ∨ hi ≤ p.val := by
  intro p hp
  obtain ⟨-, q, z, hq, h1, h2⟩ := hg p hp
  have := hole q _ hq
  simp only [HKind.bits] at this
  omega

theorem s1aNewT_en {kind : Nat} (hnt : nt.val = 2 ∨ nt.val = 3) (hk : kind = 8 ∨ kind = 14) :
    s1aNewT aligned nt us win kind = ∅ := by
  ext t
  simp only [s1aNewT, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, -⟩
  omega

/-- **`s1aRtPt` is `Pt`.** -/
theorem s1aRtPt_en (hnt : nt.val = 2 ∨ nt.val = 3) (hoff : ∀ p ∈ Pt, p.val + 4096 ≤ lo ∨ hi ≤ p.val) :
    s1aRtPt Pt lo hi aligned nt us win = Pt := by
  have h8 := s1aNewT_en (aligned := aligned) (us := us) (win := win) hnt (Or.inl rfl)
  have h14 := s1aNewT_en (aligned := aligned) (us := us) (win := win) hnt (Or.inr rfl)
  have hP : NewPt nt aligned us win = ∅ := by
    ext t
    simp only [NewPt, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, -⟩
    omega
  have hE : NewEpt nt aligned us win = ∅ := by
    ext t
    simp only [NewEpt, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, -⟩
    omega
  have hG : ∀ (A : Set U64) (f : U64 → Nat), A = ∅ → Gran A f = ∅ := by
    intro A f e
    subst e
    ext t
    simp [Gran]
  have off : PtOffR Pt lo hi = Pt := by
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, hoff p h⟩⟩
  unfold s1aRtPt
  rw [h8, h14, hP, hG _ _ hE, hG _ _ rfl, off]
  simp

/-- **`s1aRtTb` is `Tb`.** -/
theorem s1aRtTb_en (hnt : nt.val = 2 ∨ nt.val = 3) (hoff : ∀ p ∈ Pt, p.val + 4096 ≤ lo ∨ hi ≤ p.val)
    (htb : Tb ⊆ Pt) : s1aRtTb Tb Pt lo hi aligned nt us win = Tb := by
  have h14 := s1aNewT_en (aligned := aligned) (us := us) (win := win) hnt (Or.inr rfl)
  unfold s1aRtTb
  rw [h14]
  ext t
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_empty_iff_false, or_false]
  exact ⟨fun h => h.1, fun h => ⟨h, htb h, hoff t (htb h)⟩⟩

/-- **`s1aRtTe` is `Te`**: every Stage-2 table is a kept object off the hole. -/
theorem s1aRtTe_en {H' : Heap} {bits : U64 → Nat}
    (hH : ∀ p ∈ Te, H' p = some (.other (bits p)))
    (hoff : ∀ p ∈ Te, p.val + 2 ^ bits p ≤ lo ∨ hi ≤ p.val) : s1aRtTe H' Te bits lo hi = Te := by
  ext t
  exact ⟨fun h => h.1, fun h => ⟨h, hH t h, hoff t h⟩⟩

/-- **`s1aRtLv` is `Lv`.** -/
theorem s1aRtLv_en {Lv : U64 → Nat} (hnt : nt.val = 2 ∨ nt.val = 3) :
    s1aRtLv Lv aligned nt us win = Lv := by
  have h14 := s1aNewT_en (aligned := aligned) (us := us) (win := win) hnt (Or.inr rfl)
  funext t
  unfold s1aRtLv
  rw [h14]
  simp

end Fl4ProofsA64.P1.W7.R.ST
