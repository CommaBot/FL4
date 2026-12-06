/-
P3 (aarch64, A64 P7, line `rich`, R2 part 2): **the `S1aR2` part of the rich J7** (`rich_J7R2A`), built in chunks.

Hypotheses: `BootLay1`, `BootLayA`, `BootKsA`. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichR2WalkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section r2
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- **Every cap of `richOS` at `w1r`**: an old `w1` cap (the slot's `w1` cap), one of the five `w1v` caps (in its slot), a `Vcpu`, the
device Untyped, `Null` or the Thread cap. -/
theorem rich_cap_cases (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ richOS kb ib nc) :
    (y ∈ w1OS kb ib nc ∧ capA bst SR y = capA bst S1 y) ∨
      (∃ k, k < 5 ∧ y.val = newLo nc + 32 * k ∧ capA bst SR y = newC k) ∨
      (∃ k, k < 2 ∧ capA bst SR y = vcC k) ∨ capA bst SR y = devC ∨ capA bst SR y = .Null ∨
      capA bst SR y = tvC := by
  rcases capR_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with
    ⟨hx, e⟩ | ⟨k, hk, -, e⟩ | ⟨-, e⟩ | ⟨i, -, -, e⟩ | ⟨-, e⟩
  · rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with e' | ⟨k, hk, hv, e', -⟩
    · exact Or.inl ⟨hx, e.trans e'⟩
    · exact Or.inr (Or.inl ⟨k, hk, hv, e.trans e'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, hk, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))

/-- **An old page of `w1Pt` other than the ASID pool reads the same at `w1r` as at `w1`**: none of the new ranges
meets it (the pool page has the two new descriptors `PLn + 16`, `PLn + 24`). -/
theorem rich_mem_old (hnc : nc ≤ 128) {p o : U64} (hp : p ∈ w1Pt) (hpl : p.val ≠ PLb) (ho : o.val < 4096) :
    bL.mem SR (wa p o) = bL.mem S1 (wa p o) := by
  have hp' : p.val = VSb ∨ p.val = PLb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := hp
  have hv : (wa p o).val = p.val + o.val := wa_val_lt' (by omega)
  show richFM nc _ _ = _
  rw [richFM_keep (b := wa p o) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  unfold w1vFM
  rw [if_neg (by omega), w1vM_keep (b := wa p o) (by omega) (by omega) (by omega)]
  rfl

/-- **The table-key caps of `richOS`**: an old `w1` cap with its table in `w1Pt`, or one of the four new table caps in
its slot. -/
theorem rich_tkey (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ richOS kb ib nc) {k : Nat × U64}
    (h : s1aTableKey (capA bst SR y) = some k) :
    (y ∈ w1OS kb ib nc ∧ capA bst SR y = capA bst S1 y ∧ k.2 ∈ w1Pt) ∨
      (∃ j, j < 4 ∧ y.val = newLo nc + 32 * j ∧ capA bst SR y = newC j ∧ s1aTableKey (newC j) = some k) := by
  rcases rich_cap_cases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with
    ⟨hx, e⟩ | ⟨j, hj, hv, e⟩ | ⟨j, hj, e⟩ | e | e | e
  · refine Or.inl ⟨hx, e, ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := rich_old_ptP (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx
    rw [e] at h
    generalize capA bst S1 y = c at h a1 a2 a3 a4
    cases c <;> simp [s1aTableKey] at h <;> subst h <;>
      first | exact a1 _ _ _ _ rfl | exact a2 _ _ _ rfl | exact (a3 _ _ _ _ _ rfl).elim | exact (a4 _ _ _ rfl).elim
  · refine Or.inr ⟨j, ?_, hv, e, by rw [← e]; exact h⟩
    by_contra hj4
    have : j = 4 := by omega
    subst this
    rw [e] at h
    simp [newC, s1aTableKey] at h
  · rw [e] at h; unfold vcC at h; split_ifs at h <;> simp [s1aTableKey] at h
  · rw [e] at h; simp [devC, s1aTableKey] at h
  · rw [e] at h; simp [s1aTableKey] at h
  · rw [e] at h; simp [tvC, s1aTableKey] at h

end r2

end

end Fl4ProofsA64.P3.Wit
