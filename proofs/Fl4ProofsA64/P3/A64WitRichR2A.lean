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

/-! ## `S1aTableCaps` -/

theorem new_notPt : bwv S2n ∉ w1Pt ∧ bwv HWn ∉ w1Pt ∧ bwv T2n ∉ w1Pt ∧ bwv UPn ∉ w1Pt := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (have h' : _ ∨ _ ∨ _ ∨ _ ∨ _ := h; simp only [vS2, vHW, vT2, vUP] at h'; omega)

/-- The key of a new table cap names its table, outside `w1Pt`. -/
theorem newKey_notPt {j : Nat} {k : Nat × U64} (hj : j < 4) (h : s1aTableKey (newC j) = some k) : k.2 ∉ w1Pt := by
  have := new_notPt
  interval_cases j <;> simp [newC, s1aTableKey] at h <;> subst h <;> simp_all

/-- Two new table caps with one key are one cap. -/
theorem newKey_inj {j i : Nat} {k : Nat × U64} (hj : j < 4) (hi : i < 4) (h : s1aTableKey (newC j) = some k)
    (h' : s1aTableKey (newC i) = some k) : j = i := by
  have a : bwv T2n ≠ bwv UPn := fun e => by
    have := congrArg U64.val e; simp only [vT2, vUP] at this; omega
  interval_cases j <;> interval_cases i <;> simp [newC, s1aTableKey] at h h' <;> first | rfl | (subst h; cases h'; done)
    | (have := h.symm.trans h'; simp_all)

private theorem rich_capOf_pml4m (nc i : Nat) : ∀ p m a, capOf nc i = .Pml4 p m a → p = bwv VSb ∧ m = true := by
  capsplit (refine fun p m a h => ?_ <;> first
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl⟩))

/-- **Every `Pml4` cap of `richOS` is the mapped root.** -/
theorem rich_pml4 (P : BootLay1 kb ib nc) {u : U64} (hu : u ∈ richOS kb ib nc) :
    ∀ p m a, capA bst SR u = .Pml4 p m a → p = bwv VSb ∧ m = true := by
  intro p m a h
  rcases rich_cap_cases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hu with
    ⟨hx, e⟩ | ⟨j, hj, -, e⟩ | ⟨j, hj, e⟩ | e | e | e
  · rw [e] at h
    rcases w1_capS (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with
      e | ⟨i, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, -, e⟩ <;> rw [e] at h
    · cases h
    · exact rich_capOf_pml4m _ _ _ _ _ h
    · exact rich_capOf_pml4m _ _ _ _ _ h
    · exact rich_capOf_pml4m _ _ _ _ _ h
    · cases h
    · cases h
  · rw [e] at h; unfold newC at h; split_ifs at h <;> cases h
  · rw [e] at h; unfold vcC at h; split_ifs at h <;> cases h
  · rw [e] at h; cases h
  · rw [e] at h; cases h
  · rw [e] at h; cases h

/-- **`S1aTableCaps` at `w1r`**, from `w1`'s. -/
theorem rich_tableCaps (P : BootLay1 kb ib nc) (T : S1aTableCaps bst (w1OS kb ib nc) S1) :
    S1aTableCaps bst (richOS kb ib nc) SR := by
  have tk := fun {y : U64} (hy : y ∈ richOS kb ib nc) {k : Nat × U64} (h : s1aTableKey (capA bst SR y) = some k) =>
    rich_tkey (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy k kx ky
    rcases tk hx kx with ⟨hxo, ex, pk⟩ | ⟨j, hj, vj, ej, kj⟩ <;> rcases tk hy ky with ⟨hyo, ey, qk⟩ | ⟨i, hi, vi, ei, ki⟩
    · rw [ex, ey]
      exact T.references x hxo y hyo k (by rw [← ex]; exact kx) (by rw [← ey]; exact ky)
    · exact absurd pk (by rw [show k.2 = k.2 from rfl]; exact newKey_notPt hi ki)
    · exact absurd qk (newKey_notPt hj kj)
    · obtain rfl := newKey_inj hj hi kj ki
      rw [ej, ei]
  · intro x hx y hy k kx ky unm
    rcases tk hx kx with ⟨hxo, ex, pk⟩ | ⟨j, hj, vj, ej, kj⟩ <;> rcases tk hy ky with ⟨hyo, ey, qk⟩ | ⟨i, hi, vi, ei, ki⟩
    · exact T.unique x hxo y hyo k (by rw [← ex]; exact kx) (by rw [← ey]; exact ky) (by rw [← ex]; rwa [ex] at unm)
    · exact absurd pk (newKey_notPt hi ki)
    · exact absurd qk (newKey_notPt hj kj)
    · obtain rfl := newKey_inj hj hi kj ki
      exact UScalar.eq_of_val_eq (vi.trans vj.symm)
  · intro x hx p a h
    exact absurd (rich_pml4 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx p false a h).2 (by simp)
  · intro x hx p a h
    exact absurd ((rich_ptCaps (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx).2.2.2 p false a h)
      (by simp)

end r2

end

end Fl4ProofsA64.P3.Wit
