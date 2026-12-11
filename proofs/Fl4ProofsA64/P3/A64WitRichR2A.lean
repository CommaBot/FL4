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
  refine richMem_S1 (fun _ => ?_)
  rw [richFM_keep (b := wa p o) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  unfold w1vFM
  rw [if_neg (by omega), w1vM_keep (b := wa p o) (by omega) (by omega) (by omega)]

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
    have := congrArg (fun x : U64 => x.val) e; simp only [vT2, vUP] at this; omega
  have a' := a.symm
  interval_cases j <;> interval_cases i <;> simp [newC, s1aTableKey] at h h' <;> first | rfl | (subst h; simp_all)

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
    · exact T.unique x hxo y hyo k (by rw [← ex]; exact kx) (by rw [← ey]; exact ky) (by rw [← ex]; exact unm)
    · exact absurd pk (newKey_notPt hi ki)
    · exact absurd qk (newKey_notPt hj kj)
    · obtain rfl := newKey_inj hj hi kj ki
      exact UScalar.eq_of_val_eq (vi.trans vj.symm)
  · intro x hx p a h
    exact absurd (rich_pml4 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx p false a h).2 (by simp)
  · intro x hx p a h
    exact absurd ((rich_ptCaps (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx).2.2.2 p false a h)
      (by simp)

/-! ## `S1aPoolCaps` -/

/-- **`richH` keeps `w1H`'s kind on `w1Pt` and the kernel table.** -/
theorem rich_H_oldS {p : U64} (hp : p ∈ w1Pt ∪ ({bwv KTb} : Set U64)) : richH kb ib nc p = w1H kb ib nc p := by
  have hv : p.val = VSb ∨ p.val = PLb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b ∨ p.val = KTb := by
    rcases hp with h | h
    · have h' : p.val = VSb ∨ p.val = PLb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := h
      omega
    · rw [Set.mem_singleton_iff.1 h]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (bwv_val (by norm_num))))))
  unfold richH
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem rich_KtH_old {p : U64} (hp : p ∈ w1Pt ∪ ({bwv KTb} : Set U64)) :
    KtH (richH kb ib nc) {bwv KTb} p = KtH (w1H kb ib nc) {bwv KTb} p := by
  by_cases h : p ∈ ({bwv KTb} : Set U64) <;> simp [KtH, Heap.add, h, rich_H_oldS (kb := kb) (ib := ib) (nc := nc) hp]

/-- **A word of an old page (or the kernel table) reads the same at `w1r` as at `w1`**, but for the two new descriptors
of the pool page. -/
theorem rich_mem_pt (hnc : nc ≤ 128) {p o : U64} (hp : p ∈ w1Pt ∪ ({bwv KTb} : Set U64))
    (hpl : p.val = PLb → o.val ≠ 16 ∧ o.val ≠ 24) (ho : o.val < 4096) :
    bL.mem SR (wa p o) = bL.mem S1 (wa p o) := by
  have hv : p.val = VSb ∨ p.val = PLb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b ∨ p.val = KTb := by
    rcases hp with h | h
    · have h' : p.val = VSb ∨ p.val = PLb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := h
      omega
    · rw [Set.mem_singleton_iff.1 h]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (bwv_val (by norm_num))))))
  have hv' : (wa p o).val = p.val + o.val := wa_val_lt' (by omega)
  refine richMem_S1 (fun _ => ?_)
  rw [richFM_keep (b := wa p o) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  unfold w1vFM
  rw [if_neg (by omega), w1vM_keep (b := wa p o) (by omega) (by omega) (by omega)]

/-- **`S1aPoolCaps` at `w1r`**, from `w1`'s. -/
theorem rich_poolCaps (P : BootLay1 kb ib nc)
    (Rp : S1aPoolCaps bst (KtH (w1H kb ib nc) {bwv KTb}) (w1OS kb ib nc) (w1Pt ∪ {bwv KTb}) Set.univ S1) :
    S1aPoolCaps bst (KtH (richH kb ib nc) {bwv KTb}) (richOS kb ib nc) richPt Set.univ SR := by
  have hnc := P.w0.nc128
  have hk := P.kbR
  have tab : ∀ i : U64, i.val < 128 → bL.mem SR (wa kb (AtOff i)) = bL.mem S1 (wa kb (AtOff i)) := by
    intro i hi
    have hA := AtOff.v i
    have v : (wa kb (AtOff i)).val = kb.val + (AtOff i).val := wadd_val (by omega)
    exact rich_old hnc (Or.inl (by omega))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi p hp hne
    change bL.mem SR (wa kb (AtOff i)) = p at hp
    rw [tab i hi] at hp
    obtain ⟨-, hpt, hH, x, hx, base, hc, hb⟩ := Rp.present i hi p hp hne
    refine ⟨trivial, Or.inl hpt, ?_, x, Or.inl hx, base, ?_, hb⟩
    · rw [rich_KtH_old (kb := kb) (ib := ib) (nc := nc) hpt]; exact hH
    · rw [rich_cap_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx (by rw [hc]; intro h; cases h), hc]
  · intro x hx p base hc
    rcases rich_cap_cases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with
      ⟨hxo, e⟩ | ⟨j, hj, -, e⟩ | ⟨j, hj, e⟩ | e | e | e
    · rw [e] at hc
      obtain ⟨i, hi, hb, hn, hm⟩ := Rp.cap x hxo p base hc
      exact ⟨i, hi, hb, hn, by change bL.mem SR (wa kb (AtOff i)) = p; rw [tab i hi]; exact hm⟩
    · rw [e] at hc; unfold newC at hc; split_ifs at hc <;> cases hc
    · rw [e] at hc; unfold vcC at hc; split_ifs at hc <;> cases hc
    · rw [e] at hc; cases hc
    · rw [e] at hc; cases hc
    · rw [e] at hc; cases hc
  · intro i j p hi hj hne l r'
    change bL.mem SR (wa kb (AtOff i)) = p at l
    change bL.mem SR (wa kb (AtOff j)) = p at r'
    rw [tab i hi] at l
    rw [tab j hj] at r'
    exact Rp.index i j p hi hj hne l r'
  · rintro raw ⟨i, o, hi, ho, h8, ha, pool, hp, htab, hraw, hn⟩
    change bL.mem SR (wa kb (AtOff i)) = pool at htab
    rw [tab i hi] at htab
    have hp' : pool ∈ PoolSet bst Set.univ S1 := by
      obtain ⟨-, o2, h1, h2, h3, hm, hnz⟩ := hp
      have v : (wa kb o2).val = kb.val + o2.val := wadd_val (by omega)
      change bL.mem SR (wa kb o2) = pool at hm
      rw [rich_old hnc (Or.inl (by omega))] at hm
      exact ⟨trivial, o2, h1, h2, h3, hm, hnz⟩
    have hpnz : pool ≠ 0#u64 := by
      obtain ⟨-, -, -, -, -, -, hnz⟩ := hp
      exact hnz
    obtain ⟨-, hpt, -⟩ := Rp.present i hi pool htab hpnz
    have o0 : o.val = 0 := by
      have : (0#u64 : U64).val = 0 := rfl
      omega
    have hr : bL.mem S1 (wa pool o) = raw := by
      rw [← rich_mem_pt hnc hpt (fun _ => by omega) ho]; exact hraw
    exact Rp.noZero raw ⟨i, o, hi, ho, h8, ha, pool, hp', htab, hr, hn⟩

end r2

end

end Fl4ProofsA64.P3.Wit
