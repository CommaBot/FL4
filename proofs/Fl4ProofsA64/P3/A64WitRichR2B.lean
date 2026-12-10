/-
P3 (aarch64, A64 P7, line `rich`, R2 part 3): the cap-local fields of the rich `S1aR2`.
-/
import Fl4ProofsA64.P3.A64WitRichR2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section r2b
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

theorem w1Pt_ne_kt {p : U64} (h : p ∈ w1Pt) : p ≠ bwv KTb := fun e => by
  rw [e] at h
  have h' : (bwv KTb).val = VSb ∨ (bwv KTb).val = PLb ∨ (bwv KTb).val = L1b ∨ (bwv KTb).val = L2b ∨
    (bwv KTb).val = L3b := h
  rw [vKT] at h'
  norm_num at h'

theorem new_ne_kt : bwv S2n ≠ bwv KTb ∧ bwv HWn ≠ bwv KTb ∧ bwv T2n ≠ bwv KTb ∧ bwv UPn ≠ bwv KTb := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    (have := congrArg (fun x : U64 => x.val) e; simp only [vS2, vHW, vT2, vUP, vKT] at this; omega)

theorem rich_KtH_new {p : U64} {k : HKind} (h : p ≠ bwv KTb) (e : richH kb ib nc p = some k) :
    KtH (richH kb ib nc) {bwv KTb} p = some k :=
  (Heap.add_of_not (N := (· ∈ ({bwv KTb} : Set U64))) (kd := .other 12)
    (fun hm => h (Set.mem_singleton_iff.1 hm))).trans e

/-- `PtCap` at `w1r`. -/
theorem rich_pageTables (P : BootLay1 kb ib nc) : PtCap bst richPt (richOS kb ib nc) SR := by
  intro y hy p m a v h
  obtain ⟨c1, -, -, -⟩ := rich_ptCaps (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy
  exact c1 p m a v h

/-- `PtObjects` at `w1r`. -/
theorem rich_ptObjects (P : BootLay1 kb ib nc) :
    PtObjects bst (KtH (richH kb ib nc) {bwv KTb}) (richOS kb ib nc) SR := by
  obtain ⟨n2, -, n3, n4⟩ := new_ne_kt
  refine rich_capInv P ?_ ?_ (fun k _ _ _ _ _ h => by unfold vcC at h; split_ifs at h <;> cases h)
    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  · intro y hy t m a v cap
    have ht := (w1_ptCapK (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy).1 t m a v cap
    exact rich_KtH_new (w1Pt_ne_kt ht) (richH_of_w1 P (w1_pt t ht))
  · intro k hk t m a v h
    unfold newC at h
    split_ifs at h <;> first
      | (cases h; done)
      | (cases h; exact rich_KtH_new n3 rich_T2)
      | (cases h; exact rich_KtH_new n4 rich_UP)

/-- `HvObjects` at `w1r`. -/
theorem rich_hvObjects (P : BootLay1 kb ib nc) :
    HvObjects bst (KtH (richH kb ib nc) {bwv KTb}) (richOS kb ib nc) SR := by
  obtain ⟨-, n2, -, -⟩ := new_ne_kt
  refine rich_capInv P ?_ ?_ (fun k _ _ _ _ h => by unfold vcC at h; split_ifs at h <;> cases h)
    (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
  · intro y hy p m a cap
    exact ((w1_ptCapK (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy).2 p m a cap).elim
  · intro k hk p m a h
    obtain ⟨-, rfl⟩ := newC_hv h
    exact rich_KtH_new n2 rich_HW


/-- `nativeRoots` at `w1r`. -/
theorem rich_nativeRoots (P : BootLay1 kb ib nc) : ∀ x ∈ richOS kb ib nc, ∀ p m a, capA bst SR x = .Pml4 p m a →
    KtH (richH kb ib nc) {bwv KTb} p = some (.other 12) ∧ p ∈ richPt := by
  intro x hx p m a h
  obtain ⟨rfl, -⟩ := rich_pml4 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx p m a h
  have mem : bwv VSb ∈ w1Pt := Or.inl vVS
  exact ⟨rich_KtH_new (w1Pt_ne_kt mem) (richH_of_w1 P (w1_pt _ mem)), Or.inl (Or.inl mem)⟩

/-- `EptPlaced` at `w1r`. -/
theorem rich_eptRoots (hnc : nc ≤ 128) (P : BootLay1 kb ib nc) :
    EptPlaced bst (KtH (richH kb ib nc) {bwv KTb}) (richOS kb ib nc) richPt SR := by
  obtain ⟨n2, -, -, -⟩ := new_ne_kt
  refine rich_capInv P ?_ ?_ (fun k _ _ _ _ _ _ h => by unfold vcC at h; split_ifs at h <;> cases h)
    (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
  · intro y hy p l m a v h
    exact ((rich_old_ptP (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy).2.2.1 p l m a v h).elim
  · intro k hk p l m a v h
    unfold newC at h
    split_ifs at h <;> first
      | (cases h; done)
      | (cases h
         refine ⟨rich_KtH_new n2 rich_S2, ?_⟩
         rintro q ⟨p', hp', hq⟩
         rw [Set.mem_singleton_iff] at hp'
         subst hp'
         have s4 : (bwv (S2n + 4096)).val = S2n + 4096 := bwv_val (by norm_num)
         rcases hq with rfl | ⟨-, rfl⟩
         · exact Or.inr (Or.inl rfl)
         · refine Or.inr ?_
           have : wa (bwv S2n) 4096#u64 = bwv (S2n + 4096) := by
             apply UScalar.eq_of_val_eq
             rw [wa_lit (y := 4096#u64) (n := 4096) rfl (by rw [vS2]; norm_num), s4, vS2]
           rw [this]
           simp)

/-- `PtHG` at `w1r`. -/
theorem rich_ptHG (P : BootLay1 kb ib nc) : PtHG (KtH (richH kb ib nc) {bwv KTb}) richPt := by
  obtain ⟨n2, n3, n4, n5⟩ := new_ne_kt
  have e12 : (2 : Nat) ^ 12 = 4096 := by norm_num
  have e13 : (2 : Nat) ^ 13 = 8192 := by norm_num
  have s4 : (bwv (S2n + 4096)).val = S2n + 4096 := bwv_val (by norm_num)
  intro p hp
  rcases hp with (hp | hp) | hp
  · refine ⟨(w1_ptHG P p hp).1, p, 12, rich_KtH_new (w1Pt_ne_kt hp) (richH_of_w1 P (w1_pt p hp)), le_refl _, by rw [e12]⟩
  · rw [Set.mem_singleton_iff.1 hp]
    exact ⟨by rw [vKT]; try norm_num, _, 12, KtH.kt _ (Set.mem_singleton _), le_refl _, by rw [e12]⟩
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by rw [vS2]; try norm_num, _, 13, rich_KtH_new n2 rich_S2, le_refl _, by rw [e13, vS2]; omega⟩
    · exact ⟨by rw [s4]; try norm_num, bwv S2n, 13, rich_KtH_new n2 rich_S2, by rw [s4, vS2]; omega,
        by rw [e13, s4, vS2]; try omega⟩
    · exact ⟨by rw [vHW]; try norm_num, _, 13, rich_KtH_new n3 rich_HW, le_refl _, by rw [e13, vHW]; omega⟩
    · exact ⟨by rw [vH1]; try norm_num, bwv HWn, 13, rich_KtH_new n3 rich_HW, by rw [vH1, vHW]; omega,
        by rw [e13, vH1, vHW]; try omega⟩
    · exact ⟨by rw [vT2]; try norm_num, _, 12, rich_KtH_new n4 rich_T2, le_refl _, by rw [e12]⟩
    · exact ⟨by rw [vUP]; try norm_num, _, 12, rich_KtH_new n5 rich_UP, le_refl _, by rw [e12]⟩

abbrev rsR (j : Nat) : U64 := bwv (RRn + 32 * j)

theorem rsR_val {j : Nat} (h : j < 8192) : (rsR j).val = RRn + 32 * j := bwv_val (by omega)

theorem rsR_os {j : Nat} (h : j < 8192) : rsR j ∈ w1OS kb ib nc := Or.inr ⟨j, h, rsR_val h⟩

theorem capR_newR (P : BootLay1 kb ib nc) {k : Nat} (hk : k < 5) :
    capA bst SR (rsR (53 + nc + k)) = newC k := by
  have h128 := P.w0.nc128
  have hv := rsR_val (j := 53 + nc + k) (by omega)
  have g : ∀ g : Prop, (rsR (53 + nc + k)).val = RRn + 32 * (53 + nc + k) → g → g := fun _ _ h => h
  rw [richCapR_keep (x := rsR (53 + nc + k)) (by rw [hv]; omega) (by rw [hv]; omega) (by rw [hv]; omega)
    (by rw [hv]; omega) (by rw [hv]; omega) (by rw [hv]; omega) (by rw [hv]; omega)]
  exact capV_new h128 hk (by rw [rsR_val (by omega)]; omega)

/-- `HvRt` at `w1r` is the window root. -/
theorem rich_highRoots (P : BootLay1 kb ib nc) :
    ({bwv HWn} : Set U64) = HvRt bst (richOS kb ib nc) SR := by
  apply Set.eq_of_subset_of_subset
  · intro p hp
    rw [Set.mem_singleton_iff.1 hp]
    refine ⟨rsR (53 + nc + 1), Or.inl (rsR_os (by have := P.w0.nc128; omega)), true, 3#u64, ?_⟩
    rw [capR_newR P (by norm_num)]
    rfl
  · rintro p ⟨y, hy, m, a, h⟩
    rcases rich_cap_cases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with
      ⟨hx, e⟩ | ⟨j, hj, -, e⟩ | ⟨j, hj, e⟩ | e | e | e
    · rw [e] at h
      exact ((rich_old_ptP (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx).2.2.2 p m a h).elim
    · rw [e] at h
      obtain ⟨-, rfl⟩ := newC_hv h
      exact Set.mem_singleton _
    · rw [e] at h; unfold vcC at h; split_ifs at h <;> cases h
    · rw [e] at h; cases h
    · rw [e] at h; cases h
    · rw [e] at h; cases h

/-- `highLink` at `w1r`. -/
theorem rich_highLink (hnc : nc ≤ 128) : ∀ p ∈ ({bwv HWn} : Set U64),
    wa (bL.mem SR (wa p 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE = wa p 4096#u64 := by
  intro p hp
  rw [Set.mem_singleton_iff.1 hp]
  have hh := vHW
  have v : (wa (bwv HWn) 4088#u64).val = HWn + 4088 := by
    rw [wa_lit (y := 4088#u64) (n := 4088) rfl (by omega), hh]
  rw [richMem (by show (wa (bwv HWn) 4088#u64).val % 8 = 0; rw [v]), richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    w1vFM_out (by omega), w1vM_wl v, waHW]
  rw [← (tabDesc_of (Or.inr rfl)).tab]
  unfold dTabA dAddrA
  first | rfl | (simp [vspace.ADDR_MASK, layout.PPTR_BASE]) | decide

/-- A word of the new block off the two descriptors is zero. -/
theorem rich_blk_zero (hnc : nc ≤ 128) {b : U64} (h1 : S2n ≤ b.val) (h2 : b.val < NEn) (h3 : b.val ≠ S2n)
    (h4 : b.val ≠ HWn + 4088) : bL.mem SR b = 0#u64 := by
  rw [richVs_eq (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (kb := kb) (ib := ib) hnc (Or.inr (Or.inr ⟨h1, h2⟩))]
  exact w1vM_zero h1 h2 h3 h4

theorem rich_s2w (n : U64) : 8 ≤ s1aTableWidth 1#u64 n (s1aTopShift 1#u64 n) := by
  have : 0 < 2 ^ (s1aIpaWidth n - s1aTopShift 1#u64 n) := by positivity
  unfold s1aTableWidth
  rw [if_pos rfl, if_pos rfl]
  omega

/-- `S1aRootSlots` at `w1r`. -/
theorem rich_rootSlots (hnc : nc ≤ 128) (P : BootLay1 kb ib nc) (n : U64) :
    S1aRootSlots bst (richOS kb ib nc) {bwv KTb} n SR := by
  have W := w1_rootSlots (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P {bwv KTb} n
  have vS : (bwv VSb).val = VSb := vVS
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx p m a cap o ho h8
    obtain ⟨rfl, -⟩ := rich_pml4 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx p m a cap
    have mem : bwv VSb ∈ w1Pt := Or.inl vVS
    have hpl : (bwv VSb).val ≠ PLb := by rw [vS]; norm_num
    rw [rich_mem_old hnc mem hpl (by omega)]
    rcases rich_cap_cases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with
      ⟨hxo, e⟩ | ⟨j, hj, -, e⟩ | ⟨j, hj, e⟩ | e | e | e
    · exact W.native x hxo _ m a (by rw [← e]; exact cap) o ho h8
    · rw [e] at cap; unfold newC at cap; split_ifs at cap <;> cases cap
    · rw [e] at cap; unfold vcC at cap; split_ifs at cap <;> cases cap
    · rw [e] at cap; cases cap
    · rw [e] at cap; cases cap
    · rw [e] at cap; cases cap
  · intro x hx p m a v cap o ho h8
    rcases rich_cap_cases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with
      ⟨hxo, e⟩ | ⟨j, hj, -, e⟩ | ⟨j, hj, e⟩ | e | e | e
    · rw [e] at cap
      exact ((rich_old_ptP (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hxo).2.2.1 p 0#u64 m a v cap).elim
    · rw [e] at cap; unfold newC at cap
      split_ifs at cap <;> first | (cases cap; done) | skip
      cases cap
      have o8 := rich_s2w n
      have v : (wa (bwv S2n) o).val = S2n + o.val := by
        rw [wadd_val (by rw [vS2]; omega), vS2]
      exact rich_blk_zero hnc (by omega) (by omega) (by omega) (by omega)
    · rw [e] at cap; unfold vcC at cap; split_ifs at cap <;> cases cap
    · rw [e] at cap; cases cap
    · rw [e] at cap; cases cap
    · rw [e] at cap; cases cap
  · intro x hx p m a cap o ho h8 h3
    rcases rich_cap_cases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with
      ⟨hxo, e⟩ | ⟨j, hj, -, e⟩ | ⟨j, hj, e⟩ | e | e | e
    · rw [e] at cap
      exact ((rich_old_ptP (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hxo).2.2.2 p m a cap).elim
    · rw [e] at cap
      obtain ⟨-, rfl⟩ := newC_hv cap
      have v : (wa (bwv HWn) o).val = HWn + o.val := by
        rw [wadd_val (by rw [vHW]; omega), vHW]
      rw [rich_blk_zero hnc (by omega) (by omega) (by omega) (by omega)] at h3
      exact absurd h3 (by decide)
    · rw [e] at cap; unfold vcC at cap; split_ifs at cap <;> cases cap
    · rw [e] at cap; cases cap
    · rw [e] at cap; cases cap
    · rw [e] at cap; cases cap
  · intro x hx p m a cap o ho h8
    rcases rich_cap_cases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with
      ⟨hxo, e⟩ | ⟨j, hj, -, e⟩ | ⟨j, hj, e⟩ | e | e | e
    · rw [e] at cap
      exact ((rich_old_ptP (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hxo).2.2.2 p m a cap).elim
    · rw [e] at cap
      obtain ⟨-, rfl⟩ := newC_hv cap
      rw [waHW]
      have v : (wa (bwv H1n) o).val = H1n + o.val := by
        rw [wadd_val (by rw [vH1]; unfold s1aHighUnused at ho; omega), vH1]
      unfold s1aHighUnused at ho
      exact rich_blk_zero hnc (by omega) (by omega) (by omega) (by omega)
    · rw [e] at cap; unfold vcC at cap; split_ifs at cap <;> cases cap
    · rw [e] at cap; cases cap
    · rw [e] at cap; cases cap
    · rw [e] at cap; cases cap

/-- The kernel table's words are zero at `w1r`. -/
theorem rich_kt_zero (hnc : nc ≤ 128) (P : BootLay1 kb ib nc) {o : U64} (ho : o.val < 4096) :
    bL.mem SR (wa (bwv KTb) o) = 0#u64 := by
  rw [rich_mem_pt hnc (Or.inr (Set.mem_singleton _)) (fun h => absurd h (by rw [vKT]; norm_num)) ho]
  exact w1M_kt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P ho

/-- `kernelClosed` at `w1r`. -/
theorem rich_kernelClosed (hnc : nc ≤ 128) (P : BootLay1 kb ib nc) (Lv : U64 → Nat) :
    ∀ t ∈ ({bwv KTb} : Set U64), Lv t < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (bL.mem SR (wa t o) &&& 3#u64) = 3#u64 →
      wa (bL.mem SR (wa t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ ({bwv KTb} : Set U64) := by
  intro t ht _ o ho _ edge
  rw [Set.mem_singleton_iff.1 ht, rich_kt_zero hnc P ho] at edge
  exact (and3z edge).elim

/-- `kernelTables` at `w1r`, for any `Tb` holding the kernel table. -/
theorem rich_kernelTables (Tb : Set U64) (h : bwv KTb ∈ Tb) :
    ({bwv KTb} : Set U64) ⊆ Tb ∧ ∀ t ∈ ({bwv KTb} : Set U64), KtH (richH kb ib nc) {bwv KTb} t = some (.other 12) :=
  ⟨fun t ht => by rw [Set.mem_singleton_iff.1 ht]; exact h, KtH.kt⟩

/-- `highFootprint` at `w1r`. -/
theorem rich_highFootprint : Gran ({bwv HWn} : Set U64) (fun _ => 13) ⊆ richPt := by
  rintro q ⟨p, hp, hq⟩
  rw [Set.mem_singleton_iff] at hp
  subst hp
  rcases hq with rfl | ⟨-, rfl⟩
  · simp [richPt]
  · rw [waHW]; simp [richPt]

/-- `S1aHiK` at `w1r` (the kernel table and the window header have no table descriptors). -/
theorem rich_hiK (hnc : nc ≤ 128) (P : BootLay1 kb ib nc) (KLv : U64 → Nat) :
    S1aHiK bst (richOS kb ib nc) {bwv KTb} KLv SR := by
  refine ⟨?_, ?_⟩
  · intro t ht _ o ho _ h3
    rw [Set.mem_singleton_iff.1 ht, rich_kt_zero hnc P ho] at h3
    exact (and3z h3).elim
  · intro y hy R m a cap o ho h8 h3
    have hR : R ∈ HvRt bst (richOS kb ib nc) SR := ⟨y, hy, m, a, cap⟩
    rw [← rich_highRoots (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P] at hR
    rw [Set.mem_singleton_iff.1 hR] at h3
    have v : (wa (bwv HWn) o).val = HWn + o.val := by
      rw [wadd_val (by rw [vHW]; omega), vHW]
    rw [rich_blk_zero hnc (by omega) (by omega) (by omega) (by omega)] at h3
    exact (and3z h3).elim

/-- `S1aKtUt` at `w1r`: the kernel table is apart from every Untyped (old caps, and the device Untyped). -/
theorem rich_ktUt (P : BootLay1 kb ib nc) : S1aKtUt bst (richOS kb ib nc) {bwv KTb} SR := by
  rw [S1aKtUt.iff_capInv]
  refine rich_capInv (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P ?_ ?_ ?_ ?_ ?_ ?_
  · exact (S1aKtUt.iff_capInv).1 (w1K_out (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).s1aKtUt
  · intro k _ p b i d h
    unfold newC at h
    split_ifs at h <;> cases h
  · intro k _ p b i d h
    unfold vcC at h
    split_ifs at h <;> cases h
  · intro p b i d h k hk
    rw [Set.mem_singleton_iff.1 hk]
    unfold devC at h
    cases h
    right
    rw [vDV, vKT]
    norm_num
  · intro p b i d h; cases h
  · intro p b i d h; unfold tvC at h; cases h

end r2b

end

end Fl4ProofsA64.P3.Wit
