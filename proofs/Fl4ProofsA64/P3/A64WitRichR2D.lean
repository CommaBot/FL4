/-
P3 (aarch64, A64 P7, line `rich`, R2 part 6): the typing, heap, placement and path fields of `rich_J7R2A`
(`VsTyR` / `S2TyR` / `TeH` / `place` / `paths`), over the shared sets of `A64WitRichR2Par`.
-/
import Fl4ProofsA64.P3.A64WitRichR2Par
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section r2d
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

theorem t2_ne_s2 : bwv T2n ≠ bwv S2n := fun e => by
  have := congrArg (fun x : U64 => x.val) e
  simp only [vS2, vT2] at this; omega

/-- `TeH` at `w1r` over `richTe`. -/
theorem rich_teH (n : U64) (hn : n.val ≤ 42) :
    TeH (KtH (richH kb ib nc) {bwv KTb}) richTe richRe richBits n := by
  obtain ⟨n2, -, n3, -⟩ := new_ne_kt
  have s3 : s2lv n = 3 := by unfold s2lv; simp [hn]
  rintro p (rfl | rfl)
  · refine ⟨?_, fun _ => ?_⟩
    · simp only [richBits, if_pos rfl]; exact rich_KtH_new n2 rich_S2
    · simp [richBits]
  · refine ⟨?_, fun h => ?_⟩
    · simp only [richBits, if_neg t2_ne_s2]; exact rich_KtH_new n3 rich_T2
    · simp [richRe, t2_ne_s2, s3] at h


local notation "SR" => richS kb ib nc r now mt sl uw

/-- The only active ASID pool at `w1r` is the pool page. -/
theorem rich_active_pool (P : BootLay1 kb ib nc) {pool : U64} (hp : pool ∈ PoolSet bst Set.univ SR) :
    pool = bwv PLb := by
  obtain ⟨_, o, h1, h2, h8, hm, hn⟩ := hp
  change bL.mem SR (wa kb o) = pool at hm
  have hk := P.w0.kbw
  have hkb := P.kbR
  have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
  rw [rich_mem_lo P (by omega)] at hm
  exact hm.symm.trans (w1_tab P _ ⟨o, h1, h2, h8, rfl⟩ (fun hz => hn (hm.symm.trans hz)))

/-- A word of the new block is zero except the two table descriptors. -/
theorem rich_new_word (hnc : nc ≤ 128) {b : U64} (h1 : S2n ≤ b.val) (h2 : b.val < NEn) :
    bL.mem SR b = if b.val = S2n then bwv (tabE T2n) else if b.val = HWn + 4088 then bwv (tabE H1n) else 0#u64 := by
  rw [richVs_eq hnc (Or.inr (Or.inr ⟨h1, h2⟩))]
  unfold w1vM
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]

/-- `S2TyR` at `w1r` over the active pool, the window header and `richTe`. -/
theorem rich_stage2 (hnc : nc ≤ 128) (P : BootLay1 kb ib nc) (n : U64) (hn : n.val ≤ 42) :
    S2TyR bst n (PoolSet bst Set.univ SR) {bwv HWn} richTe richRe richBits SR where
  tag p hp o ho h8 nz := by
    have pl := rich_active_pool (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp
    subst pl
    have hw := rich_pool_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P o ho
    have s3 : s2lv n = 3 := by unfold s2lv; simp [hn]
    have s13 : s2rb n = 13 := by unfold s2rb; simp [hn]
    by_cases e16 : o.val = 16
    · have w : bL.mem SR (wa (bwv PLb) o) = bwv (S2n + 1) := by rw [hw, if_pos e16]
      refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)
      · show (bL.mem SR (wa (bwv PLb) o) &&& 3#u64) = 1#u64
        rw [w]; exact rich_untag_s2.2
      · show (bL.mem SR (wa (bwv PLb) o) &&& ~~~3#u64) ∈ richTe
        rw [w, rich_untag_s2.1]; simp [richTe]
      · show richRe (bL.mem SR (wa (bwv PLb) o) &&& ~~~3#u64) + 1 = s2lv n
        rw [w, rich_untag_s2.1]; simp [richRe, s3]
      · show s2rb n ≤ richBits (bL.mem SR (wa (bwv PLb) o) &&& ~~~3#u64)
        rw [w, rich_untag_s2.1]; simp [richBits, s13]
    by_cases e24 : o.val = 24
    · have w : bL.mem SR (wa (bwv PLb) o) = bwv (HWn + 2) := by rw [hw, if_neg e16, if_pos e24]
      refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · show (bL.mem SR (wa (bwv PLb) o) &&& 3#u64) = 2#u64
        rw [w]; exact rich_untag_hw.2
      · show (bL.mem SR (wa (bwv PLb) o) &&& ~~~3#u64) ∈ ({bwv HWn} : Set U64)
        rw [w, rich_untag_hw.1]; rfl
    by_cases e8 : o.val = 8
    · have w : bL.mem SR (wa (bwv PLb) o) = bwv VSb := by rw [hw, if_neg e16, if_neg e24, if_pos e8]
      refine Or.inl ⟨?_, ?_⟩
      · show (bL.mem SR (wa (bwv PLb) o) &&& 3#u64) = 0#u64
        rw [w]; rfl
      · show bL.mem SR (wa (bwv PLb) o) ∉ ({bwv HWn} : Set U64)
        rw [w]
        intro e
        have e' := congrArg (fun x : U64 => x.val) (Set.mem_singleton_iff.1 e)
        simp only [vVS, vHW] at e'
        omega
    · have w : bL.mem SR (wa (bwv PLb) o) = 0#u64 := by rw [hw, if_neg e16, if_neg e24, if_neg e8]
      exact absurd w nz
  hi R hR := by
    rw [Set.mem_singleton_iff.1 hR]
    exact rich_hw_511 hnc
  desc p hp _ hRe o ho h8 h3 := by
    have h3' : (bL.mem SR (wa p o) &&& 3#u64) = 3#u64 := h3
    have hm : ept.ADDR_MASK = 281474976706560#u64 := by unfold ept.ADDR_MASK; rfl
    have hpp : layout.PPTR_BASE = 18446603336221196288#u64 := by unfold layout.PPTR_BASE; rfl
    rcases hp with rfl | rfl
    · have ho' : o.val < 8192 := by
        have := ho; simp [richBits] at this; omega
      have hv : (wa (bwv S2n) o).val = S2n + o.val := by
        rw [wa_val_lt' (by rw [vS2]; omega), vS2]
      rw [rich_new_word hnc (by omega) (by omega)] at h3'
      by_cases e0 : o.val = 0
      · rw [if_pos (by omega)] at h3'
        have hw : bL.mem SR (wa (bwv S2n) o) = bwv (tabE T2n) := by
          rw [rich_new_word hnc (by omega) (by omega), if_pos (by omega)]
        show wa (bL.mem SR (wa (bwv S2n) o) &&& ept.ADDR_MASK) layout.PPTR_BASE ∈ richTe ∧
          richRe (wa (bL.mem SR (wa (bwv S2n) o) &&& ept.ADDR_MASK) layout.PPTR_BASE) + 1 = richRe (bwv S2n)
        rw [hw, hm, hpp]
        have tb := (tabDesc_of (t := T2n) (Or.inl rfl)).tab
        unfold dTabA dAddrA at tb
        rw [tb]
        exact ⟨by simp [richTe], by simp [richRe, t2_ne_s2]⟩
      · rw [if_neg (by omega), if_neg (by omega)] at h3'
        exact (and3z h3').elim
    · have ho' : o.val < 4096 := by
        have := ho; simp [richBits, t2_ne_s2] at this; omega
      have hv : (wa (bwv T2n) o).val = T2n + o.val := by
        rw [wa_val_lt' (by rw [vT2]; omega), vT2]
      rw [rich_new_word hnc (by omega) (by omega), if_neg (by omega), if_neg (by omega)] at h3'
      exact (and3z h3').elim

end r2d

end

end Fl4ProofsA64.P3.Wit
