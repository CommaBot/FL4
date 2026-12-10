/-
P3 (aarch64, A64 P7, line `rich`, R2 part 4): the ASID-pool facts of the rich `S1aR2Core` (`RootAgreement`).
-/
import Fl4ProofsA64.P3.A64WitRichR2B
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section r2c
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- A word of the kernel-state block reads the same at `w1r` as at `w1`. -/
theorem rich_mem_lo (P : BootLay1 kb ib nc) {b : U64} (hb : b.val + 8 ≤ kb.val + 788736) :
    bL.mem SR b = bL.mem S1 b := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  refine richMem_S1 (fun _ => ?_)
  rw [richFM_keep (b := b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  unfold w1vFM
  rw [if_neg (by omega), w1vM_keep (b := b) (by omega) (by omega) (by omega)]

/-- The ASID-table words at `w1r`. -/
theorem rich_asid_word (P : BootLay1 kb ib nc) (i : U64) (hi : i.val < 128) :
    bL.mem SR (wa kb (AtOff i)) = if i.val = 0 then bwv PLb else 0#u64 := by
  have hoff := AtOff.val_eq i
  rw [Nat.mod_eq_of_lt hi] at hoff
  have hk := P.w0.kbw
  have hkb := P.kbR
  have hv : (wa kb (AtOff i)).val = kb.val + (AtOff i).val := wadd_val (by omega)
  rw [rich_mem_lo P (by omega)]
  have := P.w0.kb64
  refine (w1S_m_val hv (by omega)).trans ?_
  by_cases e : i.val = 0
  · rw [if_pos e, w1M_ks P (o := 772352) (by omega) (by omega)]
    unfold ksW1
    rw [if_neg (by omega), if_pos rfl]
  · rw [if_neg e, w1M_ksOld P (by omega) hv (by omega) (by omega) (by omega)]
    have hal : Aligned (wa kb (AtOff i)) := by show (wa kb (AtOff i)).val % 8 = 0; omega
    exact (bootS_m hal).symm.trans (boot_asZero P.w0 _ (asW_at kb i))

/-- The ASID-pool page's words at `w1r`. -/
theorem rich_pool_word (hnc : nc ≤ 128) (P : BootLay1 kb ib nc) (o : U64) (ho : o.val < 4096) :
    bL.mem SR (wa (bwv PLb) o) =
      if o.val = 16 then bwv (S2n + 1) else if o.val = 24 then bwv (HWn + 2) else
      if o.val = 8 then bwv VSb else 0#u64 := by
  have hv := pgv vPL (by norm_num) ho
  by_cases e16 : o.val = 16
  · rw [richVs_eq hnc (Or.inl (by omega)), if_pos e16]
    unfold w1vM
    rw [if_pos (by omega)]
  by_cases e24 : o.val = 24
  · rw [richVs_eq hnc (Or.inr (Or.inl (by omega))), if_neg e16, if_pos e24]
    unfold w1vM
    rw [if_neg (by omega), if_pos (by omega)]
  have mem : bwv PLb ∈ w1Pt := Or.inr (Or.inl (bwv_val (by norm_num)))
  rw [rich_mem_pt hnc (Or.inl mem) (fun _ => ⟨e16, e24⟩) ho, if_neg e16, if_neg e24]
  have base : bL.mem S1 (wa (bwv PLb) o) = if o.val = 8 then bwv VSb else 0#u64 :=
    w1S_m_of (fun _ => (w1M_root P (o := 397312 + o.val) (by omega) (by omega)).trans (rootW_pl ho _)) (fun hna => by
      have : ¬ (wa (bwv PLb) o).val % 8 = 0 := hna
      rw [hv] at this
      rw [if_neg (by omega)])
  exact base

theorem rich_untag_s2 : (bwv (S2n + 1) &&& ~~~(3#u64)) = bwv S2n ∧ (bwv (S2n + 1) &&& 3#u64) = 1#u64 := by
  have un : (bwv (S2n + 1) &&& ~~~ vspace.ROOT_TAG) = bwv S2n := by simp only [vspace.ROOT_TAG]; rfl
  have tg : (bwv (S2n + 1) &&& vspace.ROOT_TAG) = 1#u64 := by
    simp only [vspace.ROOT_TAG]; rfl
  simp only [vspace.ROOT_TAG] at un tg
  exact ⟨un, tg⟩

theorem rich_untag_hw : (bwv (HWn + 2) &&& ~~~(3#u64)) = bwv HWn ∧ (bwv (HWn + 2) &&& 3#u64) = 2#u64 := by
  have un : (bwv (HWn + 2) &&& ~~~ vspace.ROOT_TAG) = bwv HWn := by simp only [vspace.ROOT_TAG]; rfl
  have tg : (bwv (HWn + 2) &&& vspace.ROOT_TAG) = 2#u64 := by
    simp only [vspace.ROOT_TAG]; rfl
  simp only [vspace.ROOT_TAG] at un tg
  exact ⟨un, tg⟩

/-- A mapped-root cap of `richOS` is an old native root, the Stage-2 root (ASID 2) or the window (ASID 3). -/
theorem rich_mapped (P : BootLay1 kb ib nc) {x root a tag : U64} (hx : x ∈ richOS kb ib nc)
    (h : MappedAsidRoot (capA bst SR x) root a tag) :
    (x ∈ w1OS kb ib nc ∧ capA bst SR x = capA bst S1 x ∧ root ∈ w1Pt) ∨
      (root = bwv S2n ∧ a = 2#u64 ∧ tag = 1#u64) ∨ (root = bwv HWn ∧ a = 3#u64 ∧ tag = 2#u64) := by
  rcases rich_cap_cases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with
    ⟨hxo, e⟩ | ⟨j, hj, -, e⟩ | ⟨j, hj, e⟩ | e | e | e
  · refine Or.inl ⟨hxo, e, ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := rich_old_ptP (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hxo
    rw [e] at h
    rcases h with ⟨_, c⟩ | ⟨_, va, c⟩ | ⟨_, c⟩
    · exact a2 _ _ _ c
    · exact (a3 _ _ _ _ _ c).elim
    · exact (a4 _ _ _ c).elim
  · rw [e] at h
    rcases h with ⟨ht, c⟩ | ⟨ht, va, c⟩ | ⟨ht, c⟩ <;> interval_cases j <;>
      first
      | (exfalso; revert c; simp [newC]; done)
      | skip
    · have c' : (capability.Cap.Ept (bwv S2n) 0#u64 true 2#u64 0#u64) = .Ept root 0#u64 true a va := c
      cases c'
      exact Or.inr (Or.inl ⟨rfl, rfl, ht⟩)
    · have c' : (capability.Cap.HighVSpace (bwv HWn) true 3#u64) = .HighVSpace root true a := c
      cases c'
      exact Or.inr (Or.inr ⟨rfl, rfl, ht⟩)
  · rw [e] at h
    rcases h with ⟨_, c⟩ | ⟨_, va, c⟩ | ⟨_, c⟩ <;> (exfalso; revert c; unfold vcC; split_ifs <;> intro c <;> cases c)
  · rw [e] at h
    rcases h with ⟨_, c⟩ | ⟨_, va, c⟩ | ⟨_, c⟩ <;> simp [devC] at c
  · rw [e] at h
    rcases h with ⟨_, c⟩ | ⟨_, va, c⟩ | ⟨_, c⟩ <;> simp at c
  · rw [e] at h
    rcases h with ⟨_, c⟩ | ⟨_, va, c⟩ | ⟨_, c⟩ <;> simp [tvC] at c

theorem rich_s2_ne_pt : bwv S2n ∉ w1Pt ∧ bwv HWn ∉ w1Pt := by
  constructor
  · intro h
    have h' : (bwv S2n).val = VSb ∨ (bwv S2n).val = PLb ∨ (bwv S2n).val = L1b ∨ (bwv S2n).val = L2b ∨
      (bwv S2n).val = L3b := h
    rw [vS2] at h'
    norm_num at h'
  · intro h
    have h' : (bwv HWn).val = VSb ∨ (bwv HWn).val = PLb ∨ (bwv HWn).val = L1b ∨ (bwv HWn).val = L2b ∨
      (bwv HWn).val = L3b := h
    rw [vHW] at h'
    norm_num at h'

/-- `RootAgreement` at `w1r`, over every pool. -/
theorem rich_rootAgreement (hnc : nc ≤ 128) (P : BootLay1 kb ib nc) :
    RootAgreement bst (richOS kb ib nc) Set.univ SR where
  backed asid raw h := by
    obtain ⟨i, o, hi, ho, h8, ha, pool, hp, ht, hw, hne⟩ := h
    change bL.mem SR (wa kb (AtOff i)) = pool at ht
    obtain ⟨_, _, _, _, _, _, hpool⟩ := hp
    have hi0 : i.val = 0 := by
      by_contra hne'
      have hz := rich_asid_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P i hi
      rw [if_neg hne'] at hz
      exact hpool (ht.symm.trans hz)
    have hpl : pool = bwv PLb := by
      rw [← ht, rich_asid_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P i hi, if_pos hi0]
    change bL.mem SR (wa pool o) = raw at hw
    rw [hpl, rich_pool_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P o ho] at hw
    have h128 := P.w0.nc128
    by_cases e16 : o.val = 16
    · rw [if_pos e16] at hw
      subst hw
      have ea : asid = 2#u64 := UScalar.eq_of_val_eq (by rw [ha, hi0, e16]; rfl)
      refine ⟨rsR (53 + nc + 0), Or.inl (rsR_os (by omega)), ?_⟩
      rw [capR_newR (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (by norm_num), ea,
        rich_untag_s2.1, rich_untag_s2.2]
      exact Or.inr (Or.inl ⟨rfl, 0#u64, rfl⟩)
    by_cases e24 : o.val = 24
    · rw [if_neg e16, if_pos e24] at hw
      subst hw
      have ea : asid = 3#u64 := UScalar.eq_of_val_eq (by rw [ha, hi0, e24]; rfl)
      refine ⟨rsR (53 + nc + 1), Or.inl (rsR_os (by omega)), ?_⟩
      rw [capR_newR (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (by norm_num), ea,
        rich_untag_hw.1, rich_untag_hw.2]
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    by_cases e8 : o.val = 8
    · rw [if_neg e16, if_neg e24, if_pos e8] at hw
      subst hw
      have ea : asid = 1#u64 := UScalar.eq_of_val_eq (by rw [ha, hi0, e8]; rfl)
      obtain ⟨hy, hc⟩ := w1_slotCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 3) (by omega)
      refine ⟨_, Or.inl hy, ?_⟩
      rw [rich_cap_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy (by rw [hc, cap3]; intro c; cases c),
        hc, cap3, ea]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [if_neg e16, if_neg e24, if_neg e8] at hw
      exact (hne hw.symm).elim
  agree x hx y hy root a b tag tag' cx cy := by
    have W := (w1_rootAgreement (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).agree
    have nS := (rich_s2_ne_pt).1
    have nH := (rich_s2_ne_pt).2
    have hSH : bwv S2n ≠ bwv HWn := fun e => by
      have := congrArg (fun x : U64 => x.val) e; simp only [vS2, vHW] at this; omega
    rcases rich_mapped (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx cx with
      ⟨hxo, ex, rx⟩ | ⟨rx, ax, -⟩ | ⟨rx, ax, -⟩ <;>
    rcases rich_mapped (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy cy with
      ⟨hyo, ey, ry⟩ | ⟨ry, ay, -⟩ | ⟨ry, ay, -⟩
    · rw [ex] at cx; rw [ey] at cy
      exact W x hxo y hyo root a b tag tag' cx cy
    · exact absurd (ry ▸ rx) nS
    · exact absurd (ry ▸ rx) nH
    · exact absurd (rx ▸ ry) nS
    · rw [ax, ay]
    · exact absurd (rx.symm.trans ry) hSH
    · exact absurd (rx ▸ ry) nH
    · exact absurd (rx.symm.trans ry) (Ne.symm hSH)
    · rw [ax, ay]

end r2c

end

end Fl4ProofsA64.P3.Wit
