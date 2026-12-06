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
local notation "S1" => w1S kb ib nc r now mt sl uw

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

theorem richLv_old {q : U64} (h : q ∈ insert (bwv KTb) w1Tb) : richLv q = Function.update w1Lv (bwv KTb) 1 q := by
  have hq : q.val = KTb ∨ q.val = VSb ∨ q.val = L1b ∨ q.val = L2b ∨ q.val = L3b := by
    rcases h with rfl | h
    · exact Or.inl vKT
    · exact Or.inr h
  have nH : q ≠ bwv HWn := fun e => by
    have := congrArg (fun x : U64 => x.val) e; simp only [vHW] at this; omega
  have nH1 : q ≠ wa (bwv HWn) 4096#u64 := fun e => by
    rw [waHW] at e
    have := congrArg (fun x : U64 => x.val) e; simp only [vH1] at this; omega
  unfold richLv
  rw [Function.update_of_ne nH, Function.update_of_ne nH1]

theorem richLv_hw : richLv (bwv HWn) = 0 := by
  unfold richLv; simp

theorem richLv_h1 : richLv (bwv H1n) = 1 := by
  have n : bwv H1n ≠ bwv HWn := fun e => by
    have := congrArg (fun x : U64 => x.val) e; simp only [vH1, vHW] at this; omega
  unfold richLv
  rw [waHW, Function.update_of_ne n, Function.update_self]

theorem rich_h1_mem : bwv H1n ∈ richTb := by
  unfold richTb; rw [waHW]; exact Or.inr (Or.inl rfl)

theorem rich_hw_mem : bwv HWn ∈ richTb := by
  unfold richTb; exact Or.inl rfl

theorem rich_pool_mem (P : BootLay1 kb ib nc) : bwv PLb ∈ PoolSet bst Set.univ SR := by
  have ht : bL.mem SR (wa kb (AtOff 0#u64)) = bwv PLb := by
    rw [rich_asid_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P _ (by simp)]
    simp
  have ⟨lo, hi, al⟩ := AtOff.v 0#u64
  exact ⟨trivial, AtOff 0#u64, lo, hi, al, ht, by decide⟩

/-- `VsTyR` at `w1r` over the active pool and `richTb` / `richLv`. -/
theorem rich_stage1 (hnc : nc ≤ 128) (P : BootLay1 kb ib nc) :
    VsTyR bst kb (PoolSet bst Set.univ SR) ∅ richTb richLv SR where
  tbl o h1 h2 h8 nz := by
    have hk := P.w0.kbw
    have hkb := P.kbR
    have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    have hm : bL.mem SR (wa kb o) = bL.mem S1 (wa kb o) := rich_mem_lo P (by omega)
    have nz' : bL.mem S1 (wa kb o) ≠ 0#u64 := fun h => nz (hm.trans h)
    have e := w1_tab P _ ⟨o, h1, h2, h8, rfl⟩ nz'
    show bL.mem SR (wa kb o) ∈ PoolSet bst Set.univ SR
    rw [hm, e]
    exact rich_pool_mem (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  pool p hp o ho h8 nz := by
    have pl := rich_active_pool (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp
    subst pl
    have hw := rich_pool_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P o ho
    by_cases e16 : o.val = 16
    · have w : bL.mem SR (wa (bwv PLb) o) = bwv (S2n + 1) := by rw [hw, if_pos e16]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h' : (bL.mem SR (wa (bwv PLb) o) &&& 3#u64) = 0#u64 := h
        rw [w, rich_untag_s2.2] at h'
        exact absurd h' (by decide)
      · have h' : (bL.mem SR (wa (bwv PLb) o) &&& 3#u64) = 2#u64 := h
        rw [w, rich_untag_s2.2] at h'
        exact absurd h' (by decide)
    by_cases e24 : o.val = 24
    · have w : bL.mem SR (wa (bwv PLb) o) = bwv (HWn + 2) := by rw [hw, if_neg e16, if_pos e24]
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · have h' : (bL.mem SR (wa (bwv PLb) o) &&& 3#u64) = 0#u64 := h
        rw [w, rich_untag_hw.2] at h'
        exact absurd h' (by decide)
      · show (bL.mem SR (wa (bwv PLb) o) &&& ~~~3#u64) ∈ richTb ∧
          richLv (bL.mem SR (wa (bwv PLb) o) &&& ~~~3#u64) = 0
        rw [w, rich_untag_hw.1]
        exact ⟨rich_hw_mem, richLv_hw⟩
    by_cases e8 : o.val = 8
    · have w : bL.mem SR (wa (bwv PLb) o) = bwv VSb := by rw [hw, if_neg e16, if_neg e24, if_pos e8]
      have vs : bwv VSb ∈ w1Tb := Or.inl vVS
      refine ⟨fun _ => ?_, fun h => ?_⟩
      · show bL.mem SR (wa (bwv PLb) o) ∈ richTb ∧ richLv (bL.mem SR (wa (bwv PLb) o)) = 0
        rw [w]
        refine ⟨Or.inr (Or.inr (Or.inr vs)), ?_⟩
        rw [richLv_old (Or.inr vs), Function.update_of_ne (fun e => by
          have := congrArg (fun x : U64 => x.val) e; simp only [vVS, vKT] at this; omega)]
        simp only [w1Lv, vVS]; norm_num
      · have h' : (bL.mem SR (wa (bwv PLb) o) &&& 3#u64) = 2#u64 := h
        rw [w] at h'
        exact absurd h' (by decide)
    · have w : bL.mem SR (wa (bwv PLb) o) = 0#u64 := by rw [hw, if_neg e16, if_neg e24, if_neg e8]
      exact absurd w nz
  desc p hp _ hlt o ho h8 h3 := by
    have hv0 : ∀ q : U64, (q.val = HWn ∨ q.val = H1n) → (wa q o).val = q.val + o.val :=
      fun q hq => wa_val_lt' (by omega)
    rcases hp with rfl | rfl | rfl | hp
    · have h3' : (bL.mem SR (wa (bwv HWn) o) &&& 3#u64) = 3#u64 := h3
      have hv := hv0 (bwv HWn) (Or.inl vHW)
      rw [vHW] at hv
      have hw := rich_new_word (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc
        (b := wa (bwv HWn) o) (by omega) (by omega)
      by_cases e : o.val = 4088
      · rw [if_neg (by omega), if_pos (by omega)] at hw
        have hm : vspace.ADDR_MASK = 281474976706560#u64 := by unfold vspace.ADDR_MASK; rfl
        have hpp : layout.PPTR_BASE = 18446603336221196288#u64 := by unfold layout.PPTR_BASE; rfl
        show wa (bL.mem SR (wa (bwv HWn) o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ richTb ∧
          richLv (wa (bL.mem SR (wa (bwv HWn) o) &&& vspace.ADDR_MASK) layout.PPTR_BASE) = richLv (bwv HWn) + 1
        rw [hw, hm, hpp]
        have tb := (tabDesc_of (t := H1n) (Or.inr rfl)).tab
        unfold dTabA dAddrA at tb
        rw [tb, richLv_hw, richLv_h1]
        exact ⟨rich_h1_mem, rfl⟩
      · rw [hw, if_neg (by omega), if_neg (by omega)] at h3'
        exact (and3z h3').elim
    · have h3' : (bL.mem SR (wa (wa (bwv HWn) 4096#u64) o) &&& 3#u64) = 3#u64 := h3
      rw [waHW] at h3'
      have hv := hv0 (bwv H1n) (Or.inr vH1)
      rw [vH1] at hv
      rw [rich_new_word (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc
        (b := wa (bwv H1n) o) (by omega) (by omega), if_neg (by omega), if_neg (by omega)] at h3'
      exact (and3z h3').elim
    · have h3' : (bL.mem SR (wa (bwv KTb) o) &&& 3#u64) = 3#u64 := h3
      rw [rich_kt_zero (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P ho] at h3'
      exact (and3z h3').elim
    · have hpt : p ∈ w1Pt := by
        rcases hp with e | e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inr (Or.inl e))
        · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
      have hpl : p.val ≠ PLb := by
        rcases hp with e | e | e | e <;> rw [e] <;> norm_num
      have hm := rich_mem_old (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc hpt hpl ho
      have hlt' : Function.update w1Lv (bwv KTb) 1 p < 3 := by
        rw [← richLv_old (Or.inr hp)]; exact hlt
      have h3' : (bL.mem S1 (wa p o) &&& 3#u64) = 3#u64 := by rw [← hm]; exact h3
      obtain ⟨m1, m2⟩ := (w1K_vs (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).1.desc p
        (Or.inr hp) hlt' o ho h8 h3'
      show wa (bL.mem SR (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ richTb ∧
        richLv (wa (bL.mem SR (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE) = richLv p + 1
      rw [hm]
      refine ⟨Or.inr (Or.inr m1), ?_⟩
      rw [richLv_old m1, richLv_old (Or.inr hp)]
      exact m2

theorem w1Tb_sub {q : U64} (h : q ∈ w1Tb) : q ∈ w1Pt := by
  rcases h with e | e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr e)))

/-- A page entirely below the window, or the window's link page, has no word at the window's header link word. -/
theorem hw_off_ne {t : U64} (ht : t.val + 4096 ≤ HWn ∨ t.val = H1n) {o : U64} (ho : o.val < 4096) :
    wa t o ≠ wa (bwv HWn) 4088#u64 := fun e => by
  have h1 : (wa t o).val = t.val + o.val := wa_val_lt' (by omega)
  have h2 : (wa (bwv HWn) 4088#u64).val = HWn + 4088 := by
    rw [wa_lit (y := 4088#u64) (n := 4088) rfl (by rw [vHW]; omega), vHW]
  have := congrArg (fun x : U64 => x.val) e
  simp only [h1, h2] at this
  omega

theorem w1Pt_below {q : U64} (h : q ∈ w1Pt) : q.val + 4096 ≤ HWn := by
  rcases h with e | e | e | e | e <;> omega

/-- `S1aR2Place` at `w1r`. -/
theorem rich_place (hnc : nc ≤ 128) (P : BootLay1 kb ib nc) :
    S1aR2Place richPt (PoolSet bst Set.univ SR) richTb {bwv HWn} richTe richLv richBits kb where
  pools q hq := by
    have := rich_active_pool (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hq
    rw [this]
    exact Or.inl (Or.inl (Or.inr (Or.inl (bwv_val (by norm_num)))))
  tables q hq := by
    rcases hq with rfl | rfl | rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [waHW]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl (w1Tb_sub hq))
  granules q hq := by
    obtain ⟨p, hp, hq⟩ := hq
    rcases hp with rfl | rfl
    · rcases hq with rfl | ⟨-, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · rw [wa_s2]; exact Or.inr (Or.inr (Or.inl rfl))
    · rcases hq with rfl | ⟨h, -⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · simp [richBits, t2_ne_s2] at h
  high :=
    ⟨fun R hR => by rw [Set.mem_singleton_iff.1 hR]; exact rich_hw_mem,
     fun R hR => by rw [Set.mem_singleton_iff.1 hR]; exact richLv_hw,
     fun t ht o ho h8 R hR e => by
       rw [Set.mem_singleton_iff.1 hR] at e ⊢
       rcases ht with rfl | rfl | rfl | ht
       · rfl
       · rw [waHW] at e
         exact (hw_off_ne (Or.inr vH1) ho e).elim
       · exact (hw_off_ne (Or.inl (by rw [vKT]; omega)) ho e).elim
       · exact (hw_off_ne (Or.inl (w1Pt_below (w1Tb_sub ht))) ho e).elim,
     fun q hq o ho h8 R hR e => by
       have pl := rich_active_pool (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hq
       subst pl
       rw [Set.mem_singleton_iff.1 hR] at e
       exact hw_off_ne (Or.inl (by rw [vPL]; omega)) ho e,
     fun R hR => by
       rw [Set.mem_singleton_iff.1 hR]
       rintro ⟨o, h1, h2, h8, e⟩
       have hk := P.w0.kbw
       have hkb := P.kbR
       have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
       have h2' : (wa (bwv HWn) 4088#u64).val = HWn + 4088 := by
         rw [wa_lit (y := 4088#u64) (n := 4088) rfl (by rw [vHW]; omega), vHW]
       have := congrArg (fun x : U64 => x.val) e
       simp only [hv, h2'] at this
       omega⟩
  stage2 :=
    ⟨fun p hp => by
       rcases hp with rfl | rfl
       · right; simp [richBits]
       · left; simp [richBits, t2_ne_s2],
     fun p hp => by
       rcases hp with rfl | rfl
       · simp only [richBits, if_pos rfl, vS2]; norm_num
       · simp only [richBits, if_neg t2_ne_s2, vT2]; norm_num,
     fun b hb R hR e => by
       obtain ⟨p, hp, o, ho, h8, rfl⟩ := hb
       rw [Set.mem_singleton_iff.1 hR] at e
       have h2' : (wa (bwv HWn) 4088#u64).val = HWn + 4088 := by
         rw [wa_lit (y := 4088#u64) (n := 4088) rfl (by rw [vHW]; omega), vHW]
       have := congrArg (fun x : U64 => x.val) e
       rcases hp with rfl | rfl
       · have ho' : o.val < 8192 := by
           have := ho; simp [richBits] at this; omega
         have h1 : (wa (bwv S2n) o).val = S2n + o.val := by
           rw [wa_val_lt' (by rw [vS2]; omega), vS2]
         simp only [h1, h2'] at this
         omega
       · have ho' : o.val < 4096 := by
           have := ho; simp [richBits, t2_ne_s2] at this; omega
         have h1 : (wa (bwv T2n) o).val = T2n + o.val := by
           rw [wa_val_lt' (by rw [vT2]; omega), vT2]
         simp only [h1, h2'] at this
         omega⟩

/-- An active ASID root of `richS` is the old native root (ASID 1), the Stage-2 root (2) or the window (3). -/
theorem rich_entry (hnc : nc ≤ 128) (P : BootLay1 kb ib nc) {a raw : U64}
    (h : ActiveAsidRoot bst Set.univ SR a raw) :
    (a = 1#u64 ∧ raw = bwv VSb) ∨ (a = 2#u64 ∧ raw = bwv (S2n + 1)) ∨ (a = 3#u64 ∧ raw = bwv (HWn + 2)) := by
  obtain ⟨i, o, hi, ho, h8, ha, pool, hp, ht, hw, hne⟩ := h
  have hpl : pool = bwv PLb := rich_active_pool (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp
  have hi0 : i.val = 0 := by
    by_contra hne'
    have hz := rich_asid_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P i hi
    rw [if_neg hne'] at hz
    obtain ⟨_, _, _, _, _, _, hpool⟩ := hp
    change bL.mem SR (wa kb (AtOff i)) = pool at ht
    exact hpool (ht.symm.trans hz)
  change bL.mem SR (wa pool o) = raw at hw
  rw [hpl, rich_pool_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P o ho] at hw
  by_cases e16 : o.val = 16
  · rw [if_pos e16] at hw
    exact Or.inr (Or.inl ⟨UScalar.eq_of_val_eq (by rw [ha, hi0, e16]; rfl), hw.symm⟩)
  by_cases e24 : o.val = 24
  · rw [if_neg e16, if_pos e24] at hw
    exact Or.inr (Or.inr ⟨UScalar.eq_of_val_eq (by rw [ha, hi0, e24]; rfl), hw.symm⟩)
  by_cases e8 : o.val = 8
  · rw [if_neg e16, if_neg e24, if_pos e8] at hw
    exact Or.inl ⟨UScalar.eq_of_val_eq (by rw [ha, hi0, e8]; rfl), hw.symm⟩
  · rw [if_neg e16, if_neg e24, if_neg e8] at hw
    exact (hne hw.symm).elim

omit kb ib r now mt sl uw in
/-- The shapes of every `S1aPath` over `richS` (`n.val ≤ 42`). -/
def RichPath (tag a : U64) (shift vaBase : Nat) (t : U64) : Prop :=
  (tag = 0#u64 ∧ a = 1#u64 ∧ W1Path shift vaBase t) ∨
    (tag = 2#u64 ∧ a = 3#u64 ∧ shift = 30 ∧ vaBase = 2 ^ 64 - 2 ^ 39 ∧ t = bwv H1n) ∨
    (tag = 1#u64 ∧ a = 2#u64 ∧ vaBase = 0 ∧ ((shift = 30 ∧ t = bwv S2n) ∨ (shift = 21 ∧ t = bwv T2n)))

theorem wa_hw88 : wa (bwv HWn) 4088#u64 = bwv (HWn + 4088) := by
  apply UScalar.eq_of_val_eq
  rw [wa_lit (y := 4088#u64) (n := 4088) rfl (by rw [vHW]; omega), vHW]
  exact (bwv_val (by norm_num)).symm

theorem rich_hw_word (hnc : nc ≤ 128) :
    bL.mem SR (wa (bwv HWn) 4088#u64) = bwv (tabE H1n) := by
  rw [wa_hw88, rich_new_word hnc (by rw [bwv_val (by norm_num)]; omega) (by rw [bwv_val (by norm_num)]; omega),
    if_neg (by rw [bwv_val (by norm_num)]; omega), if_pos (by rw [bwv_val (by norm_num)])]

theorem rich_old_mem (hnc : nc ≤ 128) {p o : U64} (hp : p ∈ w1Tb) (hne : p.val ≠ PLb) (ho : o.val < 4096) :
    bL.mem SR (wa p o) = bL.mem S1 (wa p o) :=
  rich_mem_pt hnc (Or.inl (w1Tb_sub hp)) (fun h => absurd h hne) ho

theorem rich_path (hnc : nc ≤ 128) (P : BootLay1 kb ib nc) {tag a t n : U64} {shift vaBase : Nat}
    (hn : n.val ≤ 42) (path : S1aPath bst Set.univ n SR tag a shift vaBase t) :
    RichPath tag a shift vaBase t := by
  induction path with
  | native entry tg =>
    rcases rich_entry (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P entry with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · rw [rich_untag_s2.2] at tg; exact absurd tg (by decide)
    · rw [rich_untag_hw.2] at tg; exact absurd tg (by decide)
  | high entry tg _ =>
    rcases rich_entry (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P entry with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd tg (by decide : (bwv VSb &&& 3#u64) ≠ 2#u64)
    · rw [rich_untag_s2.2] at tg; exact absurd tg (by decide)
    · refine Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, ?_⟩)
      change wa (bL.mem SR (wa (bwv (HWn + 2) &&& ~~~3#u64) 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE = _
      rw [rich_untag_hw.1, rich_hw_word hnc]
      unfold vspace.ADDR_MASK layout.PPTR_BASE; rfl
  | stage2 entry tg =>
    rcases rich_entry (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P entry with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd tg (by decide : (bwv VSb &&& 3#u64) ≠ 1#u64)
    · have top : s1aTopShift 1#u64 n = 30 := by unfold s1aTopShift; simp [hn]
      rw [rich_untag_s2.1, top]
      exact Or.inr (Or.inr ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)
    · rw [rich_untag_hw.2] at tg; exact absurd tg (by decide)
  | @child tag a t o shift vaBase _ level width al range descriptor ih =>
    rcases ih with ⟨rfl, rfl, old⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, s2⟩
    · rcases old with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have ho : o.val < 4096 := by
          simp [s1aTableWidth, s1aTopShift] at width
          omega
        change (bL.mem SR (wa (bwv VSb) o) &&& 3#u64) = 3#u64 at descriptor
        rw [rich_old_mem hnc (Or.inl vVS) (by rw [vVS]; omega) ho, w1_desc0 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P o ho] at descriptor ⊢
        by_cases e : o.val = 0
        · rw [if_pos e, tabE1, e]
          exact Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
        · rw [if_neg e] at descriptor
          exact (and3z descriptor).elim
      · have ho : o.val < 4096 := by
          simp [s1aTableWidth, s1aTopShift] at width
          omega
        change (bL.mem SR (wa (bwv L1b) o) &&& 3#u64) = 3#u64 at descriptor
        rw [rich_old_mem hnc (Or.inr (Or.inl vL1)) (by rw [vL1]; omega) ho, w1_desc1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P o ho] at descriptor ⊢
        by_cases e : o.val = 0
        · rw [if_pos e, tabE2, e]
          exact Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
        · rw [if_neg e] at descriptor
          exact (and3z descriptor).elim
      · have ho : o.val < 4096 := by
          simp [s1aTableWidth, s1aTopShift] at width
          omega
        change (bL.mem SR (wa (bwv L2b) o) &&& 3#u64) = 3#u64 at descriptor
        rw [rich_old_mem hnc (Or.inr (Or.inr (Or.inl vL2))) (by rw [vL2]; omega) ho, w1_desc2 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P o ho] at descriptor ⊢
        by_cases e : o.val = 16
        · rw [if_pos e, tabE3, e]
          exact Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
        · rw [if_neg e] at descriptor
          exact (and3z descriptor).elim
      · omega
    · have ho : o.val < 4096 := by
        simp [s1aTableWidth, s1aTopShift] at width
        omega
      change (bL.mem SR (wa (bwv H1n) o) &&& 3#u64) = 3#u64 at descriptor
      have hv : (wa (bwv H1n) o).val = H1n + o.val := by
        rw [wa_val_lt' (by rw [vH1]; omega), vH1]
      rw [rich_blk_zero hnc (by omega) (by omega) (by omega) (by omega)] at descriptor
      exact (and3z descriptor).elim
    · rcases s2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have ho : o.val < 8192 := by
          simp [s1aTableWidth, s1aTopShift, s1aIpaWidth, hn] at width
          omega
        change (bL.mem SR (wa (bwv S2n) o) &&& 3#u64) = 3#u64 at descriptor
        have hv : (wa (bwv S2n) o).val = S2n + o.val := by
          rw [wa_val_lt' (by rw [vS2]; omega), vS2]
        by_cases e0 : o.val = 0
        · have hw : bL.mem SR (wa (bwv S2n) o) = bwv (tabE T2n) := by
            rw [rich_new_word hnc (by omega) (by omega), if_pos (by omega)]
          have tt : wa (bwv (tabE T2n) &&& vspace.ADDR_MASK) layout.PPTR_BASE = bwv T2n := by
            unfold vspace.ADDR_MASK layout.PPTR_BASE; rfl
          rw [hw, tt, e0]
          exact Or.inr (Or.inr ⟨rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩)
        · rw [rich_new_word hnc (by omega) (by omega), if_neg (by omega), if_neg (by omega)] at descriptor
          exact (and3z descriptor).elim
      · have ho : o.val < 4096 := by
          simp [s1aTableWidth, s1aTopShift, hn] at width
          omega
        change (bL.mem SR (wa (bwv T2n) o) &&& 3#u64) = 3#u64 at descriptor
        have hv : (wa (bwv T2n) o).val = T2n + o.val := by
          rw [wa_val_lt' (by rw [vT2]; omega), vT2]
        rw [rich_new_word hnc (by omega) (by omega), if_neg (by omega), if_neg (by omega)] at descriptor
        exact (and3z descriptor).elim

theorem rich_tailCap (P : BootLay1 kb ib nc) (k : Nat) (hk : k < 3) :
    ∃ x ∈ richOS kb ib nc, capA bst SR x = (tailC k).1 := by
  obtain ⟨member, cap⟩ := w1_slotCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 16 + nc + k) (by have := P.w0.nc128; omega)
  have hne : capA bst S1 (bwv (RRb + 32 * (16 + nc + k))) ≠ .Null := by
    rw [cap, capOf_tail k]; interval_cases k <;> simp [tailC]
  exact ⟨_, Or.inl member, (rich_cap_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P member hne).trans (cap.trans (capOf_tail k))⟩

set_option maxHeartbeats 4000000 in
theorem rich_paths (hnc : nc ≤ 128) (P : BootLay1 kb ib nc) (n : U64) (hn : n.val ≤ 42) :
    S1aPathBacking bst (KtH (richH kb ib nc) {bwv KTb}) (richOS kb ib nc) Set.univ richTb richTe richLv richRe
      richBits n SR where
  tables tag a sh va t path := by
    rcases rich_path (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P hn path with ⟨rfl, rfl, old⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, s2⟩
    · rw [if_neg (by decide)]
      rcases old with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl vVS))), ?_⟩
        rw [richLv_old (Or.inr (Or.inl vVS))]; decide
      · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl vL1)))), ?_⟩
        rw [richLv_old (Or.inr (Or.inr (Or.inl vL1)))]; decide
      · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl vL2))))), ?_⟩
        rw [richLv_old (Or.inr (Or.inr (Or.inr (Or.inl vL2))))]; decide
      · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr vL3))))), ?_⟩
        rw [richLv_old (Or.inr (Or.inr (Or.inr (Or.inr vL3))))]; decide
    · rw [if_neg (by decide)]
      exact ⟨rich_h1_mem, by rw [richLv_h1]⟩
    · rw [if_pos rfl]
      rcases s2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨Or.inl rfl, by simp [richRe], ?_⟩
        simp [s1aTableWidth, s1aTopShift, s1aIpaWidth, hn, richBits]
      · refine ⟨Or.inr rfl, by simp [richRe, t2_ne_s2], ?_⟩
        simp [s1aTableWidth, s1aTopShift, s1aIpaWidth, hn, richBits, t2_ne_s2]
  children tag a sh va t path child := by
    rcases rich_path (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P hn path with ⟨rfl, rfl, old⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, s2⟩
    · rcases old with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp [s1aTopShift] at child
      · obtain ⟨x, hx, c⟩ := rich_tailCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P 0 (by norm_num)
        exact ⟨x, hx, 0#u64, c, rfl⟩
      · obtain ⟨x, hx, c⟩ := rich_tailCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P 1 (by norm_num)
        exact ⟨x, hx, 0#u64, c, rfl⟩
      · obtain ⟨x, hx, c⟩ := rich_tailCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P 2 (by norm_num)
        exact ⟨x, hx, bwv 4194304, c, rfl⟩
    · simp [s1aTopShift] at child
    · rcases s2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [s1aTopShift, hn] at child
      · refine ⟨rsR (53 + nc + 2), Or.inl (rsR_os (by omega)), 0#u64, ?_, ?_⟩
        · rw [capR_newR (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (k := 2) (by norm_num)]; simp [newC]
        · simp [s1aCapAddress]
  leaves tag a sh vaBase t path o width al range valid := by
    rcases rich_path (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P hn path with ⟨rfl, rfl, old⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, s2⟩
    · rcases old with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have ho : o.val < 4096 := by simp [s1aTableWidth, s1aTopShift] at width; omega
        rw [rich_old_mem hnc (Or.inl vVS) (by rw [vVS]; omega) ho, w1_desc0 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P o ho] at valid
        split at valid
        · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid (bwv (tabE L1b)) 39) valid).elim
        · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 39) valid).elim
      · have ho : o.val < 4096 := by simpa [s1aTableWidth, s1aTopShift] using width
        rw [rich_old_mem hnc (Or.inr (Or.inl vL1)) (by rw [vL1]; omega) ho, w1_desc1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P o ho] at valid
        split at valid
        · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid (bwv (tabE L2b)) 30) valid).elim
        · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 30) valid).elim
      · have ho : o.val < 4096 := by simpa [s1aTableWidth, s1aTopShift] using width
        rw [rich_old_mem hnc (Or.inr (Or.inr (Or.inl vL2))) (by rw [vL2]; omega) ho, w1_desc2 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P o ho] at valid
        split at valid
        · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid (bwv (tabE L3b)) 21) valid).elim
        · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 21) valid).elim
      · have ho : o.val < 4096 := by simpa [s1aTableWidth, s1aTopShift] using width
        have word := (rich_old_mem hnc (Or.inr (Or.inr (Or.inr vL3))) (by rw [vL3]; omega) ho).trans
          (w1_leafWord (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P ho)
        have small : o.val < 280 := by
          by_contra long
          have edge : 280 ≤ o.val := Nat.le_of_not_gt long
          have empty : l3W o.val = 0#u64 := by
            unfold l3W
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [word, empty] at valid
          exact (by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 12) valid
        let j := o.val / 8
        have val : o.val = 8 * j := by dsimp [j]; omega
        have bound : j < 35 := by omega
        have equal : bL.mem SR (wa (bwv L3b) o) = l3W (8 * j) := by rw [word, val]
        simp only [equal]
        obtain ⟨x, hx, cap, off⟩ :=
          w1_frameLeaf (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P j bound
        have addr : s1aCapAddress 0#u64 n (bwv (4194304 + j * 4096)) =
            4194304 + o.val / 8 * 2 ^ 12 := by
          unfold s1aCapAddress
          rw [if_neg (by decide), wv (by omega : 4194304 + j * 4096 < 2 ^ 64)]
          rfl
        have cap' := (rich_cap_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx (by rw [cap]; intro c; cases c)).trans cap
        refine ⟨x, Or.inl hx, .Small, 3#u64, false, _, rfl, cap', addr, Or.inr ⟨_, 12, ?_, le_rfl, le_rfl⟩⟩
        have old := w1_frameObj P hx cap (bits := 12#u64) (by rfl)
        exact rich_KtH_new off (richH_of_w1 P old)
    · have ho : o.val < 4096 := by simp [s1aTableWidth, s1aTopShift] at width; omega
      change s1aLeafValid (bL.mem SR (wa (bwv H1n) o)) 30 at valid
      have hv : (wa (bwv H1n) o).val = H1n + o.val := by
        rw [wa_val_lt' (by rw [vH1]; omega), vH1]
      rw [rich_blk_zero hnc (by omega) (by omega) (by omega) (by omega)] at valid
      exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 30) valid).elim
    · rcases s2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have ho : o.val < 8192 := by
          simp [s1aTableWidth, s1aTopShift, s1aIpaWidth, hn] at width
          omega
        change s1aLeafValid (bL.mem SR (wa (bwv S2n) o)) 30 at valid
        have hv : (wa (bwv S2n) o).val = S2n + o.val := by
          rw [wa_val_lt' (by rw [vS2]; omega), vS2]
        rw [rich_new_word hnc (by omega) (by omega)] at valid
        by_cases e0 : o.val = 0
        · rw [if_pos (by omega)] at valid
          exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid (bwv (tabE T2n)) 30) valid).elim
        · rw [if_neg (by omega), if_neg (by omega)] at valid
          exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 30) valid).elim
      · have ho : o.val < 4096 := by
          simp [s1aTableWidth, s1aTopShift, hn] at width
          omega
        change s1aLeafValid (bL.mem SR (wa (bwv T2n) o)) 21 at valid
        have hv : (wa (bwv T2n) o).val = T2n + o.val := by
          rw [wa_val_lt' (by rw [vT2]; omega), vT2]
        rw [rich_new_word hnc (by omega) (by omega), if_neg (by omega), if_neg (by omega)] at valid
        exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 21) valid).elim

/-- **`rich_J7R2A`**: the `S1aR2` part of the rich J7, with E3's lookup and walk facts as hypotheses. -/
theorem rich_J7R2A {A : Type} (ar : machine.Arch A) (P : BootLay1 kb ib nc) (n : U64) (hn : n.val ≤ 42)
    (hlk : VsLk bst (KtH (richH kb ib nc) {bwv KTb}) (richOS kb ib nc) Set.univ richTb richTe {bwv KTb} richLv
      richRe richBits SR)
    (hpf : PtFndAll bst (richOS kb ib nc) Set.univ richLv richRe richBits n SR)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) :
    J7R2A bst (w1Ar ar) n richPt (richZA kb ib nc) (KtH (richH kb ib nc) {bwv KTb}) (richOS kb ib nc) SR σ m := by
  have hnc := P.w0.nc128
  obtain ⟨R2w, -⟩ := w1K_s1aR2 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (fun _ => 1) (fun _ => 0) n
  refine ⟨Set.univ, richTb, {bwv HWn}, richTe, {bwv KTb}, richLv, richRe, richBits, ?_,
    rich_ktUt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P, fun _ => 1, w1Ar_ktab ar, rich_hiK (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P _⟩
  exact ⟨⟨hlk, hpf, rich_rootAgreement (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P, rich_stage1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P, rich_stage2 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P n hn,
      rich_teH n hn⟩,
    rich_place (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P, rich_poolCaps (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P R2w.poolCaps, rich_tableCaps (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P R2w.capRefs,
    rich_paths (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P n hn, rich_pageTables (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P, rich_ptHG (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P, rich_ptObjects (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P,
    rich_nativeRoots (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P, rich_eptRoots (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P, rich_hvObjects (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P, rich_hiCap511 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P,
    rich_highLink (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc, rich_highRoots (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P, rich_highFootprint,
    rich_kernelTables richTb (Or.inr (Or.inr (Or.inl rfl))), rich_kernelClosed (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P richLv,
    rich_rootSlots (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P n⟩

end r2d

end

end Fl4ProofsA64.P3.Wit
