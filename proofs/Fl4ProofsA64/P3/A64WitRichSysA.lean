/-
P3 (aarch64, A64 P7, line `rich`, E1-sys): **`SysInvA` at `w1r`.**
-/
import Fl4ProofsA64.P3.A64WitRichG1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section heap
variable {kb ib : U64} {nc : Nat}

/-- An object of `richH`: a new `tcb` / `other`, or a `w1` one. -/
theorem rich_kind (P : BootLay1 kb ib nc) {q : U64} {k : HKind} (h : richH kb ib nc q = some k) :
    (newH q = some k ∧ (k = .tcb ∨ ∃ z, k = .other z)) ∨ w1H kb ib nc q = some k := by
  rcases richH_cases h with g | ⟨-, g⟩
  · refine Or.inl ⟨g, ?_⟩
    rcases newH_cases g with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> subst e
    · exact Or.inl rfl
    all_goals exact Or.inr ⟨_, rfl⟩
  · exact Or.inr g

/-- The TCBs of `w1r`: `tv` and `w1`'s. -/
theorem rich_tcbs_iff (P : BootLay1 kb ib nc) {t : U64} :
    t ∈ (richH kb ib nc).tcbs ↔ t = bwv TVn ∨ t ∈ (w1H kb ib nc).tcbs := by
  constructor
  · intro h
    rcases rich_kind P h with ⟨g, -⟩ | g
    · left
      rcases newH_cases g with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
      · exact UScalar.eq_of_val_eq (by rw [e, vTV])
      all_goals cases e
    · exact Or.inr g
  · rintro (rfl | h)
    · exact richH_new (by simp [newH, vTV])
    · exact richH_of_w1 P h

theorem rich_scs (P : BootLay1 kb ib nc) : (richH kb ib nc).scs = (w1H kb ib nc).scs := by
  ext p; constructor
  · rintro ⟨z, h⟩
    rcases rich_kind P h with ⟨-, e⟩ | g
    · rcases e with e | ⟨z', e⟩ <;> cases e
    · exact ⟨z, g⟩
  · rintro ⟨z, h⟩; exact ⟨z, richH_of_w1 P h⟩

theorem rich_frame (P : BootLay1 kb ib nc) : (richH kb ib nc).frame = (w1H kb ib nc).frame := by
  ext b; constructor
  · rintro ⟨ha, p, k, hp, hk, hin⟩
    rcases rich_kind P hp with ⟨-, e⟩ | g
    · exfalso
      rcases e with rfl | ⟨z', rfl⟩ <;> rcases hk with hk | ⟨z, hk⟩ | ⟨hk, -⟩ <;> cases hk
    · exact ⟨ha, p, k, g, hk, hin⟩
  · rintro ⟨ha, p, k, hp, hk, hin⟩; exact ⟨ha, p, k, richH_of_w1 P hp, hk, hin⟩

/-- A word of `w1r`'s `Ω` is `w1`'s or lies in the new block. -/
theorem rich_omega (P : BootLay1 kb ib nc) {b : U64} (hb : b ∈ (richH kb ib nc).omega) :
    b ∈ (w1H kb ib nc).omega ∨ S2n ≤ b.val := by
  obtain ⟨ha, p, k, hp, hk, hin⟩ := hb
  rcases rich_kind P hp with ⟨g, -⟩ | g
  · right; have := newH_ge g; obtain ⟨h1, -⟩ := hin; omega
  · left
    exact ⟨ha, p, k, g, hk, hin⟩

theorem rich_omega_sup (P : BootLay1 kb ib nc) {b : U64} (hb : b ∈ (w1H kb ib nc).omega) :
    b ∈ (richH kb ib nc).omega := by
  obtain ⟨ha, p, k, hp, hk, hin⟩ := hb
  exact ⟨ha, p, k, richH_of_w1 P hp, hk, hin⟩

end heap

section sys
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw
local notation "HR" => richH kb ib nc
local notation "H1" => w1H kb ib nc

/-- `tv`'s slot `i`. -/
theorem tvslot_val {i : U64} (hi : i.val < 7) : (slotIdx (bwv TVn) i).val = TVn + 32 * i.val := by
  rw [slotIdx_val (by rw [vTV]; norm_num) hi, vTV]; omega

/-- **`OSOK` of `w1r`.** -/
theorem rich_osOK (P : BootLay1 kb ib nc) : OSOK (HR).tcbs (HR).omega (HR).frame (richOS kb ib nc) := by
  have W := w1_osOK P
  rw [rich_frame P]
  have hT : (H1).tcbs ⊆ (HR).tcbs := fun t ht => richH_of_w1 P ht
  have h128 := P.w0.nc128
  have lo : ∀ {x : U64}, x ∈ w1OS kb ib nc → x.val + 32 ≤ TVn := fun {x} hx => by
    rcases osR_loc P hx with h | ⟨h1, h2⟩ | ⟨i, hi, e⟩ <;> omega
  have tv : ∀ {x : U64}, x ∈ {x | ∃ i : U64, i.val < 7 ∧ x = slotIdx (bwv TVn) i} →
      ∃ i : U64, i.val < 7 ∧ x = slotIdx (bwv TVn) i ∧ x.val = TVn + 32 * i.val :=
    fun {x} ⟨i, hi, e⟩ => ⟨i, hi, e, by rw [e]; exact tvslot_val hi⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hne => ?_, fun x hx => ?_⟩
  · rcases hx with hx | hx
    · obtain ⟨ha, hs⟩ := W.slot x hx
      refine ⟨ha, fun o ho h8 => ?_⟩
      rcases hs o ho h8 with ⟨t, ht, K, hK, e⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨t, hT ht, K, hK, e⟩
      · exact Or.inr ⟨rich_omega_sup P h1, h2⟩
    · obtain ⟨i, hi, ex, hv⟩ := tv hx
      refine ⟨show x.val % 8 = 0 by omega, fun o ho h8 => Or.inl ⟨bwv TVn, ?_, ?_⟩⟩
      · exact richH_new (by simp [newH, vTV])
      · have hK : (⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩ : U64).val = i.val * 32 + o.val := bwv_val (by omega)
        refine ⟨⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩, by rw [hK]; omega, ?_⟩
        apply UScalar.eq_of_val_eq
        have e1 : (wa x o).val = x.val + o.val := wadd_val (by omega)
        have e2 : (wa (bwv TVn) ⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩).val =
            (bwv TVn).val + (⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩ : U64).val := wadd_val (by rw [hK, vTV]; omega)
        rw [e1, e2, hK, vTV]; omega
  · rcases hx with hx | hx
    · exact W.fit x hx
    · obtain ⟨i, hi, ex, hv⟩ := tv hx; omega
  · rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact W.disj x hx y hy hne
    · obtain ⟨j, hj, ey, hv⟩ := tv hy; have := lo hx; omega
    · obtain ⟨i, hi, ex, hv⟩ := tv hx; have := lo hy; omega
    · obtain ⟨i, hi, ex, hvi⟩ := tv hx
      obtain ⟨j, hj, ey, hvj⟩ := tv hy
      have : x.val ≠ y.val := fun e => hne (UScalar.eq_of_val_eq e)
      omega
  · rcases hx with hx | hx
    · exact W.nz x hx
    · obtain ⟨i, hi, ex, hv⟩ := tv hx
      intro h; have := congrArg UScalar.val h
      have z0 : (0#u64 : U64).val = 0 := rfl
      omega

/-- **`UserOK` of `w1r`.** -/
theorem rich_userOK (P : BootLay1 kb ib nc) :
    Fl4ProofsA64.P1.UserOK bst (HR).tcbs (bootCs nc) (HR).omega HR w1U SR := by
  intro b hb
  have W := Fl4ProofsA64.P2.BootEpB.w1_userOK (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl)
    (nc := nc) (uw := uw) P b hb
  obtain ⟨-, h1, -⟩ := hb
  obtain ⟨⟨ha, ht, hc⟩, hΩ, he⟩ := W
  refine ⟨⟨ha, fun t htt => ?_, hc⟩, fun hm => ?_, fun e he' => ?_⟩
  · rcases (rich_tcbs_iff P).1 htt with rfl | h
    · left; rw [vTV]; omega
    · exact ht t h
  · rcases rich_omega P hm with h | h
    · exact hΩ h
    · omega
  · rcases he' with h | h <;> rcases rich_kind P h with ⟨-, k⟩ | g
    · rcases k with k | ⟨z, k⟩ <;> cases k
    · exact he e (Or.inl g)
    · rcases k with k | ⟨z, k⟩ <;> cases k
    · exact he e (Or.inr g)

end sys

/-! ## `VsTyR` -/

/-- **The Stage-1 tables of `w1r`**: `w1`'s and the high window with its level-1 page. -/
def richTb : Set U64 := {p | p ∈ w1Tb ∨ p.val = HWn ∨ p.val = H1n}

/-- Their levels (the window's root is level `0`, its level-1 page `1`). -/
def richLv (p : U64) : Nat := if p.val = H1n then 1 else w1Lv p

theorem richLv_w1 {p : U64} (hp : p ∈ w1Tb) : richLv p = w1Lv p := by
  unfold richLv; rcases hp with e | e | e | e <;> rw [if_neg (by omega)]

theorem w1Tb_rich {p : U64} (hp : p ∈ w1Tb) : p ∈ richTb := Or.inl hp

theorem w1Tb_ne {p : U64} (hp : p ∈ w1Tb) : p.val ≠ HWn ∧ p.val ≠ H1n := by
  rcases hp with e | e | e | e <;> omega

section vs
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw
local notation "PP" => Fl4ProofsA64.P2.BootEpB.w1Pp kb ib nc r now mt sl uw

/-- **A word off every changed range is `w1`'s.** -/
theorem rM_keep {b : U64} (h : (b.val < vcLo nc ∨ vcLo nc + 64 ≤ b.val) ∧ (b.val < dvLo nc ∨ dvLo nc + 32 ≤ b.val) ∧
    (b.val < TVn ∨ TVn + 4096 ≤ b.val) ∧ (b.val < VRn ∨ VRn + 4096 ≤ b.val) ∧ (b.val < VBn ∨ VBn + 4096 ≤ b.val) ∧
    b.val ≠ RTb + 3664 ∧ (b.val < newLo nc ∨ newLo nc + 160 ≤ b.val) ∧ b.val ≠ PLn + 16 ∧ b.val ≠ PLn + 24 ∧
    (b.val < S2n ∨ NEn ≤ b.val)) : bL.mem SR b = bL.mem S1 b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rw [richMem, richFM_keep h1 h2 h3 h4 h5 h6]
  exact memV_keep h7 h8 h9 h10

/-- **The new block's words** (`w1vM`). -/
theorem rM_nb (hnc : nc ≤ 128) {b : U64} (h1 : S2n ≤ b.val) (h2 : b.val < NEn) :
    bL.mem SR b = if b.val = S2n then bwv (tabE T2n) else if b.val = HWn + 4088 then bwv (tabE H1n) else 0#u64 := by
  rw [richMem, richFM_keep (b := b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  unfold w1vFM; rw [if_neg (by omega)]; unfold w1vM
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

/-- **The root pool's words** at offsets `16` and `24` are the Stage-2 root's and the window's. -/
theorem rM_pool (hnc : nc ≤ 128) {o : U64} (ho : o.val < 4096) :
    bL.mem SR (wa (bwv PLb) o) = if o.val = 16 then bwv (S2n + 1) else if o.val = 24 then bwv (HWn + 2)
      else bL.mem S1 (wa (bwv PLb) o) := by
  have hv : (wa (bwv PLb) o).val = PLn + o.val := by rw [wadd_val (by rw [vPL]; omega), vPL]
  by_cases h16 : o.val = 16
  · rw [if_pos h16, richMem, richFM_keep (b := wa (bwv PLb) o) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    unfold w1vFM; rw [if_neg (by omega)]; unfold w1vM; rw [if_pos (by omega)]
  by_cases h24 : o.val = 24
  · rw [if_neg h16, if_pos h24, richMem, richFM_keep (b := wa (bwv PLb) o) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    unfold w1vFM; rw [if_neg (by omega)]; unfold w1vM; rw [if_neg (by omega), if_pos (by omega)]
  rw [if_neg h16, if_neg h24]
  exact rM_keep (by omega)

theorem s2tag : (bwv (S2n + 1) &&& 3#u64) = 1#u64 := by decide
theorem hwtag : (bwv (HWn + 2) &&& 3#u64) = 2#u64 := by decide
theorem hwun : (bwv (HWn + 2) &&& ~~~3#u64) = bwv HWn := by decide
theorem h1tag : (bwv (tabE H1n) &&& 3#u64) = 3#u64 := by decide
theorem h1tab : wa (bwv (tabE H1n) &&& vspace.ADDR_MASK) layout.PPTR_BASE = bwv H1n := by
  unfold vspace.ADDR_MASK layout.PPTR_BASE; rfl

/-- A pool word of `w1r`: the window's two entries, or `w1`'s. -/
theorem pool_cases (hnc : nc ≤ 128) {p : U64} (hp : p ∈ PP) {o : U64} (ho : o.val < 4096)
    (hne : bL.mem SR (wa p o) ≠ 0#u64) :
    (o.val = 16 ∧ bL.mem SR (wa p o) = bwv (S2n + 1)) ∨ (o.val = 24 ∧ bL.mem SR (wa p o) = bwv (HWn + 2)) ∨
      (bL.mem SR (wa p o) = bL.mem S1 (wa p o)) := by
  have e : p = bwv PLb := Fl4ProofsA64.P2.BootEpB.w1_pp hp
  subst e
  rw [rM_pool hnc ho] at hne ⊢
  by_cases h16 : o.val = 16
  · rw [if_pos h16]; exact Or.inl ⟨h16, rfl⟩
  by_cases h24 : o.val = 24
  · rw [if_neg h16, if_pos h24]; exact Or.inr (Or.inl ⟨h24, rfl⟩)
  · rw [if_neg h16, if_neg h24]; exact Or.inr (Or.inr rfl)

/-- The reachable tables of `w1r`. -/
theorem rich_reach (P : BootLay1 kb ib nc) {p : U64}
    (h : VsReach bst (PoolSet bst PP SR) (∅ : Set U64) richLv SR p) : p ∈ w1Tb ∨ p.val = HWn ∨ p.val = H1n := by
  have h128 := P.w0.nc128
  have V1 : VsTy bst kb (PoolSet bst Set.univ S1) w1Tb w1Lv S1 :=
    (w1_column (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P ∅).1.2.2.2.2.1
  induction h with
  | hr hR => exact absurd hR (Set.notMem_empty _)
  | @root0 q o hq ho h8 hne htag =>
    rcases pool_cases h128 hq.1 ho hne with ⟨-, e⟩ | ⟨-, e⟩ | e
    · rw [e, s2tag] at htag; exact absurd htag (by decide)
    · rw [e, hwtag] at htag; exact absurd htag (by decide)
    · rw [e] at hne htag ⊢
      exact Or.inl ((V1.pool q hq.1 o ho h8 hne).1 htag).1
  | @root2 q o hq ho h8 htag =>
    have hne : bL.mem SR (wa q o) ≠ 0#u64 := fun e => by rw [e] at htag; exact absurd htag (by decide)
    rcases pool_cases h128 hq.1 ho hne with ⟨-, e⟩ | ⟨-, e⟩ | e
    · rw [e, s2tag] at htag; exact absurd htag (by decide)
    · rw [e, hwun]; exact Or.inr (Or.inl (bwv_val (by norm_num)))
    · rw [e] at hne htag ⊢
      exact Or.inl ((V1.pool q hq.1 o ho h8 hne).2 htag).1
  | @step q o hr hl ho h8 htag ih =>
    rcases ih with hq | hq | hq
    · have hb := w1Tb_ne hq
      have hv : (wa q o).val = q.val + o.val := wadd_val (by rcases hq with e | e | e | e <;> omega)
      have kp : bL.mem SR (wa q o) = bL.mem S1 (wa q o) := by
        apply rM_keep; rcases hq with e | e | e | e <;> omega
      rw [kp] at htag ⊢
      rw [richLv_w1 hq] at hl
      exact Or.inl (V1.desc q hq hl o ho h8 htag).1
    · have hv : (wa q o).val = q.val + o.val := wadd_val (by omega)
      have := rM_nb h128 (b := wa q o) (by omega) (by omega)
      have hz : bL.mem SR (wa q o) = if o.val = 4088 then bwv (tabE H1n) else 0#u64 := by
        rw [this]
        by_cases e : o.val = 4088
        · rw [if_pos e, if_neg (by omega), if_pos (by omega)]
        · rw [if_neg e, if_neg (by omega), if_neg (by omega)]
      by_cases e : o.val = 4088
      · rw [hz, if_pos e, h1tab]; exact Or.inr (Or.inr (bwv_val (by norm_num)))
      · rw [hz, if_neg e] at htag; exact absurd htag (by decide)
    · have hv : (wa q o).val = q.val + o.val := wadd_val (by omega)
      have := rM_nb h128 (b := wa q o) (by omega) (by omega)
      rw [this, if_neg (by omega), if_neg (by omega)] at htag
      exact absurd htag (by decide)

/-- **`VsTyR` at `w1r`.** -/
theorem rich_vsTy (P : BootLay1 kb ib nc) :
    VsTyR bst (LawfulStore.ksb (st := bst) SR) (PoolSet bst PP SR) (∅ : Set U64) richTb richLv SR := by
  have h128 := P.w0.nc128
  have hk := P.kbR
  have V1 : VsTy bst kb (PoolSet bst Set.univ S1) w1Tb w1Lv S1 :=
    (w1_column (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P ∅).1.2.2.2.2.1
  refine ⟨fun o h1 h2 h8 hne => ?_, fun q hq o ho h8 hne => ?_, fun q hq hr o ho h8 htag => ?_⟩
  · have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    have kp : bL.mem SR (wa kb o) = bL.mem S1 (wa kb o) := by apply rM_keep; omega
    rw [kp] at hne ⊢
    exact ⟨V1.tbl o h1 h2 h8 hne, o, h1, h2, h8, kp, hne⟩
  · refine ⟨fun htag => ?_, fun htag => ?_⟩
    · rcases pool_cases h128 hq.1 ho hne with ⟨-, e⟩ | ⟨-, e⟩ | e
      · rw [e, s2tag] at htag; exact absurd htag (by decide)
      · rw [e, hwtag] at htag; exact absurd htag (by decide)
      · rw [e] at hne htag ⊢
        obtain ⟨a, b⟩ := (V1.pool q hq.1 o ho h8 hne).1 htag
        exact ⟨w1Tb_rich a, by rw [richLv_w1 a]; exact b⟩
    · rcases pool_cases h128 hq.1 ho hne with ⟨-, e⟩ | ⟨-, e⟩ | e
      · rw [e, s2tag] at htag; exact absurd htag (by decide)
      · rw [e, hwun]; refine ⟨Or.inr (Or.inl (bwv_val (by norm_num))), ?_⟩
        unfold richLv; rw [if_neg (by rw [bwv_val (by norm_num)]; omega)]
        unfold w1Lv; rw [if_neg (by rw [bwv_val (by norm_num)]; omega), if_neg (by rw [bwv_val (by norm_num)]; omega),
          if_neg (by rw [bwv_val (by norm_num)]; omega)]
      · rw [e] at hne htag ⊢
        obtain ⟨a, b⟩ := (V1.pool q hq.1 o ho h8 hne).2 htag
        exact ⟨w1Tb_rich a, by rw [richLv_w1 a]; exact b⟩
  · rcases hq with hq | hq | hq
    · have hb := w1Tb_ne hq
      have hv : (wa q o).val = q.val + o.val := wadd_val (by rcases hq with e | e | e | e <;> omega)
      have kp : bL.mem SR (wa q o) = bL.mem S1 (wa q o) := by
        apply rM_keep; rcases hq with e | e | e | e <;> omega
      rw [kp] at htag ⊢
      rw [richLv_w1 hq] at hr
      obtain ⟨a, b⟩ := V1.desc q hq hr o ho h8 htag
      exact ⟨w1Tb_rich a, by rw [richLv_w1 a, richLv_w1 hq]; exact b⟩
    · have hv : (wa q o).val = q.val + o.val := wadd_val (by omega)
      have := rM_nb h128 (b := wa q o) (by omega) (by omega)
      by_cases e : o.val = 4088
      · rw [this, if_neg (by omega), if_pos (by omega), h1tab]
        refine ⟨Or.inr (Or.inr (bwv_val (by norm_num))), ?_⟩
        unfold richLv; rw [if_pos (bwv_val (by norm_num)), if_neg (by omega)]
        unfold w1Lv; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [this, if_neg (by omega), if_neg (by omega)] at htag; exact absurd htag (by decide)
    · have hv : (wa q o).val = q.val + o.val := wadd_val (by omega)
      have := rM_nb h128 (b := wa q o) (by omega) (by omega)
      rw [this, if_neg (by omega), if_neg (by omega)] at htag
      exact absurd htag (by decide)

end vs

end

end Fl4ProofsA64.P3.Wit
