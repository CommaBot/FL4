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

theorem rich_scsS (P : BootLay1 kb ib nc) : (richH kb ib nc).scs = (w1H kb ib nc).scs := by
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

/-- A word of `w1r`'s `Ω` is `w1`'s or lies in the new block, off `tv`'s page. -/
theorem rich_omega (P : BootLay1 kb ib nc) {b : U64} (hb : b ∈ (richH kb ib nc).omega) :
    b ∈ (w1H kb ib nc).omega ∨ (S2n ≤ b.val ∧ (b.val < TVn ∨ TVn + 4096 ≤ b.val)) := by
  obtain ⟨ha, p, k, hp, hk, hin⟩ := hb
  obtain ⟨hin1, hin2⟩ := hin
  rcases rich_kind P hp with ⟨g, -⟩ | g
  · right
    rcases newH_cases g with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exfalso; rcases hk with h | ⟨z, h⟩ | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
    all_goals (simp only [HKind.bits] at hin2; omega)
  · left
    exact ⟨ha, p, k, g, hk, ⟨hin1, hin2⟩⟩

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
  obtain ⟨-, h1, h1'⟩ := hb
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
def richTbS : Set U64 := {p | p ∈ w1Tb ∨ p.val = HWn ∨ p.val = H1n}

/-- Their levels (the window's root is level `0`, its level-1 page `1`). -/
def richLvS (p : U64) : Nat := if p.val = H1n then 1 else w1Lv p

theorem richLv_w1 {p : U64} (hp : p ∈ w1Tb) : richLvS p = w1Lv p := by
  unfold richLvS; rcases hp with e | e | e | e <;> rw [if_neg (by omega)]

theorem w1Tb_rich {p : U64} (hp : p ∈ w1Tb) : p ∈ richTbS := Or.inl hp

theorem w1Tb_ne {p : U64} (hp : p ∈ w1Tb) : p.val ≠ HWn ∧ p.val ≠ H1n := by
  rcases hp with e | e | e | e <;> omega

section vs
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw
local notation "PP" => Fl4ProofsA64.P2.BootEpB.w1Pp kb ib nc r now mt sl uw

/-- **A word off every changed range is `w1`'s.** -/
theorem rM_keep {b : U64} (h : (b.val < vcLo nc ∨ vcLo nc + 64 ≤ b.val) ∧ (b.val < tsLo nc ∨ dvLo nc + 32 ≤ b.val) ∧
    (b.val < TVn ∨ TVn + 4096 ≤ b.val) ∧ (b.val < VRn ∨ VRn + 4096 ≤ b.val) ∧ (b.val < VBn ∨ VBn + 4096 ≤ b.val) ∧
    b.val ≠ RTb + 3664 ∧ (b.val < newLo nc ∨ newLo nc + 160 ≤ b.val) ∧ b.val ≠ PLn + 16 ∧ b.val ≠ PLn + 24 ∧
    (b.val < S2n ∨ NEn ≤ b.val)) : bL.mem SR b = bL.mem S1 b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine richMem_S1 (fun _ => ?_)
  rw [richFM_keep h1 h2 h3 h4 h5 h6]
  show w1vFM nc _ b = _
  rw [w1vFM_out h7, w1vM_keep h8 h9 h10]

/-- **The new block's words** (`w1vM`). -/
theorem rM_nb (hnc : nc ≤ 128) {b : U64} (h1 : S2n ≤ b.val) (h2 : b.val < NEn) :
    bL.mem SR b = if b.val = S2n then bwv (tabE T2n) else if b.val = HWn + 4088 then bwv (tabE H1n) else 0#u64 := by
  refine richMem_val (fun _ => ?_) (fun hna => ?_)
  · rw [richFM_keep (b := b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    unfold w1vFM; rw [if_neg (by omega)]; unfold w1vM
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · have : ¬ b.val % 8 = 0 := hna
    rw [if_neg (by omega), if_neg (by omega)]

/-- **The root pool's words** at offsets `16` and `24` are the Stage-2 root's and the window's. -/
theorem rM_pool (hnc : nc ≤ 128) {o : U64} (ho : o.val < 4096) :
    bL.mem SR (wa (bwv PLb) o) = if o.val = 16 then bwv (S2n + 1) else if o.val = 24 then bwv (HWn + 2)
      else bL.mem S1 (wa (bwv PLb) o) := by
  have hv : (wa (bwv PLb) o).val = PLn + o.val := by rw [wadd_val (by rw [vPL]; omega), vPL]
  by_cases h16 : o.val = 16
  · rw [if_pos h16, richMem (by show (wa (bwv PLb) o).val % 8 = 0; rw [hv]; omega), richFM_keep (b := wa (bwv PLb) o) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    unfold w1vFM; rw [if_neg (by omega)]; unfold w1vM; rw [if_pos (by omega)]
  by_cases h24 : o.val = 24
  · rw [if_neg h16, if_pos h24, richMem (by show (wa (bwv PLb) o).val % 8 = 0; rw [hv]; omega), richFM_keep (b := wa (bwv PLb) o) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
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
theorem pool_cases (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ PP) {o : U64} (ho : o.val < 4096)
    (hne : bL.mem SR (wa p o) ≠ 0#u64) :
    (o.val = 16 ∧ bL.mem SR (wa p o) = bwv (S2n + 1)) ∨ (o.val = 24 ∧ bL.mem SR (wa p o) = bwv (HWn + 2)) ∨
      (bL.mem SR (wa p o) = bL.mem S1 (wa p o)) := by
  have e : p = bwv PLb := Fl4ProofsA64.P2.BootEpB.w1_pp P hp
  subst e
  rw [rM_pool P.w0.nc128 ho]
  by_cases h16 : o.val = 16
  · rw [if_pos h16]; exact Or.inl ⟨h16, rfl⟩
  by_cases h24 : o.val = 24
  · rw [if_neg h16, if_pos h24]; exact Or.inr (Or.inl ⟨h24, rfl⟩)
  · rw [if_neg h16, if_neg h24]; exact Or.inr (Or.inr rfl)

/-- The window root's and its level-1 page's words. -/
theorem rM_hw (hnc : nc ≤ 128) {q : U64} (hq : q.val = HWn ∨ q.val = H1n) {o : U64} (ho : o.val < 4096) :
    bL.mem SR (wa q o) = if q.val = HWn ∧ o.val = 4088 then bwv (tabE H1n) else 0#u64 := by
  have hv : (wa q o).val = q.val + o.val := wadd_val (by omega)
  rw [rM_nb hnc (b := wa q o) (by omega) (by omega)]
  by_cases e : q.val = HWn ∧ o.val = 4088
  · rw [if_pos e, if_neg (by omega), if_pos (by omega)]
  · rw [if_neg e, if_neg (by omega), if_neg (by omega)]

theorem richLv_hwS {q : U64} (h : q.val = HWn) : richLvS q = 0 := by
  unfold richLvS w1Lv; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem richLv_h1S {q : U64} (h : q.val = H1n) : richLvS q = 1 := by
  unfold richLvS; rw [if_pos h]

/-- **`VsTyR` at `w1r`.** -/
theorem rich_vsTy (P : BootLay1 kb ib nc) :
    VsTyR bst (LawfulStore.ksb (st := bst) SR) (PoolSet bst PP SR) (∅ : Set U64) richTbS richLvS SR := by
  have h128 := P.w0.nc128
  have hk := P.kbR
  have V1 : VsTy bst kb (PoolSet bst Set.univ S1) w1Tb w1Lv S1 :=
    (w1_column (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P ∅).1.2.2.2.2.1
  refine ⟨fun o h1 h2 h8 hne => ?_, fun q hq o ho h8 hne => ?_, fun q hq _ hr o ho h8 htag => ?_⟩
  · have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    have kp : bL.mem SR (wa kb o) = bL.mem S1 (wa kb o) := by apply rM_keep; omega
    change bL.mem SR (wa kb o) ≠ 0#u64 at hne
    have hne' : bL.mem S1 (wa kb o) ≠ 0#u64 := by rw [← kp]; exact hne
    show bL.mem SR (wa kb o) ∈ PoolSet bst PP SR
    exact ⟨by rw [kp]; exact V1.tbl o h1 h2 h8 hne', o, h1, h2, h8, rfl, hne⟩
  · refine ⟨fun htag => ?_, fun htag => ?_⟩
    · rcases pool_cases P hq.1 ho hne with ⟨-, e⟩ | ⟨-, e⟩ | e
      · rw [e, s2tag] at htag; exact absurd htag (by decide)
      · rw [e, hwtag] at htag; exact absurd htag (by decide)
      · rw [e] at hne htag ⊢
        obtain ⟨a, b⟩ := (V1.pool q hq.1 o ho h8 hne).1 htag
        exact ⟨w1Tb_rich a, by rw [richLv_w1 a]; exact b⟩
    · rcases pool_cases P hq.1 ho hne with ⟨-, e⟩ | ⟨-, e⟩ | e
      · rw [e, s2tag] at htag; exact absurd htag (by decide)
      · rw [e, hwun]
        exact ⟨Or.inr (Or.inl (bwv_val (by norm_num))), richLv_hwS (bwv_val (by norm_num))⟩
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
    · rw [rM_hw h128 (Or.inl hq) ho] at htag ⊢
      by_cases e : q.val = HWn ∧ o.val = 4088
      · rw [if_pos e, h1tab]
        exact ⟨Or.inr (Or.inr (bwv_val (by norm_num))), by rw [richLv_h1S (bwv_val (by norm_num)), richLv_hwS hq]⟩
      · rw [if_neg e] at htag; exact absurd htag (by decide)
    · rw [rM_hw h128 (Or.inr hq) ho, if_neg (by omega)] at htag
      exact absurd htag (by decide)

end vs

/-! ## `BXI` -/

section bxi
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw
local notation "HR" => richH kb ib nc
local notation "H1" => w1H kb ib nc

theorem vmN4 : sched.TS_RUNNING_VM ≠ sched.TS_BLOCKED_ON_SEND := by
  unfold sched.TS_RUNNING_VM sched.TS_BLOCKED_ON_SEND; decide
theorem vmN3 : sched.TS_RUNNING_VM ≠ sched.TS_BLOCKED_ON_RECV := by
  unfold sched.TS_RUNNING_VM sched.TS_BLOCKED_ON_RECV; decide
theorem vmN6 : sched.TS_RUNNING_VM ≠ sched.TS_BLOCKED_ON_NTFN := by
  unfold sched.TS_RUNNING_VM sched.TS_BLOCKED_ON_NTFN; decide
theorem vmN5 : sched.TS_RUNNING_VM ≠ sched.TS_BLOCKED_ON_REPLY := by
  unfold sched.TS_RUNNING_VM sched.TS_BLOCKED_ON_REPLY; decide
theorem vmNbl : ¬ Blocked sched.TS_RUNNING_VM := by
  rintro (h | h | h)
  · exact vmN4 h
  · exact vmN3 h
  · exact vmN6 h

/-- Where a `w1` TCB lies: below the root-server block, or the root TCB. -/
theorem tcb_loc (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (H1).tcbs) : t.val + 4096 ≤ RRb ∨ t.val = RTb := by
  rcases w1T P ht with h | rfl
  · obtain ⟨c, hc, e⟩ := bootH_tcbs h
    have := P.ibR; have := P.w0.ib4k; omega
  · right; exact vRT

/-- A `w1` TCB's word off the bound-VCPU word is `w1`'s. -/
theorem rd_old (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (H1).tcbs) {K : U64} {k : Nat} (hk : K.val = k)
    (hK : k < 4096) (h3 : k ≠ 3664) : bL.mem SR (wa t K) = bL.mem S1 (wa t K) := by
  have h128 := P.w0.nc128
  rcases tcb_loc P ht with h | h
  · have hv : (wa t K).val = t.val + k := wal hk (by omega)
    exact rM_keep (by omega)
  · have hv : (wa t K).val = t.val + k := wal hk (by omega)
    exact rM_keep (by omega)

theorem rd_tv (P : BootLay1 kb ib nc) {K : U64} {k : Nat} (hk : K.val = k) (hK : k < 4096) :
    bL.mem SR (wa (bwv TVn) K) = tvW k := by
  have hv : (wa (bwv TVn) K).val = TVn + k := by rw [wal hk (by rw [vTV]; omega), vTV]
  refine richMem_val (fun _ => richFM_tv P.w0.nc128 hK hv) (fun hna => tvW_un ?_)
  have : ¬ (wa (bwv TVn) K).val % 8 = 0 := hna
  rw [hv] at this; omega

theorem rd_zero (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (HR).tcbs) {K : U64} {k : Nat} (hk : K.val = k)
    (hK : k < 4096) (h3 : k ≠ 3664) (htv : tvW k = 0#u64) (h1 : ∀ t ∈ (H1).tcbs, bL.mem S1 (wa t K) = 0#u64) :
    bL.mem SR (wa t K) = 0#u64 := by
  rcases (rich_tcbs_iff P).1 ht with rfl | h
  · rw [rd_tv P hk hK]; exact htv
  · rw [rd_old P h hk hK h3]; exact h1 t h

theorem r_inq (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (HR).tcbs) : bL.mem SR (inqA t) = 0#u64 :=
  rd_zero P ht (K := 3592#u64) (k := 3592) (by simp) (by omega) (by omega) (by simp [tvW])
    (fun t h => m1_inq P h)

theorem r_sc_old (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (H1).tcbs) :
    bL.mem SR (scA t) = bL.mem S1 (scA t) :=
  rd_old P ht (K := 3464#u64) (k := 3464) (by simp) (by omega) (by omega)

theorem r_st_old (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (H1).tcbs) :
    bL.mem SR (stA t) = bL.mem S1 (stA t) := by
  rw [Fl4ProofsA64.P3.Vcpu.stA_eq_wa]
  exact rd_old P ht (K := 3328#u64) (k := 3328) (by simp) (by omega) (by omega)

/-- A thread's state at `w1r`: idle, the root's running, or `tv`'s `TS_RUNNING_VM`. -/
theorem r_st (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (HR).tcbs) :
    (t ∈ (bootH kb ib nc).tcbs ∧ bL.mem SR (stA t) = 7#u64) ∨ (t = bwv RTb ∧ bL.mem SR (stA t) = 1#u64) ∨
      (t = bwv TVn ∧ bL.mem SR (stA t) = sched.TS_RUNNING_VM) := by
  rcases (rich_tcbs_iff P).1 ht with rfl | h
  · exact Or.inr (Or.inr ⟨rfl, rich_tv_state P.w0.nc128⟩)
  · rw [r_st_old P h]
    rcases m1_st P h with ⟨a, e⟩ | ⟨a, e⟩
    · exact Or.inl ⟨a, e⟩
    · exact Or.inr (Or.inl ⟨a, e⟩)

/-- A node word of `w1r` is `w1`'s. -/
theorem rd_node (P : BootLay1 kb ib nc) {c K : U64} (hc : c.val < nc) (hK : K.val < 4288) :
    bL.mem SR (bL.nodeAt SR c K) = bL.mem S1 (bL.nodeAt S1 c K) := by
  have h128 := P.w0.nc128
  have hk := P.kbR
  have hv := nodeAt_bv (r := r) (now := now) (mt := mt) P.w0 (c := c) (by omega) hK
  show bL.mem SR (bL.nodeAt (bootS kb ib nc r now mt) c K) = bL.mem S1 (bL.nodeAt (bootS kb ib nc r now mt) c K)
  exact rM_keep (by rw [hv]; omega)

theorem cur_r (P : BootLay1 kb ib nc) : bL.curW SR = bL.curW S1 :=
  rd_node P (c := 0#u64) (K := layout.node.CUR_THREAD) (by rw [w0c]; exact P.w0.nc0) (by simp [layout.node.CUR_THREAD])
theorem idle_r (P : BootLay1 kb ib nc) : bL.idleW SR = bL.idleW S1 :=
  rd_node P (c := 0#u64) (K := layout.node.IDLE_THREAD) (by rw [w0c]; exact P.w0.nc0) (by simp [layout.node.IDLE_THREAD])
theorem act_r (P : BootLay1 kb ib nc) : bL.actionW SR = bwv RTb :=
  (rd_node P (c := 0#u64) (K := layout.node.SCHED_ACTION) (by rw [w0c]; exact P.w0.nc0)
    (by simp [layout.node.SCHED_ACTION])).trans (w1_act P)

theorem nz_r (P : BootLay1 kb ib nc) {c : U64} (hc : c ∈ bootCs nc) {K : U64} {k : Nat} (hk : K.val = k)
    (hK : k < 4288) (hz : NZ k) (h16 : k ≠ 16) : bL.mem SR (bL.nodeAt SR c K) = 0#u64 :=
  (rd_node P (show c.val < nc from hc) (by omega)).trans (nz1 P hc hk hK hz h16)

theorem rt_mem (P : BootLay1 kb ib nc) : bwv RTb ∈ (HR).tcbs := (rich_tcbs_iff P).2 (Or.inr w1_rtT)

theorem rt_st (P : BootLay1 kb ib nc) : bL.mem SR (stA (bwv RTb)) = 1#u64 := by
  rw [r_st_old P w1_rtT]
  rcases m1_st P (w1_rtT (kb := kb) (ib := ib) (nc := nc)) with ⟨h, -⟩ | ⟨-, e⟩
  · obtain ⟨c, hc', e⟩ := bootH_tcbs h; rw [vRT] at e; have := P.ibR; omega
  · exact e

/-- **`SchedQueuesInv` at `w1r`** (every queue empty; `tv` is unqueued; the action thread the root TCB). -/
theorem rich_sqi (P : BootLay1 kb ib nc) :
    SchedQueuesInv bst (HR).tcbs (bootCs nc) (HR).omega HR SR (fun _ _ => []) (fun _ => []) := by
  have W := w1_sqi (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have h128 := P.w0.nc128
  have hk := P.kbR
  have rq : ∀ {c : U64}, c ∈ bootCs nc → ∀ p : U64, p.val < 256 → bL.rqQ SR c p = ⟨0#u64, 0#u64⟩ := fun {c} hc p hp => by
    unfold LawfulStore.rqQ
    rw [nz_r P hc (rqOff_val hp) (by omega) (NZ.ge (by omega)) (by omega),
      nz_r P hc (rqTailOff_val hp) (by omega) (NZ.ge (by omega)) (by omega)]
  exact
  { tcbs := fun t ht => by
      rcases (rich_tcbs_iff P).1 ht with rfl | h
      · exact ⟨by rw [vTV] <;> omega, by rw [vTV, bw_two12] <;> omega, by rw [vTV, bw_two12] <;> omega⟩
      · exact w1_tcbPlaced P t h
    nodes := fun c hc => by
      have N := w1_nodePlaced (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc
      have hc' : c.val < nc := hc
      refine ⟨N.align, N.fits, fun t ht => ?_⟩
      rcases (rich_tcbs_iff P).1 ht with rfl | h
      · show (bwv TVn).val + 2 ^ 12 ≤ kb.val + 223488 + c.val * 4288 ∨ kb.val + 223488 + c.val * 4288 + 4288 ≤ (bwv TVn).val
        rw [vTV]; omega
      · exact N.disj t h
    cur := zero_cs P.w0
    aff := fun t ht => by
      rcases (rich_tcbs_iff P).1 ht with rfl | h
      · rw [show bL.mem SR (affA (bwv TVn)) = 0#u64 from (rd_tv P (K := 3520#u64) (k := 3520) (by simp) (by omega)).trans
          (by simp [tvW])]
        exact zero_cs P.w0
      · rw [show bL.mem SR (affA t) = bL.mem S1 (affA t) from rd_old P h (K := 3520#u64) (k := 3520) (by simp) (by omega) (by omega)]
        exact W.aff t h
    prio := fun t ht => by
      rcases (rich_tcbs_iff P).1 ht with rfl | h
      · rw [show bL.mem SR (prioA (bwv TVn)) = 255#u64 from (rd_tv P (K := 3448#u64) (k := 3448) (by simp) (by omega)).trans
          (by simp [tvW])]
        simp
      · rw [show bL.mem SR (prioA t) = bL.mem S1 (prioA t) from rd_old P h (K := 3448#u64) (k := 3448) (by simp) (by omega) (by omega)]
        exact W.prio t h
    ready := fun c hc => ⟨⟨fun p hp => by rw [rq hc p hp]; exact QueueRel.nil,
        fun _ _ _ _ _ x hx => (List.not_mem_nil hx).elim⟩,
      ⟨fun p hp => by
        rw [show bL.l2W SR c (p.val / 64) = 0#u64 from nz_r P hc (l2Off_val (by omega)) (by omega) (NZ.ge (by omega)) (by omega)]
        simp,
      fun i hi => by
        rw [show bL.l1W SR c = 0#u64 from nz_r P hc l1Off_val (by omega) (NZ.ge (by omega)) (by omega)]
        simp only [show (0#u64).bv.getLsbD i = false by simp, Bool.false_eq_true, false_iff, not_and, not_not]
        intro h
        exact nz_r P hc (l2Off_val (by omega)) (by omega) (NZ.ge (by omega)) (by omega)⟩⟩
    release := fun c hc => by
      have h1 : (layout.node.RELEASE_HEAD).val = 64 := by simp [layout.node.RELEASE_HEAD]
      have h2 : (core.num.U64.wrapping_add layout.node.RELEASE_HEAD 8#u64).val = 72 := by
        unfold layout.node.RELEASE_HEAD; rfl
      have : bL.relQ SR c = ⟨0#u64, 0#u64⟩ := by
        unfold LawfulStore.relQ
        rw [nz_r P hc h1 (by omega) (by unfold NZ; decide) (by omega), nz_r P hc h2 (by omega) (by unfold NZ; decide) (by omega)]
      rw [this]; exact QueueRel.nil
    inQ := fun _ _ _ _ _ h => (List.not_mem_nil h).elim
    inR := fun _ _ _ h => (List.not_mem_nil h).elim
    queued := fun t ht => by rw [r_inq P ht]; simp
    released := fun t ht => by rw [r_inq P ht]; simp
    inqLt := fun t ht => by rw [r_inq P ht]; simp
    excl := fun _ _ h => (List.not_mem_nil h).elim
    action := Or.inr (Or.inr (by rw [act_r P]; exact rt_mem P))
    runQ := fun _ _ _ _ _ h => (List.not_mem_nil h).elim
    runR := fun _ _ _ h => (List.not_mem_nil h).elim
    actOK := fun _ => by
      rw [act_r P]
      refine ⟨?_, fun _ _ h => (List.not_mem_nil h).elim⟩
      rw [rt_st P]; exact Or.inl bwR1
    eps := ⟨∅, fun _ => [], fun _ he => he.elim, fun _ he => he.elim, fun _ he => he.elim, fun _ he => he.elim,
      fun t ht _ hb => by
        rcases r_st P ht with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hb
        · exact absurd hb bwNbl
        · exact absurd hb b1Nbl
        · exact absurd hb vmNbl,
      fun t ht _ hs => by
        rcases r_st P ht with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hs
        · rcases hs with h | h
          · exact absurd h bwN4
          · exact absurd h bwN3
        · rcases hs with h | h
          · exact absurd h b1N4
          · exact absurd h b1N3
        · rcases hs with h | h
          · exact absurd h vmN4
          · exact absurd h vmN3,
      fun t ht _ hs => by
        rcases r_st P ht with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hs
        · exact absurd hs bwN6
        · exact absurd hs b1N6
        · exact absurd hs vmN6,
      fun e => ⟨fun he => he.elim, fun h => by
        rcases h with h | h
        · rcases rich_kind P h with ⟨-, k⟩ | g
          · rcases k with k | ⟨z, k⟩ <;> cases k
          · exact (noK1 P g (Or.inl rfl)).elim
        · rcases rich_kind P h with ⟨-, k⟩ | g
          · rcases k with k | ⟨z, k⟩ <;> cases k
          · exact (noK1 P g (Or.inr rfl)).elim⟩,
      fun _ he => he.elim, fun _ he => he.elim, fun _ he => he.elim⟩
    curT := by
      show bL.curW SR ∈ (HR).tcbs
      rw [cur_r P]; exact (rich_tcbs_iff P).2 (Or.inr (cur1_mem P))
    idleT := by
      show bL.idleW SR ∈ (HR).tcbs
      rw [idle_r P]; exact (rich_tcbs_iff P).2 (Or.inr (w1_idleT P (bootH_tcbs (idle1_mem P))))
    ksOut := fun t ht => by
      rcases (rich_tcbs_iff P).1 ht with rfl | h
      · show (bwv TVn).val + 2 ^ 12 ≤ kb.val ∨ kb.val + 223488 ≤ (bwv TVn).val
        rw [vTV]; omega
      · exact W.ksOut t h
    omega := fun a ha => by
      rcases rich_omega P ha with h | ⟨h1, h2⟩
      · obtain ⟨hal, h2, h3⟩ := W.omega a h
        refine ⟨hal, fun t ht => ?_, h3⟩
        rcases (rich_tcbs_iff P).1 ht with rfl | h'
        · obtain ⟨-, p, k, hp, -, ⟨-, hin2⟩⟩ := h
          have := w1H_end P hp; rw [vTV]; omega
        · exact h2 t h'
      · refine ⟨ha.1, fun t ht => ?_, fun c hc => ?_⟩
        · rcases (rich_tcbs_iff P).1 ht with rfl | h'
          · rw [vTV]; exact h2
          · rcases tcb_loc P h' with h3 | h3 <;> omega
        · have hc' : c.val < nc := hc
          show a.val < kb.val + 223488 + c.val * 4288 ∨ kb.val + 223488 + c.val * 4288 + 4288 ≤ a.val
          omega }

theorem sc_loc (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs) : p.val + 256 ≤ RRb ∨ p.val = SCb := by
  rcases w1Sc P hp with ⟨h, hz⟩ | ⟨rfl, hz⟩
  · obtain ⟨c, hc, e, -⟩ := memS P.w0 h
    have := P.ibR; omega
  · right; exact vSC

theorem r_scReply (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (HR).scs) : bL.mem SR (scReplyA p) = 0#u64 := by
  rw [rich_scsS P] at hp
  have h128 := P.w0.nc128
  have hv : (wa p layout.sc.REPLY).val = p.val + 32 :=
    wal (by simp [layout.sc.REPLY]) (by rcases sc_loc P hp with h | h <;> omega)
  have e : bL.mem SR (wa p layout.sc.REPLY) = bL.mem S1 (wa p layout.sc.REPLY) :=
    rM_keep (by rcases sc_loc P hp with h | h <;> omega)
  exact e.trans (m1_scReply P hp)

/-- **`BoundInv` at `w1r`.** -/
theorem rich_bound (P : BootLay1 kb ib nc) : BoundInv bst (HR).tcbs (HR).scs SR := by
  have W := w1_bound (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have hit : bL.idleW S1 ∈ (H1).tcbs := w1_idleT P (bootH_tcbs (idle1_mem P))
  rw [rich_scsS P]
  exact
  { q := fun t ht h => by rw [r_inq P ht] at h; simp at h
    r := fun t ht h => by rw [r_inq P ht] at h; simp at h
    act := fun _ => by rw [act_r P, r_sc_old P w1_rtT]; exact sc1_ne0 P w1_rtT
    idle := by
      show bL.mem SR (scA (bL.idleW SR)) ≠ 0#u64
      rw [idle_r P, r_sc_old P hit]; exact sc1_ne0 P hit
    resume := fun h => absurd ((h.symm.trans (act_r P)).symm) rt_ne0
    idleNB := by
      show ¬ BlockedR (bL.mem SR (stA (bL.idleW SR)))
      rw [idle_r P, r_st_old P hit]; exact W.idleNB
    sact := fun t ht _ hne => by
      rcases (rich_tcbs_iff P).1 ht with rfl | h
      · exact absurd ((rd_tv P (K := 3464#u64) (k := 3464) (by simp) (by omega)).trans (by simp [tvW])) hne
      · rw [r_sc_old P h] at hne ⊢; exact sc1_mem P h }

theorem noRp_r (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (HR).replies) : False := by
  rcases rich_kind P hp with ⟨-, k⟩ | g
  · rcases k with k | ⟨z, k⟩ <;> cases k
  · exact noRp1 P g

/-- **`ReplyInv` at `w1r`** (no reply object). -/
theorem rich_reply (P : BootLay1 kb ib nc) : ReplyInv bst (HR).tcbs (HR).replies (HR).scs SR := by
  rw [rich_scsS P]
  exact
  { reply := fun t ht h => by
      rcases r_st P ht with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h
      · exact absurd h bwN5
      · exact absurd h b1N5
      · exact absurd h vmN5
    recv := fun t ht h => by
      rcases r_st P ht with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h
      · exact absurd h bwN3
      · exact absurd h b1N3
      · exact absurd h vmN3
    next := fun _ hr => (noRp_r P hr).elim
    prev := fun _ hr => (noRp_r P hr).elim
    back := fun _ hr => (noRp_r P hr).elim
    screp := fun c hc h => absurd (r_scReply P (by rw [rich_scsS P]; exact hc)) h
    idle := fun c hc _ => r_scReply P (by rw [rich_scsS P]; exact hc)
    head := fun _ hr => (noRp_r P hr).elim }

/-- **`SgOK` at `w1r`.** -/
theorem rich_sgok (P : BootLay1 kb ib nc) : SgOK bst (HR).omega (HR).frame SR := by
  have W := w1_sgok (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  rw [rich_frame P]
  exact ⟨fun b hb => rich_omega_sup P (W.sub b hb), W.ks, fun o ho h8 => rich_omega_sup P (W.ksΩ o ho h8)⟩

/-! ## `XInv` and `SCsOK` -/

theorem richH_zero (P : BootLay1 kb ib nc) : richH kb ib nc 0#u64 = none := by
  rw [richH_old (by simp [newH]), w1H_zero P]

theorem r_tz (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (HR).tcbs) {K : U64} {k : Nat} (hk : K.val = k)
    (hK : k < 4096) (h3 : k ≠ 3664) (htv : tvW k = 0#u64)
    (h1 : ∀ t ∈ (H1).tcbs, Tz (H1).tcbs (bL.mem S1 (wa t K))) : Tz (HR).tcbs (bL.mem SR (wa t K)) := by
  rcases (rich_tcbs_iff P).1 ht with rfl | h
  · rw [rd_tv P hk hK, htv]; exact Tz.zero
  · rw [rd_old P h hk hK h3]
    exact (h1 t h).imp id fun hx => (rich_tcbs_iff P).2 (Or.inr hx)

theorem r_scw (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs) {K : U64} (hK : K.val < 128) :
    bL.mem SR (wa p K) = bL.mem S1 (wa p K) := by
  have h128 := P.w0.nc128
  have hv : (wa p K).val = p.val + K.val := wal rfl (by rcases sc_loc P hp with h | h <;> omega)
  exact rM_keep (by rcases sc_loc P hp with h | h <;> omega)

theorem r_scTcb (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs) : bL.mem SR (scTcbA p) = bL.mem S1 (scTcbA p) :=
  r_scw P hp (K := layout.sc.TCB) (by simp [layout.sc.TCB])
theorem r_scCore (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs) : bL.mem SR (scCoreA p) = bL.mem S1 (scCoreA p) :=
  r_scw P hp (K := layout.sc.CORE) (by simp [layout.sc.CORE])
theorem r_scNtfn (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs) : bL.mem SR (scNtfnA p) = bL.mem S1 (scNtfnA p) :=
  r_scw P hp (K := layout.sc.NTFN) (by simp [layout.sc.NTFN])
theorem r_scYf (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs) :
    bL.mem SR (scYieldFromA p) = bL.mem S1 (scYieldFromA p) :=
  r_scw P hp (K := layout.sc.YIELD_FROM) (by simp [layout.sc.YIELD_FROM])
theorem r_rmax (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs) : bL.rmax SR p = bL.rmax S1 p :=
  r_scw P hp (K := layout.sc.REFILL_MAX) (by simp [layout.sc.REFILL_MAX])
theorem r_rhead (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs) : bL.rhead SR p = bL.rhead S1 p :=
  r_scw P hp (K := layout.sc.REFILL_HEAD) (by simp [layout.sc.REFILL_HEAD])
theorem r_rtail (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs) : bL.rtail SR p = bL.rtail S1 p :=
  r_scw P hp (K := layout.sc.REFILL_TAIL) (by simp [layout.sc.REFILL_TAIL])

theorem csc_r (P : BootLay1 kb ib nc) : bL.cscW SR = bL.cscW S1 :=
  rd_node P (c := 0#u64) (K := layout.node.CUR_SC) (by rw [w0c]; exact P.w0.nc0) (by simp [layout.node.CUR_SC])

theorem r_scA_tv (P : BootLay1 kb ib nc) : bL.mem SR (scA (bwv TVn)) = 0#u64 :=
  (rd_tv P (K := 3464#u64) (k := 3464) (by simp) (by omega)).trans (by simp [tvW])

theorem r_aff_old (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem SR (affA t) = bL.mem S1 (affA t) :=
  rd_old P ht (K := 3520#u64) (k := 3520) (by simp) (by omega) (by omega)

section zeros
theorem r_bound (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (HR).tcbs) : bL.mem SR (boundA t) = 0#u64 :=
  rd_zero P ht (K := 3368#u64) (k := 3368) (by simp) (by omega) (by omega) (by simp [tvW]) (fun t h => m1_bound P h)
theorem r_yield (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (HR).tcbs) : bL.mem SR (yieldA t) = 0#u64 :=
  rd_zero P ht (K := 3472#u64) (k := 3472) (by simp) (by omega) (by omega) (by simp [tvW]) (fun t h => m1_yield P h)
theorem r_td (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (HR).tcbs) : bL.mem SR (tdA t) = 0#u64 :=
  rd_zero P ht (K := 3528#u64) (k := 3528) (by simp) (by omega) (by omega) (by simp [tvW]) (fun t h => m1_td P h)
theorem r_tl (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (HR).tcbs) : bL.mem SR (tlA t) = 0#u64 :=
  rd_zero P ht (K := 3544#u64) (k := 3544) (by simp) (by omega) (by omega) (by simp [tvW]) (fun t h => m1_tl P h)
theorem r_tr (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (HR).tcbs) : bL.mem SR (trA t) = 0#u64 :=
  rd_zero P ht (K := 3552#u64) (k := 3552) (by simp) (by omega) (by omega) (by simp [tvW]) (fun t h => m1_tr P h)
theorem r_tp (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (HR).tcbs) : bL.mem SR (tpA t) = 0#u64 :=
  rd_zero P ht (K := 3560#u64) (k := 3560) (by simp) (by omega) (by omega) (by simp [tvW]) (fun t h => m1_tp P h)
end zeros

theorem rich_noNt (P : BootLay1 kb ib nc) {n : U64} (hn : n ∈ (HR).ntfns) : False := by
  rcases rich_kind P (show richH kb ib nc n = some .ntfn from hn) with ⟨-, e⟩ | g
  · rcases e with e | ⟨z, e⟩ <;> cases e
  · exact noNt1 P (show n ∈ (H1).ntfns from g)

/-- **`ScExtra` at `w1r`.** -/
theorem rich_scx (P : BootLay1 kb ib nc) : ScExtra bst (HR).tcbs (bootCs nc) (HR).scs (HR).ntfns SR := by
  have W := w1_scx (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have hS : (HR).scs = (H1).scs := rich_scsS P
  have hT : ∀ {x : U64}, x ∈ (H1).tcbs → x ∈ (HR).tcbs := fun hx => (rich_tcbs_iff P).2 (Or.inr hx)
  have h128 := P.w0.nc128
  refine
  { bound := fun t ht h => ?_
    cur := by rw [csc_r P, hS]; exact W.cur
    core := fun c hc => ?_
    bnd := fun t ht h => absurd (r_bound P ht) h
    nsc := fun _ hn => (rich_noNt P hn).elim
    tm := {
      npl := fun c hc => ?_
      lt := fun y hy => r_tz P hy (K := 3544#u64) (k := 3544) (by simp) (by omega) (by omega) (by simp [tvW])
        fun t h => W.tm.lt t h
      rt := fun y hy => r_tz P hy (K := 3552#u64) (k := 3552) (by simp) (by omega) (by omega) (by simp [tvW])
        fun t h => W.tm.rt t h
      pt := fun y hy => r_tz P hy (K := 3560#u64) (k := 3560) (by simp) (by omega) (by omega) (by simp [tvW])
        fun t h => W.tm.pt t h
      root := fun c hc => by
        rw [rd_node P (show c.val < nc from hc) (by simp [layout.node.TIMER_ROOT])]
        exact (W.tm.root c hc).imp id hT
      min := fun c hc => by
        rw [rd_node P (show c.val < nc from hc) (by simp [layout.node.TIMER_MIN])]
        exact (W.tm.min c hc).imp id hT
      core := fun y hy h => absurd (r_td P hy) h
      dn := fun y hy => r_tz P hy (K := 3576#u64) (k := 3576) (by simp) (by omega) (by omega) (by simp [tvW])
        fun t h => m1_dn P h
      dp := fun y hy => r_tz P hy (K := 3584#u64) (k := 3584) (by simp) (by omega) (by omega) (by simp [tvW])
        fun t h => m1_dp P h
      dh := fun c hc => by
        rw [rd_node P (show c.val < nc from hc) (by simp [layout.node.DEBUG_TCBS])]
        exact (W.tm.dh c hc).imp id hT }
    ntb := fun _ hn => (rich_noNt P hn).elim
    rb := {
      tree := fun c hc => ⟨.leaf, {
        rep := TRB.Rep.leaf _ _ (nz_r P hc timer_root_val (by omega) (NZ.ge (by omega)) (by omega))
        nodup := List.nodup_nil
        inT := fun _ h => (List.not_mem_nil h).elim
        armed := fun _ h => (List.not_mem_nil h).elim
        core := fun _ h => (List.not_mem_nil h).elim
        sorted := List.Pairwise.nil
        bal := ⟨0, TRB.Bal.leaf⟩
        black := rfl
        min := nz_r P hc timer_min_val (by omega) (NZ.ge (by omega)) (by omega) }⟩
      armed := fun y hy h => absurd (r_td P hy) h
      idle := fun y hy _ => ⟨r_tl P hy, r_tr P hy, r_tp P hy⟩ }
    scn := fun c hc h => absurd ((r_scNtfn P (by rwa [hS] at hc)).trans (m1_scNtfn P (by rwa [hS] at hc))) h
    yt := ⟨fun c hc h => ?_, fun t ht h => absurd (r_yield P ht) h,
      fun c hc h => absurd ((r_scYf P (by rwa [hS] at hc)).trans (m1_scYf P (by rwa [hS] at hc))) h⟩
    bs := {
      tb := fun t ht h => absurd (r_bound P ht) h
      nt := fun _ hn => (rich_noNt P hn).elim
      sn := fun c hc _ h => absurd ((r_scNtfn P (by rwa [hS] at hc)).trans (m1_scNtfn P (by rwa [hS] at hc))) h }
    tsc := fun p hp hne h0 => ?_
    aff := fun t ht h => ?_ }
  · rcases (rich_tcbs_iff P).1 ht with rfl | h1
    · exact absurd (r_scA_tv P) h
    · rw [r_sc_old P h1] at h ⊢
      obtain ⟨a, b, c⟩ := W.bound t h1 h
      rw [r_scTcb P a, r_scCore P a]
      exact ⟨by rw [hS]; exact a, b, c⟩
  · have hc' : c ∈ (H1).scs := by rwa [hS] at hc
    rw [r_scCore P hc']; exact W.core c hc'
  · have N := w1_nodePlaced (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc
    have := lay_new
    have := P.kbR
    refine ⟨N.align, N.fits, fun t ht => ?_⟩
    rcases (rich_tcbs_iff P).1 ht with rfl | h
    · have h1 := N.fits
      have h2 := N.align
      show (bwv TVn).val + 2 ^ 12 ≤ kb.val + 223488 + c.val * 4288 ∨ kb.val + 223488 + c.val * 4288 + 4288 ≤ (bwv TVn).val
      rw [vTV]; have : c.val < nc := hc
      omega
    · exact N.disj t h
  · have hc' : c ∈ (H1).scs := by rwa [hS] at hc
    rw [r_scTcb P hc'] at h ⊢
    exact hT (W.yt.1 c hc' h)
  · have hp' : p ∈ (H1).scs := by rwa [hS] at hp
    rw [r_scTcb P hp'] at h0 ⊢
    have hx := W.yt.1 p hp' h0
    rw [r_sc_old P hx]
    exact W.tsc p hp' hne h0
  · rcases (rich_tcbs_iff P).1 ht with rfl | h1
    · exact absurd (r_scA_tv P) h
    · rw [r_sc_old P h1] at h ⊢
      have a := (W.bound t h1 h).1
      rw [r_scCore P a, r_aff_old P h1]
      exact W.aff t h1 h

/-- **`XInv` at `w1r`.** -/
theorem rich_xinv (P : BootLay1 kb ib nc) :
    XInv bst (HR).tcbs (bootCs nc) (HR).omega (HR).frame (HR).replies (HR).scs (HR).ntfns (HR).scBits SR :=
  ⟨ObjsOK.of_heap (richH_ok P) (richH_zero P) _, rich_reply P, rich_scx P⟩

/-- **`SCsOK` at `w1r`.** -/
theorem rich_scsok (P : BootLay1 kb ib nc) :
    SCsOK bst (HR).tcbs (HR).omega (HR).frame (HR).scs (HR).scBits (HR).scs SR := by
  have W := w1_scsok (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have X := w1_scx (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have hS : (HR).scs = (H1).scs := rich_scsS P
  have hZ : ∀ p ∈ (H1).scs, (HR).scBits p = (H1).scBits p := fun p hp => by
    obtain ⟨z, hz⟩ := hp
    rw [Heap.scBits_eq hz, Heap.scBits_eq (richH_of_w1 P hz)]
  rw [hS, rich_frame P]
  refine
  { sub := fun b hb => rich_omega_sup P (W.sub b hb)
    ks := W.ks
    ksΩ := fun o ho h8 => rich_omega_sup P (W.ksΩ o ho h8)
    disj := ?_
    all := ?_
    act := ?_
    spor := fun c hc _ => hc
    spSg := W.spSg
    rep := fun c hc _ => hc
    repSg := W.repSg
    scKs := ?_ }
  · intro t ht h1 h2 b hb
    rcases (rich_tcbs_iff P).1 ht with rfl | h
    · exact absurd (r_scA_tv P) h1
    · have a := (X.bound t h (by rwa [r_sc_old P h] at h1)).1
      have e : bL.cscW SR = bL.cscW S1 := csc_r P
      rw [r_sc_old P h] at h1 h2 hb
      rw [e] at h2 ⊢
      rw [hZ _ a] at hb
      rw [hZ _ X.cur]
      exact W.disj t h h1 h2 b hb
  · intro c hc
    obtain ⟨hwf, hm, hf⟩ := W.all c hc
    rw [hZ c hc]
    refine ⟨fun h => ?_, hm, hf⟩
    rw [r_rmax P hc] at h
    have w := hwf h
    exact ⟨w.placed, by rw [r_rmax P hc]; exact w.min_le, by rw [r_rmax P hc]; exact w.le_abs,
      by rw [r_rhead P hc, r_rmax P hc]; exact w.head_lt, by rw [r_rtail P hc, r_rmax P hc]; exact w.tail_lt⟩
  · intro c hc
    rw [r_rmax P hc]; exact W.act c hc
  · intro c hc; rw [hZ c hc]; exact W.scKs c hc

end bxi

end

end Fl4ProofsA64.P3.Wit
