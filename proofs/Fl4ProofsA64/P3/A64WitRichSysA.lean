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
theorem rich_osOK (P : BootLay1 kb ib nc) : OSOK HR.tcbs HR.omega HR.frame (richOS kb ib nc) := by
  have W := w1_osOK P
  rw [rich_frame P]
  have hT : H1.tcbs ⊆ HR.tcbs := fun t ht => richH_of_w1 P ht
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
      · have hK : (⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩ : U64).val = i.val * 32 + o.val := wv (by omega)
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
    Fl4ProofsA64.P1.UserOK bst HR.tcbs (bootCs nc) HR.omega HR w1U SR := by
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

end

end Fl4ProofsA64.P3.Wit
