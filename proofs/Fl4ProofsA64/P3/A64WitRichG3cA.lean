/-
P3 (aarch64, A64 P7, line `rich`, E1 part 6): **`bufVs` and `vsVc` at `w1r`** (the rich analogues of `w1_bufVsA` and
the VCPU-word disjointness): the root IPC buffer is off the installed pool, its tables and the ASID table, and no
Stage-1 footprint word lies in a VCPU page. Hypotheses: `BootLay1`. New module.
-/
import Fl4ProofsA64.P3.A64WitRichG3bA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section g3c
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

set_option hygiene false in
local notation "SR" => richS kb ib nc r now mt sl uw

/-- A page of `utVsPtA` at `w1r` is the pool or a Stage-1 table. -/
theorem rich_utVs_val {p : U64} (h : p ∈ utVsPtA bst w1Pp w1Tb w1Lv SR) :
    p.val = PLb ∨ p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := by
  rcases h with h | h
  · exact Or.inl h.1
  · rcases VsRt_sub h with g | g | g | g
    · exact Or.inr (Or.inl g)
    · exact Or.inr (Or.inr (Or.inl g))
    · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr g)))

/-- **`bufVs` at `w1r`.** -/
theorem rich_bufVs (P : BootLay1 kb ib nc) :
    ∀ b, Fl4ProofsA64.P3.Endp.BufW w1BfA b → ¬ VsR (bL.ksb SR) (utVsPtA bst w1Pp w1Tb w1Lv SR) b := by
  intro b hb h
  have bv : IPb ≤ b.val ∧ b.val < IPb + 1024 := by
    obtain ⟨bp, hbp, k, hk, rfl⟩ := hb
    obtain rfl : bp = (bwv IPb, specPtr (bwv IPb)) := hbp
    dsimp only
    rw [bufW_ipb hk]; omega
  obtain ⟨b1, b2⟩ := bv
  have kbR := P.kbR
  have ibR := P.ibR
  change VsR kb _ b at h
  rcases h with ⟨p, hp, o, h1, h2, e⟩ | ⟨o, o1, o2, -, e⟩
  · have pv := rich_utVs_val hp
    have ev : (wa p o).val = p.val + o.val := waV (by omega)
    rw [e, ev] at b1 b2
    omega
  · have ev : (wa kb o).val = kb.val + o.val := waV (by omega)
    rw [e, ev] at b1 b2
    omega

/-- **`vsVc` at `w1r`.** -/
theorem rich_vsVc (P : BootLay1 kb ib nc) :
    ∀ b, VsFootA (richZA kb ib nc).Pp (richZA kb ib nc).S1 (richZA kb ib nc).Y (bL.ksb SR) b →
      ¬ VcW (richZA kb ib nc).V b := by
  intro b h ⟨v, hv, o, ho, ho8, e⟩
  have kbR := P.kbR
  have hkw := P.w0.kbw
  have h128 := P.w0.nc128
  have hv' : v = bwv VBn ∨ v = bwv VRn := hv
  have hvv : v.val = VBn ∨ v.val = VRn := by
    rcases hv' with rfl | rfl
    · left; rw [vVB]
    · right; rw [vVR]
  have ev : (wa v o).val = v.val + o.val := waV (by rcases hvv with h | h <;> omega)
  have hY : ∀ y ∈ (richZA kb ib nc).Y, y = bwv HWn := fun y hy => hy
  have hPp : ∀ p ∈ (richZA kb ib nc).Pp, p.val = PLb := fun p hp => hp
  have hS1 : ∀ p ∈ (richZA kb ib nc).S1, p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b :=
    fun p hp => w1Tb_val (rich_s1 hp)
  have e4096 : (4096#u64 : U64).val = 4096 := rfl
  cases h with
  | asid hi hh =>
    have := atAF_valA hkw hh
    have e' : atAF kb hi = wa v o := e
    rw [e', ev] at this; rcases hvv with h | h <;> omega
  | pool p lo hp hl =>
    have := hPp p hp
    have h2 := peAF_valA (p := p) (by omega) hl
    rw [e, ev] at h2; rcases hvv with h | h <;> omega
  | pt p i hp hi =>
    have := hS1 p hp
    have h2 := peAF_valA (p := p) (by rcases this with h | h | h | h <;> omega) hi
    rw [e, ev] at h2; rcases hvv with h | h <;> rcases this with h' | h' | h' | h' <;> omega
  | high y i hy hi =>
    have hy' := hY y hy
    subst hy'
    have h1 : (wa (bwv HWn) 4096#u64).val = HWn + 4096 := by rw [waV (by rw [vHW]; omega), vHW]; omega
    have h2 := peAF_valA (p := wa (bwv HWn) 4096#u64) (by omega) hi
    rw [e, ev] at h2; rcases hvv with h | h <;> omega

end g3c
end
end Fl4ProofsA64.P3.Wit
