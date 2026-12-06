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
  show richFM nc _ _ = _
  rw [richFM_keep (b := b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  unfold w1vFM
  rw [if_neg (by omega), w1vM_keep (b := b) (by omega) (by omega) (by omega)]
  rfl

/-- The ASID-table words at `w1r`. -/
theorem rich_asid_word (P : BootLay1 kb ib nc) (i : U64) (hi : i.val < 128) :
    bL.mem SR (wa kb (AtOff i)) = if i.val = 0 then bwv PLb else 0#u64 := by
  have hoff := AtOff.val_eq i
  rw [Nat.mod_eq_of_lt hi] at hoff
  have hk := P.w0.kbw
  have hkb := P.kbR
  have hv : (wa kb (AtOff i)).val = kb.val + (AtOff i).val := wadd_val (by omega)
  rw [rich_mem_lo P (by omega)]
  show w1M kb ib nc r now mt sl uw _ = _
  by_cases e : i.val = 0
  · rw [if_pos e, w1M_ks P (o := 772352) (by omega) (by omega)]
    unfold ksW1
    rw [if_neg (by omega), if_pos rfl]
  · rw [if_neg e, w1M_ksOld P (by omega) hv (by omega) (by omega) (by omega)]
    exact boot_asZero P.w0 _ (asW_at kb i)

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
    (w1M_root P (o := 397312 + o.val) (by omega) (by omega)).trans (rootW_pl ho _)
  exact base

end r2c

end

end Fl4ProofsA64.P3.Wit
