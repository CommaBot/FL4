/-
P3 (aarch64, A64 Stage 7, line S1-C, E3): **l4v's `pt_lookup_from_level` finds a table that a walk slot names** —
the completeness half that `unmap_page_table_loopA` (`P3/VsWalkA`) does not state: that lemma returns the found slot
for `some` and `InvalidRoot` for `none`, and says nothing of *which* slots a `none` run excludes.

* **`lf_hitA`**: if a reachable table `t` of `Tb` has a walk of `va` (`WalkSlotA`, the walk `VsUniqA.s1` gives) down to a
  slot `w` that is a table-reachable valid descriptor naming `pt` (`S1EntryA`), then l4v's lookup from `t` at its level
  returns a slot (`.ok`), not `InvalidRoot`. The proof is the induction `unmap_page_table_loopA` runs, on the walk.

No named premise. New module.
-/
import Fl4ProofsA64.P3.VsWalkA
import Fl4ProofsA64.P3.VsUniqShrinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : Fl4SpecA64.State Unit} {mem : U64 → U64} {ksb : U64}

/-- A shift `sh ≤ 63` as a `U64`. -/
theorem exists_shU {sh : Nat} (h : sh < 64) : ∃ shU : U64, shU.val = sh :=
  ⟨⟨BitVec.ofNat 64 sh⟩, by
    show (BitVec.ofNat 64 sh).toNat = sh
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)⟩

theorem walkIdx_eq_idxA (va : U64) {sh : Nat} {shU : U64} (h : shU.val = sh) : walkIdx va sh 512 = idxA va shU := by
  apply UScalar.eq_of_val_eq
  rw [walkIdx_val va sh 512 (by norm_num) (by norm_num), idxA_val, h]

/-- **`lf_hitA`** (module docstring). -/
theorem lf_hitA (R : VsRelA Pp Tb Lv X Y mem ksb σ) (va pt : U64) {t : U64} {sh : Nat} {w : U64}
    (W : WalkSlotA (S1TabA Tb Y) mem va t sh n w) :
    n = 512 → t ∈ Tb → VsReachA Pp Tb Y mem ksb t → sh = 39 - 9 * Lv t → S1EntryA Pp Tb Y mem ksb w →
    (mem w &&& 3#u64) = 3#u64 → dTabA (mem w) = pt →
    ∃ x, (Fl4SpecA64.ptLookupFromLevelN (Z := Unit) (3 - Lv t) (lvA (3 - Lv t)) (specPtr t) va.bv (specPtr pt)).run σ =
      ({(.ok x, σ)}, False) := by
  induction W with
  | here t sh n =>
    intro hn ht hreach hsh hS hv hd
    subst hn
    obtain ⟨tag', sh', τ, i', hp', hτ, h12', hi', hwe⟩ := hS
    have hi := walkIdx_lt va sh 512 (by norm_num) (by norm_num)
    have hτt := (peAF_injA_s (S1TabA.mod4k R hτ) (R.al_mod ht) hi' hi hwe.symm).1
    subst hτt
    -- the shift of the path to `τ`
    have hsh' : sh' = 39 - 9 * Lv τ := by
      rcases (R.path_props hp').2 with ⟨-, -, h⟩ | ⟨-, -, y, hy, -, hq⟩
      · exact h
      · exact absurd (hq ▸ ht) (R.ytb y hy)
    have hlt : Lv τ < 3 := by have := R.lv τ ht; omega
    obtain ⟨m, hm⟩ : ∃ m, 3 - Lv τ = m + 1 := ⟨2 - Lv τ, by omega⟩
    obtain ⟨shU, hshU⟩ := exists_shU (sh := sh) (by omega)
    have hidx : walkIdx va sh 512 = idxA va shU := walkIdx_eq_idxA va hshU
    obtain ⟨t', hk, hty, hrel⟩ := R.pt τ ht
    have hpre := hrel hreach (walkIdx va sh 512) hi
    have hshl : shU.val = 12 + 9 * (m + 1) := by rw [hshU]; omega
    have hread := ptesOf_atA hk (ptT := Fl4SpecA64.levelType (lvA (m + 1)))
      (by rw [hty, levelType_lvA (by omega)]; congr 1; omega) (R.al_mod ht) hi
    have hso := slotOffA va τ shU (l := m + 1) (by omega) hshl
    have hso' : Fl4SpecA64.ptSlotOffset (lvA (m + 1)) (specPtr τ) va.bv = specPtr (peAF τ (walkIdx va sh 512)) := by
      rw [hidx]; exact hso
    rw [← hso'] at hread
    rw [hm]
    rw [ptLookupFromLevelN_succA m (lvA (m + 1)) _ _ _ σ _ (lvA_pos (by omega) (by omega)) hread]
    generalize hpe : Fl4SpecA64.ptApply t' (walkIdx va sh 512).bv = pte at hpre hread
    cases pte with
    | invalidPTE => exact absurd (hpre.symm.trans ((and3_bits_sh _).1 hv).1) Bool.false_ne_true
    | pagePTE pa sm pat prt =>
      exfalso
      obtain ⟨-, -, -, hk3, -⟩ := hpre
      have := hk3.1 ((and3_bits_sh _).1 hv).2
      omega
    | pageTablePTE ppn =>
      obtain ⟨-, -, -, h44, hppn, hT, hL⟩ := hpre
      subst hppn
      rw [if_pos (show (Fl4SpecA64.PTE.pageTablePTE (ppnA (mem (peAF τ (walkIdx va sh 512))))).isPageTablePTE = true from rfl),
        pptrFromPte_tabA _ h44]
      rw [hd, if_pos rfl]
      exact ⟨_, rfl⟩
  | @down t sh n w h3 h12 hc W' ih =>
    intro hn ht hreach hsh hS hv hd
    subst hn
    have hi := walkIdx_lt va sh 512 (by norm_num) (by norm_num)
    have hlt : Lv t < 3 := by have := R.lv t ht; omega
    obtain ⟨m, hm⟩ : ∃ m, 3 - Lv t = m + 1 := ⟨2 - Lv t, by omega⟩
    obtain ⟨shU, hshU⟩ := exists_shU (sh := sh) (by omega)
    have hidx : walkIdx va sh 512 = idxA va shU := walkIdx_eq_idxA va hshU
    obtain ⟨t', hk, hty, hrel⟩ := R.pt t ht
    have hpre := hrel hreach (walkIdx va sh 512) hi
    have hshl : shU.val = 12 + 9 * (m + 1) := by rw [hshU]; omega
    have hread := ptesOf_atA hk (ptT := Fl4SpecA64.levelType (lvA (m + 1)))
      (by rw [hty, levelType_lvA (by omega)]; congr 1; omega) (R.al_mod ht) hi
    have hso := slotOffA va t shU (l := m + 1) (by omega) hshl
    have hso' : Fl4SpecA64.ptSlotOffset (lvA (m + 1)) (specPtr t) va.bv = specPtr (peAF t (walkIdx va sh 512)) := by
      rw [hidx]; exact hso
    rw [← hso'] at hread
    have hreach' : VsReachA Pp Tb Y mem ksb (dTabA (mem (peAF t (walkIdx va sh 512)))) := by
      obtain ⟨tag, sh0, htag, hpath⟩ := hreach
      have hsh0 : sh0 = 39 - 9 * Lv t := by
        rcases (R.path_props hpath).2 with ⟨-, -, hsh0⟩ | ⟨-, -, y, hy, -, hq⟩
        · exact hsh0
        · exact absurd (hq ▸ ht) (R.ytb y hy)
      exact ⟨tag, sh0 - 9, htag, .child hpath (Or.inl ht) (by omega) hi h3⟩
    rw [hm]
    rw [ptLookupFromLevelN_succA m (lvA (m + 1)) _ _ _ σ _ (lvA_pos (by omega) (by omega)) hread]
    generalize hpe : Fl4SpecA64.ptApply t' (walkIdx va sh 512).bv = pte at hpre hread
    obtain ⟨hb0, hb1⟩ := (and3_bits_sh _).1 h3
    cases pte with
    | invalidPTE => exact absurd (hpre.symm.trans hb0) Bool.false_ne_true
    | pagePTE pa sm pat prt =>
      exfalso
      obtain ⟨-, -, -, hk3, -⟩ := hpre
      have := hk3.1 hb1
      omega
    | pageTablePTE ppn =>
      obtain ⟨-, -, -, h44, hppn, hT, hL⟩ := hpre
      subst hppn
      rw [if_pos (show (Fl4SpecA64.PTE.pageTablePTE (ppnA (mem (peAF t (walkIdx va sh 512))))).isPageTablePTE = true from rfl),
        pptrFromPte_tabA _ h44]
      by_cases hq : dTabA (mem (peAF t (walkIdx va sh 512))) = pt
      · rw [hq, if_pos rfl]
        exact ⟨_, rfl⟩
      · rw [if_neg (fun e => hq (specPtr_inj e)), lvA_pred (by omega) (by omega), Nat.add_sub_cancel]
        have hL' : 3 - Lv (dTabA (mem (peAF t (walkIdx va sh 512)))) = m := by omega
        have := ih rfl hT hreach' (by omega) hS hv hd
        rw [hL'] at this
        exact this
end

end

end Fl4ProofsA64.P3
