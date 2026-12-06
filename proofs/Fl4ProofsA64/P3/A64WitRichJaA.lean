/-
P3 (aarch64, A64 P7, line `rich`, E1 part G2-j (a)): **the state / CDT / cap-validity fields of `JAtZA` at `w1r`**
(`RichJa`; the scheduler / VSpace / VCPU fields are `P3/A64WitRichJbA`).

`w1`'s `JAtZA` (`w1_jAtZA` at the trivial arch relation) gives every old fact; the new objects (`tv`, the two VCPUs,
the five `w1v` caps, the VCPU caps, the device Untyped) are checked directly. Hypotheses: `BootLay1`, `W1W`.
Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64WitRichJHA
import Fl4ProofsA64.P3.A64WitRichG1bA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp

noncomputable section
open Classical

section ja
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}
variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)
  (hW : W1W kb ib nc r now mt sl uw)

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

include hL hK P in
/-- `w1`'s `JAtZA` at the trivial arch relation. -/
theorem rich_w1J : JAtZA (L := bL) (A := Unit) (fun _ _ => True) (w1ZA kb ib nc) S1 ()
    (w1SA kb ib nc now mt sl) (w1MA ib nc) :=
  w1_jAtZA hL hK P (bootWordsA_w0 (r := r) (now := now) (mt := mt) P.w0 hL.scOff hK.scOff) (fun _ _ => True) trivial

include hL hK P hW

theorem rich_thT (t : U64) : richThA kb ib nc t = some .tcb ↔ t ∈ (richH kb ib nc).tcbs := by
  have J := rich_w1J (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P
  constructor
  · intro h
    rcases richTh_cases h with ⟨rfl, -⟩ | ⟨-, e⟩ | ⟨-, -, -, h'⟩
    · exact richH_tv
    · cases e
    · have := (J.thT t).1 (w1vTh_tcb h')
      exact richH_of_w1 P this
  · intro h
    rcases richH_cases (show richH kb ib nc t = some .tcb from h) with g | ⟨hn, g⟩
    · rcases newH_cases g with ⟨e, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · have : t = bwv TVn := UScalar.eq_of_val_eq (e.trans vTV.symm)
        subst this; exact richTh_tv
      all_goals cases h
    · have n1 : t ≠ bwv TVn := fun e => by subst e; simp [newH, vTV] at hn
      have n2 : t ≠ bwv VRn := fun e => by subst e; simp [newH, vVR] at hn
      have n3 : t ≠ bwv VBn := fun e => by subst e; simp [newH, vVB] at hn
      have h1 : w1ThA kb ib nc t = some .tcb := (J.thT t).2 (by exact g)
      exact richTh_old hL hK P h1

theorem rich_ksFit : (bL.ksb SR).val + ksSizeA ≤ 2 ^ 64 := hK.fit

theorem rich_idleT : ∀ c ∈ (richZA kb ib nc).Cs, bL.mem SR (bL.nodeAt SR c layout.node.IDLE_THREAD) ∈
    (richZA kb ib nc).T := by
  intro c hc
  have hc' : c.val < nc := hc
  rw [richMem_node P hc' (by simp [layout.node.IDLE_THREAD])]
  exact richH_of_w1 P (by exact (rich_w1J (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P).idleT c (show c ∈ (w1ZA kb ib nc).Cs from hc))

theorem rich_idleC : ∀ c ∈ (richZA kb ib nc).Cs, bL.mem SR (bL.nodeAt SR c layout.node.IDLE_SC) ∈
    (richZA kb ib nc).C := by
  intro c hc
  have hc' : c.val < nc := hc
  rw [richMem_node P hc' (by simp [layout.node.IDLE_SC])]
  obtain ⟨z, hz⟩ := (rich_w1J (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P).idleC c (show c ∈ (w1ZA kb ib nc).Cs from hc)
  exact ⟨z, richH_of_w1 P hz⟩

theorem rich_curT : ∀ c ∈ (richZA kb ib nc).Cs, bL.mem SR (bL.nodeAt SR c layout.node.CUR_THREAD) ∈
    (richZA kb ib nc).T := by
  intro c hc
  have hc' : c.val < nc := hc
  rw [richMem_node P hc' (by simp [layout.node.CUR_THREAD])]
  exact richH_of_w1 P (by exact (rich_w1J (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P).curT c (show c ∈ (w1ZA kb ib nc).Cs from hc))

theorem rich_cscC : ∀ c ∈ (richZA kb ib nc).Cs, bL.mem SR (bL.nodeAt SR c layout.node.CUR_SC) ∈
    (richZA kb ib nc).C := by
  intro c hc
  have hc' : c.val < nc := hc
  rw [richMem_node P hc' (by simp [layout.node.CUR_SC])]
  obtain ⟨z, hz⟩ := (rich_w1J (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P).cscC c (show c ∈ (w1ZA kb ib nc).Cs from hc)
  exact ⟨z, richH_of_w1 P hz⟩

theorem rich_scOffD : ∀ p, InDomA (richZA kb ib nc) p →
    specPtr p ≠ (richMA ib nc).idleScOf (richMA ib nc).curCore → specPtr p ≠ Fl4SpecA64.idleScPtr := by
  have J := rich_w1J (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P
  intro p hp hne
  rcases hp with hp | hp | hp | hp
  · obtain ⟨k, hk⟩ : ∃ k, richThA kb ib nc p = some k := by
      cases e : richThA kb ib nc p with
      | none => exact absurd e hp
      | some k => exact ⟨k, rfl⟩
    rcases richTh_cases hk with ⟨rfl, -⟩ | ⟨h | h, -⟩ | ⟨n1, n2, n3, h'⟩
    · exact sp_ne_scA (by norm_num) (by norm_num)
    · subst h; exact sp_ne_scA (by norm_num) (by norm_num)
    · subst h; exact sp_ne_scA (by norm_num) (by norm_num)
    · by_cases hF : p = bwv FRn
      · subst hF; exact sp_ne_scA (by norm_num) (by norm_num)
      · have h1 : w1ThA kb ib nc p = some k := by
          unfold w1vThA at h'; rw [if_neg hF] at h'; exact h'
        exact J.scOffD p (Or.inl (by show w1ThA kb ib nc p ≠ none; rw [h1]; simp)) hne
  · rcases hp with rfl | rfl <;> exact sp_ne_scA (by norm_num) (by norm_num)
  · have : p = bwv S2n := hp
    subst this; exact sp_ne_scA (by norm_num) (by norm_num)
  · have : p = bwv HWn := hp
    subst this; exact sp_ne_scA (by norm_num) (by norm_num)

theorem rich_cv : ∀ y, IsSlotA (richThA kb ib nc) y →
    CapValidA (richThA kb ib nc) (capAtA (bL.mem SR) y) := by
  intro y hy
  have hy' := richIsSlot hL hK P hy
  show CapValidA _ (capA bst SR y)
  rcases rcap_cases P hy' with ⟨h, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · rw [e]
    have c := (rich_w1J (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P).cv y (by rw [← w1OS_eqA hL hK P] at h; exact h)
    change CapValidA (w1ThA kb ib nc) (capA bst S1 y) at c
    revert c
    cases capA bst S1 y <;> intro c <;> try exact c
    · exact ⟨richTh_old hL hK P c.1, c.2⟩
    · exact richTh_old hL hK P c
  · rw [e]
    interval_cases k
    all_goals first | exact trivial | exact fun h => absurd h (by decide)
  · rw [e]; unfold vcC; split_ifs <;> exact trivial
  · rw [e]; exact trivial
  · rw [e]; exact trivial
  · rw [e]; exact richTh_tv

theorem rich_pml (y : U64) (hy : IsSlotA (richThA kb ib nc) y) (p : U64) (mp : Bool) (asid : U64)
    (hc : capAtA (bL.mem SR) y = .Pml4 p mp asid) : p ∈ w1Tb ∧ w1Lv p = 0 := by
  have hy' := richIsSlot hL hK P hy
  change capA bst SR y = .Pml4 p mp asid at hc
  rcases rcap_cases P hy' with ⟨h, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · rw [e] at hc
    exact (rich_w1J (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P).pml y (by rw [← w1OS_eqA hL hK P] at h; exact h) p mp asid hc
  · rw [e] at hc; interval_cases k <;> cases hc
  · rw [e] at hc; unfold vcC at hc; split_ifs at hc <;> cases hc
  · rw [e] at hc; cases hc
  · rw [e] at hc; cases hc
  · rw [e] at hc; cases hc

end ja

end

end Fl4ProofsA64.P3.Wit
