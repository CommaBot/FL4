/-
P3 (aarch64, A64 P7, line `rich`, E1 part 2): **group 1, the set / coverage fields**: `setsInH` and `finCov` at `w1r`.

* `newH_*`: the position of each new object in `newH`;
* `w1Th_far` / `richTh_old`: `w1`'s typed heap holds nothing at the new block, so its objects are `richThA`'s;
* `rich_setsInH` (`SetsInHA`: the pools, tables, `T2`, the VCPUs and the roots sit in `richH`'s `other` objects);
* `rich_finCov` (`FinCovA`: every well-formed spec CNode / TCB has its typed-heap entry).

Hypotheses: `BootLay1`, `BootLayA`, `BootKsA`. Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64WitRichG1A
import Fl4ProofsA64.P3.SlotCoverageBootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

section g1b
variable {kb ib now mt sl : U64} {nc : Nat}

theorem newH_t2 {q : U64} (h : q.val = T2n) : newH q = some (.other 12) := by unfold newH; simp [h]
theorem newH_vr {q : U64} (h : q.val = VRn) : newH q = some (.other 12) := by unfold newH; simp [h]
theorem newH_vb {q : U64} (h : q.val = VBn) : newH q = some (.other 12) := by unfold newH; simp [h]
theorem newH_s2 {q : U64} (h : q.val = S2n) : newH q = some (.other 13) := by unfold newH; simp [h]
theorem newH_hw {q : U64} (h : q.val = HWn) : newH q = some (.other 13) := by unfold newH; simp [h]

/-- **`setsInH`.** -/
theorem rich_setsInH (P : BootLay1 kb ib nc) : SetsInHA (richZA kb ib nc) (richH kb ib nc) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases hp with ((hp | hp) | hp) | hp
    · exact rich_ptH P p (Or.inl hp)
    · exact rich_ptH P p (Or.inr hp)
    · have e : p = bwv T2n := hp
      have hv : p.val = T2n := by rw [e]; exact bwv_val (by norm_num)
      exact ⟨p, 12, richH_new (newH_t2 hv), le_refl _, by norm_num⟩
    · rcases (show p = bwv VBn ∨ p = bwv VRn from hp) with e | e
      · have hv : p.val = VBn := by rw [e]; exact vVB
        exact ⟨p, 12, richH_new (newH_vb hv), le_refl _, by norm_num⟩
      · have hv : p.val = VRn := by rw [e]; exact vVR
        exact ⟨p, 12, richH_new (newH_vr hv), le_refl _, by norm_num⟩
  · rcases hp with hp | hp
    · have e : p = bwv S2n := hp
      have hv : p.val = S2n := by rw [e]; exact bwv_val (by norm_num)
      exact ⟨p, 13, richH_new (newH_s2 hv), le_refl _, by norm_num⟩
    · have e : p = bwv HWn := hp
      have hv : p.val = HWn := by rw [e]; exact bwv_val (by norm_num)
      exact ⟨p, 13, richH_new (newH_hw hv), le_refl _, by norm_num⟩

variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)
include hL hK P

/-- `w1`'s typed heap is empty at the new block. -/
theorem w1Th_far {p : U64} (hp : S2n ≤ p.val) : w1ThA kb ib nc p = none := by
  cases h : w1ThA kb ib nc p with
  | none => rfl
  | some k =>
    exfalso
    have hkb := P.kbR
    have hib := P.ibR
    rcases w1ThA_cases h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | hb
    · rw [e, vRR] at hp; omega
    · rw [e, vRT] at hp; omega
    · unfold FrPg at e; omega
    · rcases bootTh_loc hL hK hb with ⟨c, hc, -, hv, -, -⟩ | ⟨-, i, hi, hv, -, -⟩ <;> omega

/-- A `w1` typed-heap object is `richThA`'s. -/
theorem richTh_old {p : U64} {k : ObjKindA} (h : w1ThA kb ib nc p = some k) : richThA kb ib nc p = some k := by
  have n1 : p ≠ bwv TVn := fun e => by
    rw [e, w1Th_far hL hK P (p := bwv TVn) (by rw [vTV]; norm_num)] at h; cases h
  have n2 : p ≠ bwv VRn := fun e => by
    rw [e, w1Th_far hL hK P (p := bwv VRn) (by rw [vVR]; norm_num)] at h; cases h
  have n3 : p ≠ bwv VBn := fun e => by
    rw [e, w1Th_far hL hK P (p := bwv VBn) (by rw [vVB]; norm_num)] at h; cases h
  unfold richThA
  rw [if_neg n1, if_neg (by rintro (e | e) <;> contradiction)]
  exact w1vTh_old hL hK P h

/-- **`finCov`.** -/
theorem rich_finCov : FinCovA (richZA kb ib nc).th (richSA kb ib nc now mt sl) := by
  have W := w1_slotHeapCovA (kb := kb) (ib := ib) (now := now) (mt := mt) (sl := sl) hL hK
  refine ⟨fun q r cs hk wf => ?_, fun q x hk => ?_⟩
  · change richKA kb ib nc now mt sl q = some (.cnode r cs) at hk
    unfold richKA at hk
    split_ifs at hk with h1 h2 h3 h4 h5 h6
    · cases hk
    · cases hk
    · cases hk
    · cases hk
    · cases hk
      rw [h5, fl4Ptr_specPtr]
      exact richTh_old hL hK P w1ThA_rr
    · cases hk
    · rcases w1vK_cases hL hK P hk with ⟨-, e⟩ | ⟨-, e⟩ | e | e | e
      · cases e
      · cases e
      · cases e
      · cases e
      · exact richTh_old hL hK P (W.cnode q r cs e wf)
  · change richKA kb ib nc now mt sl q = some (.tcb x) at hk
    unfold richKA at hk
    split_ifs at hk with h1 h2 h3 h4 h5 h6
    · rw [h1, fl4Ptr_specPtr]; exact richTh_tv (kb := kb) (ib := ib) (nc := nc)
    · cases hk
    · cases hk
    · rw [h4, fl4Ptr_specPtr]; exact richTh_old hL hK P w1ThA_rt
    · cases hk
    · cases hk
    · rcases w1vK_cases hL hK P hk with ⟨-, e⟩ | ⟨-, e⟩ | e | e | e
      · cases e
      · cases e
      · cases e
      · cases e
      · exact richTh_old hL hK P (W.tcb q x e)

end g1b

end

end Fl4ProofsA64.P3.Wit
