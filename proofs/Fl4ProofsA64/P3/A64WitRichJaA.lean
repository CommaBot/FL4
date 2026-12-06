/-
P3 (aarch64, A64 P7, line `rich`, E1 part G2-j (a)): **the state / CDT / cap-validity fields of `JAtZA` at `w1r`**
(`RichJa`; the scheduler / VSpace / VCPU fields are `P3/A64WitRichJbA`).

`w1`'s `JAtZA` (`w1_jAtZA` at the trivial arch relation) gives every old fact; the new objects (`tv`, the two VCPUs,
the five `w1v` caps, the VCPU caps, the device Untyped) are checked directly. Hypotheses: `BootLay1`, `W1W`.
Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64WitRichJHA
import Fl4ProofsA64.P3.A64WitRichG1bA
import Fl4ProofsA64.P3.A64WitRichG6A
import Fl4ProofsA64.P3.A64WitRichG2A
import Fl4ProofsA64.P3.A64WitRichJbA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp

noncomputable section
open Classical

section jaPure

theorem newC_wfA {k : Nat} (hk : k < 5) : CapWfA (newC k) := by
  unfold newC
  split_ifs with h0 h1 h2 h3
  · exact ⟨by decide, by decide⟩
  · exact (by decide : (3 : Nat) < 2 ^ 16)
  · exact (by decide : (2 : Nat) < 2 ^ 16)
  · exact (by decide : (0 : Nat) < 2 ^ 16)
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show SpNoOvA (bwv FRn) 21
    exact spNoOvA_of (by rw [bwv_val (n := FRn) (by norm_num)]; omega)
      (by rw [bwv_val (n := FRn) (by norm_num)]; omega)

theorem devC_wfA : CapWfA devC := by
  show SpNoOvA (bwv DVn) 12
  exact spNoOvA_of (by rw [bwv_val (n := DVn) (by norm_num)]; omega)
    (by rw [bwv_val (n := DVn) (by norm_num)]; omega)

theorem rcapOf_wfA (nc i : Nat) : CapWfA (rcapOf nc i) := by
  unfold rcapOf
  split_ifs with h1 h2 h3 h4
  · exact newC_wfA (by omega)
  · unfold vcC; exact trivial
  · unfold tvC; exact trivial
  · exact devC_wfA
  · exact capOf_wfA nc i

theorem tcbVm_slot {i : Nat} (hi : i < tcbSlotsA) :
    Fl4SpecA64.tcbCnodeMap tcbVmA (Fl4SpecA64.tcbCnodeIndex i) = some .nullCap := by
  unfold tcbSlotsA at hi
  interval_cases i <;>
    simp [Fl4SpecA64.tcbCnodeMap, Function.update_apply, tcbIdx_eq, Fl4SpecA64.tcbStage2Slot,
      Fl4SpecA64.tcbHighVSpaceSlot, tcbVmA, Fl4SpecA64.defaultTcb, Fl4SpecA64.ExtTcb.default]

end jaPure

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


/-! ## Placement and the core count -/

theorem rich_csN : ∃ n, 0 < n ∧ n ≤ 128 ∧ ∀ c : U64, c ∈ (richZA kb ib nc).Cs ↔ c.val < n :=
  (rich_w1J (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P).csN

omit hW in
/-- Every `w1` object ends below the image page's end. -/
theorem w1Th_end {p : U64} {k : ObjKindA} (h : w1ThA kb ib nc p = some k) : p.val + k.size ≤ IMb + 4096 := by
  have hk := P.kbR
  have hi := P.ibR
  rcases w1ThA_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hF, rfl⟩ | hb
  · have : (ObjKindA.cnode 13).size = 262144 := rfl
    rw [this, vRR]; norm_num
  · have : ObjKindA.tcb.size = 4096 := rfl
    rw [this, vRT]; norm_num
  · have : (ObjKindA.other 4096).size = 4096 := rfl
    rw [this]; unfold FrPg at hF; omega
  · rcases bootTh_loc hL hK hb with ⟨c, hc, -, hv, -, hs⟩ | ⟨-, i, hi', hv, -, hs⟩ <;> rw [hs] <;> omega

omit hW in
/-- **The objects of `richThA`**: the four new ones, or a `w1` object. -/
theorem richTh_info {p : U64} {k : ObjKindA} (h : richThA kb ib nc p = some k) :
    (p.val = TVn ∧ k.size = 4096) ∨ (p.val = VRn ∧ k.size = 4096) ∨ (p.val = VBn ∧ k.size = 4096) ∨
      (p.val = FRn ∧ k.size = 2 ^ 21) ∨ (w1ThA kb ib nc p = some k ∧ p.val + k.size ≤ IMb + 4096) := by
  rcases richTh_cases h with ⟨rfl, rfl⟩ | ⟨hp, rfl⟩ | ⟨-, -, -, h'⟩
  · exact Or.inl ⟨vTV, rfl⟩
  · rcases hp with rfl | rfl
    · exact Or.inr (Or.inl ⟨vVR, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨vVB, rfl⟩))
  · unfold w1vThA at h'
    split_ifs at h' with e
    · cases h'; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [e]; exact vFR, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h', w1Th_end hL hK P h'⟩)))

theorem rich_place : PlaceA (richThA kb ib nc) (bL.ksb SR) := by
  have J := rich_w1J (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P
  have W : PlaceA (w1ThA kb ib nc) kb := J.place
  have hk := P.kbR
  have hf : ksSizeA = 788736 := rfl
  show PlaceA (richThA kb ib nc) kb
  refine ⟨fun p k h => ?_, fun p k h => ?_, fun p q kp kq hp hq hne => ?_, fun p k h hn => ?_, fun i hi => ?_,
    fun p k h => ?_⟩
  · rcases richTh_info hL hK P h with ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨ho, -⟩ <;> first | (rw [s]; omega) | exact W.align p k ho
  · rcases richTh_info hL hK P h with ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨ho, -⟩ <;> first | omega | exact W.fit p k ho
  · have hne' : p.val ≠ q.val := fun h => hne (UScalar.eq_of_val_eq h)
    rcases richTh_info hL hK P hp with ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨ho, he⟩ <;>
      rcases richTh_info hL hK P hq with ⟨e', s'⟩ | ⟨e', s'⟩ | ⟨e', s'⟩ | ⟨e', s'⟩ | ⟨ho', he'⟩
    all_goals first | omega | exact W.apart p q kp kq ho ho' hne
  · rcases richTh_info hL hK P h with ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨ho, -⟩
    all_goals first | (right; omega) | exact W.ks p k ho hn
  · exact richTh_oldG6 hL hK P (W.irq i hi)
  · rcases richTh_info hL hK P h with ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨ho, -⟩
    all_goals first | (intro e0; have : p.val = 0 := by rw [e0]; rfl
                       omega) | exact W.nz p k ho

omit hW in
theorem rich_boot_lt {p : U64} {k : ObjKindA} (hb : bootThA kb ib nc p = some k) : p.val + 4096 ≤ RRb := by
  have hkb := P.kbR
  have hib := P.ibR
  rcases bootTh_loc hL hK hb with ⟨c, hc, -, hv, -⟩ | ⟨-, i, hi, hv, -⟩ <;> omega

omit hW in
/-- A boot slot (idle TCB / IRQ node) reads the same cap at `w1r` as at `w1` (`Null`). -/
theorem rich_memEq {y : U64} (hy : IsSlotA (bootThA kb ib nc) y) :
    capAtA (bL.mem SR) y = capAtA (bL.mem S1) y := by
  have hnc := P.w0.nc128
  have hle : y.val + 32 ≤ RRb := by
    obtain ⟨p, ⟨n, hn, i, hi, e⟩ | ⟨ht, i, hi, e⟩⟩ := hy
    · have hp := rich_boot_lt hL hK P hn
      have hn0 : n = 0 := by
        rcases bootTh_loc hL hK hn with ⟨-, -, -, -, e', -⟩ | ⟨-, -, -, -, e', -⟩
        · cases e'
        · exact ObjKindA.cnode.inj e'
      subst hn0
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      rw [e, slotAddrA_zero]; omega
    · have hp := rich_boot_lt hL hK P ht
      unfold tcbSlotsA at hi
      have := slotAddrA_valN (p := p) (j := i) (by omega)
      rw [e, this]; omega
  exact (rich_cap_keep hnc (Or.inl (by omega)) : capA bst SR y = capA bst S1 y)

omit hW in
/-- **`StateRelA` at `w1r`.** -/
theorem rich_stateRelA :
    StateRelA (richThA kb ib nc) (bL.mem SR) (richSA kb ib nc now mt sl) := by
  have J := rich_w1J (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P
  have hnc := P.w0.nc128
  have back : ∀ {p : U64} {k : ObjKindA}, w1vThA kb ib nc p = some k → (∀ z, k ≠ .other z) →
      w1ThA kb ib nc p = some k := by
    intro p k h hk
    unfold w1vThA at h
    split_ifs at h
    · cases h; exact absurd rfl (hk _)
    · exact h
  constructor
  · intro p r' h
    rcases richTh_cases h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, h'⟩
    · cases e
    · cases e
    · have hb := back h' (fun _ e => by cases e)
      rcases w1ThA_cases hb with ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | hbt
      · obtain rfl : r' = 13 := ObjKindA.cnode.inj e
        refine ⟨_, richK_rr, richCs_wf nc, fun idx hl => ?_⟩
        obtain ⟨hj, ha, -⟩ := rr_capA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hl
        refine ⟨absCapA (rcapOf nc (blvA idx)), by simp [richCsA, hl], ?_⟩
        rw [ha]
        have hc : capAtA (bL.mem SR) (rs (blvA idx)) = rcapOf nc (blvA idx) := rich_cap_rs P hj
        rw [hc]
        exact CapRelA.of_abs (rcapOf_wfA nc _) rfl
      · cases e
      · cases e
      · rcases bootTh_loc hL hK hbt with ⟨-, -, -, -, e', -⟩ | ⟨-, -, -, -, e', -⟩
        · cases e'
        · obtain rfl : r' = 0 := ObjKindA.cnode.inj e'
          obtain ⟨cs, hcs, wf, hsl⟩ := J.st.cnode p 0 hb
          refine ⟨cs, ?_, wf, fun idx hl => ?_⟩
          · have hp := rich_boot_lt hL hK P hbt
            have hlt := w1Th_lt hL hK P hb
            show richKA kb ib nc now mt sl (specPtr p) = _
            rw [richKA_w1 hL hK P hlt (by omega) (by omega) (by omega) (by omega)]
            exact hcs
          · obtain ⟨ac, hac, hrel⟩ := hsl idx hl
            refine ⟨ac, hac, ?_⟩
            obtain rfl : idx = [] := List.eq_nil_of_length_eq_zero hl
            rw [slotAddrA_nil] at hrel ⊢
            rw [rich_memEq hL hK P (y := p) ⟨p, Or.inl ⟨0, hbt, 0, by norm_num, (slotAddrA_zero p).symm⟩⟩]
            exact hrel
  · intro t h
    rcases richTh_cases h with ⟨rfl, -⟩ | ⟨-, e⟩ | ⟨-, -, -, h'⟩
    · refine ⟨tcbVmA, richK_tv, fun i hi => ?_⟩
      refine ⟨.nullCap, tcbVm_slot hi, ?_⟩
      have hv : (slotAddrA (specPtr (bwv TVn)) (BitVec.ofNat 64 i)).val = TVn + 32 * i := by
        unfold tcbSlotsA at hi
        rw [slotAddrA_valN (by rw [vTV]; omega), vTV]
      have hc : capAtA (bL.mem SR) (slotAddrA (specPtr (bwv TVn)) (BitVec.ofNat 64 i)) = .Null :=
        capR_tv hnc (by unfold tcbSlotsA at hi; exact hi) hv
      rw [hc]; exact CapRelA.null
    · cases e
    · have hb := back h' (fun _ e => by cases e)
      rcases w1ThA_cases hb with ⟨-, e⟩ | ⟨rfl, -⟩ | ⟨-, e⟩ | hbt
      · cases e
      · refine ⟨rootTcbBA, richK_rt, fun i hi => ?_⟩
        refine ⟨absCapA (rtCapA i), rootTcbA_slot hi, ?_⟩
        have hi7 : i < 7 := hi
        have hv : (slotAddrA (specPtr (bwv RTb)) (BitVec.ofNat 64 i)).val = RTb + 32 * i := by
          unfold tcbSlotsA at hi
          rw [slotAddrA_valN (by rw [vRT]; omega), vRT]
        have hc : capAtA (bL.mem SR) (slotAddrA (specPtr (bwv RTb)) (BitVec.ofNat 64 i)) = rtCapA i := by
          have h1 : capAtA (bL.mem SR) (slotAddrA (specPtr (bwv RTb)) (BitVec.ofNat 64 i)) =
              capAtA (bL.mem S1) (slotAddrA (specPtr (bwv RTb)) (BitVec.ofNat 64 i)) :=
            (rich_cap_keep hnc (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) :
              capA bst SR _ = capA bst S1 _)
          rw [h1]
          exact rt_capA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hi
        rw [hc]
        exact CapRelA.of_abs (rtCapA_wf i) rfl
      · cases e
      · have hp := rich_boot_lt hL hK P hbt
        have hlt := w1Th_lt hL hK P hb
        obtain ⟨x, hx, hs⟩ := J.st.tcb t hb
        refine ⟨x, ?_, fun i hi => ?_⟩
        · show richKA kb ib nc now mt sl (specPtr t) = _
          rw [richKA_w1 hL hK P hlt (by omega) (by omega) (by omega) (by omega)]
          exact hx
        · obtain ⟨ac, hac, hrel⟩ := hs i hi
          refine ⟨ac, hac, ?_⟩
          rw [rich_memEq hL hK P (y := slotAddrA (specPtr t) (BitVec.ofNat 64 i))
            ⟨t, Or.inr ⟨hbt, i, hi, rfl⟩⟩]
          exact hrel

end ja

end

end Fl4ProofsA64.P3.Wit
