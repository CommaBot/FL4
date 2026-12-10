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
import Fl4ProofsA64.P3.A64WitRichSysLA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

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

theorem rich_back {kb ib : U64} {nc : Nat} {p : U64} {k : ObjKindA} (h : w1vThA kb ib nc p = some k)
    (hk : ∀ z, k ≠ .other z) : w1ThA kb ib nc p = some k := by
  unfold w1vThA at h
  split_ifs at h
  · cases h; exact absurd rfl (hk _)
  · exact h

/-- A root slot that `rcapOf` leaves `Null` and that is not below the new ones lies in the gap or beyond. -/
theorem rcapOf_null_pos {nc j : Nat} (h53 : 53 + nc ≤ j) (h : rcapOf nc j = .Null) :
    60 + nc ≤ j ∧ j ≠ 62 + nc ∧ j ≠ 63 + nc := by
  unfold rcapOf at h
  split_ifs at h with b1 b2 b3 b4
  · exfalso
    rcases newC_cap_cases (c := .Null) (k := j - (53 + nc)) (by omega) h.symm with e | e | e | e | e <;> cases e
  · exfalso; unfold vcC at h; split_ifs at h <;> cases h
  · exfalso; simp [tvC] at h
  · exfalso; simp [devC] at h
  · exact ⟨by omega, by omega, by omega⟩

/-- **The ghost parent map `w1Par` is `MdbOK` over `richG`** (as `w1_mdbOK_par`). -/
theorem rich_mdbOK_par {nc : Nat} (hnc : nc ≤ 128) : Fl4Proofs.P3.Mdb.MdbOK w1Par (richG nc) where
  nodup := richG_nodup hnc
  par_mem y x h := by
    rcases w1Par_some_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨richG_mem.2 (Or.inl (by simp)), richG_mem.2 (Or.inl (by simp))⟩
  seg ch hch A u B hsp := by
    simp only [richG, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at hch
    rcases hch with (rfl | rfl | rfl) | ⟨i, hi, rfl⟩
    · rcases A with _ | ⟨a, A⟩
      · simp only [List.nil_append, List.cons.injEq] at hsp
        obtain ⟨rfl, rfl⟩ := hsp
        refine ⟨[ts 0#u64], [], rfl, fun v => ?_⟩
        rw [w1Par_desc_iff]
        have h23 : rs 2 ≠ rs 3 := fun e => by have := rs_inj (by omega) (by omega) e; omega
        have h210 : rs 2 ≠ rs 10 := fun e => by have := rs_inj (by omega) (by omega) e; omega
        simp [h23, h210]
      · rcases A with _ | ⟨a2, A⟩
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsp
          obtain ⟨-, rfl, rfl⟩ := hsp
          refine ⟨[], [], rfl, fun v => ?_⟩
          rw [w1Par_desc_iff]
          have h0 : ts 0#u64 ≠ rs 2 := (rs_ne_ts (by omega) (by simp)).symm
          have h1 : ts 0#u64 ≠ rs 3 := (rs_ne_ts (by omega) (by simp)).symm
          have h2 : ts 0#u64 ≠ rs 10 := (rs_ne_ts (by omega) (by simp)).symm
          simp [h0, h1, h2]
        · simp at hsp
    · rcases A with _ | ⟨a, A⟩
      · simp only [List.nil_append, List.cons.injEq] at hsp
        obtain ⟨rfl, rfl⟩ := hsp
        refine ⟨[ts 1#u64], [], rfl, fun v => ?_⟩
        rw [w1Par_desc_iff]
        have h32 : rs 3 ≠ rs 2 := fun e => by have := rs_inj (by omega) (by omega) e; omega
        have h310 : rs 3 ≠ rs 10 := fun e => by have := rs_inj (by omega) (by omega) e; omega
        simp [h32, h310]
      · rcases A with _ | ⟨a2, A⟩
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsp
          obtain ⟨-, rfl, rfl⟩ := hsp
          refine ⟨[], [], rfl, fun v => ?_⟩
          rw [w1Par_desc_iff]
          have h0 : ts 1#u64 ≠ rs 2 := (rs_ne_ts (by omega) (by simp)).symm
          have h1 : ts 1#u64 ≠ rs 3 := (rs_ne_ts (by omega) (by simp)).symm
          have h2 : ts 1#u64 ≠ rs 10 := (rs_ne_ts (by omega) (by simp)).symm
          simp [h0, h1, h2]
        · simp at hsp
    · rcases A with _ | ⟨a, A⟩
      · simp only [List.nil_append, List.cons.injEq] at hsp
        obtain ⟨rfl, rfl⟩ := hsp
        refine ⟨[ts 2#u64], [], rfl, fun v => ?_⟩
        rw [w1Par_desc_iff]
        have h102 : rs 10 ≠ rs 2 := fun e => by have := rs_inj (by omega) (by omega) e; omega
        have h103 : rs 10 ≠ rs 3 := fun e => by have := rs_inj (by omega) (by omega) e; omega
        simp [h102, h103]
      · rcases A with _ | ⟨a2, A⟩
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsp
          obtain ⟨-, rfl, rfl⟩ := hsp
          refine ⟨[], [], rfl, fun v => ?_⟩
          rw [w1Par_desc_iff]
          have h0 : ts 2#u64 ≠ rs 2 := (rs_ne_ts (by omega) (by simp)).symm
          have h1 : ts 2#u64 ≠ rs 3 := (rs_ne_ts (by omega) (by simp)).symm
          have h2 : ts 2#u64 ≠ rs 10 := (rs_ne_ts (by omega) (by simp)).symm
          simp [h0, h1, h2]
        · simp at hsp
    · obtain ⟨h1, -, h3, h4, h5⟩ := richSingle_mem.1 hi
      rcases A with _ | ⟨a, A⟩
      · simp only [List.nil_append, List.cons.injEq] at hsp
        obtain ⟨rfl, rfl⟩ := hsp
        refine ⟨[], [], rfl, fun v => ?_⟩
        rw [w1Par_desc_iff]
        have hi2 : rs i ≠ rs 2 := fun e => h3 (rs_inj (by omega) (by omega) e)
        have hi3 : rs i ≠ rs 3 := fun e => h4 (rs_inj (by omega) (by omega) e)
        have hi10 : rs i ≠ rs 10 := fun e => h5 (rs_inj (by omega) (by omega) e)
        simp [hi2, hi3, hi10]
      · simp at hsp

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
    rcases richTh_casesS h with ⟨rfl, -⟩ | ⟨-, e⟩ | ⟨-, -, -, h'⟩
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
    rcases richTh_casesS hk with ⟨rfl, -⟩ | ⟨h | h, -⟩ | ⟨n1, n2, n3, h'⟩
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
  rcases richTh_casesS h with ⟨rfl, rfl⟩ | ⟨hp, rfl⟩ | ⟨-, -, -, h'⟩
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
    rcases richTh_casesS h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, h'⟩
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
    rcases richTh_casesS h with ⟨rfl, -⟩ | ⟨-, e⟩ | ⟨-, -, -, h'⟩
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

/-! ## The CDT, the tree and `is_original_cap` -/

omit hL hK hW in
/-- A root slot's `NEXT` word beyond the written ones is `w1`'s. -/
theorem rich_w24_keep {j : Nat} (hj : j < 8192) (h1 : 60 + nc ≤ j) (h2 : j ≠ 62 + nc) (h3 : j ≠ 63 + nc) :
    bL.mem SR (wa (rs j) 24#u64) = bL.mem S1 (wa (rs j) 24#u64) := by
  have hnc := P.w0.nc128
  have hv := rs_val hj
  have v : (wa (rs j) 24#u64).val = RRb + 32 * j + 24 := by
    rw [wa_lit (y := 24#u64) (n := 24) rfl (by omega), hv]
  refine richMem_S1 (fun _ => ?_)
  rw [richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  show w1vFM nc _ _ = _
  rw [w1vFM_out (by omega), w1vM_keep (by omega) (by omega) (by omega)]

omit hL hK hW in
/-- **The revocable bit of root slot `j` at `w1r`** is "`rcapOf` is non-`Null`". -/
theorem rich_rev_rs {j : Nat} (hj : j < 8192) :
    revA (bL.mem SR) (rs j) = decide (rcapOf nc j ≠ .Null) := by
  have hnc := P.w0.nc128
  have hcn : ∀ {k : Nat}, k < 8192 → revA (bL.mem S1) (rs k) = decide (cw0 nc k ≠ 0) := fun {k} hk => by
    unfold revA
    rw [rs_md P hk (K := 24#u64) (k := 24) rfl (by omega) (by omega), mdbR_revA]
  by_cases a1 : j < 53 + nc
  · have e : revA (bL.mem SR) (rs j) = revA (bL.mem S1) (rs j) := by
      unfold revA
      rw [old_w24 P (Or.inl ⟨j, a1, rfl⟩)]
    rw [e, hcn hj, rcapOf_old a1]
    exact decide_eq_decide.2 (not_congr (capOf_null nc j)).symm
  by_cases a2 : j ∈ richSingle nc ∧ 53 + nc ≤ j
  · obtain ⟨hs, a3⟩ := a2
    have hne := (richSingle_mem.1 hs).2.1
    have h1 : revA (bL.mem SR) (rs j) = true := rev_of_flag (rich_w24_new P hs a3)
    rw [h1]
    exact (decide_eq_true hne).symm
  · have hc : rcapOf nc j = .Null := by
      by_contra hc
      apply a2
      have hlt : j < 64 + nc := by
        by_contra hh
        apply hc
        rw [rcapOf_big (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact (capOf_null nc j).2 (capOf_big (by omega))
      exact ⟨richSingle_mem.2 ⟨hlt, hc, by omega, by omega, by omega⟩, by omega⟩
    obtain ⟨b1, b2, b3⟩ := rcapOf_null_pos (by omega) hc
    have hc' : capOf nc j = .Null := by
      rw [← rcapOf_big (by omega) (by omega) b2 b3 (by omega)]; exact hc
    have e : revA (bL.mem SR) (rs j) = revA (bL.mem S1) (rs j) := by
      unfold revA
      rw [rich_w24_keep P hj b1 b2 b3]
    rw [e, hcn hj, hc]
    have hcw : cw0 nc j = 0 := (capOf_null nc j).1 hc'
    simp [hcw]

omit hL hK hW in
/-- A `tv` slot's `NEXT` word is `0`: not revocable. -/
theorem rich_rev_tv {i : Nat} (hi : i < 7) :
    revA (bL.mem SR) (slotAddrA (specPtr (bwv TVn)) (BitVec.ofNat 64 i)) = false := by
  have hnc := P.w0.nc128
  have hv : (slotAddrA (specPtr (bwv TVn)) (BitVec.ofNat 64 i)).val = TVn + 32 * i := by
    rw [slotAddrA_valN (by rw [vTV]; omega), vTV]
  have v : (wa (slotAddrA (specPtr (bwv TVn)) (BitVec.ofNat 64 i)) 24#u64).val = TVn + (32 * i + 24) := by
    rw [wa_lit (y := 24#u64) (n := 24) rfl (by omega), hv]; omega
  unfold revA
  rw [richMem (by show (wa (slotAddrA (specPtr (bwv TVn)) (BitVec.ofNat 64 i)) 24#u64).val % 8 = 0; rw [v]; omega), richFM_tv (o := 32 * i + 24) hnc (by omega) v]
  have z : tvW (32 * i + 24) = 0#u64 := by
    unfold tvW; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [z]; decide

omit hW in
/-- An abstract slot of `w1ThA` is one of `richThA`. -/
theorem rich_absLift {x : Fl4SpecA64.CslotPtr} (h : AbsSlotA (w1ThA kb ib nc) x) :
    AbsSlotA (richThA kb ib nc) x := by
  obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := h
  · exact ⟨p, e1, Or.inl (richTh_oldG6 hL hK P hc)⟩
  · exact ⟨p, e1, Or.inr ⟨richTh_oldG6 hL hK P ht, i, hi, e2⟩⟩

omit hW in
/-- **`is_original_cap` is the revocable bit at `w1r`** (`CdtRelA.orig`). -/
theorem rich_origA : ∀ x, AbsSlotA (richThA kb ib nc) x →
    richOrigA nc x = revA (bL.mem SR) (cslotAddrA x) := by
  have hnc := P.w0.nc128
  have C := w1SA_cs (now := now) (mt := mt) (sl := sl) hL hK P
  have W := w1_origS (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P C
  rintro ⟨q, idx⟩ hx
  by_cases hRR : q = specPtr (bwv RRb) ∧ idx.length = 13
  · obtain ⟨rfl, hl⟩ := hRR
    obtain ⟨hj, ha, -⟩ := rr_capA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hl
    show richOrigA nc (specPtr (bwv RRb), idx) =
      revA (bL.mem SR) (slotAddrA (specPtr (bwv RRb)) (Fl4SpecA64.ofBl idx))
    rw [ha, rich_rev_rs P hj]
    simp [richOrigA, hl]
  · have h0 : richOrigA nc (q, idx) = false := if_neg hRR
    rw [h0]
    have old : AbsSlotA (w1ThA kb ib nc) (q, idx) →
        ((cslotAddrA (q, idx)).val + 32 ≤ newLo nc ∨
          (RTb ≤ (cslotAddrA (q, idx)).val ∧ (cslotAddrA (q, idx)).val + 32 ≤ RTb + 224)) →
        false = revA (bL.mem SR) (cslotAddrA (q, idx)) := by
      intro ho hw
      have e' : w1OrigA nc (q, idx) = revA (bL.mem S1) (cslotAddrA (q, idx)) := W _ ho
      have h1 : w1OrigA nc (q, idx) = false := if_neg hRR
      calc false = revA (bL.mem S1) (cslotAddrA (q, idx)) := by rw [← e', h1]
        _ = revA (bL.mem SR) (cslotAddrA (q, idx)) := by
          unfold revA; rw [rich_w24_old hnc hw]
    obtain ⟨p, e1, hc⟩ := hx
    simp only at e1
    subst e1
    rcases hc with hcn | ⟨ht, i, hi, e2⟩
    · rcases richTh_casesS hcn with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, h'⟩
      · cases e
      · cases e
      · have hb := rich_back h' (fun _ e => by cases e)
        rcases w1ThA_cases hb with ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | hbt
        · exact absurd ⟨rfl, ObjKindA.cnode.inj e⟩ hRR
        · cases e
        · cases e
        · have hp := rich_boot_lt hL hK P hbt
          have hl0 : idx.length = 0 := by
            rcases bootTh_loc hL hK hbt with ⟨-, -, -, -, e', -⟩ | ⟨-, -, -, -, e', -⟩
            · cases e'
            · exact ObjKindA.cnode.inj e'
          obtain rfl : idx = [] := List.eq_nil_of_length_eq_zero hl0
          have ea : cslotAddrA (specPtr p, ([] : List Bool)) = p := slotAddrA_nil p
          refine old ⟨p, rfl, Or.inl hb⟩ ?_
          rw [ea]; left; omega
    · simp only at e2
      subst e2
      have hi7 : i < 7 := hi
      show false = revA (bL.mem SR)
        (slotAddrA (specPtr p) (Fl4SpecA64.ofBl (Fl4SpecA64.tcbCnodeIndex i)))
      rw [ofBl_tcbIdx i (by omega)]
      rcases richTh_casesS ht with ⟨rfl, -⟩ | ⟨-, e⟩ | ⟨-, -, -, h'⟩
      · exact (rich_rev_tv P hi7).symm
      · cases e
      · have hb := rich_back h' (fun _ e => by cases e)
        rcases w1ThA_cases hb with ⟨-, e⟩ | ⟨rfl, -⟩ | ⟨-, e⟩ | hbt
        · cases e
        · have hv : (slotAddrA (specPtr (bwv RTb)) (BitVec.ofNat 64 i)).val = RTb + 32 * i := by
            rw [slotAddrA_valN (by rw [vRT]; omega), vRT]
          have := old ⟨bwv RTb, rfl, Or.inr ⟨hb, i, hi, rfl⟩⟩
          rw [show cslotAddrA (specPtr (bwv RTb), Fl4SpecA64.tcbCnodeIndex i) =
            slotAddrA (specPtr (bwv RTb)) (BitVec.ofNat 64 i) by
              show slotAddrA _ (Fl4SpecA64.ofBl _) = _
              rw [ofBl_tcbIdx i (by omega)]] at this
          exact this (Or.inr ⟨by omega, by omega⟩)
        · cases e
        · have hp := rich_boot_lt hL hK P hbt
          have hv := slotAddrA_valN (p := p) (j := i) (by omega)
          have := old ⟨p, rfl, Or.inr ⟨hb, i, hi, rfl⟩⟩
          rw [show cslotAddrA (specPtr p, Fl4SpecA64.tcbCnodeIndex i) =
            slotAddrA (specPtr p) (BitVec.ofNat 64 i) by
              show slotAddrA _ (Fl4SpecA64.ofBl _) = _
              rw [ofBl_tcbIdx i (by omega)]] at this
          exact this (Or.inl (by omega))

omit hW in
/-- **`UtInvA` at `w1r` over the ghost parent map `w1Par`** (`w1_utInvA_par`'s argument; only `Desc` needs extra
work, and its pairs are `rs`-to-`ts` with no Untyped). -/
theorem rich_utInvA_par : UtInvA bst (richOS kb ib nc) w1Par SR := by
  have hnc := P.w0.nc128
  have h0 : UtInvA bst (richOS kb ib nc) (fun _ => none) SR := rich_utInvA P
  have hts0 : capA bst SR (ts 0#u64) = capOf nc 2 := by
    rw [rich_cap_ts P (k := 0#u64) (by decide)]
    have hc := cap_rt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 0#u64) (by simp)
    simpa [cap2] using hc
  have hts1 : capA bst SR (ts 1#u64) = capOf nc 3 := by
    rw [rich_cap_ts P (k := 1#u64) (by decide)]
    have hc := cap_rt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 1#u64) (by simp)
    simpa [cap3] using hc
  have hts2 : capA bst SR (ts 2#u64) = bufC := by
    rw [rich_cap_ts P (k := 2#u64) (by decide)]
    have hc := cap_rt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 2#u64) (by simp)
    simpa using hc
  refine ⟨h0.reg, fun x hx p b i d hcx y hd => ?_, h0.noov, h0.excl, h0.fib,
    (fun x hx p b i d hcx y hy hne hp hnd => by
      rcases h0.drange x hx p b i d hcx y hy hne hp hnd with h | h <;>
        (cases h with | single h1 => cases h1 | tail _ h1 => cases h1)),
    fun x y hd hu => ?_⟩
  · rcases w1Par_desc_iff.1 hd with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
      rcases rich_ut_sl P hx hcx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      (have := rs_inj (by omega) (by omega) e; omega)
  · rcases w1Par_desc_iff.1 hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [hts0, cap2] at hu; cases hu
    · rw [hts1, cap3] at hu; cases hu
    · rw [hts2] at hu; cases hu

omit hW in
/-- **`TreeA` at `w1r`** over the ghost `richG` and the parent map `w1Par`. -/
theorem rich_treeA_par : TreeA bst (richOS kb ib nc) (richG nc) w1Par SR :=
  ⟨rich_mdbLk P, rich_mdbOK_par P.w0.nc128, rich_utInvA_par hL hK P⟩

/-- **`CdtRelA` at `w1r`.** -/
theorem rich_cdtRelA :
    CdtRelA (L := bL) bst (richThA kb ib nc) SR (richSA kb ib nc now mt sl) ⟨richG nc, w1Par⟩ where
  tree := by
    have e : {a | IsSlotA (richThA kb ib nc) a} = richOS kb ib nc :=
      Set.ext fun y => ⟨rich_isSlot hL hK P, rich_slot_of hL hK P⟩
    show TreeA bst {a | IsSlotA (richThA kb ib nc) a} (richG nc) w1Par SR
    rw [e]
    exact rich_treeA_par hL hK P
  cdt sl' hsl := by
    have hP := rich_place hL hK P hW
    change ((w1CdtA sl').map cslotAddrA) = w1Par (cslotAddrA sl')
    unfold w1CdtA
    by_cases h0 : sl' = w1RtSlotA 0
    · rw [if_pos h0, h0, cslotAddr_rt0A, w1Par_ts0]; simp only [Option.map_some]
      exact congrArg some (cslotAddr_rrA (j := 2) hL hK P (by omega))
    · by_cases h1 : sl' = w1RtSlotA 1
      · rw [if_neg h0, if_pos h1, h1, cslotAddr_rt1A, w1Par_ts1]; simp only [Option.map_some]
        exact congrArg some (cslotAddr_rrA (j := 3) hL hK P (by omega))
      · by_cases h2 : sl' = w1RtSlotA 2
        · rw [if_neg h0, if_neg h1, if_pos h2, h2, cslotAddr_rt2A, w1Par_ts2]; simp only [Option.map_some]
          exact congrArg some (cslotAddr_rrA (j := 10) hL hK P (by omega))
        · rw [if_neg h0, if_neg h1, if_neg h2]
          symm
          by_contra hne
          obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
          rcases w1Par_some_iff.1 hy with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
          · exact h0 (cslotAddrA_inj hP hsl (rich_absLift hL hK P (w1RtSlotA_abs (i := 0) (by omega)))
              (e.trans cslotAddr_rt0A.symm))
          · exact h1 (cslotAddrA_inj hP hsl (rich_absLift hL hK P (w1RtSlotA_abs (i := 1) (by omega)))
              (e.trans cslotAddr_rt1A.symm))
          · exact h2 (cslotAddrA_inj hP hsl (rich_absLift hL hK P (w1RtSlotA_abs (i := 2) (by omega)))
              (e.trans cslotAddr_rt2A.symm))
  cdt_slot x q h := by
    change w1CdtA x = some q at h
    unfold w1CdtA at h
    by_cases h0 : x = w1RtSlotA 0
    · rw [if_pos h0] at h; obtain rfl := Option.some.inj h
      exact ⟨by rw [h0]; exact rich_absLift hL hK P (w1RtSlotA_abs (i := 0) (by omega)),
        rich_absLift hL hK P (w1RrSlotA_abs _)⟩
    · by_cases h1 : x = w1RtSlotA 1
      · rw [if_neg h0, if_pos h1] at h; obtain rfl := Option.some.inj h
        exact ⟨by rw [h1]; exact rich_absLift hL hK P (w1RtSlotA_abs (i := 1) (by omega)),
          rich_absLift hL hK P (w1RrSlotA_abs _)⟩
      · by_cases h2 : x = w1RtSlotA 2
        · rw [if_neg h0, if_neg h1, if_pos h2] at h; obtain rfl := Option.some.inj h
          exact ⟨by rw [h2]; exact rich_absLift hL hK P (w1RtSlotA_abs (i := 2) (by omega)),
            rich_absLift hL hK P (w1RrSlotA_abs _)⟩
        · rw [if_neg h0, if_neg h1, if_neg h2] at h; cases h
  orig := rich_origA hL hK P
  par_slot a b e := by
    rcases w1Par_some_iff.1 e with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨_, rich_absLift hL hK P (w1RtSlotA_abs (i := 0) (by omega)), cslotAddr_rt0A⟩
    · exact ⟨_, rich_absLift hL hK P (w1RtSlotA_abs (i := 1) (by omega)), cslotAddr_rt1A⟩
    · exact ⟨_, rich_absLift hL hK P (w1RtSlotA_abs (i := 2) (by omega)), cslotAddr_rt2A⟩
  prev a p e := (rich_mdbInvA P).orig a p e

/-! ## The assembled joint relation -/

/-- **`JAtZAX` at `w1r`** (`JAtZA` from this module and `P3/A64WitRichJbA`; the three extension records are `rich_ext`). -/
theorem rich_j (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) :
    JAtZAX (L := bL) (A := Unit) (fun _ _ => True) (richZA kb ib nc) SR ()
      (richSA kb ib nc now mt sl) (richMA ib nc) :=
  ⟨{ st := rich_stateRelA hL hK P
     cdt := rich_cdtRelA hL hK P hW
     sch := rich_sch hL hK P hW
     ar := trivial
     place := rich_place hL hK P hW
     irq := rich_irq P hK hW
     rest := rich_rest hL hK P hW
     thT := rich_thT hL hK P hW
     csN := rich_csN hL hK P hW
     idleT := rich_idleT hL hK P hW
     idleC := rich_idleC hL hK P hW
     curT := rich_curT hL hK P hW
     cscC := rich_cscC hL hK P hW
     ksFit := rich_ksFit hL hK P hW
     scOffD := rich_scOffD hL hK P hW
     cv := rich_cv hL hK P hW
     pml := rich_pml hL hK P hW
     vs := (rich_vs P hI).1
     ext := (rich_vs P hI).2
     vsu := rich_vsuA hL hK P hI },
    (rich_ext hL hK P).1, (rich_ext hL hK P).2.1, (rich_ext hL hK P).2.2⟩

end ja

end

end Fl4ProofsA64.P3.Wit
