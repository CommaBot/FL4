/-
P3 (aarch64, Stage 5 vsinv S6): **`VsUniqA` at A64-Boot's `w1`** (`w1_vsuA_of`). `w1` has no Stage-2 root, high window
or Stage-2 table (`X = Y = T2 = ∅`), so only the Stage-1 fields have content: the one active ASID is 1 (pool entry 1,
the VSpace root), the walk is root[0] → L1[0] → L2[2] → L3, and the three mapped page-table caps of
`create_it_address_space` (L1 and L2 at address 0, L3 at 0x400000, ASID 1) lie on it. No premise. New module.
-/
import Fl4ProofsA64.P3.JBootW1SA
import Fl4ProofsA64.P3.VsUniqA
import Fl4ProofsA64.P2.BootSysA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- A root CNode slot holding a page-table cap is one of the root task's three (L1, L2, L3). -/
theorem capOf_ptCapA (nc i : Nat) {p : U64} {mp : Bool} {asid va : U64}
    (h : capOf nc i = .PageTable p mp asid va) :
    asid = 1#u64 ∧ ((p = bwv L1b ∧ va = 0#u64) ∨ (p = bwv L2b ∧ va = 0#u64) ∨ (p = bwv L3b ∧ va = bwv 4194304)) := by
  unfold capOf at h
  by_cases hlo : i < 16
  · rw [slotC_lo hlo] at h
    interval_cases i <;> cases h
  by_cases hsc : i < 16 + nc
  · rw [slotC_sch (by omega) hsc] at h
    cases h
  rw [slotC_hi (by omega)] at h
  generalize i - (16 + nc) = k at h
  by_cases hlt : k < 37
  · interval_cases k <;> cases h <;> simp
  · rw [tailC_big (by omega)] at h
    cases h

/-- No root CNode slot holds an UNMAPPED root cap (`rootOnce` at boot; the root task's VSpace cap is mapped). -/
theorem capOf_noRootUnmA (nc i : Nat) {q : U64} (h : RootUnmA q (capOf nc i)) : False := by
  unfold capOf at h
  by_cases hlo : i < 16
  · rw [slotC_lo hlo] at h
    interval_cases i <;> rcases h with ⟨a, h⟩ | ⟨a, v, h⟩ | ⟨a, h⟩ <;> cases h
  by_cases hsc : i < 16 + nc
  · rw [slotC_sch (by omega) hsc] at h
    rcases h with ⟨a, h⟩ | ⟨a, v, h⟩ | ⟨a, h⟩ <;> cases h
  rw [slotC_hi (by omega)] at h
  generalize i - (16 + nc) = k at h
  by_cases hlt : k < 37
  · interval_cases k <;> rcases h with ⟨a, h⟩ | ⟨a, v, h⟩ | ⟨a, h⟩ <;> cases h
  · rw [tailC_big (by omega)] at h
    rcases h with ⟨a, h⟩ | ⟨a, v, h⟩ | ⟨a, h⟩ <;> cases h

/-- No root CNode slot holds an UNMAPPED page-table cap (the twin of `capOf_noRootUnmA`). -/
theorem capOf_noPtUnmA (nc i : Nat) {q : U64} (h : PtUnmA q (capOf nc i)) : False := by
  unfold capOf at h
  by_cases hlo : i < 16
  · rw [slotC_lo hlo] at h
    interval_cases i <;> rcases h with ⟨a, v, h⟩ <;> cases h
  by_cases hsc : i < 16 + nc
  · rw [slotC_sch (by omega) hsc] at h
    rcases h with ⟨a, v, h⟩ <;> cases h
  rw [slotC_hi (by omega)] at h
  generalize i - (16 + nc) = k at h
  by_cases hlt : k < 37
  · interval_cases k <;> rcases h with ⟨a, v, h⟩ <;> cases h
  · rw [tailC_big (by omega)] at h
    rcases h with ⟨a, v, h⟩ <;> cases h

section vs
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

theorem w1_bwvNeA {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : bwv a ≠ bwv b := fun e =>
  h (by have := congrArg UScalar.val e; rwa [wv ha, wv hb] at this)

theorem w1_tabE_and3A {t : Nat} (ht : t = L1b ∨ t = L2b ∨ t = L3b) : (bwv (tabE t) &&& 3#u64) = 3#u64 := by
  rcases ht with rfl | rfl | rfl <;> rfl

/-- **The ASID table at `w1`, through the store.** -/
theorem w1_asidW' (P : BootLay1 kb ib nc) {hi : U64} (hh : hi.val < 128) :
    (w1S kb ib nc r now mt sl uw).m (atAF kb hi) = if hi.val = 0 then bwv PLb else 0#u64 := by
  have hv := atAF_valA (kb := kb) P.w0.kbw hh
  have := P.w0.kb64
  rw [w1S_m (by show (atAF kb hi).val % 8 = 0; rw [hv]; omega)]
  exact w1_asidW P hh

/-- **The pool's words at `w1`, through the store.** -/
theorem w1_poolW' (P : BootLay1 kb ib nc) {lo : U64} (hl : lo.val < 512) :
    (w1S kb ib nc r now mt sl uw).m (peAF (bwv PLb) lo) = if lo.val = 1 then bwv VSb else 0#u64 := by
  have hv := peAF_valA (p := bwv PLb) (by rw [vPL]; norm_num) hl
  rw [vPL] at hv
  rw [w1S_m (by show (peAF (bwv PLb) lo).val % 8 = 0; rw [hv]; omega)]
  exact w1_poolW P hl

/-- **A table's words at `w1`, through the store.** -/
theorem w1_ptMem' (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ w1Tb) {i : U64} (hi : i.val < 512) :
    (w1S kb ib nc r now mt sl uw).m (peAF p i) = ptWA p.val (8 * i.val) := by
  have hb := w1Tb_val hp
  have hv := peAF_valA (p := p) (by omega) hi
  rw [w1S_m (by show (peAF p i).val % 8 = 0; rw [hv]; omega)]
  exact w1_ptMem P hp hi

/-- The only active ASID of `w1` is 1, with the root task's VSpace root. -/
theorem w1_activeA (P : BootLay1 kb ib nc) {asid raw : U64}
    (h : ActiveAsidRootA ((w1S kb ib nc r now mt sl uw).m) kb w1Pp asid raw) : asid = 1#u64 ∧ raw = bwv VSb := by
  obtain ⟨hi, lo, hhi, hlo, he, pool, hp, hpne, htab, hw, hrne⟩ := h
  rw [w1_asidW' P hhi] at htab
  by_cases h0 : hi.val = 0
  · rw [if_pos h0] at htab
    subst htab
    rw [w1_poolW' P hlo] at hw
    by_cases h1 : lo.val = 1
    · rw [if_pos h1] at hw
      refine ⟨UScalar.eq_of_val_eq ?_, hw.symm⟩
      rw [he, h0, h1]; rfl
    · rw [if_neg h1] at hw; exact absurd hw.symm hrne
  · rw [if_neg h0] at htab; exact absurd htab.symm hpne

theorem w1_activeIA (P : BootLay1 kb ib nc) :
    ActiveAsidRootA ((w1S kb ib nc r now mt sl uw).m) kb w1Pp 1#u64 (bwv VSb) := by
  refine ⟨0#u64, 1#u64, by decide, by decide, by rfl, bwv PLb, vPL, bwv_PL_ne0, ?_, ?_, ?_⟩
  · rw [w1_asidW' P (hi := 0#u64) (by decide), if_pos (show (0#u64 : U64).val = 0 from rfl)]
  · rw [w1_poolW' P (lo := 1#u64) (by decide), if_pos (show (1#u64 : U64).val = 1 from rfl)]
  · exact fun e => by have := congrArg UScalar.val e; rw [vVS] at this; simp at this

/-- The valid table descriptors of the three upper tables of `w1`: one each. -/
theorem w1_descA (P : BootLay1 kb ib nc) {t i : U64} (ht : t = bwv VSb ∨ t = bwv L1b ∨ t = bwv L2b)
    (hi : i.val < 512) (h3 : ((w1S kb ib nc r now mt sl uw).m (peAF t i) &&& 3#u64) = 3#u64) :
    (t = bwv VSb ∧ i = 0#u64 ∧ dTabA ((w1S kb ib nc r now mt sl uw).m (peAF t i)) = bwv L1b) ∨
    (t = bwv L1b ∧ i = 0#u64 ∧ dTabA ((w1S kb ib nc r now mt sl uw).m (peAF t i)) = bwv L2b) ∨
    (t = bwv L2b ∧ i = 2#u64 ∧ dTabA ((w1S kb ib nc r now mt sl uw).m (peAF t i)) = bwv L3b) := by
  have vL1 : (bwv L1b).val = L1b := wv (by norm_num)
  have vL2 : (bwv L2b).val = L2b := wv (by norm_num)
  have z : ¬ ((0#u64 : U64) &&& 3#u64) = 3#u64 := by
    intro e; have := congrArg UScalar.val e; simp at this
  rcases ht with rfl | rfl | rfl
  · rw [w1_ptMem' P (Or.inl vVS) hi, vVS, ptWA_VS] at h3 ⊢
    by_cases h : 8 * i.val = 0
    · rw [if_pos h]
      exact Or.inl ⟨rfl, UScalar.eq_of_val_eq (show i.val = 0 by omega), (tabE_okA (Or.inl rfl)).2.2.2⟩
    · rw [if_neg h] at h3; exact absurd h3 z
  · rw [w1_ptMem' P (Or.inr (Or.inl vL1)) hi, vL1, ptWA_L1] at h3 ⊢
    by_cases h : 8 * i.val = 0
    · rw [if_pos h]
      exact Or.inr (Or.inl ⟨rfl, UScalar.eq_of_val_eq (show i.val = 0 by omega), (tabE_okA (Or.inr (Or.inl rfl))).2.2.2⟩)
    · rw [if_neg h] at h3; exact absurd h3 z
  · rw [w1_ptMem' P (Or.inr (Or.inr (Or.inl vL2))) hi, vL2, ptWA_L2] at h3 ⊢
    by_cases h : 8 * i.val = 16
    · rw [if_pos h]
      exact Or.inr (Or.inr ⟨rfl, UScalar.eq_of_val_eq (show i.val = 2 by omega), (tabE_okA (Or.inr (Or.inr rfl))).2.2.2⟩)
    · rw [if_neg h] at h3; exact absurd h3 z

/-- The Stage-1 walk of `w1`: four tables. -/
theorem w1_vsPathA (P : BootLay1 kb ib nc) {tag : U64} {sh : Nat} {t : U64}
    (h : VsPathA w1Pp w1Tb ∅ ((w1S kb ib nc r now mt sl uw).m) kb tag sh t) :
    (sh = 39 ∧ t = bwv VSb) ∨ (sh = 30 ∧ t = bwv L1b) ∨ (sh = 21 ∧ t = bwv L2b) ∨ (sh = 12 ∧ t = bwv L3b) := by
  induction h with
  | native hact _ _ => exact Or.inl ⟨rfl, (w1_activeA P hact).2⟩
  | high _ _ hy => exact absurd hy (Set.notMem_empty _)
  | child _ _ h12 hi h3 ih =>
    rcases ih with ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩
    · rcases w1_descA P (Or.inl ht) hi h3 with ⟨-, -, e⟩ | ⟨e', -⟩ | ⟨e', -⟩
      · exact Or.inr (Or.inl ⟨rfl, e⟩)
      · exact absurd (ht.symm.trans e') (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
      · exact absurd (ht.symm.trans e') (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
    · rcases w1_descA P (Or.inr (Or.inl ht)) hi h3 with ⟨e', -⟩ | ⟨-, -, e⟩ | ⟨e', -⟩
      · exact absurd (ht.symm.trans e') (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, e⟩))
      · exact absurd (ht.symm.trans e') (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
    · rcases w1_descA P (Or.inr (Or.inr ht)) hi h3 with ⟨e', -⟩ | ⟨e', -⟩ | ⟨-, -, e⟩
      · exact absurd (ht.symm.trans e') (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
      · exact absurd (ht.symm.trans e') (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, e⟩))
    · omega

/-- A reachable valid table descriptor of `w1` above level 3 is one of three. -/
theorem w1_pathDescA (P : BootLay1 kb ib nc) {tag : U64} {sh : Nat} {t i : U64}
    (h : VsPathA w1Pp w1Tb ∅ ((w1S kb ib nc r now mt sl uw).m) kb tag sh t) (h12 : 12 < sh) (hi : i.val < 512)
    (h3 : ((w1S kb ib nc r now mt sl uw).m (peAF t i) &&& 3#u64) = 3#u64) :
    (t = bwv VSb ∧ i = 0#u64 ∧ dTabA ((w1S kb ib nc r now mt sl uw).m (peAF t i)) = bwv L1b) ∨
    (t = bwv L1b ∧ i = 0#u64 ∧ dTabA ((w1S kb ib nc r now mt sl uw).m (peAF t i)) = bwv L2b) ∨
    (t = bwv L2b ∧ i = 2#u64 ∧ dTabA ((w1S kb ib nc r now mt sl uw).m (peAF t i)) = bwv L3b) := by
  refine w1_descA P ?_ hi h3
  rcases w1_vsPathA P h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)
  · omega

/-- The three descriptors are on the walks of the three caps' addresses. -/
theorem w1_walkA (P : BootLay1 kb ib nc) :
    let M := (w1S kb ib nc r now mt sl uw).m
    WalkSlotA (S1TabA w1Tb ∅) M 0#u64 (bwv VSb) 39 512 (peAF (bwv VSb) 0#u64) ∧
    WalkSlotA (S1TabA w1Tb ∅) M 0#u64 (bwv VSb) 39 512 (peAF (bwv L1b) 0#u64) ∧
    WalkSlotA (S1TabA w1Tb ∅) M (bwv 4194304) (bwv VSb) 39 512 (peAF (bwv L2b) 2#u64) := by
  intro M
  have vL1 : (bwv L1b).val = L1b := wv (by norm_num)
  have vL2 : (bwv L2b).val = L2b := wv (by norm_num)
  have w0 : ∀ sh, walkIdx 0#u64 sh 512 = 0#u64 := fun sh => by
    unfold walkIdx; apply UScalar.eq_of_val_eq; simp [UScalar.val]
  have a39 : walkIdx (bwv 4194304) 39 512 = 0#u64 := by unfold walkIdx; rfl
  have a30 : walkIdx (bwv 4194304) 30 512 = 0#u64 := by unfold walkIdx; rfl
  have a21 : walkIdx (bwv 4194304) 21 512 = 2#u64 := by unfold walkIdx; rfl
  have mVS : M (peAF (bwv VSb) 0#u64) = bwv (tabE L1b) := by
    show (w1S kb ib nc r now mt sl uw).m _ = _
    rw [w1_ptMem' P (Or.inl vVS) (by decide), vVS, ptWA_VS]; rfl
  have mL1 : M (peAF (bwv L1b) 0#u64) = bwv (tabE L2b) := by
    show (w1S kb ib nc r now mt sl uw).m _ = _
    rw [w1_ptMem' P (Or.inr (Or.inl vL1)) (by decide), vL1, ptWA_L1]; rfl
  have tL1 : S1TabA w1Tb ∅ (bwv L1b) := Or.inl (Or.inr (Or.inl vL1))
  have tL2 : S1TabA w1Tb ∅ (bwv L2b) := Or.inl (Or.inr (Or.inr (Or.inl vL2)))
  have dVS : dTabA (M (peAF (bwv VSb) 0#u64)) = bwv L1b := by rw [mVS]; exact (tabE_okA (Or.inl rfl)).2.2.2
  have dL1 : dTabA (M (peAF (bwv L1b) 0#u64)) = bwv L2b := by rw [mL1]; exact (tabE_okA (Or.inr (Or.inl rfl))).2.2.2
  have vVS3 : (M (peAF (bwv VSb) 0#u64) &&& 3#u64) = 3#u64 := by rw [mVS]; exact w1_tabE_and3A (Or.inl rfl)
  have vL13 : (M (peAF (bwv L1b) 0#u64) &&& 3#u64) = 3#u64 := by
    rw [mL1]; exact w1_tabE_and3A (Or.inr (Or.inl rfl))
  have down : ∀ (va t c : U64) (sh : Nat) (w : U64), walkIdx va sh 512 = 0#u64 → (M (peAF t 0#u64) &&& 3#u64) = 3#u64 →
      12 < sh → dTabA (M (peAF t 0#u64)) = c → S1TabA w1Tb ∅ c → WalkSlotA (S1TabA w1Tb ∅) M va c (sh - 9) 512 w →
      WalkSlotA (S1TabA w1Tb ∅) M va t sh 512 w := by
    intro va t c sh w hx hv h12 hd hc hw
    refine .down t sh 512 w ?_ h12 ?_ ?_ <;> rw [hx]
    · exact hv
    · rw [hd]; exact hc
    · rw [hd]; exact hw
  refine ⟨?_, ?_, ?_⟩
  · have := WalkSlotA.here (P := S1TabA w1Tb ∅) (mem := M) (va := 0#u64) (bwv VSb) 39 512
    rwa [w0] at this
  · refine down _ _ _ 39 _ (w0 _) vVS3 (by omega) dVS tL1 ?_
    have := WalkSlotA.here (P := S1TabA w1Tb ∅) (mem := M) (va := 0#u64) (bwv L1b) 30 512
    rwa [w0] at this
  · refine down _ _ _ 39 _ a39 vVS3 (by omega) dVS tL1 (down _ _ _ 30 _ a30 vL13 (by omega) dL1 tL2 ?_)
    have := WalkSlotA.here (P := S1TabA w1Tb ∅) (mem := M) (va := bwv 4194304) (bwv L2b) 21 512
    rwa [a21] at this

/-- **`VsUniqA` at `w1`.** -/
theorem w1_vsuA_of (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) (σ : Fl4SpecA64.State Unit)
    (Sh2 : U64 → Nat) :
    VsUniqA (w1ThA kb ib nc) w1Pp w1Tb ∅ ∅ ∅ Sh2 ((w1S kb ib nc r now mt sl uw).m) kb σ where
  t2 _ _ _ _ _ _ h := absurd h (Set.notMem_empty _)
  s1 y hy ptr asid va hc _ tag sh t i hp _ h12 hi h3 hd := by
    have hy' : y ∈ w1OS kb ib nc :=
      (congrArg (fun slots : Set U64 => y ∈ slots) (w1OS_eqA hL hK P)).mp hy
    change capA bst (w1S kb ib nc r now mt sl uw) y = .PageTable ptr true asid va at hc
    have hcap : ∃ j, capOf nc j = .PageTable ptr true asid va := by
      rcases w1_capS P hy' with e | ⟨j, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨_, -, -, -, e⟩ <;> rw [e] at hc
      · cases hc
      · exact ⟨j, hc⟩
      · exact ⟨2, hc⟩
      · exact ⟨3, hc⟩
      · cases hc
      · cases hc
    obtain ⟨j, hj⟩ := hcap
    obtain ⟨rfl, hv⟩ := capOf_ptCapA nc j hj
    refine ⟨bwv VSb, w1_activeIA P, Or.inl ⟨by simp [tagA, vVS], Or.inl vVS, ?_⟩⟩
    obtain ⟨wA, wB, wC⟩ := w1_walkA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
    rcases w1_pathDescA P hp h12 hi h3 with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      rw [e] at hd <;> subst hd <;> rcases hv with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
    all_goals first
      | exact wA
      | exact wB
      | exact wC
      | exact absurd q (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
  out y hy ptr asid va hc := by
    refine ⟨fun _ => ?_, Set.notMem_empty _⟩
    exfalso
    have hy' : y ∈ w1OS kb ib nc :=
      (congrArg (fun slots : Set U64 => y ∈ slots) (w1OS_eqA hL hK P)).mp hy
    have h : PtUnmA ptr (capA bst (w1S kb ib nc r now mt sl uw) y) :=
      ⟨asid, va, hc⟩
    rcases w1_capS P hy' with e | ⟨j, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨_, -, -, -, e⟩ <;> rw [e] at h
    all_goals first
      | exact capOf_noPtUnmA _ _ h
      | (rcases h with ⟨a, v, h⟩ <;> cases h)
  inj2 w1 _ h1 := by
    rcases h1 with ⟨_, _, ha, -⟩ | ⟨_, _, -, ht, -⟩
    · exact absurd ha.1 (Set.notMem_empty _)
    · exact absurd ht (Set.notMem_empty _)
  rootInj2 _ _ _ h1 := absurd h1.1 (Set.notMem_empty _)
  inj1 _ _ _ _ t t' i i' p1 _ h12 hi h3 p2 _ h12' hi' h3' he _ := by
    rcases w1_pathDescA P p1 h12 hi h3 with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      rcases w1_pathDescA P p2 h12' hi' h3' with ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ <;>
      have he' := e.symm.trans (he.trans e')
    all_goals first
      | rfl
      | exact absurd he' (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
  rootInj1 _ _ _ h1 h2 := (w1_activeA P h1).1.trans (w1_activeA P h2).1.symm
  rootOnce y hy rr h := by
    exfalso
    have hy' : y ∈ w1OS kb ib nc :=
      (congrArg (fun slots : Set U64 => y ∈ slots) (w1OS_eqA hL hK P)).mp hy
    change RootUnmA rr (capA bst (w1S kb ib nc r now mt sl uw) y) at h
    rcases w1_capS P hy' with e | ⟨j, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨_, -, -, -, e⟩ <;> rw [e] at h
    all_goals first
      | exact capOf_noRootUnmA _ _ h
      | (rcases h with ⟨a, h⟩ | ⟨a, v, h⟩ | ⟨a, h⟩ <;> cases h)
  ptOnce y hy rr h := by
    exfalso
    have hy' : y ∈ w1OS kb ib nc :=
      (congrArg (fun slots : Set U64 => y ∈ slots) (w1OS_eqA hL hK P)).mp hy
    change PtUnmA rr (capA bst (w1S kb ib nc r now mt sl uw) y) at h
    rcases w1_capS P hy' with e | ⟨j, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨_, -, -, -, e⟩ <;> rw [e] at h
    all_goals first
      | exact capOf_noPtUnmA _ _ h
      | (rcases h with ⟨a, v, h⟩ <;> cases h)

end vs

end

end Fl4ProofsA64.P3
