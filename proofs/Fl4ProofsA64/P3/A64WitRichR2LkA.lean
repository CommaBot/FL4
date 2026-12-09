/-
P3 (aarch64, A64 P7, line `rich`, R2 `Lk`): **`rich_vsLk` and `rich_ptFndAll`** at `w1r` over the shared
parameters of `A64WitRichR2Par`.
-/
import Fl4ProofsA64.P3.A64WitRichR2Par
import Fl4ProofsA64.P3.ExtVsWalkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section r2lk
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- The tables a rich cap can name: the old `w1Pt` pages and the new objects. -/
def LkNew (t : U64) : Prop :=
  t = bwv S2n ∨ t = bwv HWn ∨ t = bwv H1n ∨ t = bwv T2n ∨ t = bwv UPn

/-- **The cap-local facts of the rich world**: the only unmapped cap is the `UPn` page, named tables
are old or new, and no mapped cap names `UPn`. -/
def LkCap (c : capability.Cap) : Prop :=
  (∀ p n, UnmCap c p n → p = bwv UPn ∧ n = 4096) ∧
  (∀ t, NamesV c t → t ∈ w1Pt ∨ LkNew t) ∧ (∀ t, MapV c t → t ≠ bwv UPn)

theorem lk_ne_up : bwv S2n ≠ bwv UPn ∧ bwv HWn ≠ bwv UPn ∧ bwv H1n ≠ bwv UPn ∧ bwv T2n ≠ bwv UPn := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    (have := congrArg (fun x : U64 => x.val) e; simp only [vS2, vHW, vH1, vT2, vUP] at this; omega)

theorem lk_upPt : bwv UPn ∉ w1Pt := by
  intro h
  have h' : (bwv UPn).val = VSb ∨ (bwv UPn).val = PLb ∨ (bwv UPn).val = L1b ∨ (bwv UPn).val = L2b ∨
    (bwv UPn).val = L3b := h
  rw [vUP] at h'
  norm_num at h'

theorem lk_triv (c : capability.Cap) (h1 : ∀ t m a v, c ≠ .PageTable t m a v) (h2 : ∀ t m a, c ≠ .Pml4 t m a)
    (h3 : ∀ t m a, c ≠ .HighVSpace t m a) (h4 : ∀ t l m a v, c ≠ .Ept t l m a v) : LkCap c := by
  obtain ⟨u, n⟩ := vs_triv c h1 h2 h3 h4
  exact ⟨fun p k h => (u p k h).elim, fun t h => Or.inl (n t h), fun t h hu => lk_upPt (by subst hu; exact n _ h.names)⟩

theorem lk_newC {k : Nat} (hk : k < 5) : LkCap (newC k) := by
  obtain ⟨n1, n2, n3, n4⟩ := lk_ne_up
  interval_cases k
  · show LkCap (.Ept (bwv S2n) 0#u64 true 2#u64 0#u64)
    refine ⟨fun p n h => ?_, fun t h => ?_, fun t h => ?_⟩
    · rcases h with ⟨-, a, v, h⟩ | ⟨-, a, v, h⟩ <;> cases h
    · rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨m, a, h⟩ | ⟨R, m, a, h, -⟩ | ⟨l, m, a, v, h⟩ <;> cases h
      exact Or.inr (Or.inl rfl)
    · rcases h with ⟨a, v, h⟩ | ⟨a, h⟩ | ⟨a, h⟩ | ⟨R, a, h, -⟩ | ⟨l, a, v, h⟩ <;> cases h
      exact n1
  · show LkCap (.HighVSpace (bwv HWn) true 3#u64)
    refine ⟨fun p n h => ?_, fun t h => ?_, fun t h => ?_⟩
    · rcases h with ⟨-, a, v, h⟩ | ⟨-, a, v, h⟩ <;> cases h
    · rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨m, a, h⟩ | ⟨R, m, a, h, ht⟩ | ⟨l, m, a, v, h⟩ <;> cases h
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rw [ht, waHW]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rcases h with ⟨a, v, h⟩ | ⟨a, h⟩ | ⟨a, h⟩ | ⟨R, a, h, ht⟩ | ⟨l, a, v, h⟩ <;> cases h
      · exact n2
      · rw [ht, waHW]; exact n3
  · show LkCap (.PageTable (bwv T2n) true 2#u64 0#u64)
    refine ⟨fun p n h => ?_, fun t h => ?_, fun t h => ?_⟩
    · rcases h with ⟨-, a, v, h⟩ | ⟨-, a, v, h⟩ <;> cases h
    · rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨m, a, h⟩ | ⟨R, m, a, h, ht⟩ | ⟨l, m, a, v, h⟩ <;> cases h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rcases h with ⟨a, v, h⟩ | ⟨a, h⟩ | ⟨a, h⟩ | ⟨R, a, h, ht⟩ | ⟨l, a, v, h⟩ <;> cases h
      exact n4
  · show LkCap (.PageTable (bwv UPn) false 0#u64 0#u64)
    refine ⟨fun p n h => ?_, fun t h => ?_, fun t h => ?_⟩
    · rcases h with ⟨hn, a, v, h⟩ | ⟨-, a, v, h⟩ <;> cases h
      exact ⟨rfl, hn⟩
    · rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨m, a, h⟩ | ⟨R, m, a, h, ht⟩ | ⟨l, m, a, v, h⟩ <;> cases h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rcases h with ⟨a, v, h⟩ | ⟨a, h⟩ | ⟨a, h⟩ | ⟨R, a, h, ht⟩ | ⟨l, a, v, h⟩ <;> cases h
  · exact lk_triv _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)

/-- Every slot of `richOS` satisfies `LkCap`. -/
theorem rich_lkCap (P : BootLay1 kb ib nc) : CapInv bst LkCap (richOS kb ib nc) SR := by
  refine rich_capInv (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P ?_ (fun k hk => lk_newC hk) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨u, n⟩ := w1_capV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy
    exact ⟨fun p k h => (u p k h).elim, fun t h => Or.inl (n t h), fun t h hu => lk_upPt (by subst hu; exact n _ h.names)⟩
  · intro k hk; exact lk_triv _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)
  · exact lk_triv _ (fun _ _ _ _ h => by simp [devC] at h) (fun _ _ _ h => by simp [devC] at h)
      (fun _ _ _ h => by simp [devC] at h) (fun _ _ _ _ _ h => by simp [devC] at h)
  · exact lk_triv _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)
  · exact lk_triv _ (fun _ _ _ _ h => by simp [tvC] at h) (fun _ _ _ h => by simp [tvC] at h)
      (fun _ _ _ h => by simp [tvC] at h) (fun _ _ _ _ _ h => by simp [tvC] at h)

/-! ## Words, pools and Stage-1 reachability -/

theorem lk_tabH1 : wa (bwv (tabE H1n) &&& vspace.ADDR_MASK) layout.PPTR_BASE = bwv H1n := by
  unfold vspace.ADDR_MASK layout.PPTR_BASE; rfl

theorem lk_lv {p : U64} (hp : p ∈ w1Tb) : richLv p = w1Lv p := by
  have h : p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := hp
  have n1 : p ≠ bwv KTb := fun e => by rw [e, vKT] at h; first | omega | norm_num at h
  have n2 : p ≠ wa (bwv HWn) 4096#u64 := by
    rw [waHW]; exact fun e => by rw [e, vH1] at h; first | omega | norm_num at h
  have n3 : p ≠ bwv HWn := fun e => by rw [e, vHW] at h; first | omega | norm_num at h
  unfold richLv
  rw [Function.update_of_ne n3, Function.update_of_ne n2, Function.update_of_ne n1]

/-- The window root's words: only `+4088` is nonzero. -/
theorem lk_word_hw (hnc : nc ≤ 128) (o : U64) (ho : o.val < 4096) :
    bL.mem SR (wa (bwv HWn) o) = if o.val = 4088 then bwv (tabE H1n) else 0#u64 := by
  have hv : (wa (bwv HWn) o).val = HWn + o.val := by
    rw [wa_val_lt' (by rw [vHW]; omega), vHW]
  rw [richVs_eq (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (kb := kb) (ib := ib) hnc
    (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  by_cases e : o.val = 4088
  · rw [if_pos e, w1vM_wl (by omega)]
  · rw [if_neg e, w1vM_zero (by omega) (by omega) (by omega) (by omega)]

/-- The window's link page `H1n` is all zero. -/
theorem lk_word_h1 (hnc : nc ≤ 128) (o : U64) (ho : o.val < 4096) :
    bL.mem SR (wa (bwv H1n) o) = 0#u64 := by
  have hv : (wa (bwv H1n) o).val = H1n + o.val := by
    rw [wa_val_lt' (by rw [vH1]; omega), vH1]
  rw [richVs_eq (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (kb := kb) (ib := ib) hnc
    (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  exact w1vM_zero (by omega) (by omega) (by omega) (by omega)

theorem rich_active_poolS (P : BootLay1 kb ib nc) {pool : U64} (hp : pool ∈ PoolSet bst Set.univ SR) :
    pool = bwv PLb := by
  obtain ⟨_, o, h1, h2, h8, hm, hn⟩ := hp
  change bL.mem SR (wa kb o) = pool at hm
  have hk := P.w0.kbw
  have hkb := P.kbR
  have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
  rw [rich_mem_lo (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (b := wa kb o) (by omega)] at hm
  exact hm.symm.trans (w1_tab P _ ⟨o, h1, h2, h8, rfl⟩ (fun hz => hn (hm.symm.trans hz)))

/-- The nonzero words of the active pool. -/
theorem rich_active_word (P : BootLay1 kb ib nc) {pool o : U64} (hp : pool ∈ PoolSet bst Set.univ SR)
    (ho : o.val < 4096) (hn : bL.mem SR (wa pool o) ≠ 0#u64) :
    bL.mem SR (wa pool o) = bwv VSb ∨ bL.mem SR (wa pool o) = bwv (S2n + 1) ∨
      bL.mem SR (wa pool o) = bwv (HWn + 2) := by
  have hnc := P.w0.nc128
  rw [rich_active_poolS (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp] at hn ⊢
  rw [rich_pool_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc P o ho] at hn ⊢
  by_cases e16 : o.val = 16
  · rw [if_pos e16]; exact Or.inr (Or.inl rfl)
  by_cases e24 : o.val = 24
  · rw [if_neg e16, if_pos e24]; exact Or.inr (Or.inr rfl)
  by_cases e8 : o.val = 8
  · rw [if_neg e16, if_neg e24, if_pos e8]; exact Or.inl rfl
  · rw [if_neg e16, if_neg e24, if_neg e8] at hn; exact (hn rfl).elim

/-- **Stage-1 reachability at `w1r`** stays in the old tables and the window's two pages. -/
theorem rich_vsReach (P : BootLay1 kb ib nc) {p : U64}
    (h : VsReach bst (PoolSet bst Set.univ SR) ∅ richLv SR p) :
    p ∈ w1Tb ∨ p = bwv HWn ∨ p = bwv H1n := by
  have hnc := P.w0.nc128
  induction h with
  | hr hp => exact (Set.notMem_empty _ hp).elim
  | root0 hp ho _ hn h0 =>
    rcases rich_active_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp ho hn with e | e | e
    · rw [e]; exact Or.inl (Or.inl vVS)
    · rw [e, rich_untag_s2.2] at h0; exact absurd h0 (by decide)
    · rw [e, rich_untag_hw.2] at h0; exact absurd h0 (by decide)
  | @root2 pool off hp ho _ h2 =>
    have hn : bL.mem SR (wa pool off) ≠ 0#u64 := by
      intro e; rw [e] at h2; exact (show (0#u64 &&& 3#u64 : U64) ≠ 2#u64 by decide) h2
    rcases rich_active_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp ho hn with e | e | e
    · rw [e] at h2; exact absurd h2 (by decide)
    · rw [e, rich_untag_s2.2] at h2; exact absurd h2 (by decide)
    · rw [e, rich_untag_hw.1]; exact Or.inr (Or.inl rfl)
  | @step p o _ hl ho _ h3 ih =>
    rcases ih with hp | rfl | rfl
    · have hpw : p ∈ w1Pt := by
        have h' : p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := hp
        show p.val = VSb ∨ p.val = PLb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b
        omega
      have hpl : p.val ≠ PLb := by
        have h' : p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := hp
        omega
      have ew := rich_mem_old (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (kb := kb) (ib := ib)
        hnc hpw hpl (o := o) ho
      rw [ew] at h3 ⊢
      rw [lk_lv hp] at hl
      have he := w1_edge (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (Lv := w1Lv)
        (fun _ h => rfl) hp hl ho h3
      rcases he with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact Or.inl (Or.inr (Or.inl vL1))
      · exact Or.inl (Or.inr (Or.inr (Or.inl vL2)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr vL3)))
    · rw [lk_word_hw (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc o ho] at h3 ⊢
      by_cases e : o.val = 4088
      · rw [if_pos e, lk_tabH1]; exact Or.inr (Or.inr rfl)
      · rw [if_neg e] at h3; exact (and3z h3).elim
    · rw [lk_word_h1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc o ho] at h3
      exact (and3z h3).elim

/-! ## Stage-2 reachability and `VsLk` -/

theorem lk_tabT2 : wa (bwv (tabE T2n) &&& ept.ADDR_MASK) layout.PPTR_BASE = bwv T2n := by
  unfold ept.ADDR_MASK layout.PPTR_BASE; rfl

theorem lk_re : richRe (bwv S2n) = 2 ∧ richRe (bwv T2n) = 1 ∧ richBits (bwv S2n) = 13 ∧
    richBits (bwv T2n) = 12 := by
  have ne : bwv T2n ≠ bwv S2n := fun e => by
    have := congrArg (fun x : U64 => x.val) e; simp only [vS2, vT2] at this; omega
  unfold richRe richBits
  rw [if_pos rfl, if_neg ne, if_pos rfl, if_neg ne]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem lk_word_s2 (hnc : nc ≤ 128) (o : U64) (ho : o.val < 8192) :
    bL.mem SR (wa (bwv S2n) o) = if o.val = 0 then bwv (tabE T2n) else 0#u64 := by
  have hv : (wa (bwv S2n) o).val = S2n + o.val := by
    rw [wa_val_lt' (by rw [vS2]; omega), vS2]
  rw [richVs_eq (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (kb := kb) (ib := ib) hnc
    (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  by_cases e : o.val = 0
  · rw [if_pos e, w1vM_s2e (by omega)]
  · rw [if_neg e, w1vM_zero (by omega) (by omega) (by omega) (by omega)]

theorem lk_word_t2 (hnc : nc ≤ 128) (o : U64) (ho : o.val < 4096) :
    bL.mem SR (wa (bwv T2n) o) = 0#u64 := by
  have hv : (wa (bwv T2n) o).val = T2n + o.val := by
    rw [wa_val_lt' (by rw [vT2]; omega), vT2]
  rw [richVs_eq (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (kb := kb) (ib := ib) hnc
    (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  exact w1vM_zero (by omega) (by omega) (by omega) (by omega)

/-- **Stage-2 reachability at `w1r`**: the root and its one table. -/
theorem rich_s2Reach (P : BootLay1 kb ib nc) {p : U64}
    (h : S2Reach bst (PoolSet bst Set.univ SR) richRe richBits SR p) : p = bwv S2n ∨ p = bwv T2n := by
  have hnc := P.w0.nc128
  obtain ⟨r1, r2, r3, r4⟩ := lk_re
  induction h with
  | @root pool off hp ho _ h1 =>
    have hn : bL.mem SR (wa pool off) ≠ 0#u64 := by
      intro e; rw [e] at h1; exact (show (0#u64 &&& 3#u64 : U64) ≠ 1#u64 by decide) h1
    rcases rich_active_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp ho hn with e | e | e
    · rw [e] at h1; exact absurd h1 (by decide)
    · rw [e, rich_untag_s2.1]; exact Or.inl rfl
    · rw [e, rich_untag_hw.2] at h1; exact absurd h1 (by decide)
  | @step p o _ hl ho _ h3 ih =>
    rcases ih with rfl | rfl
    · rw [r3] at ho
      rw [lk_word_s2 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc o (by simpa using ho)] at h3 ⊢
      by_cases e : o.val = 0
      · rw [if_pos e, lk_tabT2]; exact Or.inr rfl
      · rw [if_neg e] at h3; exact (and3z h3).elim
    · rw [r4] at ho
      rw [lk_word_t2 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc o (by simpa using ho)] at h3
      exact (and3z h3).elim

theorem lk_kt : bwv KTb ∉ w1Pt ∧ ¬ LkNew (bwv KTb) := by
  constructor
  · intro h
    have h' : (bwv KTb).val = VSb ∨ (bwv KTb).val = PLb ∨ (bwv KTb).val = L1b ∨ (bwv KTb).val = L2b ∨
      (bwv KTb).val = L3b := h
    rw [vKT] at h'; omega
  · rintro (e | e | e | e | e) <;>
      (have := congrArg (fun x : U64 => x.val) e; simp only [vKT, vS2, vHW, vH1, vT2, vUP] at this; omega)

theorem lk_newCap (P : BootLay1 kb ib nc) {k : Nat} (hk : k < 5) :
    rsR (53 + nc + k) ∈ richOS kb ib nc ∧ capA bst SR (rsR (53 + nc + k)) = newC k := by
  have h128 := P.w0.nc128
  exact ⟨Or.inl (rsR_os (by omega)),
    capR_newR (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hk⟩

/-- **`VsLk` at `w1r`** over the shared parameters of `A64WitRichR2Par`. -/
theorem rich_vsLk (P : BootLay1 kb ib nc) :
    VsLk bst (KtH (richH kb ib nc) {bwv KTb}) (richOS kb ib nc) Set.univ richTb richTe {bwv KTb}
      richLv richRe richBits SR where
  bk1 t hr ht hk := by
    rcases rich_vsReach (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hr with hw | rfl | rfl
    · obtain ⟨y, hy, hm⟩ := w1_backed (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hw
      have hne : capA bst S1 y ≠ .Null := by
        rcases hm with ⟨a, v, e⟩ | ⟨a, e⟩ | ⟨a, e⟩ | ⟨R, a, e, -⟩ | ⟨l, a, v, e⟩ <;> rw [e] <;>
          intro h <;> cases h
      exact ⟨y, Or.inl hy, by
        rw [rich_cap_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy hne]; exact hm⟩
    · obtain ⟨hy, hc⟩ := lk_newCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (k := 1) (by norm_num)
      exact ⟨_, hy, by rw [hc]; exact Or.inr (Or.inr (Or.inl ⟨3#u64, rfl⟩))⟩
    · obtain ⟨hy, hc⟩ := lk_newCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (k := 1) (by norm_num)
      exact ⟨_, hy, by rw [hc]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨bwv HWn, 3#u64, rfl, waHW.symm⟩)))⟩
  bk2 t _ ht := by
    rcases ht with rfl | rfl
    · obtain ⟨hy, hc⟩ := lk_newCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (k := 0) (by norm_num)
      exact ⟨_, hy, by rw [hc]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0#u64, 2#u64, 0#u64, rfl⟩)))⟩
    · obtain ⟨hy, hc⟩ := lk_newCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (k := 2) (by norm_num)
      exact ⟨_, hy, by rw [hc]; exact Or.inl ⟨2#u64, 0#u64, rfl⟩⟩
  kt t ht y hy hn := by
    rw [Set.mem_singleton_iff.1 ht] at hn
    rcases (rich_lkCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P y hy).2.1 _ hn with h | h
    · exact lk_kt.1 h
    · exact lk_kt.2 h
  ex x hx y hy p n hu hm :=
    (rich_lkCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P y hy).2.2 p hm
      ((rich_lkCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P x hx).1 p n hu).1
  zr x hx p n hu o ho h8 := by
    obtain ⟨rfl, rfl⟩ := (rich_lkCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P x hx).1 p n hu
    have hv : (wa (bwv UPn) o).val = UPn + o.val := by
      rw [wa_val_lt' (by rw [vUP]; omega), vUP]
    exact rich_blk_zero (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P.w0.nc128 (by omega)
      (by omega) (by omega) (by omega)
  vh := by
    refine ⟨fun x hx p n hu => ?_, fun t hr ht hk => ?_, fun t hr ht => ?_⟩
    · obtain ⟨rfl, rfl⟩ := (rich_lkCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P x hx).1 p n hu
      exact ⟨12, by norm_num, rich_KtH_new new_ne_kt.2.2.2 rich_UP⟩
    · rcases rich_vsReach (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hr with hw | rfl | rfl
      · exact Or.inl (rich_KtH_new (fun e => hk (Set.mem_singleton_iff.2 e)) (richH_of_w1 P (w1Tb_h hw)))
      · obtain ⟨hy, hc⟩ := lk_newCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (k := 1) (by norm_num)
        exact Or.inr ⟨bwv HWn, rich_KtH_new new_ne_kt.2.1 rich_HW, Or.inl rfl, _, hy, 3#u64, by rw [hc]; rfl⟩
      · obtain ⟨hy, hc⟩ := lk_newCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (k := 1) (by norm_num)
        exact Or.inr ⟨bwv HWn, rich_KtH_new new_ne_kt.2.1 rich_HW, Or.inr waHW.symm, _, hy, 3#u64, by rw [hc]; rfl⟩
    · rcases ht with rfl | rfl
      · rw [lk_re.2.2.1]; exact rich_KtH_new new_ne_kt.1 rich_S2
      · rw [lk_re.2.2.2]; exact rich_KtH_new new_ne_kt.2.2.1 rich_T2

/-! ## The concrete walks at `w1r` -/

theorem lk_ht (P : BootLay1 kb ib nc) : bL.mem SR (wa kb (AtOff 0#u64)) = bwv PLb := by
  rw [rich_asid_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P _ (by simp)]
  rfl

theorem lk_hp (P : BootLay1 kb ib nc) : bwv PLb ∈ PoolSet bst Set.univ SR := by
  have ⟨lo, hi, al⟩ := AtOff.v 0#u64
  exact ⟨trivial, AtOff 0#u64, lo, hi, al, lk_ht (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P,
    by decide⟩

theorem lk_find1 (P : BootLay1 kb ib nc) : vspace.find_asid_raw bst SR 1#u64 = ok (.Ok (bwv VSb)) := by
  have hm : bL.mem SR (wa (bwv PLb) 8#u64) = bwv VSb := by
    rw [rich_pool_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P.w0.nc128 P _ (by simp)]
    first | rfl | simp
  exact ActiveAsidRoot.find (Pp := Set.univ) (s := SR)
    ⟨0#u64, 8#u64, by decide, by decide, by decide, rfl, bwv PLb,
      lk_hp (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P,
      lk_ht (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P, hm, by decide⟩

theorem lk_find2 (P : BootLay1 kb ib nc) :
    vspace.find_asid_raw bst SR 2#u64 = ok (.Ok (bwv (S2n + 1))) := by
  have hm : bL.mem SR (wa (bwv PLb) 16#u64) = bwv (S2n + 1) := by
    rw [rich_pool_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P.w0.nc128 P _ (by simp)]
    first | rfl | simp
  exact ActiveAsidRoot.find (Pp := Set.univ) (s := SR)
    ⟨0#u64, 16#u64, by decide, by decide, by decide, rfl, bwv PLb,
      lk_hp (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P,
      lk_ht (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P, hm, by decide⟩

omit r now mt sl uw in
theorem lk_eptFind {s : BS} (hf : vspace.find_asid_raw bst s 2#u64 = ok (.Ok (bwv (S2n + 1)))) :
    ept.find bst s 2#u64 = ok (.Ok (bwv S2n)) := by
  have t1 : (bwv (S2n + 1) &&& vspace.ROOT_TAG) = 1#u64 := by simp only [vspace.ROOT_TAG]; rfl
  have t2 : (bwv (S2n + 1) &&& ~~~vspace.ROOT_TAG) = bwv S2n := by simp only [vspace.ROOT_TAG]; rfl
  have t3 : vspace.ROOT_S2 = 1#u64 := by unfold vspace.ROOT_S2; rfl
  unfold ept.find
  rw [hf, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, t1, t2, t3, bne_self_eq_false,
    Bool.false_eq_true, if_false]

theorem lk_loop_continue {ptr va table shift level slot word next level' : U64}
    (hlevel : level < 3#u64) (ha : vspace.entry_addr table va shift = ok slot)
    (hm : bL.mem SR slot = word) (ht : vspace.is_table word shift = ok true)
    (hp : vspace.table_of word = ok next) (hne : next ≠ ptr) (hs : level + 1#u64 = ok level') :
    vspace.unmap_page_table_loop bst SR va ptr table shift level =
      vspace.unmap_page_table_loop bst SR va ptr next (core.num.U64.wrapping_sub shift 9#u64) level' := by
  have step : vspace.unmap_page_table_loop.body bst SR va ptr table shift level =
      ok (.cont (next, core.num.U64.wrapping_sub shift 9#u64, level')) := by
    unfold vspace.unmap_page_table_loop.body
    simp only [if_pos hlevel, ha, hm, ht, hp, hs, if_neg hne, lift, bind_ok, bL.read_eq, if_true]
  unfold vspace.unmap_page_table_loop
  conv_lhs =>
    rw [loop]
    dsimp only
    rw [step, bind_ok]

theorem lk_loop_done {ptr va table shift level slot word : U64}
    (hlevel : level < 3#u64) (ha : vspace.entry_addr table va shift = ok slot)
    (hm : bL.mem SR slot = word) (ht : vspace.is_table word shift = ok true)
    (hp : vspace.table_of word = ok ptr) :
    vspace.unmap_page_table_loop bst SR va ptr table shift level = ok (some slot) := by
  have step : vspace.unmap_page_table_loop.body bst SR va ptr table shift level =
      ok (.done (some slot)) := by
    unfold vspace.unmap_page_table_loop.body
    simp only [if_pos hlevel, ha, hm, ht, hp, lift, bind_ok, bL.read_eq, if_true, if_pos rfl]
  unfold vspace.unmap_page_table_loop
  rw [loop]
  dsimp only
  rw [step, bind_ok]

theorem lk_eloop_done {ptr ipa table shift mask rem slot word : U64}
    (hr : rem > 0#u64) (ha : ept.entry_addr table ipa shift mask = ok slot)
    (hm : bL.mem SR slot = word) (ht : ept.is_table word shift = ok true)
    (hp : ept.table_of word = ok ptr) :
    ept.unmap_table_loop bst SR ipa ptr table shift mask rem = ok (some slot) := by
  have step : ept.unmap_table_loop.body bst SR ipa ptr table shift mask rem = ok (.done (some slot)) := by
    unfold ept.unmap_table_loop.body
    simp only [if_pos hr, ha, hm, ht, hp, lift, bind_ok, bL.read_eq, if_true, if_pos rfl]
  unfold ept.unmap_table_loop
  rw [loop]
  dsimp only
  rw [step, bind_ok]

/-- The Stage-2 walk to `T2n` at ASID 2, address 0: one level below the root. -/
theorem lk_ewalk (P : BootLay1 kb ib nc) :
    ept.unmap_table_loop bst SR 0#u64 (bwv T2n) (bwv S2n) 30#u64 1023#u64 2#u64 = ok (some (bwv S2n)) := by
  have h0 : bL.mem SR (bwv S2n) = bwv (tabE T2n) :=
    lk_word_s2 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P.w0.nc128 0#u64 (by simp)
  have ha : ept.entry_addr (bwv S2n) 0#u64 30#u64 1023#u64 = ok (bwv S2n) := by
    rw [ept_entry_addrE _ _ _ _ (k := 10) (by decide) (by decide)]
    congr 1
  have ht : ept.is_table (bwv (tabE T2n)) 30#u64 = ok true := by
    rw [ept_is_tableE]
    exact boot_is_table (by unfold vspace.PAGE_BITS; decide) (tabDesc_of (Or.inl rfl)).and3
  have hp : ept.table_of (bwv (tabE T2n)) = ok (bwv T2n) := by
    simp only [ept.table_of, layout.pptr, lift, bind_ok, lk_tabT2]
  exact lk_eloop_done (by decide) ha h0 ht hp

/-! ## `rich_ptFndAll` -/

theorem lk_geom40 : ept.geom 40#u64 =
    ok { ipa_bits := 40#u64, top_shift := 30#u64, top_mask := 1023#u64, levels := 3#u64 } := by
  unfold ept.geom
  rw [if_pos (by decide)]

/-- `ptr` is no root and no active pool entry names it, when it avoids the three pool targets. -/
theorem lk_root (P : BootLay1 kb ib nc) {ptr : U64}
    (h : bwv VSb ≠ ptr ∧ bwv S2n ≠ ptr ∧ bwv HWn ≠ ptr) :
    NoRoot bst (PoolSet bst Set.univ SR) ∅ SR ptr := by
  refine ⟨Set.notMem_empty _, ?_⟩
  intro pool hp o ho h8 hn0
  obtain rfl := rich_active_poolS (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp
  rcases rich_active_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp ho hn0 with w | w | w
  · rw [w]; exact ⟨fun _ => h.1, fun hh => (hh rfl).elim⟩
  · rw [w]
    refine ⟨fun hh => ?_, fun _ => ?_⟩
    · rw [rich_untag_s2.2] at hh; exact absurd hh (by decide)
    · rw [rich_untag_s2.1]; exact h.2.1
  · rw [w]
    refine ⟨fun hh => ?_, fun _ => ?_⟩
    · rw [rich_untag_hw.2] at hh; exact absurd hh (by decide)
    · rw [rich_untag_hw.1]; exact h.2.2

/-- A reachable Stage-2 descriptor names `T2n` and sits at the root `S2n`. -/
theorem lk_s2Nm (P : BootLay1 kb ib nc) {t b : U64}
    (h : S2Nm bst (PoolSet bst Set.univ SR) richRe richBits SR t b) : t = bwv T2n ∧ b = bwv S2n := by
  have hnc := P.w0.nc128
  obtain ⟨p, o, hp, hpos, ho, h8, rfl, h3, ht⟩ := h
  obtain ⟨r1, r2, r3, r4⟩ := lk_re
  rcases rich_s2Reach (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp with rfl | rfl
  · rw [r3] at ho
    rw [lk_word_s2 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc o (by simpa using ho)] at h3 ht
    by_cases e : o.val = 0
    · rw [if_pos e, lk_tabT2] at ht
      have eo : o = 0#u64 := UScalar.eq_of_val_eq e
      refine ⟨ht.symm, ?_⟩
      rw [eo]; first | rfl | decide
    · rw [if_neg e] at h3; exact (and3z h3).elim
  · rw [r4] at ho
    rw [lk_word_t2 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc o (by simpa using ho)] at h3
    exact (and3z h3).elim

/-- A reachable Stage-1 descriptor names an old table (with its edge) or `H1n`. -/
theorem lk_vsNm (P : BootLay1 kb ib nc) {t b : U64}
    (h : VsNm bst (PoolSet bst Set.univ SR) ∅ richLv SR t b) : W1Edge t b ∨ t = bwv H1n := by
  have hnc := P.w0.nc128
  obtain ⟨p, o, hr, hl, ho, h8, rfl, h3, et⟩ := h
  rcases rich_vsReach (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hr with hp | rfl | rfl
  · have hpw : p ∈ w1Pt := by
      have h' : p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := hp
      show p.val = VSb ∨ p.val = PLb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b
      omega
    have hpl : p.val ≠ PLb := by
      have h' : p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := hp
      omega
    have ew := rich_mem_old (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (kb := kb) (ib := ib) hnc hpw hpl (o := o) ho
    rw [ew] at h3 et
    rw [lk_lv hp] at hl
    have he := w1_edge (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (Lv := w1Lv) (fun _ h => rfl) hp hl ho h3
    rw [et] at he
    exact Or.inl he
  · rw [lk_word_hw (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc o ho] at h3 et
    by_cases e : o.val = 4088
    · rw [if_pos e, lk_tabH1] at et; exact Or.inr et.symm
    · rw [if_neg e] at h3; exact (and3z h3).elim
  · rw [lk_word_h1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc o ho] at h3
    exact (and3z h3).elim

set_option maxHeartbeats 2000000 in
/-- **`w1_walk` at `w1r`**: the Stage-1 walk from `VSb` to a descriptor naming an old table. -/
theorem rich_walk (P : BootLay1 kb ib nc) {ptr a va b : U64} (hc : W1PtCap ptr a va) (he : W1Edge ptr b) :
    vspace.unmap_page_table_loop bst SR va ptr (bwv VSb) vspace.TOP_LEVEL_SHIFT 0#u64 = ok (some b) := by
  have hnc := P.w0.nc128
  have mVS : bwv VSb ∈ w1Pt := Or.inl vVS
  have mL1 : bwv L1b ∈ w1Pt := Or.inr (Or.inr (Or.inl vL1))
  have mL2 : bwv L2b ∈ w1Pt := Or.inr (Or.inr (Or.inr (Or.inl vL2)))
  have h0S : bL.mem S1 (bwv VSb) = bwv (tabE L1b) :=
    w1_desc0 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P 0#u64 (by simp)
  have h1S : bL.mem S1 (bwv L1b) = bwv (tabE L2b) :=
    w1_desc1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P 0#u64 (by simp)
  have h2S : bL.mem S1 (wa (bwv L2b) 16#u64) = bwv (tabE L3b) := by
    rw [w1_desc2 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P _ (by simp)]
    rfl
  have h0 : bL.mem SR (bwv VSb) = bwv (tabE L1b) :=
    (rich_mem_old (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc mVS (by rw [vVS]; norm_num) (o := 0#u64) (by simp)).trans h0S
  have h1 : bL.mem SR (bwv L1b) = bwv (tabE L2b) :=
    (rich_mem_old (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc mL1 (by rw [vL1]; norm_num) (o := 0#u64) (by simp)).trans h1S
  have h2 : bL.mem SR (wa (bwv L2b) 16#u64) = bwv (tabE L3b) :=
    (rich_mem_old (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc mL2 (by rw [vL2]; norm_num) (o := 16#u64) (by simp)).trans h2S
  have t0 := boot_is_table (e := bwv (tabE L1b)) (sh := 39#u64) (by unfold vspace.PAGE_BITS; decide) rfl
  have t1 := boot_is_table (e := bwv (tabE L2b)) (sh := 30#u64) (by unfold vspace.PAGE_BITS; decide) rfl
  have t2 := boot_is_table (e := bwv (tabE L3b)) (sh := 21#u64) (by unfold vspace.PAGE_BITS; decide) rfl
  have p0 : vspace.table_of (bwv (tabE L1b)) = ok (bwv L1b) := by
    simp only [vspace.table_of, layout.pptr, lift, bind_ok, tabE1]
  have p1 : vspace.table_of (bwv (tabE L2b)) = ok (bwv L2b) := by
    simp only [vspace.table_of, layout.pptr, lift, bind_ok, tabE2]
  have p2 : vspace.table_of (bwv (tabE L3b)) = ok (bwv L3b) := by
    simp only [vspace.table_of, layout.pptr, lift, bind_ok, tabE3]
  have a0 : vspace.entry_addr (bwv VSb) 0#u64 39#u64 = ok (bwv VSb) :=
    boot_entry (index := 0#u64) rfl rfl
  have a1 : vspace.entry_addr (bwv L1b) 0#u64 30#u64 = ok (bwv L1b) :=
    boot_entry (index := 0#u64) rfl rfl
  have a0' : vspace.entry_addr (bwv VSb) (bwv 4194304) 39#u64 = ok (bwv VSb) :=
    boot_entry (index := 0#u64) rfl rfl
  have a1' : vspace.entry_addr (bwv L1b) (bwv 4194304) 30#u64 = ok (bwv L1b) :=
    boot_entry (index := 0#u64) rfl rfl
  have a2 : vspace.entry_addr (bwv L2b) (bwv 4194304) 21#u64 = ok (wa (bwv L2b) 16#u64) :=
    boot_entry (index := 2#u64) rfl rfl
  rcases hc with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases he with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ <;>
    try (exact ((by decide : _ ≠ _) hp).elim)
  all_goals rw [show vspace.TOP_LEVEL_SHIFT = 39#u64 by unfold vspace.TOP_LEVEL_SHIFT; rfl]
  · exact lk_loop_done (by decide) a0 h0 t0 p0
  · rw [lk_loop_continue (ptr := bwv L2b) (level := 0#u64) (level' := 1#u64)
      (by decide) a0 h0 t0 p0 (by decide) rfl]
    exact lk_loop_done (by decide) a1 h1 t1 p1
  · rw [lk_loop_continue (ptr := bwv L3b) (level := 0#u64) (level' := 1#u64)
      (by decide) a0' h0 t0 p0 (by decide) rfl]
    rw [show core.num.U64.wrapping_sub 39#u64 9#u64 = 30#u64 by rfl]
    rw [lk_loop_continue (ptr := bwv L3b) (level := 1#u64) (level' := 2#u64)
      (by decide) a1' h1 t1 p1 (by decide) rfl]
    exact lk_loop_done (by decide) a2 h2 t2 p2

/-- **`PtFndAll` at `w1r`**: each mapped PageTable cap (the old `L1/L2/L3` at ASID 1 and `T2n` at ASID 2)
agrees with its active walk. `hn` pins the Stage-2 IPA width to the platform's 40 bits. -/
theorem rich_ptFndAll (P : BootLay1 kb ib nc) (n : U64) (hn : n.val = 40) :
    PtFndAll bst (richOS kb ib nc) Set.univ richLv richRe richBits n SR := by
  have hn' : n = 40#u64 := UScalar.eq_of_val_eq hn
  subst hn'
  intro x hx ptr a va hcap
  rcases rich_cap_cases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with
    ⟨hxo, e⟩ | ⟨k, hk, -, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · rw [e] at hcap
    have hc := w1_pt_cap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hxo hcap
    have hne : bwv VSb ≠ ptr ∧ bwv S2n ≠ ptr ∧ bwv HWn ≠ ptr := by
      rcases hc.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
        (intro e; have := congrArg (fun x : U64 => x.val) e
         simp only [vVS, vS2, vHW, vL1, vL2, vL3] at this; omega)
    have hed : ptr ≠ bwv H1n := by
      rcases hc.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        (intro e; have := congrArg (fun x : U64 => x.val) e
         simp only [vH1, vL1, vL2, vL3] at this; omega)
    refine ⟨lk_root (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hne, ?_, ?_⟩
    · intro b hb
      have := (lk_s2Nm (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hb).1
      rcases hc.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        (have := congrArg (fun x : U64 => x.val) this
         simp only [vT2, vL1, vL2, vL3] at this; omega)
    · intro b hb
      rcases lk_vsNm (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hb with he | he
      · refine ⟨bwv VSb, bwv VSb, vspace.TOP_LEVEL_SHIFT, 0#u64, ?_, by decide,
          Or.inr ⟨by decide, rfl, rfl, rfl⟩, rich_walk (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc he⟩
        rw [hc.1]
        exact lk_find1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
      · exact (hed he).elim
  · rw [e] at hcap
    unfold newC at hcap
    split_ifs at hcap <;> cases hcap
    have hne : bwv VSb ≠ bwv T2n ∧ bwv S2n ≠ bwv T2n ∧ bwv HWn ≠ bwv T2n := by
      refine ⟨?_, ?_, ?_⟩ <;>
        (intro e; have := congrArg (fun x : U64 => x.val) e
         simp only [vVS, vS2, vHW, vT2] at this; omega)
    refine ⟨lk_root (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hne, ?_, ?_⟩
    · intro b hb
      obtain ⟨-, hb2⟩ := lk_s2Nm (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hb
      refine ⟨bwv (S2n + 1), bwv S2n, _, lk_find2 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P, rich_untag_s2.2,
        lk_eptFind (lk_find2 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P), lk_geom40, ?_⟩
      rw [hb2]
      exact lk_ewalk (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
    · intro b hb
      exfalso
      rcases lk_vsNm (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hb with he | he
      · rcases he with ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ <;>
          (have := congrArg (fun x : U64 => x.val) hp
           simp only [vT2, vL1, vL2, vL3] at this; omega)
      · have := congrArg (fun x : U64 => x.val) he
        simp only [vT2, vH1] at this; omega
  · rw [e] at hcap; unfold vcC at hcap; split_ifs at hcap <;> cases hcap
  · rw [e] at hcap; cases hcap
  · rw [e] at hcap; cases hcap
  · rw [e] at hcap; cases hcap

end r2lk

end

end Fl4ProofsA64.P3.Wit
