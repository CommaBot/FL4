/-
P3 (aarch64, A64 P7, line `rich`, E3 part 3): **the non-R2 part of `RichG6.j7` at `w1r`.**

`J7A bst R` at `Z = richZA`, `H = KtH (richH …) {kt}`, `OS = richOS`, `s = richS`: `VrOK`, `PoolNamed`, `S1aArmCol`,
`S1aCapCol`, `VcCap`, `DevFrAl`, `HiCap511`, `SchedPageA ⊆ Pt`, the schedApart clause, `FrUb`, the `Ub` facts, with
the page set `richPt` and the user words `richUb` below. `R richPt …` (`J7R2A`, the `S1aR2` part) is an explicit
hypothesis of `rich_J7A_of`; the R2 executor's theorem fills it (handoff `a64p7-richR2.md`).
Hypotheses: `BootLay1`, `BootLayA`, `BootKsA`. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichG6A
import Fl4ProofsA64.P3.A64WitRichG1A
import Fl4ProofsA64.P3.A64WitRichG1cA
import Fl4ProofsA64.P3.Stage3J7A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-- **The page-table pages `Pt` of the rich J7** (`w1Pt`, the kernel table, the Stage-2 root's two pages, the window's two
pages, the Stage-2 table and the unmapped table). -/
def richPt : Set U64 :=
  w1Pt ∪ {bwv KTb} ∪ {bwv S2n, bwv (S2n + 4096), bwv HWn, bwv H1n, bwv T2n, bwv UPn}

/-- **The user words `Ub` of the rich J7**: `w1Ub` and the aligned words of the 2 MiB frame. -/
def richUb : Set U64 := w1Ub ∪ {b | Aligned b ∧ FRn ≤ b.val ∧ b.val < FRn + 2097152}

section g7
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

/-! ## Cap-local classes: old slots transport from `w1`, the new caps are checked one by one -/

/-- **A cap-local class holds on `richOS` at `w1r`** if it holds on `w1OS` at `w1`, on the five `w1v` caps, the two
`Vcpu` caps, the device Untyped and `Null` (`tv`'s slots). -/
theorem rich_capInv {Pr : capability.Cap → Prop} (P : BootLay1 kb ib nc)
    (h1 : CapInv bst Pr (w1OS kb ib nc) S1) (hn : ∀ k, k < 5 → Pr (newC k)) (hv : ∀ k, k < 2 → Pr (vcC k))
    (hd : Pr devC) (h0 : Pr .Null) (ht : Pr tvC) : CapInv bst Pr (richOS kb ib nc) SR := by
  intro y hy
  rcases capR_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with
    ⟨hx, e⟩ | ⟨k, hk, -, e⟩ | ⟨-, e⟩ | ⟨i, -, -, e⟩ | ⟨-, e⟩
  · rw [e]
    rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with e' | ⟨k, hk, -, e', -⟩
    · rw [e']; exact h1 y hx
    · rw [e']; exact hn k hk
  · rw [e]; exact hv k hk
  · rw [e]; exact hd
  · rw [e]; exact h0
  · rw [e]; exact ht

theorem newC_hv {k : Nat} {p : U64} {m : Bool} {a : U64} (h : newC k = .HighVSpace p m a) : k = 1 ∧ p = bwv HWn := by
  unfold newC at h
  split_ifs at h <;> first | (cases h; exact ⟨by omega, rfl⟩) | (cases h; done)

theorem newC_frame {k : Nat} {ptr : U64} {size : capability.FrameSize} {rights : U64} {d : Bool} {x1 x2 : Bool}
    {x3 x4 : U64} (h : newC k = .Frame ptr size rights d x1 x2 x3 x4) :
    ptr = bwv FRn ∧ size = .Large ∧ d = false := by
  unfold newC at h
  split_ifs at h <;> first | (cases h; exact ⟨rfl, rfl, rfl⟩) | (cases h; done)

/-- **`FrUb`** at `w1r`: `w1`'s, and the 2 MiB frame's aligned words are `richUb`'s. -/
theorem rich_frUb (P : BootLay1 kb ib nc) : FrUb bst richUb (richOS kb ib nc) SR := by
  refine rich_capInv P ?_ ?_ (fun k _ _ _ _ _ _ _ _ h => by unfold vcC at h; split_ifs at h <;> cases h)
    (fun _ _ _ _ _ _ _ h => by cases h) (FrUbP.null _) (fun _ _ _ _ _ _ _ h => by cases h)
  · intro y hy ptr size rights x1 x2 x3 x4 hc bits hb b hal h1 h2
    exact Or.inl (w1_frUb P y hy ptr size rights x1 x2 x3 x4 hc bits hb b hal h1 h2)
  · intro k hk ptr size rights x1 x2 x3 x4 hc bits hb b hal h1 h2
    obtain ⟨rfl, rfl, -⟩ := newC_frame hc
    rw [frame_large_bits] at hb
    have hb' := okinj hb
    subst hb'
    rw [vFR] at h1 h2
    have e : (21#u64 : U64).val = 21 := rfl
    rw [e] at h2
    exact Or.inr ⟨hal, h1, by omega⟩

/-- **`DevFrAl`** at `w1r`. -/
theorem rich_devFrAl (P : BootLay1 kb ib nc) : DevFrAl bst (richOS kb ib nc) SR := by
  refine rich_capInv P (w1_devFrAl P) ?_ (fun k _ _ _ _ _ _ _ _ h => by unfold vcC at h; split_ifs at h <;> cases h)
    (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
  intro k hk p sz r m e a v h
  unfold newC at h
  split_ifs at h <;> cases h

/-- **`VcCap`** at `w1r`: the two `Vcpu` caps name `richV`; no other cap is a `Vcpu` cap. -/
theorem rich_vcCap (P : BootLay1 kb ib nc) : VcCap bst richV (richOS kb ib nc) SR := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, hvc, -⟩, -⟩ := w1_column (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P Set.univ
  refine rich_capInv P ?_ ?_ ?_ (fun v h => by cases h) (VcCapP.null _) (fun v h => by cases h)
  · intro y hy v h
    exact absurd (hvc y hy v h) (Set.notMem_empty v)
  · intro k _ v h; unfold newC at h; split_ifs at h <;> cases h
  · intro k hk v h
    unfold vcC at h
    split_ifs at h <;> (cases h; simp [richV])

/-- **The window root's entry `511`** is the table descriptor of `H1`. -/
theorem rich_hw_511 (hnc : nc ≤ 128) : (bL.mem SR (wa (bwv HWn) 4088#u64) &&& 3#u64) = 3#u64 := by
  have hh := vHW
  have v : (wa (bwv HWn) 4088#u64).val = HWn + 4088 := by
    rw [wa_lit (y := 4088#u64) (n := 4088) rfl (by omega), hh]
  rw [richMem (by show (wa (bwv HWn) 4088#u64).val % 8 = 0; rw [v]), richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    w1vFM_out (by omega), w1vM_wl v]
  exact (tabDesc_of (Or.inr rfl)).and3

/-- **`HiCap511`** at `w1r`: `w1` has no `HighVSpace` cap, the new one is the window root. -/
theorem rich_hiCap511 (P : BootLay1 kb ib nc) : HiCap511 bst (richOS kb ib nc) SR := by
  intro y hy p m a h
  rcases capR_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with
    ⟨hx, e⟩ | ⟨k, hk, -, e⟩ | ⟨-, e⟩ | ⟨i, -, -, e⟩ | ⟨-, e⟩
  · rw [e] at h
    rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with e' | ⟨k, hk, -, e', -⟩
    · rw [e'] at h; exact absurd h ((w1_ptCapK (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx).2 p m a)
    · rw [e'] at h
      obtain ⟨-, rfl⟩ := newC_hv h
      exact rich_hw_511 P.w0.nc128
  · rw [e] at h; unfold vcC at h; split_ifs at h <;> cases h
  · rw [e] at h; cases h
  · rw [e] at h; cases h
  · rw [e] at h; cases h

/-! ## `PoolNamed`, the `VcW` clauses, the scheduler pages -/

set_option maxHeartbeats 4000000 in
private theorem rich_capOf_pml4 (nc i : Nat) : ∀ p m a, capOf nc i = .Pml4 p m a → p ∈ w1Pt := by
  capsplit (refine fun p m a h => ?_ <;> first
    | (cases h; done)
    | (cases h; exact Or.inl (bwv_val (by norm_num))))

set_option maxHeartbeats 4000000 in
private theorem rich_capOf_ept (nc i : Nat) : ∀ p l m a v, capOf nc i = .Ept p l m a v → False := by
  capsplit (intro p l m a v h; cases h)

set_option maxHeartbeats 4000000 in
private theorem rich_capOf_hv (nc i : Nat) : ∀ y m a, capOf nc i = .HighVSpace y m a → False := by
  capsplit (intro y m a h; cases h)

/-- **An old slot's cap is a `w1` page-table-class cap**: page tables / `Pml4` name `w1Pt`, no `Ept`, no `HighVSpace`. -/
theorem rich_old_ptP (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ w1OS kb ib nc) :
    (∀ p m a v, capA bst S1 y = .PageTable p m a v → p ∈ w1Pt) ∧ (∀ p m a, capA bst S1 y = .Pml4 p m a → p ∈ w1Pt) ∧
      (∀ p l m a v, capA bst S1 y = .Ept p l m a v → False) ∧ (∀ q m a, capA bst S1 y = .HighVSpace q m a → False) := by
  have K := w1_ptCapK (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy
  refine ⟨fun p m a v h => K.1 p m a v h, ?_, ?_, fun q m a h => K.2 q m a h⟩
  · intro p m a h
    rcases w1_capS (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with
      e | ⟨i, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, -, e⟩ <;> rw [e] at h
    · cases h
    · exact rich_capOf_pml4 _ _ _ _ _ h
    · exact rich_capOf_pml4 _ _ _ _ _ h
    · exact rich_capOf_pml4 _ _ _ _ _ h
    · cases h
    · cases h
  · intro p l m a v h
    rcases w1_capS (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with
      e | ⟨i, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, -, e⟩ <;> rw [e] at h
    · cases h
    · exact rich_capOf_ept _ _ _ _ _ _ _ h
    · exact rich_capOf_ept _ _ _ _ _ _ _ h
    · exact rich_capOf_ept _ _ _ _ _ _ _ h
    · cases h
    · cases h

/-- **A `w1OS` slot with a non-`Null` `w1` cap reads it at `w1r`.** -/
theorem rich_cap_w1 (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ w1OS kb ib nc) (hne : capA bst S1 y ≠ .Null) :
    capA bst SR y = capA bst S1 y := by
  have h128 : nc ≤ 128 := P.w0.nc128
  rcases capR_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (Or.inl hy) with
    ⟨-, e⟩ | ⟨k, hk, hx, -⟩ | ⟨hx, -⟩ | ⟨i, hi, hx, -⟩ | ⟨hx, -⟩
  · rw [e]
    rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with e' | ⟨k, -, -, -, e'⟩
    · exact e'
    · exact absurd e' hne
  all_goals
    exfalso; apply hne
    rcases osR_loc P hy with h | ⟨h1, h2⟩ | ⟨j, hj, e2⟩
    · omega
    · omega
    · rw [cap_root P hj e2]
      exact (capOf_null nc j).2 (capOf_big (by omega))

theorem wa_s2 : wa (bwv S2n) 4096#u64 = bwv (S2n + 4096) := by
  apply UScalar.eq_of_val_eq
  rw [wa_lit (y := 4096#u64) (n := 4096) rfl (by rw [vS2]; omega), vS2]
  exact (bwv_val (by norm_num)).symm

/-- **The page-table-class caps of `richOS`**: `Pt` pages for page tables / `Pml4`, only the mapped flag `true` for `Ept` / `HighVSpace`. -/
theorem rich_ptCaps (P : BootLay1 kb ib nc) {u : U64} (hu : u ∈ richOS kb ib nc) :
    (∀ p m a v, capA bst SR u = .PageTable p m a v → p ∈ richPt) ∧ (∀ p m a, capA bst SR u = .Pml4 p m a → p ∈ richPt) ∧
      (∀ p l m a v, capA bst SR u = .Ept p l m a v → m = true) ∧ (∀ q m a, capA bst SR u = .HighVSpace q m a → m = true) := by
  rcases capR_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hu with
    ⟨hx, e⟩ | ⟨k, hk, -, e⟩ | ⟨-, e⟩ | ⟨i, -, -, e⟩ | ⟨-, e⟩
  · rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with e' | ⟨k, hk, -, e', -⟩
    · obtain ⟨a1, a2, a3, a4⟩ := rich_old_ptP (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx
      refine ⟨fun p m a v h => ?_, fun p m a h => ?_, fun p l m a v h => ?_, fun q m a h => ?_⟩
      · rw [e, e'] at h; exact Or.inl (Or.inl (a1 p m a v h))
      · rw [e, e'] at h; exact Or.inl (Or.inl (a2 p m a h))
      · rw [e, e'] at h; exact (a3 p l m a v h).elim
      · rw [e, e'] at h; exact (a4 q m a h).elim
    · refine ⟨fun p m a v h => ?_, fun p m a h => ?_, fun p l m a v h => ?_, fun q m a h => ?_⟩
      · rw [e, e'] at h; unfold newC at h
        split_ifs at h <;> first | (cases h; done) | (cases h; simp [richPt])
      · rw [e, e'] at h; unfold newC at h; split_ifs at h <;> cases h
      · rw [e, e'] at h; unfold newC at h
        split_ifs at h <;> first | (cases h; done) | (cases h; rfl)
      · rw [e, e'] at h; unfold newC at h
        split_ifs at h <;> first | (cases h; done) | (cases h; rfl)
  · refine ⟨fun p m a v h => ?_, fun p m a h => ?_, fun p l m a v h => ?_, fun q m a h => ?_⟩ <;>
      rw [e] at h <;> unfold vcC at h <;> split_ifs at h <;> cases h
  · refine ⟨fun p m a v h => ?_, fun p m a h => ?_, fun p l m a v h => ?_, fun q m a h => ?_⟩ <;>
      rw [e] at h <;> cases h
  · refine ⟨fun p m a v h => ?_, fun p m a h => ?_, fun p l m a v h => ?_, fun q m a h => ?_⟩ <;>
      rw [e] at h <;> cases h
  · refine ⟨fun p m a v h => ?_, fun p m a h => ?_, fun p l m a v h => ?_, fun q m a h => ?_⟩ <;>
      rw [e] at h <;> cases h

/-- **`SchedPageA ⊆ richPt`.** -/
theorem rich_schedPage (P : BootLay1 kb ib nc) :
    ∀ p, SchedPageA bst (richZA kb ib nc) (richOS kb ib nc) SR p → p ∈ richPt := by
  rintro p (h | h | h | h | ⟨r', hr, rfl⟩ | h | ⟨y, hy, rfl⟩ | ⟨u, hu, hc⟩)
  · have h' : p.val = PLb := h
    exact Or.inl (Or.inl (Or.inr (Or.inl h')))
  · rcases h with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · have h' : p = bwv T2n := h
    subst h'; simp [richPt]
  · have h' : p = bwv S2n := h
    subst h'; simp [richPt]
  · have h' : r' = bwv S2n := hr
    subst h'; rw [wa_s2]; simp [richPt]
  · have h' : p = bwv HWn := h
    subst h'; simp [richPt]
  · have h' : y = bwv HWn := hy
    subst h'; rw [waHW]; simp [richPt]
  · obtain ⟨c1, c2, c3, c4⟩ := rich_ptCaps (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hu
    rcases hc with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨a, v, h⟩ | ⟨q, a, v, h, rfl⟩ | ⟨y, a, h, rfl⟩
    · exact c1 _ _ _ _ h
    · exact c2 _ _ _ h
    · exact absurd (c3 _ _ _ _ _ h) (by decide)
    · exact absurd (c3 _ _ _ _ _ h) (by decide)
    · exact absurd (c4 _ _ _ h) (by decide)

/-- **`VcPoolNamed`**: `PoolNamed` at `w1r`: the ASID table is `w1`'s (the block is below the new slots), and the pool's
`AsidPool` cap slot keeps its cap. -/
theorem rich_poolNamed (P : BootLay1 kb ib nc) : PoolNamed bst (richOS kb ib nc) SR := by
  obtain ⟨⟨-, -, hpn, -⟩, -⟩ := w1_column (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P Set.univ
  intro i
  have hnc := P.w0.nc128
  have hk := P.kbR
  have hA := AtOff.v i
  have v : (wa kb (AtOff i)).val = kb.val + (AtOff i).val := wadd_val (by omega)
  have hb : bL.mem SR (wa kb (AtOff i)) = bL.mem S1 (wa kb (AtOff i)) := rich_old hnc (Or.inl (by omega))
  have e : vspace.asid_table bst SR i = vspace.asid_table bst S1 i := by
    rw [vspace.asid_table.eq, vspace.asid_table.eq]
    show ok (bL.mem SR (wa kb (AtOff i))) = ok (bL.mem S1 (wa kb (AtOff i)))
    rw [hb]
  rw [e]
  refine WP.spec_mono (hpn i) fun pool hp hne => ?_
  obtain ⟨y, hy, b, hc⟩ := hp hne
  exact ⟨y, Or.inl hy, b, by rw [rich_cap_w1 P hy (by rw [hc]; intro h; cases h), hc]⟩

/-- **The `VcW` words are off the kernel-state block** (`VRn > kb + 223488`). -/
theorem rich_vcKs (P : BootLay1 kb ib nc) : ∀ b, VcW richV b → ∀ o : U64, o.val < 223488 → wa kb o ≠ b := by
  intro b hb o ho e
  obtain ⟨l1, -⟩ := rich_vcW_loc hb
  have hk := P.kbR
  have v : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
  rw [e] at v
  omega

/-- **The `VcW` words are not `richUb` words.** -/
theorem rich_vcUb : ∀ b, VcW richV b → b ∉ richUb := by
  intro b hb h
  obtain ⟨l1, l2⟩ := rich_vcW_loc hb
  rcases h with ⟨_, h | h | h⟩ | ⟨_, h1, h2⟩ <;> omega

theorem rich_ubAligned : ∀ b ∈ richUb, Aligned b := by
  rintro b (hb | ⟨hb, -⟩)
  · exact hb.1
  · exact hb

/-- **An `Untyped` cap of `richOS`**: `w1`'s RAM untyped, or the device untyped. -/
theorem rich_ut (P : BootLay1 kb ib nc) {u : U64} (hu : u ∈ richOS kb ib nc) {p b i : U64} {d : Bool}
    (h : capA bst SR u = .Untyped p b i d) : (p = bwv UTb ∧ b = 20#u64) ∨ (p = bwv DVn ∧ b = 12#u64) := by
  rcases capR_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hu with
    ⟨hx, e⟩ | ⟨k, hk, -, e⟩ | ⟨hx, e⟩ | ⟨i, -, -, e⟩ | ⟨-, e⟩
  · rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with e' | ⟨k, hk, -, e', -⟩
    · obtain ⟨-, rfl, rfl, -, -⟩ := w1_ut P hx (by rw [← e', ← e]; exact h)
      exact Or.inl ⟨rfl, rfl⟩
    · rw [e, e'] at h; unfold newC at h; split_ifs at h <;> cases h
  · rw [e] at h; unfold vcC at h; split_ifs at h <;> cases h
  · rw [e] at h; unfold devC at h; cases h; exact Or.inr ⟨rfl, rfl⟩
  · rw [e] at h; cases h
  · rw [e] at h; cases h

/-- **The kernel table's placement at `w1r`** (`w1K_out`'s, over `richH`). -/
theorem rich_ktOut (P : BootLay1 kb ib nc) :
    KtOut bst (richH kb ib nc) (bootCs nc) (richOS kb ib nc) richV richUb {bwv KTb} SR where
  al q hq := by have := ktv hq; omega
  fits q hq := by have := ktv hq; omega
  nz q hq e := by have := ktv hq; rw [e] at this; simp at this
  fresh q hq p k hp := by
    have vq := ktv hq
    rcases richH_cases hp with g | ⟨-, g⟩
    · left; have := newH_ge g; omega
    · right
      rcases w1H_pos P g with ⟨-, h⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨j, -, hj, -, h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
      · omega
      · rw [p18]; omega
      · rw [pT]; omega
      · rw [two12]; omega
      · rw [p7]; omega
      · rw [two12]; omega
  disj q hq q' hq' hne := absurd ((Set.mem_singleton_iff.1 hq).trans (Set.mem_singleton_iff.1 hq').symm) hne
  nodes q hq c hc := by
    have vq := ktv hq
    have hc' : c.val < nc := hc
    have := P.kbR; have := P.w0.nc128
    right
    show kb.val + 223488 + c.val * 4288 + 4288 ≤ q.val
    omega
  ks q hq := by
    have vq := ktv hq
    have := P.kbR
    right
    show kb.val + 788736 ≤ q.val
    omega
  ut q hq u hu p b i d h := by
    have vq := ktv hq
    rcases rich_ut (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hu h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h20 : (20#u64 : U64).val = 20 := by simp
      right
      rw [vUT, h20, show (2 : Nat) ^ 20 = 1048576 by norm_num]
      omega
    · have h12 : (12#u64 : U64).val = 12 := by simp
      right
      rw [vDV, h12, show (2 : Nat) ^ 12 = 4096 by norm_num]
      omega
  os q hq y hy := by
    have vq := ktv hq
    have := P.kbR; have := P.ibR
    rcases hy with hy | ⟨i, hi, rfl⟩
    · right
      rcases w1OS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩ <;>
        omega
    · left
      have := slotIdx_val (t := bwv TVn) (by rw [vTV]; norm_num) (i := i) hi
      rw [vTV] at this
      omega
  vc q hq v hv := by
    have vq := ktv hq
    left
    rcases richV_cases hv with rfl | rfl
    · rw [vVB]; omega
    · rw [vVR]; omega
  ub q hq b hb := by
    have vq := ktv hq
    rcases hb with hb | ⟨-, h1, h2⟩
    · left
      rcases hb.2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    · right; omega

/-! ## `VrOK` -/

/-- **`VrOK` at pages inside `other` objects** (`VrOK.bootU` generalized: the pages need not be object starts; `Vc` may be
nonempty). -/
theorem vrOK_pages {H : Heap} {OS Vc Ub Pt : Set U64} {kb : U64} (hH : HeapOK H)
    (h0 : VrOK H.omega H.frame H.scs H.scBits OS Vc ∅ kb ∅) (hkw : kb.val + 788736 ≤ 2 ^ 64)
    (hPt : ∀ p ∈ Pt, ∃ q z, H q = some (.other z) ∧ q.val ≤ p.val ∧ p.val + 4096 ≤ q.val + 2 ^ z)
    (hal : ∀ p ∈ Pt, p.val % 8 = 0) (hfit : ∀ p ∈ Pt, p.val + 4096 ≤ 2 ^ 64)
    (hPO : ∀ p ∈ Pt, ∀ y ∈ OS, y.val + 32 ≤ p.val ∨ p.val + 4096 ≤ y.val)
    (hPK : ∀ p ∈ Pt, p.val + 4096 ≤ kb.val ∨ kb.val + 223488 ≤ p.val)
    (hPV : ∀ p ∈ Pt, ∀ v ∈ Vc, p.val + 4096 ≤ v.val ∨ v.val + 4096 ≤ p.val)
    (hVf : ∀ v ∈ Vc, v.val + 4096 ≤ 2 ^ 64)
    (hKU : KsU Ub kb) (hPU : ∀ b ∈ Ub, ¬ PtW Pt b) :
    VrOK H.omega H.frame H.scs H.scBits OS Vc Ub kb Pt := by
  have info : ∀ b, PtW Pt b → ∃ p ∈ Pt, ∃ q z, H q = some (.other z) ∧ b.val % 8 = 0 ∧ q.val ≤ b.val ∧
      b.val < q.val + 2 ^ z ∧ p.val ≤ b.val ∧ b.val < p.val + 4096 := by
    rintro b ⟨p, hp, o, ho, h8, rfl⟩
    obtain ⟨q, z, hq, q1, q2⟩ := hPt p hp
    have hf := hfit p hp
    have h8' := hal p hp
    have hv : (wa p o).val = p.val + o.val := wadd_val (by omega)
    exact ⟨p, hp, q, z, hq, by rw [hv]; omega, by rw [hv]; omega, by rw [hv]; omega, by rw [hv]; omega,
      by rw [hv]; omega⟩
  have asv : ∀ b, AsW kb b → b.val = kb.val + (b.val - kb.val) ∧ ∃ o : U64, 772352 ≤ o.val ∧ o.val < 773376 ∧ b.val = kb.val + o.val := by
    rintro b ⟨o, h1, h2, h8, rfl⟩
    have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    exact ⟨by omega, o, h1, h2, hv⟩
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb c hc => ?_, fun b hb => ?_, fun b hb => ?_,
    fun b hb => ?_, fun b hb o ho => ?_⟩
  · rcases hb with hb | hb
    · obtain ⟨p, hp, q, z, hq, h8, -⟩ := info b hb
      exact h8
    · exact h0.al b (Or.inr hb)
  · rcases hb with hb | hb
    · obtain ⟨p, hp, q, z, hq, h8, q1, q2, -⟩ := info b hb
      exact (HeapOK.otherW hH hq h8 q1 q2).1
    · exact h0.om b (Or.inr hb)
  · rcases hb with hb | hb
    · obtain ⟨p, hp, q, z, hq, h8, q1, q2, -⟩ := info b hb
      exact (HeapOK.otherW hH hq h8 q1 q2).2
    · exact h0.sg b (Or.inr hb)
  · rcases hb with hb | hb
    · obtain ⟨p, hp, q, z, hq, h8, q1, q2, -⟩ := info b hb
      obtain ⟨z', hz⟩ := hc
      rintro ⟨g1, g2⟩
      rw [Heap.scBits_eq hz] at g2
      have e : c ≠ q := by rintro rfl; rw [hq] at hz; cases hz
      have g := hH.disj c (.sc z') q (.other z) hz hq e
      rw [show (HKind.sc z').bits = z' from rfl, show (HKind.other z).bits = z from rfl] at g
      rcases g with g | g <;> omega
    · exact h0.sc b (Or.inr hb) c hc
  · rcases hb with hb | hb
    · obtain ⟨p, hp, q, z, hq, h8, q1, q2, p1, p2⟩ := info b hb
      rintro ⟨y, hy, g1, g2⟩
      rcases hPO p hp y hy with g | g <;> omega
    · exact h0.os b (Or.inr hb)
  · rcases hb with hb | hb
    · obtain ⟨p, hp, q, z, hq, h8, q1, q2, p1, p2⟩ := info b hb
      rintro ⟨v, hv, o', ho', -, e⟩
      have hv2 : (wa v o').val = v.val + o'.val := wadd_val (by have := hVf v hv; omega)
      rw [← e] at hv2
      rcases hPV p hp v hv with g | g <;> omega
    · exact h0.vc b (Or.inr hb)
  · rcases hb with hb | hb
    · exact fun hu => hPU b hu hb
    · intro hu
      obtain ⟨-, o', h1, h2, hv⟩ := asv b hb
      rcases hKU _ hu with g | g <;> omega
  · rcases hb with hb | hb
    · obtain ⟨p, hp, q, z, hq, h8, q1, q2, p1, p2⟩ := info b hb
      intro e
      have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
      rw [e] at hv
      rcases hPK p hp with g | g <;> omega
    · exact h0.ks b (Or.inr hb) o ho

/-- A `w1r` frame word is a `w1` frame word. -/
theorem rich_frame_old (P : BootLay1 kb ib nc) {b : U64} (hb : b ∈ (richH kb ib nc).frame) :
    b ∈ (w1H kb ib nc).frame := by
  obtain ⟨ha, p, k, hp, hk, hin⟩ := hb
  rcases richH_cases hp with g | ⟨-, g⟩
  · exfalso
    rcases newH_cases g with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      rcases hk with hk | ⟨z, hk⟩ | ⟨hk, -⟩ <;> cases hk
  · exact ⟨ha, p, k, g, hk, hin⟩

/-- A `w1r` SC is a `w1` SC of the same size. -/
theorem rich_sc_old (P : BootLay1 kb ib nc) {c : U64} (hc : c ∈ (richH kb ib nc).scs) :
    c ∈ (w1H kb ib nc).scs ∧ (richH kb ib nc).scBits c = (w1H kb ib nc).scBits c := by
  obtain ⟨z, hz⟩ := hc
  rcases richH_cases hz with g | ⟨-, g⟩
  · exfalso
    rcases newH_cases g with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
  · exact ⟨⟨z, g⟩, by rw [Heap.scBits_eq hz, Heap.scBits_eq g]⟩

/-- **The table-only `VrOK` at `w1r`** (`w1_vr0`, over `richH`, `richOS`, the VCPUs). -/
theorem rich_vr0 (P : BootLay1 kb ib nc) :
    VrOK (richH kb ib nc).omega (richH kb ib nc).frame (richH kb ib nc).scs (richH kb ib nc).scBits
      (richOS kb ib nc) richV ∅ kb ∅ := by
  have W := w1_vr0 P
  have hk := P.kbR
  refine ⟨fun b hb => W.al b hb, fun b hb => Heap.omega_mono (H := richH kb ib nc)
    (fun q k h => richH_of_w1 P h) (W.om b hb), fun b hb hf => W.sg b hb (rich_frame_old P hf),
    fun b hb c hc => ?_, fun b hb => ?_, fun b hb hv => ?_, fun b _ => Set.notMem_empty b,
    fun b hb => W.ks b hb⟩
  · obtain ⟨hc', e⟩ := rich_sc_old P hc
    rw [e]
    exact W.sc b hb c hc'
  · rintro ⟨y, hy, g1, g2⟩
    obtain ⟨o, o1, o2, -, -, hv⟩ := asW_v P hb
    rcases hy with hy | ⟨i, hi, rfl⟩
    · exact W.os b hb ⟨y, hy, g1, g2⟩
    · have := slotIdx_val (t := bwv TVn) (by rw [vTV]; norm_num) (i := i) hi
      rw [vTV] at this
      omega
  · obtain ⟨o, o1, o2, -, -, hv'⟩ := asW_v P hb
    obtain ⟨l1, l2⟩ := rich_vcW_loc hv
    omega

/-- The page-table pages other than the kernel table: `w1`'s and the new ones. -/
def richPt0 : Set U64 :=
  w1Pt ∪ {bwv S2n, bwv (S2n + 4096), bwv HWn, bwv H1n, bwv T2n, bwv UPn}

theorem richPt_eq : richPt = richPt0 ∪ {bwv KTb} := Set.union_right_comm _ _ _

theorem rich_S2 : richH kb ib nc (bwv S2n) = some (.other 13) := by
  unfold richH; simp [vS2]
theorem rich_HW : richH kb ib nc (bwv HWn) = some (.other 13) := by
  unfold richH; simp [vHW]
theorem rich_T2 : richH kb ib nc (bwv T2n) = some (.other 12) := by
  unfold richH; simp [vT2]
theorem rich_UP : richH kb ib nc (bwv UPn) = some (.other 12) := by
  unfold richH; simp [vUP]

/-- Where a page of `richPt0` lies. -/
theorem rich_ptLoc {p : U64} (hp : p ∈ richPt0) : p.val % 8 = 0 ∧
    ((∃ j, (j = 96 ∨ j = 97 ∨ j = 101 ∨ j = 102 ∨ j = 103) ∧ p.val = RRb + 4096 * j) ∨
      (S2n ≤ p.val ∧ p.val + 4096 ≤ NEn)) := by
  rcases hp with hp | hp
  · obtain ⟨j, hj, e⟩ := w1_ptPos hp
    exact ⟨by omega, Or.inl ⟨j, hj, e⟩⟩
  · have s4 : (bwv (S2n + 4096)).val = S2n + 4096 := bwv_val (by norm_num)
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [vS2]; exact ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
    · rw [s4]; exact ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
    · rw [vHW]; exact ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
    · rw [vH1]; exact ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
    · rw [vT2]; exact ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
    · rw [vUP]; exact ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩

theorem rich_pages (P : BootLay1 kb ib nc) :
    ∀ p ∈ richPt0, ∃ q z, richH kb ib nc q = some (.other z) ∧ q.val ≤ p.val ∧ p.val + 4096 ≤ q.val + 2 ^ z := by
  intro p hp
  have e12 : (2 : Nat) ^ 12 = 4096 := by norm_num
  have e13 : (2 : Nat) ^ 13 = 8192 := by norm_num
  rcases hp with hp | hp
  · exact ⟨p, 12, richH_of_w1 P (w1_pt p hp), le_refl _, by rw [e12]⟩
  · have s4 : (bwv (S2n + 4096)).val = S2n + 4096 := bwv_val (by norm_num)
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, 13, rich_S2, le_refl _, by rw [e13, vS2]; omega⟩
    · exact ⟨bwv S2n, 13, rich_S2, by rw [s4, vS2]; omega, by rw [e13, s4, vS2] <;> omega⟩
    · exact ⟨_, 13, rich_HW, le_refl _, by rw [e13, vHW]; omega⟩
    · exact ⟨bwv HWn, 13, rich_HW, by rw [vH1, vHW]; omega, by rw [e13, vH1, vHW] <;> omega⟩
    · exact ⟨_, 12, rich_T2, le_refl _, by rw [e12]⟩
    · exact ⟨_, 12, rich_UP, le_refl _, by rw [e12]⟩

/-- **`VrOK` at `w1r`** over the plain heap, the non-kernel-table pages. -/
theorem rich_vrOK0 (P : BootLay1 kb ib nc) :
    VrOK (richH kb ib nc).omega (richH kb ib nc).frame (richH kb ib nc).scs (richH kb ib nc).scBits
      (richOS kb ib nc) richV richUb kb richPt0 := by
  have hk := P.kbR
  have hVf : ∀ v ∈ richV, v.val + 4096 ≤ 2 ^ 64 := by
    intro v hv
    rcases richV_cases hv with rfl | rfl
    · rw [vVB]; norm_num
    · rw [vVR]; norm_num
  have V0 : VrOK (richH kb ib nc).omega (richH kb ib nc).frame (richH kb ib nc).scs (richH kb ib nc).scBits
      (richOS kb ib nc) richV richUb kb richPt0 := by
    refine vrOK_pages (richH_ok P) (rich_vr0 P) P.w0.kbw (rich_pages P) (fun p hp => (rich_ptLoc hp).1)
      (fun p hp => ?_) (fun p hp y hy => ?_) (fun p hp => ?_) (fun p hp v hv => ?_) hVf (fun b hb => ?_)
      (fun b hb => ?_)
    · obtain ⟨-, h⟩ := rich_ptLoc hp
      rcases h with ⟨j, hj, e⟩ | ⟨h1, h2⟩ <;> omega
    · obtain ⟨-, h⟩ := rich_ptLoc hp
      rcases hy with hy | ⟨i, hi, rfl⟩
      · rcases osR_loc P hy with g | ⟨g1, g2⟩ | ⟨i, hi, e⟩ <;> rcases h with ⟨j, hj, e'⟩ | ⟨h1, h2⟩ <;> omega
      · have := slotIdx_val (t := bwv TVn) (by rw [vTV]; norm_num) (i := i) hi
        rw [vTV] at this
        rcases h with ⟨j, hj, e'⟩ | ⟨h1, h2⟩ <;> omega
    · obtain ⟨-, h⟩ := rich_ptLoc hp
      rcases h with ⟨j, hj, e⟩ | ⟨h1, h2⟩ <;> omega
    · obtain ⟨-, h⟩ := rich_ptLoc hp
      rcases richV_cases hv with rfl | rfl <;> (try rw [vVB]) <;> (try rw [vVR])
      all_goals rcases h with ⟨j, hj, e⟩ | ⟨h1, h2⟩ <;> omega
    · have := P.kbR
      rcases hb with hb | hb
      · right; obtain ⟨-, h⟩ := hb; omega
      · right; obtain ⟨-, h1, h2⟩ := hb; omega
    · rintro ⟨p, hp, o, ho, h8, rfl⟩
      obtain ⟨-, h⟩ := rich_ptLoc hp
      have hv : (wa p o).val = p.val + o.val := wadd_val (by rcases h with ⟨j, hj, e⟩ | ⟨h1, h2⟩ <;> omega)
      rcases hb with hb | hb
      · obtain ⟨-, h'⟩ := hb
        rcases h with ⟨j, hj, e⟩ | ⟨h1, h2⟩ <;> omega
      · obtain ⟨-, h1, h2⟩ := hb
        rcases h with ⟨j, hj, e⟩ | ⟨h1', h2'⟩ <;> omega
  exact V0

/-- **`VrOK` at `w1r`**, over the heap with the kernel table. -/
theorem rich_vrOK (P : BootLay1 kb ib nc) :
    VrOK (KtH (richH kb ib nc) {bwv KTb}).omega (KtH (richH kb ib nc) {bwv KTb}).frame
      (KtH (richH kb ib nc) {bwv KTb}).scs (KtH (richH kb ib nc) {bwv KTb}).scBits (richOS kb ib nc) richV richUb kb
      richPt := by
  have hk := P.kbR
  have hVf : ∀ v ∈ richV, v.val + 4096 ≤ 2 ^ 64 := by
    intro v hv
    rcases richV_cases hv with rfl | rfl
    · rw [vVB]; norm_num
    · rw [vVR]; norm_num
  have V0 := rich_vrOK0 P
  rw [richPt_eq]
  exact (rich_ktOut (r := 0#u64) (now := 0#u64) (mt := 0#u64) (sl := 0#u64) (uw := fun _ => 0#u64) P).vrOK hVf P.w0.kbw V0

theorem rich_tvH : richH kb ib nc (bwv TVn) = some .tcb := by unfold richH; simp [vTV]
theorem rich_vbH : richH kb ib nc (bwv VBn) = some (.other 12) := by unfold richH; simp [vVB]
theorem rich_vrH : richH kb ib nc (bwv VRn) = some (.other 12) := by unfold richH; simp [vVR]

/-- A word of `w1`'s `Ω` ends inside the image page. -/
theorem w1_omegaEnd (P : BootLay1 kb ib nc) {b : U64} (hb : b ∈ (w1H kb ib nc).omega) : b.val < IMb + 4096 := by
  obtain ⟨-, p, k, hp, -, h1, h2⟩ := hb
  have := w1H_end P hp
  omega

/-- **`S1aArmCol` at `w1r`**, at the heap with the kernel table. -/
theorem rich_armCol (P : BootLay1 kb ib nc) :
    S1aArmCol bst (KtH (richH kb ib nc) {bwv KTb}) (bootCs nc) (richOS kb ib nc) richV richUb SR := by
  have col := w1_column (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P Set.univ
  obtain ⟨⟨hcase, -, -, -, -, -, -, -, -, -, -, -⟩, hkb, hup, -, hnt⟩ := col
  have X := rich_ktOut (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have hk := P.kbR
  have hnc := P.w0.nc128
  have ks := X.ksOff (rich_ko P)
  have eT : (KtH (richH kb ib nc) {bwv KTb}).tcbs = (richH kb ib nc).tcbs := X.addOKP.tcbs_eq (by simp)
  have hg := X.hg
  have hmo : ∀ {b : U64}, b ∈ (w1H kb ib nc).omega → b ∈ (KtH (richH kb ib nc) {bwv KTb}).omega := fun hb =>
    X.addOKP.omega_sub (Heap.omega_mono (H := richH kb ib nc) (fun q k h => richH_of_w1 P h) hb)
  have hpm : ∀ i : U64, bL.mem SR (wa kb (AtOff i)) = bL.mem S1 (wa kb (AtOff i)) := fun i => by
    have hA := AtOff.v i
    have v : (wa kb (AtOff i)).val = kb.val + (AtOff i).val := wadd_val (by omega)
    exact rich_old hnc (Or.inl (by omega))
  have hae : ∀ i, vspace.asid_table bst SR i = vspace.asid_table bst S1 i := fun i => by
    rw [vspace.asid_table.eq, vspace.asid_table.eq]
    show ok (bL.mem SR (wa kb (AtOff i))) = ok (bL.mem S1 (wa kb (AtOff i)))
    rw [hpm i]
  refine ⟨⟨fun x hx => ?_, ?_, fun i => ?_, fun i => ?_⟩, ⟨ks.1, ks.2, ?_, ?_, fun hi h => ?_⟩, ?_, ?_, ?_⟩
  · rcases hx with hx | ⟨i, hi, rfl⟩
    · obtain ⟨h1, q, k, hq, h2⟩ := hcase.slot x hx
      exact ⟨h1, q, k, hg _ _ (richH_of_w1 P hq), h2⟩
    · have v : (slotIdx (bwv TVn) i).val = TVn + i.val * 32 := by
        rw [slotIdx_val (by rw [vTV]; norm_num) hi, vTV]
      have hb : (HKind.tcb).bits = 12 := rfl
      refine ⟨by rw [v]; omega, bwv TVn, .tcb, hg _ _ rich_tvH, by rw [v, vTV]; omega, by rw [v, vTV, hb]; omega,
        fun _ => by rw [v, vTV]; omega, Or.inl rfl⟩
  · rw [eT]
    intro t ht i hi
    rcases richTcbs_casesAp ht with e | ht
    · have : t = bwv TVn := UScalar.eq_of_val_eq (by rw [vTV]; exact e)
      subst this
      exact Or.inr ⟨i, hi, rfl⟩
    · exact Or.inl (hcase.ts t ht i hi)
  · rw [hae i]
    refine WP.spec_mono (hcase.po i) fun pool hp hne asid => ?_
    have w := hp hne asid
    refine ⟨w.al, hmo w.om, by rw [X.addOKP.frame_eq_other]; exact fun h => w.sg (rich_frame_old P h),
      fun y hy => ?_, w.ks⟩
    rcases hy with hy | ⟨j, hj, rfl⟩
    · exact w.os y hy
    · have v : (slotIdx (bwv TVn) j).val = TVn + j.val * 32 := by
        rw [slotIdx_val (by rw [vTV]; norm_num) hj, vTV]
      have := w1_omegaEnd P w.om
      omega
  · rw [hae i]
    refine WP.spec_mono (hcase.pobj i) fun pool hp hne => ?_
    exact hg _ _ (richH_of_w1 P (hp hne))
  · intro x hx
    rcases hx with hx | ⟨j, hj, rfl⟩
    · exact hkb.slotKs x hx
    · have v : (slotIdx (bwv TVn) j).val = TVn + j.val * 32 := by
        rw [slotIdx_val (by rw [vTV]; norm_num) hj, vTV]
      show (_ ≤ kb.val ∨ kb.val + 43232 ≤ _) ∧ (_ ≤ kb.val + 772352 ∨ kb.val + 773376 ≤ _)
      omega
  · intro b hb
    rcases hb with hb | ⟨-, h1, h2⟩
    · exact hkb.ksU b hb
    · show b.val < kb.val ∨ kb.val + 788736 ≤ b.val
      omega
  · exact hmo (hkb.hT hi h)
  · intro b hb p h
    have h' := (X.addOKP.some_ne (by simp)).1 h
    rcases richH_cases h' with g | ⟨-, g⟩
    · rcases newH_cases g with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
    · rcases hb with hb | ⟨-, h1, h2⟩
      · exact hnt b hb p g
      · have := w1H_end P g
        simp only [HKind.bits] at this
        omega
  · intro i hne b hb
    change bL.mem SR (wa kb (AtOff i)) ≠ 0#u64 at hne
    change ¬ ((bL.mem SR (wa kb (AtOff i))).val ≤ b.val ∧ b.val < (bL.mem SR (wa kb (AtOff i))).val + 4096)
    rw [hpm i] at hne ⊢
    rcases hb with hb | ⟨-, h1, h2⟩
    · exact hup i hne b hb
    · have hp : w1H kb ib nc (bL.mem S1 (wa kb (AtOff i))) = some (.other 12) := pool_of_poolObj hcase.pobj hne
      have := w1H_end P hp
      simp only [HKind.bits] at this
      omega
  · intro v hv
    refine hg _ _ ?_
    rcases richV_cases hv with rfl | rfl
    · exact rich_vbH
    · exact rich_vrH

theorem rich_frH : richH kb ib nc (bwv FRn) = some (.other 21) := by unfold richH; simp [vFR]

/-- **A non-device `Untyped` cap of `richOS`** is `w1`'s RAM untyped. -/
theorem rich_utF (P : BootLay1 kb ib nc) {u : U64} (hu : u ∈ richOS kb ib nc) {p b i : U64}
    (h : capA bst SR u = .Untyped p b i false) : p = bwv UTb ∧ b = 20#u64 := by
  rcases capR_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hu with
    ⟨hx, e⟩ | ⟨k, hk, -, e⟩ | ⟨hx, e⟩ | ⟨i, -, -, e⟩ | ⟨-, e⟩
  · rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with e' | ⟨k, hk, -, e', -⟩
    · obtain ⟨-, rfl, rfl, -, -⟩ := w1_ut P hx (by rw [← e', ← e]; exact h)
      exact ⟨rfl, rfl⟩
    · rw [e, e'] at h; unfold newC at h; split_ifs at h <;> cases h
  · rw [e] at h; unfold vcC at h; split_ifs at h <;> cases h
  · rw [e] at h; unfold devC at h; cases h
  · rw [e] at h; cases h
  · rw [e] at h; cases h

/-- **A non-device `Frame` cap of `richOS`** is a `w1` one, or the 2 MiB frame. -/
theorem rich_frCap (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ richOS kb ib nc) {ptr : U64} {size : capability.FrameSize}
    {rights : U64} {x1 x2 : Bool} {x3 x4 : U64}
    (h : capA bst SR y = .Frame ptr size rights false x1 x2 x3 x4) :
    (y ∈ w1OS kb ib nc ∧ capA bst S1 y = .Frame ptr size rights false x1 x2 x3 x4) ∨ (ptr = bwv FRn ∧ size = .Large) := by
  rcases capR_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with
    ⟨hx, e⟩ | ⟨k, hk, -, e⟩ | ⟨hx, e⟩ | ⟨i, -, -, e⟩ | ⟨-, e⟩
  · rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with e' | ⟨k, hk, -, e', -⟩
    · exact Or.inl ⟨hx, by rw [← e', ← e]; exact h⟩
    · rw [e, e'] at h
      have := newC_frame h
      exact Or.inr ⟨this.1, this.2.1⟩
  · rw [e] at h; unfold vcC at h; split_ifs at h <;> cases h
  · rw [e] at h; unfold devC at h; cases h
  · rw [e] at h; cases h
  · rw [e] at h; cases h

/-- **`S1aCapCol` at `w1r`**, at the heap with the kernel table. -/
theorem rich_capCol (P : BootLay1 kb ib nc) :
    S1aCapCol bst (KtH (richH kb ib nc) {bwv KTb}) (richOS kb ib nc) richUb SR := by
  have X := rich_ktOut (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have hg := X.hg
  have hnc := P.w0.nc128
  have e21 : (21#u64 : U64).val = 21 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rcases hb with hb | ⟨hal, h1, h2⟩
    · obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hbits, g1, g2⟩ := w1_ubFr P b hb
      exact ⟨y, Or.inl hy, ptr, size, rights, x1, x2, x3, x4, bits,
        by rw [rich_cap_w1 P hy (by rw [hc]; intro h; cases h)]; exact hc, hbits, g1, g2⟩
    · have hv := rs_val (i := 57 + nc) (by omega)
      have hc : capA bst SR (rs (57 + nc)) = .Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64 := by
        rw [rich_cap_rs P (by omega)]
        unfold rcapOf
        rw [if_pos (by omega), show 57 + nc - (53 + nc) = 4 by omega]
        simp [newC]
      refine ⟨rs (57 + nc), Or.inl (slot_os (by omega)), bwv FRn, .Large, 3#u64, false, false, 0#u64, 0#u64, 21#u64,
        hc, frame_large_bits, by rw [vFR]; omega, by rw [vFR, e21]; omega⟩
  · have hoff : ∀ u ∈ richOS kb ib nc, ∀ p b i, capA bst SR u = .Untyped p b i false →
        ∀ w ∈ FrameWords bst (richOS kb ib nc) SR, ¬ (p.val ≤ w.val ∧ w.val < p.val + 2 ^ b.val) := by
      intro u hu p b i hc w hw ⟨g1, g2⟩
      obtain ⟨rfl, rfl⟩ := rich_utF P hu hc
      obtain ⟨-, y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc', hbits, h1, h2⟩ := hw
      rw [vUT] at g1
      rw [vUT, show (20#u64 : U64).val = 20 by rfl, show (2 : Nat) ^ 20 = 1048576 by norm_num] at g2
      rcases rich_frCap P hy hc' with ⟨hy1, hc1⟩ | ⟨rfl, rfl⟩
      · obtain ⟨rfl, hF⟩ := (w1_rootCap P hy1).fr _ _ _ _ _ _ _ _ hc1
        rw [small_bits hbits] at h2
        rw [bw_two12] at h2
        unfold FrPg at hF
        rcases hF with ⟨f1, f2, -⟩ | e | e | e <;> omega
      · rw [frame_large_bits] at hbits
        have hb' := okinj hbits
        subst hb'
        rw [vFR] at h1 h2
        rw [e21] at h2
        omega
    exact ⟨fun u hu p b i hc w hw h => hoff u hu p b i hc w hw ⟨by omega, h.2⟩,
      fun u hu p b i hc _ w hw => hoff u hu p b i hc w hw⟩
  · have ci : CapInv bst (fun c => ∀ ptr size rights x1 x2 x3 x4, c = .Frame ptr size rights false x1 x2 x3 x4 →
        FrObj (KtH (richH kb ib nc) {bwv KTb}) ptr size) (richOS kb ib nc) SR := by
      refine rich_capInv P ?_ ?_ (fun k _ _ _ _ _ _ _ _ h => by unfold vcC at h; split_ifs at h <;> cases h)
        (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
      · intro y hy ptr size rights x1 x2 x3 x4 hc bits hb
        exact FrAt.mono (fun q k h => hg _ _ (richH_of_w1 P h)) (w1_frameOK P y hy ptr size rights x1 x2 x3 x4 hc bits hb)
      · intro k hk ptr size rights x1 x2 x3 x4 hc bits hb
        obtain ⟨rfl, rfl, -⟩ := newC_frame hc
        rw [frame_large_bits] at hb
        have hb' := okinj hb
        subst hb'
        exact FrAt.ofObj (hg _ _ (by rw [e21]; exact rich_frH))
    intro y hy ptr size rights x1 x2 x3 x4 hc
    exact ci y hy ptr size rights x1 x2 x3 x4 hc

/-- **The non-R2 part of the rich J7**: `J7A` at `w1r`, given the `R2` part `R richPt …` as a hypothesis. -/
theorem rich_J7A_of (P : BootLay1 kb ib nc) (R : Set U64 → JSlotA BS) (σ : Fl4SpecA64.State Unit)
    (m : Fl4SpecA64.McState)
    (hR : R richPt (richZA kb ib nc) (KtH (richH kb ib nc) {bwv KTb}) (richOS kb ib nc) SR σ m) :
    J7A bst R (richZA kb ib nc) (KtH (richH kb ib nc) {bwv KTb}) (richOS kb ib nc) SR σ m :=
  ⟨richPt, richUb, rich_vrOK P, rich_poolNamed P, rich_armCol P, rich_capCol P, rich_vcCap P, rich_devFrAl P,
    rich_hiCap511 P, rich_schedPage P, rich_vcKs P, rich_frUb P, rich_ubAligned, rich_vcUb, hR⟩

end g7

end

end Fl4ProofsA64.P3.Wit
