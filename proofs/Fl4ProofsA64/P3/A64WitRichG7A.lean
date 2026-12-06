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
  rw [richMem, richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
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

end g7

end

end Fl4ProofsA64.P3.Wit
