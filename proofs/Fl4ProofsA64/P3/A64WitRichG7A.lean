/-
P3 (aarch64, A64 P7, line `rich`, E3 part 3): **the non-R2 part of `RichG6.j7` at `w1r`.**

`J7A bst R` at `Z = richZA`, `H = KtH (richH …) {kt}`, `OS = richOS`, `s = richS`: `VrOK`, `PoolNamed`, `S1aArmCol`,
`S1aCapCol`, `VcCap`, `DevFrAl`, `HiCap511`, `SchedPageA ⊆ Pt`, the schedApart clause, `FrUb`, the `Ub` facts, with
the page set `richPt` and the user words `richUb` below. `R richPt …` (`J7R2A`, the `S1aR2` part) is an explicit
hypothesis of `rich_J7A_of`; the R2 executor's theorem fills it (handoff `a64p7-richR2.md`).
Hypotheses: `BootLay1`, `BootLayA`, `BootKsA`. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichG6A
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
    (hd : Pr devC) (h0 : Pr .Null) : CapInv bst Pr (richOS kb ib nc) SR := by
  intro y hy
  rcases capR_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with
    ⟨hx, e⟩ | ⟨k, hk, -, e⟩ | ⟨-, e⟩ | ⟨i, -, -, e⟩
  · rw [e]
    rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with e' | ⟨k, hk, -, e', -⟩
    · rw [e']; exact h1 y hx
    · rw [e']; exact hn k hk
  · rw [e]; exact hv k hk
  · rw [e]; exact hd
  · rw [e]; exact h0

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
    (fun _ _ _ _ _ _ _ h => by cases h) (FrUbP.null _)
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
    (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
  intro k hk p sz r m e a v h
  unfold newC at h
  split_ifs at h <;> cases h

/-- **`VcCap`** at `w1r`: the two `Vcpu` caps name `richV`; no other cap is a `Vcpu` cap. -/
theorem rich_vcCap (P : BootLay1 kb ib nc) : VcCap bst richV (richOS kb ib nc) SR := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, hvc, -⟩, -⟩ := w1_column (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P Set.univ
  refine rich_capInv P ?_ ?_ ?_ (fun v h => by cases h) (VcCapP.null _)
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
    ⟨hx, e⟩ | ⟨k, hk, -, e⟩ | ⟨-, e⟩ | ⟨i, -, -, e⟩
  · rw [e] at h
    rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with e' | ⟨k, hk, -, e', -⟩
    · rw [e'] at h; exact absurd h ((w1_ptCapK (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx).2 p m a)
    · rw [e'] at h
      obtain ⟨-, rfl⟩ := newC_hv h
      exact rich_hw_511 P.w0.nc128
  · rw [e] at h; unfold vcC at h; split_ifs at h <;> cases h
  · rw [e] at h; cases h
  · rw [e] at h; cases h

end g7

end

end Fl4ProofsA64.P3.Wit
