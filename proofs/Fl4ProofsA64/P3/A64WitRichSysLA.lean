/-
P3 (aarch64, A64 P7, line `rich`, E1-sys part 2): **`SysL` at `w1r`.**

Stage 1 (this part): the classification of every `richOS` slot's cap (`rich_capS`, the mirror of `w1_capS` with `rcapOf`),
what the caps name (`RichK`: no `Zombie` / `IoPort`; thread caps name the root TCB or `tv`; the CNode caps the root CNode;
the SC caps the root SC), and the cap-local `SysL` fields over it.
-/
import Fl4ProofsA64.P3.A64WitRichSysA
import Fl4ProofsA64.P1.BootSysL1
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-! ## What the root caps name -/

/-- **What `w1r`'s caps name.** -/
structure RichK (c : capability.Cap) : Prop where
  nz : ∀ p t n, c ≠ .Zombie p t n
  io : ∀ f l o, c ≠ .IoPort f l o
  th : ∀ p, c = .Thread p → p = bwv RTb ∨ p = bwv TVn
  cn : ∀ p r g b, c = .CNode p r g b → p = bwv RRb ∧ r = 13#u64
  sc : ∀ p z, c = .SchedContext p z → p = bwv SCb

macro "rkr" : tactic => `(tactic|
  (refine ⟨fun p t n h => ?_, fun f l o h => ?_, fun p h => ?_, fun p r g b h => ?_, fun p z h => ?_⟩ <;>
    first
    | (cases h; done)
    | (cases h; exact rfl)
    | (cases h; exact ⟨rfl, rfl⟩)
    | (cases h; exact Or.inl rfl)
    | (cases h; exact Or.inr rfl)))

theorem RichK.of_root {c : capability.Cap} (h : RootK c) : RichK c :=
  ⟨h.nz, h.io, fun p e => Or.inl (h.th p e), h.cn, h.sc⟩

theorem richK_null : RichK .Null := by rkr

theorem richK_newC (k : Nat) : RichK (newC k) := by
  unfold newC; split_ifs <;> rkr

theorem richK_vcC (k : Nat) : RichK (vcC k) := by
  unfold vcC; split_ifs <;> rkr

theorem richK_devC : RichK devC := by unfold devC; rkr

theorem richK_tvC : RichK tvC := by unfold tvC; rkr

theorem richK_rcapOf (nc i : Nat) : RichK (rcapOf nc i) := by
  unfold rcapOf
  split_ifs
  · exact richK_newC _
  · exact richK_vcC _
  · exact richK_tvC
  · exact richK_devC
  · exact RichK.of_root (rootK_of nc i)

/-! ## The caps by slot -/

section cap
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "SV" => w1vS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw
local notation "HR" => richH kb ib nc
local notation "H1" => w1H kb ib nc

/-- A `w1` slot below the root CNode (idle slots, root TCB slots, IRQ nodes) reads its `w1` cap. -/
theorem rich_cap_lo (P : BootLay1 kb ib nc) {x : U64}
    (h : x.val + 32 ≤ RRn ∨ (18446604435733233664 ≤ x.val ∧ x.val + 32 ≤ 18446604435733233664 + 224)) :
    capA bst SR x = capA bst S1 x := by
  have h128 : nc ≤ 128 := P.w0.nc128
  have hw : x.val + 32 ≤ 2 ^ 64 := by rcases h with h | ⟨h1, h2⟩ <;> omega
  rw [capR_keep (x := x) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw]
  exact capV_keep (by omega) (by omega) (by omega) hw

/-- **Root CNode slot `i`'s cap at `w1r`.** -/
theorem rich_cap_rs (P : BootLay1 kb ib nc) {i : Nat} (hi : i < 8192) :
    capA bst SR (rs i) = rcapOf nc i := by
  have h128 : nc ≤ 128 := P.w0.nc128
  have hv : (rs i).val = RRb + 32 * i := rs_val hi
  have hw : (rs i).val + 32 ≤ 2 ^ 64 := by omega
  unfold rcapOf
  by_cases a1 : 53 + nc ≤ i ∧ i < 58 + nc
  · rw [if_pos a1,
      capR_keep (x := rs i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw]
    exact capV_new h128 (k := i - (53 + nc)) (by omega) (by omega)
  rw [if_neg a1]
  by_cases a2 : 58 + nc ≤ i ∧ i < 60 + nc
  · rw [if_pos a2]
    exact capR_vc (k := i - (58 + nc)) (by omega) (by omega) hw
  rw [if_neg a2]
  by_cases a3 : i = 62 + nc
  · rw [if_pos a3]
    exact capR_ts (by omega) hw
  rw [if_neg a3]
  by_cases a4 : i = 63 + nc
  · rw [if_pos a4]
    exact capR_dv (by omega) hw
  rw [if_neg a4]
  rw [capR_keep (x := rs i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw,
    capV_keep (by omega) (by omega) (by omega) hw]
  exact cap_root P hi hv

/-- **Every `richOS` slot's cap, by slot** (`w1_capS` with `rcapOf`; `tv`'s slots are `Null`). -/
theorem rich_capS (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ richOS kb ib nc) :
    capA bst SR y = .Null ∨ (∃ i < 8192, y = rs i ∧ capA bst SR y = rcapOf nc i) ∨
    (y = ts 0#u64 ∧ capA bst SR y = capOf nc 2) ∨ (y = ts 1#u64 ∧ capA bst SR y = capOf nc 3) ∨
    (y = ts 2#u64 ∧ capA bst SR y = bufC) ∨
    (∃ i : U64, 3 ≤ i.val ∧ i.val < 7 ∧ y = ts i ∧ capA bst SR y = .Null) := by
  have h128 : nc ≤ 128 := P.w0.nc128
  rcases hy with hy | ⟨i, hi, rfl⟩
  · rcases osR_loc P hy with h | ⟨h1, h2⟩ | ⟨i, hi, e⟩
    · have e := rich_cap_lo P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (x := y) (Or.inl h)
      rcases w1_capS P hy with g | ⟨i, hi, rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨i, h3, h4, rfl, g⟩
      · exact Or.inl (e.trans g)
      · exfalso; have := rs_val hi; omega
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, e.trans g⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e.trans g⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e.trans g⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, h3, h4, rfl, e.trans g⟩))))
    · have e := rich_cap_lo P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (x := y) (Or.inr ⟨h1, h2⟩)
      rcases w1_capS P hy with g | ⟨i, hi, rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨i, h3, h4, rfl, g⟩
      · exact Or.inl (e.trans g)
      · exfalso; have := rs_val hi; omega
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, e.trans g⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e.trans g⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e.trans g⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, h3, h4, rfl, e.trans g⟩))))
    · have hy' : y = rs i := UScalar.eq_of_val_eq (by rw [e, rs_val hi])
      subst hy'
      exact Or.inr (Or.inl ⟨i, hi, rfl, rich_cap_rs P hi⟩)
  · exact Or.inl (capR_tv h128 (i := i.val) hi (tvslot_val hi))

/-- **Every `richOS` slot's cap is `RichK`.** -/
theorem rich_capK (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ richOS kb ib nc) : RichK (capA bst SR y) := by
  rcases rich_capS P hy with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h]
  · exact richK_null
  · exact richK_rcapOf nc i
  · exact RichK.of_root (rootK_of nc 2)
  · exact RichK.of_root (rootK_of nc 3)
  · exact RichK.of_root rootK_buf
  · exact richK_null

end cap

end

end Fl4ProofsA64.P3.Wit
