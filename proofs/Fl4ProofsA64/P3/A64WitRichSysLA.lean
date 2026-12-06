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

section loc
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw
local notation "HR" => richH kb ib nc
local notation "H1" => w1H kb ib nc
local notation "OSR" => richOS kb ib nc

/-- A `w1r` TCB `t`'s slot `x = t + d` (`d ∈ {64, 160}`): `Null`, or the root TCB's buffer slot. -/
theorem rich_tcbslot {t x : U64} (ht : t ∈ (HR).tcbs) (hx : x ∈ OSR) {d : Nat} (hd : d = 64 ∨ d = 160)
    (hxv : x.val = t.val + d) : capA bst SR x = .Null ∨ (x = ts 2#u64 ∧ capA bst SR x = bufC) := by
  have h128 := P.w0.nc128
  rcases (rich_tcbs_iff P).1 ht with rfl | h
  · rw [vTV] at hxv
    rcases hx with hx | ⟨i, hi, rfl⟩
    · rcases osR_loc P hx with h | ⟨h1, h2⟩ | ⟨i, hi, e⟩ <;> omega
    · exact Or.inl (capR_tv h128 (i := i.val) hi (tvslot_val hi))
  · have ht' := w1_tcbV P h
    rcases rich_capS P hx with g | ⟨i, hi, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, g⟩ | ⟨i, -, -, -, g⟩
    · exact Or.inl g
    · exfalso; have := congrArg UScalar.val e; rw [rs_val hi] at this; omega
    · exfalso; have := congrArg UScalar.val e; rw [ts0v] at this; omega
    · exfalso; have := congrArg UScalar.val e; rw [ts1v] at this; omega
    · exact Or.inr ⟨e, g⟩
    · exact Or.inl g

/-- **`CnOmega` at `w1r`.** -/
theorem rich_cnOmega : CnOmega bst HR OSR SR := fun y hy =>
  ⟨fun p r g b h => by
    obtain ⟨rfl, rfl⟩ := (rich_capK P hy).cn p r g b h
    rw [show (13#u64 : U64).val + 5 = 18 from rfl]; exact richH_of_w1 P (w1H_cn vRR),
   fun p t n h => absurd h ((rich_capK P hy).nz p t n)⟩

/-- **`BufHold` at `w1r`.** -/
theorem rich_bufHold : BufHold bst HR OSR SR := by
  rintro x hx ⟨t, ht, rfl⟩
  have hv : (sbWordA t).val = t.val + 64 := by
    rw [sbWordA_eq]; exact wa_lit (n := 64) (by simp) (by
      rcases (rich_tcbs_iff P).1 ht with rfl | h
      · rw [vTV]; omega
      · have h5 := w1_tcbV P h; have := P.ibR; rcases h5 with h6 | h6 <;> omega)
  rcases rich_tcbslot P ht hx (d := 64) (Or.inl rfl) hv with h | ⟨-, h⟩
  · rw [h]; exact Or.inl rfl
  · rw [h]; exact Or.inr ⟨_, _, _, _, _, _, _, rfl⟩

/-- **`EptSlot` at `w1r`.** -/
theorem rich_ept : EptSlot bst HR OSR SR := by
  rintro x hx ⟨t, ht, rfl⟩
  have hv : (slotIdx t 5#u64).val = t.val + 160 := by
    rw [slotIdx_valG (by
      rw [show (5#u64 : U64).val = 5 by simp]
      rcases (rich_tcbs_iff P).1 ht with rfl | h
      · rw [vTV]; omega
      · have h5 := w1_tcbV P h; have := P.ibR; rcases h5 with h6 | h6 <;> omega),
      show (5#u64 : U64).val = 5 by simp]
  rcases rich_tcbslot P ht hx (d := 160) (Or.inr rfl) hv with h | ⟨e, -⟩
  · rw [h]; exact EptCap.null
  · exfalso; have := congrArg UScalar.val e; rw [hv, ts2v] at this
    rcases (rich_tcbs_iff P).1 ht with rfl | h
    · rw [vTV] at this; omega
    · have := w1_tcbV P h; omega

/-- **`CapInv ScCapP` at `w1r`.** -/
theorem rich_scCap : CapInv bst (ScCapP (HR).scs) OSR SR := fun y hy p b e => by
  obtain rfl := (rich_capK P hy).sc p b e
  rw [rich_scs P]
  exact ⟨w1_rsc, fun h => by have := congrArg UScalar.val h; rw [vSC] at this; simp at this⟩

/-- **`CtOff` at `w1r`.** -/
theorem rich_ctOff : CtOff bst (bL.ksb SR) OSR SR := fun y hy => by
  refine ⟨fun p r g b e i hi hisl => ?_, fun p t n e => absurd e ((rich_capK P hy).nz p t n)⟩
  obtain ⟨rfl, rfl⟩ := (rich_capK P hy).cn p r g b e
  have e13 : (2 : Nat) ^ ((13#u64 : U64).val % 64) = 8192 := by simp
  rw [e13] at hi
  obtain ⟨j, hj, ej⟩ := hisl
  change slotIdx (bwv RRb) i = irqSlotA kb j at ej
  have := P.kbR
  have v1 := slotIdx_valG (t := bwv RRb) (i := i) (by rw [vRR]; omega)
  have v2 := irqSlot_val P.w0.kbw hj
  have := congrArg UScalar.val ej
  rw [v1, v2, vRR] at this
  omega

/-- **`IpcAl` at `w1r`.** -/
theorem rich_ipcAl : IpcAl bst HR SR := by
  intro t ht
  rcases (rich_tcbs_iff P).1 ht with rfl | h
  · rw [ibWordA_eq, rd_tv P (K := 3512#u64) (k := 3512) (by simp) (by omega)]
    simp [tvW]
  · rw [ibWordA_eq, rd_old P h (K := 3512#u64) (k := 3512) (by simp) (by omega) (by omega), ← ibWordA_eq]
    exact w1_ipcAl P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) t h

/-- **`CapInv IdP` at `w1r`.** -/
theorem rich_idP : CapInv bst (IdP (bL.idleW SR) (bL.mem SR (scA (bL.idleW SR)))) OSR SR := by
  intro y hy
  have K : RichK (capA bst SR y) := rich_capK P hy
  have hI := w1_idleV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have hS := w1_idleScV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have hid : bL.idleW S1 ∈ (H1).tcbs := w1_idleT P (bootH_tcbs (idle1_mem P))
  rw [idle_r P, r_sc_old P hid]
  have := P.ibR; have := P.w0.nc0
  refine ⟨fun e => ?_, fun z e => ?_, fun f l o e => K.io f l o e⟩
  · rcases K.th _ e with h | h <;> (have := congrArg UScalar.val h; rw [hI] at this; first | rw [vRT] at this | rw [vTV] at this) <;> omega
  · have := congrArg UScalar.val (K.sc _ _ e); rw [hS, vSC] at this; omega

end loc

end

end Fl4ProofsA64.P3.Wit
