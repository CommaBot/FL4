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
  rw [richCapR_keep (x := x) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw]
  exact capV_keep (by omega) (by omega) (by omega) hw

/-- **Root CNode slot `i`'s cap at `w1r`.** -/
theorem rich_cap_rs_sl (P : BootLay1 kb ib nc) {i : Nat} (hi : i < 8192) :
    capA bst SR (rs i) = rcapOf nc i := by
  have h128 : nc ≤ 128 := P.w0.nc128
  have hv : (rs i).val = RRb + 32 * i := rs_val hi
  have hw : (rs i).val + 32 ≤ 2 ^ 64 := by omega
  unfold rcapOf
  by_cases a1 : 53 + nc ≤ i ∧ i < 58 + nc
  · rw [if_pos a1,
      richCapR_keep (x := rs i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw]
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
  rw [richCapR_keep (x := rs i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw,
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
      exact Or.inr (Or.inl ⟨i, hi, rfl, rich_cap_rs_sl P hi⟩)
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
  rw [rich_scsS P]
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

/-! ## The ghost `richG` and the range classes -/

section ghost

/-- The root slots holding `RngKeyA` caps at `w1r`: `w1`'s, the four new tables, the two VCPUs, `Thread tv`. -/
def IsRkR (nc i : Nat) : Prop :=
  IsRk nc i ∨ (53 + nc ≤ i ∧ i < 57 + nc) ∨ i = 58 + nc ∨ i = 59 + nc ∨ i = 62 + nc

/-- The bases of the four new object caps. -/
def newBase (k : Nat) : Nat := if k = 0 then S2n else if k = 1 then HWn else if k = 2 then T2n else UPn

/-- The bases of the `IsRkR` caps. -/
def rkPR (nc i : Nat) : Nat :=
  if 53 + nc ≤ i ∧ i < 57 + nc then newBase (i - (53 + nc)) else if i = 58 + nc then VBn
  else if i = 59 + nc then VRn else if i = 62 + nc then TVn else rkP nc i

theorem newBase_inj {k l : Nat} (hk : k < 4) (hl : l < 4) (e : newBase k = newBase l) : k = l := by
  interval_cases k <;> interval_cases l <;> first | rfl | (exfalso; revert e; unfold newBase; norm_num)

theorem rkPR_old {nc i : Nat} (h : IsRk nc i) : rkPR nc i = rkP nc i := by
  unfold IsRk at h; unfold rkPR
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem rkPR_lt (nc i : Nat) : rkPR nc i < 2 ^ 64 := by
  unfold rkPR; split_ifs
  · unfold newBase; split_ifs <;> decide
  all_goals first | exact rkP_lt nc i | decide

theorem rkP_mem (nc i : Nat) : rkP nc i = RTb ∨ rkP nc i = RRb ∨ rkP nc i = VSb ∨ rkP nc i = PLb ∨
    rkP nc i = SCb ∨ rkP nc i = L1b ∨ rkP nc i = L2b ∨ rkP nc i = L3b := by
  unfold rkP; split_ifs <;> simp

theorem newBase_mem (k : Nat) : newBase k = S2n ∨ newBase k = HWn ∨ newBase k = T2n ∨ newBase k = UPn := by
  unfold newBase; split_ifs <;> simp

theorem rkPR_key {nc i : Nat} (hi : IsRkR nc i) :
    (IsRk nc i ∧ rkPR nc i = rkP nc i) ∨ (53 + nc ≤ i ∧ i < 57 + nc ∧ rkPR nc i = newBase (i - (53 + nc))) ∨
    (i = 58 + nc ∧ rkPR nc i = VBn) ∨ (i = 59 + nc ∧ rkPR nc i = VRn) ∨ (i = 62 + nc ∧ rkPR nc i = TVn) := by
  by_cases a1 : 53 + nc ≤ i ∧ i < 57 + nc
  · exact Or.inr (Or.inl ⟨a1.1, a1.2, by unfold rkPR; rw [if_pos a1]⟩)
  by_cases a2 : i = 58 + nc
  · exact Or.inr (Or.inr (Or.inl ⟨a2, by unfold rkPR; rw [if_neg a1, if_pos a2]⟩))
  by_cases a3 : i = 59 + nc
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a3, by unfold rkPR; rw [if_neg a1, if_neg a2, if_pos a3]⟩)))
  by_cases a4 : i = 62 + nc
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a4, by unfold rkPR; rw [if_neg a1, if_neg a2, if_neg a3, if_pos a4]⟩)))
  have ho : IsRk nc i := by unfold IsRkR IsRk at hi; unfold IsRk; omega
  exact Or.inl ⟨ho, rkPR_old ho⟩

theorem rkPR_inj {nc i j : Nat} (hi : IsRkR nc i) (hj : IsRkR nc j) (e : rkPR nc i = rkPR nc j) : i = j := by
  have hd : [S2n, HWn, T2n, UPn, VBn, VRn, TVn, RTb, RRb, VSb, PLb, SCb, L1b, L2b, L3b].Nodup := by decide
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hd
  have hpi := rkP_mem nc i
  have hpj := rkP_mem nc j
  have hni := newBase_mem (i - (53 + nc))
  have hnj := newBase_mem (j - (53 + nc))
  rcases rkPR_key hi with ⟨oi, ei⟩ | ⟨l1, l2, ei⟩ | ⟨l1, ei⟩ | ⟨l1, ei⟩ | ⟨l1, ei⟩ <;>
  rcases rkPR_key hj with ⟨oj, ej⟩ | ⟨m1, m2, ej⟩ | ⟨m1, ej⟩ | ⟨m1, ej⟩ | ⟨m1, ej⟩ <;>
  rw [ei, ej] at e <;>
  first
  | exact rkP_inj oi oj (congrArg bwv e)
  | (have := newBase_inj (k := i - (53 + nc)) (l := j - (53 + nc)) (by omega) (by omega) e; omega)
  | omega

theorem rcapOf_lt {nc i : Nat} (h : i < 53 + nc) : rcapOf nc i = capOf nc i := by
  unfold rcapOf; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem rcapOf_big_sl {nc i : Nat} (h : 64 + nc ≤ i) : rcapOf nc i = .Null := by
  unfold rcapOf; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have := capOf_null nc i
  exact this.2 (capOf_big (by omega))

theorem ptr_newC {k : Nat} (hk : k < 4) : ptrA (newC k) = bwv (newBase k) := by
  interval_cases k
  · exact ptrA_of rfl
  · exact ptrA_of rfl
  · exact ptrA_of rfl
  · exact ptrA_of rfl

theorem rcapOf_rk {nc i : Nat} (h : RngKeyA (rcapOf nc i)) : IsRkR nc i := by
  unfold rcapOf at h
  split_ifs at h with a1 a2 a3 a4
  · by_cases e : i = 57 + nc
    · exfalso
      have e4 : i - (53 + nc) = 4 := by omega
      rw [e4] at h
      exact absurd h.2.2 (by unfold newC; simp [isFrA])
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · unfold IsRkR; omega
  · unfold IsRkR; omega
  · exfalso; exact absurd h.2.1 (by unfold devC; simp [isUtA])
  · exact Or.inl (capOf_rk h)

theorem rcapOf_ptr {nc i : Nat} (h : IsRkR nc i) : ptrA (rcapOf nc i) = bwv (rkPR nc i) := by
  by_cases a1 : 53 + nc ≤ i ∧ i < 57 + nc
  · unfold rcapOf rkPR
    rw [if_pos (by omega), if_pos a1]
    exact ptr_newC (by omega)
  by_cases a2 : i = 58 + nc
  · subst a2
    unfold rcapOf rkPR
    rw [if_neg (by omega), if_pos (by omega), if_neg a1, if_pos rfl, show 58 + nc - (58 + nc) = 0 by omega]
    exact ptrA_of rfl
  by_cases a3 : i = 59 + nc
  · subst a3
    unfold rcapOf rkPR
    rw [if_neg (by omega), if_pos (by omega), if_neg a1, if_neg (by omega), if_pos rfl,
      show 59 + nc - (58 + nc) = 1 by omega]
    exact ptrA_of rfl
  by_cases a4 : i = 62 + nc
  · subst a4
    unfold rcapOf rkPR
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg a1, if_neg (by omega), if_neg (by omega), if_pos rfl]
    exact ptrA_of rfl
  have ho : IsRk nc i := by unfold IsRkR IsRk at h; unfold IsRk; omega
  rw [rkPR_old ho, rcapOf_lt (by unfold IsRk at ho; omega)]
  exact capOf_rkP ho

/-- The ghost's slots, in order. -/
theorem richG_flat_sl {nc : Nat} :
    (richG nc).flatten = [rs 2, ts 0#u64, rs 3, ts 1#u64, rs 10, ts 2#u64] ++ (richSingle nc).map rs := by
  simp only [richG, List.flatten_append, flat_single]; rfl

theorem richG_mem_sl {nc : Nat} {x : U64} : x ∈ (richG nc).flatten ↔
    x ∈ [rs 2, ts 0#u64, rs 3, ts 1#u64, rs 10, ts 2#u64] ∨ ∃ i ∈ richSingle nc, rs i = x := by
  rw [richG_flat_sl, List.mem_append, List.mem_map]

theorem richG_len_sl {nc : Nat} : ∀ ch ∈ richG nc, ch.length ≤ 2 := by
  intro ch h
  simp only [richG, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at h
  rcases h with (rfl | rfl | rfl) | ⟨i, -, rfl⟩ <;> simp

theorem six_disR {nc : Nat} (h128 : nc ≤ 128) :
    ∀ a ∈ [rs 2, ts 0#u64, rs 3, ts 1#u64, rs 10, ts 2#u64], ∀ b ∈ (richSingle nc).map rs, a ≠ b := by
  intro a ha b hb e
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
  obtain ⟨h1, -, h3, h4, h5⟩ := richSingle_mem.1 hi
  have hi' : i < 8192 := by omega
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h3 (rs_inj (by omega) hi' e).symm
  · exact rs_ne_ts hi' (by simp) e.symm
  · exact h4 (rs_inj (by omega) hi' e).symm
  · exact rs_ne_ts hi' (by simp) e.symm
  · exact h5 (rs_inj (by omega) hi' e).symm
  · exact rs_ne_ts hi' (by simp) e.symm

theorem richG_nodup {nc : Nat} (h128 : nc ≤ 128) : (richG nc).flatten.Nodup := by
  rw [richG_flat_sl, List.nodup_append]
  refine ⟨by decide, List.Nodup.map_on (fun a ha b hb e => rs_inj (by have := (richSingle_mem.1 ha).1; omega)
    (by have := (richSingle_mem.1 hb).1; omega) e) (List.nodup_range.filter _), ?_⟩
  first
    | exact six_disR h128
    | exact fun a ha hb => six_disR h128 a ha a hb rfl
    | exact fun a ha b hb => six_disR h128 a ha b hb

theorem rkC_memR {nc i : Nat} (hi : IsRkR nc i) (hn : rcapOf nc i ≠ .Null) : rkC i ∈ richG nc := by
  have h1 : i < 64 + nc := by unfold IsRkR IsRk at hi; omega
  have e10 : i ≠ 10 := by unfold IsRkR IsRk at hi; omega
  unfold rkC richG
  by_cases e2 : i = 2
  · rw [if_pos e2]; simp
  by_cases e3 : i = 3
  · rw [if_neg e2, if_pos e3]; simp
  rw [if_neg e2, if_neg e3]
  exact List.mem_append_right _ (List.mem_map.2 ⟨i, richSingle_mem.2 ⟨h1, hn, e2, e3, e10⟩, rfl⟩)

section slotsR
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "OSR" => richOS kb ib nc

/-- **An `RngKeyA` cap of `w1r` sits in its `IsRkR` slot's chain and is that slot's cap.** -/
theorem rich_rkSlot {y : U64} (hy : y ∈ OSR) (hk : RngKeyA (capA bst SR y)) :
    ∃ i, IsRkR nc i ∧ capA bst SR y = rcapOf nc i ∧ y ∈ rkC i ∧ rkC i ∈ richG nc := by
  have hn : ∀ i, RngKeyA (rcapOf nc i) → rcapOf nc i ≠ .Null := fun i h e => RngKeyA.not_null (e ▸ h)
  rcases rich_capS P hy with h | ⟨i, -, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨i, -, -, rfl, h⟩
  · rw [h] at hk; exact absurd hk RngKeyA.not_null
  · rw [h] at hk
    refine ⟨i, rcapOf_rk hk, h, ?_, rkC_memR (rcapOf_rk hk) (hn i hk)⟩
    unfold rkC; split_ifs <;> simp_all
  · rw [h, ← rcapOf_lt (nc := nc) (i := 2) (by omega)] at hk ⊢
    exact ⟨2, Or.inl (Or.inr (Or.inl rfl)), by rfl, by simp [rkC],
      rkC_memR (Or.inl (Or.inr (Or.inl rfl))) (hn 2 hk)⟩
  · rw [h, ← rcapOf_lt (nc := nc) (i := 3) (by omega)] at hk ⊢
    exact ⟨3, Or.inl (Or.inr (Or.inr (Or.inl rfl))), by rfl, by simp [rkC],
      rkC_memR (Or.inl (Or.inr (Or.inr (Or.inl rfl)))) (hn 3 hk)⟩
  · rw [h] at hk; exact absurd hk.2.2 (by decide)
  · rw [h] at hk; exact absurd hk RngKeyA.not_null

theorem rich_rkSame {x y : U64} (hx : x ∈ OSR) (hy : y ∈ OSR) (kx : RngKeyA (capA bst SR x))
    (ky : RngKeyA (capA bst SR y)) (e : ptrA (capA bst SR x) = ptrA (capA bst SR y)) :
    ∃ i, capA bst SR x = rcapOf nc i ∧ capA bst SR y = rcapOf nc i ∧ x ∈ rkC i ∧ y ∈ rkC i ∧ rkC i ∈ richG nc := by
  obtain ⟨i, hi, cx, mx, gi⟩ := rich_rkSlot P hx kx
  obtain ⟨j, hj, cy, my, -⟩ := rich_rkSlot P hy ky
  rw [cx, cy, rcapOf_ptr hi, rcapOf_ptr hj] at e
  obtain rfl := rkPR_inj hi hj (by have := congrArg UScalar.val e; rwa [BootWit.wv (rkPR_lt nc i), BootWit.wv (rkPR_lt nc j)] at this)
  exact ⟨i, cx, cy, mx, my, gi⟩

theorem rich_rngOne : RngOneA64 bst (richG nc) SR := by
  have hos : ∀ y ∈ (richG nc).flatten, y ∈ OSR := fun y hy => by
    rcases richG_mem_sl.1 hy with h | ⟨i, hi, rfl⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact Or.inl (slot_os (by have := P.w0.nc128; omega))
        | exact Or.inl (Or.inl (Or.inr ⟨_, by simp, rfl⟩))
    · exact Or.inl (slot_os (by have := (richSingle_mem.1 hi).1; have := P.w0.nc128; omega))
  refine ⟨fun y hy y' hy' k k' e => ?_, fun ch hch i j k y z y' hi hj hk hij hjk _ _ _ => ?_⟩
  · obtain ⟨i, -, -, mx, my, gi⟩ := rich_rkSame P (hos y hy) (hos y' hy') k k' (congrArg Prod.fst e)
    exact ⟨rkC i, gi, mx, my⟩
  · have := richG_len_sl ch hch
    have : k < ch.length := (List.getElem?_eq_some_iff.1 hk).1
    omega

theorem rich_kindA : KindA bst OSR SR :=
  ⟨fun x hx y hy kx ky e => by
    obtain ⟨i, cx, cy, -⟩ := rich_rkSame P hx hy kx ky e
    rw [cx, cy]⟩

theorem rich_clsA : ClsA bst OSR SR :=
  ⟨fun x hx y hy kx ky e => by
    obtain ⟨i, cx, cy, -⟩ := rich_rkSame P hx hy kx ky e
    rw [cx, cy]⟩

end slotsR

end ghost

section lkR
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

set_option hygiene false in
local notation "SR" => richS kb ib nc r now mt sl uw
set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "OSR" => richOS kb ib nc

theorem newSlotW_16 (k : Nat) : newSlotW (32 * k + 16) = 0#u64 := by
  unfold newSlotW; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem vcSlotW_16 (k : Nat) : vcSlotW (32 * k + 16) = 0#u64 := by
  unfold vcSlotW; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem vcSlotW_24 (k : Nat) : vcSlotW (32 * k + 24) = bwv (3 * P48n) := by
  unfold vcSlotW; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem newSlotW_24 (k : Nat) : newSlotW (32 * k + 24) = bwv (3 * P48n) := by
  unfold newSlotW; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem tsSlotW_16 : tsSlotW 16 = 0#u64 := by
  unfold tsSlotW; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem tsSlotW_24 : tsSlotW 24 = bwv (3 * P48n) := by
  unfold tsSlotW; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem devSlotW_16 : devSlotW 16 = 0#u64 := by
  unfold devSlotW; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem devSlotW_24 : devSlotW 24 = bwv (3 * P48n) := by
  unfold devSlotW; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- A word off every new range (and off `w1v`'s new slots / pool words / block) is `w1`'s. -/
theorem richMemR_keep {b : U64} (h1 : b.val < vcLo nc ∨ vcLo nc + 64 ≤ b.val)
    (h2 : b.val < tsLo nc ∨ dvLo nc + 32 ≤ b.val) (h3 : b.val < TVn ∨ TVn + 4096 ≤ b.val)
    (h4 : b.val < VRn ∨ VRn + 4096 ≤ b.val) (h5 : b.val < VBn ∨ VBn + 4096 ≤ b.val)
    (h6 : b.val ≠ RTb + 3664) (h0 : b.val < newLo nc ∨ newLo nc + 160 ≤ b.val)
    (p1 : b.val ≠ PLn + 16) (p2 : b.val ≠ PLn + 24) (p3 : b.val < S2n ∨ NEn ≤ b.val) :
    bL.mem SR b = bL.mem S1 b := by
  refine richMem_S1 (fun _ => ?_)
  rw [richFM_keep h1 h2 h3 h4 h5 h6]
  show w1vFM nc _ b = _
  rw [w1vFM_out h0, w1vM_keep p1 p2 p3]

theorem rs_old_mem {i : Nat} (hi : i < 8192) (hn : i < 53 + nc ∨ (60 + nc ≤ i ∧ i < 62 + nc) ∨ 64 + nc ≤ i)
    (hnc : nc ≤ 128) {K : U64} (hK : K.val = 16 ∨ K.val = 24) :
    bL.mem SR (wa (rs i) K) = bL.mem S1 (wa (rs i) K) := by
  have hv : (wa (rs i) K).val = RRb + 32 * i + K.val := by
    rw [wadd_val (by rw [rs_val hi]; omega), rs_val hi]
  exact richMemR_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem rs_new {i : Nat} (h1 : 53 + nc ≤ i) (h2 : i < 58 + nc) (hnc : nc ≤ 128) :
    bL.mem SR (wa (rs i) 16#u64) = 0#u64 ∧ NxA bst SR (rs i) = 0#u64 := by
  have hi8 : i < 8192 := by omega
  have v16 : (wa (rs i) 16#u64).val = RRb + 32 * i + 16 := by
    rw [wadd_val (by rw [rs_val hi8]; simp; omega), rs_val hi8]; simp
  have v24 : (wa (rs i) 24#u64).val = RRb + 32 * i + 24 := by
    rw [wadd_val (by rw [rs_val hi8]; simp; omega), rs_val hi8]; simp
  have e16 : bL.mem (w1vS kb ib nc r now mt sl uw) (wa (rs i) 16#u64) = newSlotW (32 * (i - (53 + nc)) + 16) :=
    memV_new (k := i - (53 + nc)) (o := 16) (by omega) (by omega) (by omega)
  have e24 : bL.mem (w1vS kb ib nc r now mt sl uw) (wa (rs i) 24#u64) = newSlotW (32 * (i - (53 + nc)) + 24) :=
    memV_new (k := i - (53 + nc)) (o := 24) (by omega) (by omega) (by omega)
  have hal16 : Aligned (wa (rs i) 16#u64) := by show (wa (rs i) 16#u64).val % 8 = 0; rw [v16]; omega
  have hal24 : Aligned (wa (rs i) 24#u64) := by show (wa (rs i) 24#u64).val % 8 = 0; rw [v24]; omega
  refine ⟨?_, ?_⟩
  · rw [richMem hal16, richFM_keep (b := wa (rs i) 16#u64) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← w1vMem hal16]
    exact e16.trans (newSlotW_16 _)
  · unfold NxA
    rw [richMem hal24, richFM_keep (b := wa (rs i) 24#u64) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← w1vMem hal24]
    show sxF (bL.mem (w1vS kb ib nc r now mt sl uw) (wa (rs i) 24#u64)) = _
    rw [e24, newSlotW_24]; exact sx_flag

theorem rs_sp {i : Nat} (hi : (58 + nc ≤ i ∧ i < 60 + nc) ∨ i = 62 + nc ∨ i = 63 + nc) (hnc : nc ≤ 128) :
    bL.mem SR (wa (rs i) 16#u64) = 0#u64 ∧ NxA bst SR (rs i) = 0#u64 := by
  have hi8 : i < 8192 := by omega
  have v16 : (wa (rs i) 16#u64).val = RRb + 32 * i + 16 := by
    rw [wadd_val (by rw [rs_val hi8]; simp; omega), rs_val hi8]; simp
  have v24 : (wa (rs i) 24#u64).val = RRb + 32 * i + 24 := by
    rw [wadd_val (by rw [rs_val hi8]; simp; omega), rs_val hi8]; simp
  have hal16 : Aligned (wa (rs i) 16#u64) := by show (wa (rs i) 16#u64).val % 8 = 0; rw [v16]; omega
  have hal24 : Aligned (wa (rs i) 24#u64) := by show (wa (rs i) 24#u64).val % 8 = 0; rw [v24]; omega
  unfold NxA
  rcases hi with h | h | h
  · rw [richMem hal16, richMem hal24, richFM_vc (b := wa (rs i) 16#u64) (d := 32 * (i - (58 + nc)) + 16) (by omega) (by omega),
      richFM_vc (b := wa (rs i) 24#u64) (d := 32 * (i - (58 + nc)) + 24) (by omega) (by omega),
      vcSlotW_16, vcSlotW_24]
    exact ⟨rfl, sx_flag⟩
  · rw [richMem hal16, richMem hal24, richFM_ts (b := wa (rs i) 16#u64) (d := 16) (by omega) (by omega),
      richFM_ts (b := wa (rs i) 24#u64) (d := 24) (by omega) (by omega), tsSlotW_16, tsSlotW_24]
    exact ⟨rfl, sx_flag⟩
  · rw [richMem hal16, richMem hal24, richFM_dv (b := wa (rs i) 16#u64) (d := 16) (by omega) (by omega),
      richFM_dv (b := wa (rs i) 24#u64) (d := 24) (by omega) (by omega), devSlotW_16, devSlotW_24]
    exact ⟨rfl, sx_flag⟩

theorem rs_prevR (P : BootLay1 kb ib nc) {i : Nat} (hi : i < 8192) : bL.mem SR (wa (rs i) 16#u64) = 0#u64 := by
  have hnc := P.w0.nc128
  by_cases c1 : i < 53 + nc ∨ (60 + nc ≤ i ∧ i < 62 + nc) ∨ 64 + nc ≤ i
  · rw [rs_old_mem hi c1 hnc (K := 16#u64) (Or.inl (by simp))]; exact rs_prev P hi
  by_cases c2 : 53 + nc ≤ i ∧ i < 58 + nc
  · exact (rs_new c2.1 c2.2 hnc).1
  · exact (rs_sp (by omega) hnc).1

theorem rs_nxR (P : BootLay1 kb ib nc) {i : Nat} (hi : i < 8192) (h2 : i ≠ 2) (h3 : i ≠ 3) (h10 : i ≠ 10) :
    NxA bst SR (rs i) = 0#u64 := by
  have hnc := P.w0.nc128
  by_cases c1 : i < 53 + nc ∨ (60 + nc ≤ i ∧ i < 62 + nc) ∨ 64 + nc ≤ i
  · have e : NxA bst S1 (rs i) = 0#u64 := by
      by_cases h0 : cw0 nc i = 0
      · exact (nx_null P hi h0).2
      · exact nx_single P (w1Single_mem.2 ⟨by by_contra hc; exact h0 (capOf_big (by omega)), h0, h2, h3, h10⟩)
    unfold NxA at e ⊢
    rw [rs_old_mem hi c1 hnc (K := 24#u64) (Or.inr (by simp))]; exact e
  by_cases c2 : 53 + nc ≤ i ∧ i < 58 + nc
  · exact (rs_new c2.1 c2.2 hnc).2
  · exact (rs_sp (by omega) hnc).2

theorem nx_2R (P : BootLay1 kb ib nc) : NxA bst SR (rs 2) = ts 0#u64 := by
  have hnc := P.w0.nc128
  have e := nx_2 P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  unfold NxA at e ⊢
  rw [rs_old_mem (i := 2) (by omega) (Or.inl (by omega)) hnc (K := 24#u64) (Or.inr (by simp))]; exact e
theorem nx_3R (P : BootLay1 kb ib nc) : NxA bst SR (rs 3) = ts 1#u64 := by
  have hnc := P.w0.nc128
  have e := nx_3 P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  unfold NxA at e ⊢
  rw [rs_old_mem (i := 3) (by omega) (Or.inl (by omega)) hnc (K := 24#u64) (Or.inr (by simp))]; exact e
theorem nx_10R (P : BootLay1 kb ib nc) : NxA bst SR (rs 10) = ts 2#u64 := by
  have hnc := P.w0.nc128
  have e := nx_10 P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  unfold NxA at e ⊢
  rw [rs_old_mem (i := 10) (by omega) (Or.inl (by omega)) hnc (K := 24#u64) (Or.inr (by simp))]; exact e

theorem ts_old_mem {i : U64} (hi : i.val < 7) (hnc : nc ≤ 128) {K : U64} (hK : K.val = 16 ∨ K.val = 24) :
    bL.mem SR (wa (ts i) K) = bL.mem S1 (wa (ts i) K) := by
  have hv : (wa (ts i) K).val = RTb + (i.val * 32 + K.val) := by
    rw [wadd_val (by rw [ts_val hi]; omega), ts_val hi]; omega
  exact richMemR_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem ts_prev0R (P : BootLay1 kb ib nc) : bL.mem SR (wa (ts 0#u64) 16#u64) = rs 2 := by
  rw [ts_old_mem (i := 0#u64) (by simp) P.w0.nc128 (K := 16#u64) (Or.inl (by simp))]; exact ts_prev0 P
theorem ts_prev1R (P : BootLay1 kb ib nc) : bL.mem SR (wa (ts 1#u64) 16#u64) = rs 3 := by
  rw [ts_old_mem (i := 1#u64) (by simp) P.w0.nc128 (K := 16#u64) (Or.inl (by simp))]; exact ts_prev1 P
theorem ts_prev2R (P : BootLay1 kb ib nc) : bL.mem SR (wa (ts 2#u64) 16#u64) = rs 10 := by
  rw [ts_old_mem (i := 2#u64) (by simp) P.w0.nc128 (K := 16#u64) (Or.inl (by simp))]; exact ts_prev2 P

theorem ts_nxR (P : BootLay1 kb ib nc) {i : U64} (hi : i.val < 7) : NxA bst SR (ts i) = 0#u64 := by
  have e := ts_nx P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hi
  unfold NxA at e ⊢
  rw [ts_old_mem hi P.w0.nc128 (K := 24#u64) (Or.inr (by simp))]; exact e

theorem ts_prevNR (P : BootLay1 kb ib nc) {i : U64} (h1 : 3 ≤ i.val) (hi : i.val < 7) :
    bL.mem SR (wa (ts i) 16#u64) = 0#u64 := by
  rw [ts_old_mem hi P.w0.nc128 (K := 16#u64) (Or.inl (by simp))]; exact ts_prevN P h1 hi

theorem rich_cap_ts_sl (P : BootLay1 kb ib nc) {i : U64} (hi : i.val < 7) :
    capA bst SR (ts i) = capA bst S1 (ts i) := by
  have hm : ts i ∈ w1OS kb ib nc := Or.inl (Or.inr ⟨i, hi, rfl⟩)
  rcases osR_loc P hm with h | h | ⟨j, hj, e⟩
  · exact rich_cap_lo P (Or.inl h)
  · exact rich_cap_lo P (Or.inr h)
  · exfalso; have := ts_val hi; omega

/-- **`MdbLk` at `w1r`** over the ghost `richG`. -/
theorem rich_mdbLk (P : BootLay1 kb ib nc) : MdbLk bst OSR (richG nc) SR := by
  have h128 := P.w0.nc128
  have hG : ∀ ch ∈ richG nc, ch = [rs 2, ts 0#u64] ∨ ch = [rs 3, ts 1#u64] ∨ ch = [rs 10, ts 2#u64] ∨
      ∃ j ∈ richSingle nc, ch = [rs j] := by
    intro ch h
    simp only [richG, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at h
    rcases h with (h | h | h) | ⟨j, hj, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, h.symm⟩))
  refine ⟨richG_nodup h128, fun ch hch => ?_, fun ch hch i a b ha hb => ?_, fun ch hch a ha => ?_,
    fun ch hch a ha => ?_, fun x => ⟨fun hx => ?_, fun ⟨hx, hn⟩ => ?_⟩⟩
  · rcases hG ch hch with rfl | rfl | rfl | ⟨j, -, rfl⟩ <;> simp
  · rcases hG ch hch with rfl | rfl | rfl | ⟨j, -, rfl⟩ <;> rcases i with _ | i <;> simp at ha hb
    · subst ha hb; exact ⟨nx_2R P, ts_prev0R P⟩
    · subst ha hb; exact ⟨nx_3R P, ts_prev1R P⟩
    · subst ha hb; exact ⟨nx_10R P, ts_prev2R P⟩
  · rcases hG ch hch with rfl | rfl | rfl | ⟨j, hj, rfl⟩ <;> simp at ha <;> subst ha
    · exact rs_prevR P (by omega)
    · exact rs_prevR P (by omega)
    · exact rs_prevR P (by omega)
    · exact rs_prevR P (by have := (richSingle_mem.1 hj).1; omega)
  · rcases hG ch hch with rfl | rfl | rfl | ⟨j, hj, rfl⟩ <;> simp at ha <;> subst ha
    · exact ts_nxR P (by simp)
    · exact ts_nxR P (by simp)
    · exact ts_nxR P (by simp)
    · obtain ⟨h1, -, h3, h4, h5⟩ := richSingle_mem.1 hj
      exact rs_nxR P (by omega) h3 h4 h5
  · rcases richG_mem_sl.1 hx with h | ⟨i, hi, rfl⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨Or.inl (slot_os (by omega)), by
          rw [rich_cap_rs_sl P (i := 2) (by omega), rcapOf_lt (nc := nc) (i := 2) (by omega)]
          exact fun e => cw0_2 nc ((capOf_null nc 2).1 e)⟩
      · exact ⟨Or.inl (Or.inl (Or.inr ⟨0#u64, by simp, rfl⟩)), by
          rw [rich_cap_ts_sl P (i := 0#u64) (by simp), cap_rt P (i := 0#u64) (by simp)]; simp⟩
      · exact ⟨Or.inl (slot_os (by omega)), by
          rw [rich_cap_rs_sl P (i := 3) (by omega), rcapOf_lt (nc := nc) (i := 3) (by omega)]
          exact fun e => cw0_3 nc ((capOf_null nc 3).1 e)⟩
      · exact ⟨Or.inl (Or.inl (Or.inr ⟨1#u64, by simp, rfl⟩)), by
          rw [rich_cap_ts_sl P (i := 1#u64) (by simp), cap_rt P (i := 1#u64) (by simp)]; simp⟩
      · exact ⟨Or.inl (slot_os (by omega)), by
          rw [rich_cap_rs_sl P (i := 10) (by omega), rcapOf_lt (nc := nc) (i := 10) (by omega)]
          exact fun e => cw0_10 nc ((capOf_null nc 10).1 e)⟩
      · exact ⟨Or.inl (Or.inl (Or.inr ⟨2#u64, by simp, rfl⟩)), by
          rw [rich_cap_ts_sl P (i := 2#u64) (by simp), cap_rt P (i := 2#u64) (by simp)]; simp⟩
    · obtain ⟨h1, h2, -⟩ := richSingle_mem.1 hi
      exact ⟨Or.inl (slot_os (by omega)), by rw [rich_cap_rs_sl P (by omega)]; exact h2⟩
  · rcases rich_capS P hx with h | ⟨i, -, rfl, h⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨i, -, -, rfl, h⟩
    · exact absurd h hn
    · rw [h] at hn
      apply richG_mem_sl.2
      by_cases e2 : i = 2
      · subst e2; exact Or.inl (by simp)
      by_cases e3 : i = 3
      · subst e3; exact Or.inl (by simp)
      by_cases e10 : i = 10
      · subst e10; exact Or.inl (by simp)
      exact Or.inr ⟨i, richSingle_mem.2 ⟨by by_contra hc; exact hn (rcapOf_big_sl (by omega)), hn, e2, e3, e10⟩, rfl⟩
    · exact richG_mem_sl.2 (Or.inl (by simp))
    · exact richG_mem_sl.2 (Or.inl (by simp))
    · exact richG_mem_sl.2 (Or.inl (by simp))
    · exact absurd h hn

theorem low_mem (hnc : nc ≤ 128) {x : U64} (hl : x.val + 32 ≤ RRn ∨ (18446604435733233664 ≤ x.val ∧ x.val + 32 ≤ 18446604435733233664 + 224))
    {K : U64} (hK : K.val = 16 ∨ K.val = 24) : bL.mem SR (wa x K) = bL.mem S1 (wa x K) := by
  have hv : (wa x K).val = x.val + K.val := wadd_val (by omega)
  exact richMemR_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- **`NullLk` at `w1r`.** -/
theorem rich_nullLk (P : BootLay1 kb ib nc) : NullLk bst OSR SR := by
  have hnc := P.w0.nc128
  intro x hx hn
  rcases hx with hx | ⟨i, hi, rfl⟩
  · rcases osR_loc P hx with h | h | ⟨j, hj, e⟩
    · have c := rich_cap_lo P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (x := x) (Or.inl h)
      obtain ⟨a, b⟩ := w1_nullLk P x hx (by rw [← c]; exact hn)
      refine ⟨by rw [low_mem hnc (Or.inl h) (K := 16#u64) (Or.inl (by simp))]; exact a, ?_⟩
      unfold NxA at b ⊢
      rw [low_mem hnc (Or.inl h) (K := 24#u64) (Or.inr (by simp))]; exact b
    · have c := rich_cap_lo P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (x := x) (Or.inr h)
      obtain ⟨a, b⟩ := w1_nullLk P x hx (by rw [← c]; exact hn)
      refine ⟨by rw [low_mem hnc (Or.inr h) (K := 16#u64) (Or.inl (by simp))]; exact a, ?_⟩
      unfold NxA at b ⊢
      rw [low_mem hnc (Or.inr h) (K := 24#u64) (Or.inr (by simp))]; exact b
    · have hy : x = rs j := UScalar.eq_of_val_eq (by rw [e, rs_val hj])
      subst hy
      rw [rich_cap_rs_sl P hj] at hn
      have n2 : j ≠ 2 := by
        rintro rfl; rw [rcapOf_lt (nc := nc) (i := 2) (by omega)] at hn
        exact cw0_2 nc ((capOf_null nc 2).1 hn)
      have n3 : j ≠ 3 := by
        rintro rfl; rw [rcapOf_lt (nc := nc) (i := 3) (by omega)] at hn
        exact cw0_3 nc ((capOf_null nc 3).1 hn)
      have n10 : j ≠ 10 := by
        rintro rfl; rw [rcapOf_lt (nc := nc) (i := 10) (by omega)] at hn
        exact cw0_10 nc ((capOf_null nc 10).1 hn)
      exact ⟨rs_prevR P hj, rs_nxR P hj n2 n3 n10⟩
  · have hv : (slotIdx (bwv TVn) i).val = TVn + 32 * i.val := by
      have := slotIdx_val (t := bwv TVn) (by rw [vTV]; norm_num) (i := i) (by omega)
      rw [this, vTV]; omega
    have hw : ∀ K : U64, (K.val = 16 ∨ K.val = 24) → bL.mem SR (wa (slotIdx (bwv TVn) i) K) = 0#u64 := by
      intro K hK
      have hb : (wa (slotIdx (bwv TVn) i) K).val = TVn + (32 * i.val + K.val) := by
        rw [wadd_val (by rw [hv]; omega), hv]; omega
      rw [richMem (by show (wa (slotIdx (bwv TVn) i) K).val % 8 = 0; rw [hb]; omega), richFM_tv (b := wa (slotIdx (bwv TVn) i) K) (o := 32 * i.val + K.val) hnc (by omega) (by omega)]
      unfold tvW; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact ⟨hw 16#u64 (Or.inl (by simp)), nxA_zero _ _ (hw 24#u64 (Or.inr (by simp)))⟩

end lkR
/-! ## The untyped invariant at `w1r` (`PhysR` / `PhysD` of every slot's cap, the two untypeds, `UtInvA`, `MdbST`) -/

/-- A physical cap's range is, unless it is untyped, apart from the device untyped's page. -/
def PhysD (c : capability.Cap) : Prop :=
  physA c = true → isUtA c = true ∨ topA c < DVn ∨ DVn + 4096 ≤ baseA c

theorem physD_np {c : capability.Cap} (h : physA c = false) : PhysD c := fun h' => absurd (h.symm.trans h') (by decide)

theorem physD_of {c : capability.Cap} {p : U64} {n : Nat} (hp : ptrA c = p) (hs : (sizeA c).val = n) (h64 : n < 64)
    (hw : p.val + 2 ^ n ≤ 2 ^ 64)
    (hr : isUtA c = true ∨ p.val + 2 ^ n ≤ DVn ∨ DVn + 4096 ≤ p.val) : PhysD c := by
  intro _
  have hm := mskA_val (b := sizeA c) (by omega)
  rw [hs] at hm
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hb : baseA c = p.val := by unfold baseA; rw [hp]
  have ht : topA c = p.val + (2 ^ n - 1) := by
    unfold topA; rw [hp, wadd_val (by rw [hm]; omega), hm]
  rw [ht, hb]
  generalize 2 ^ n = M at *
  rcases hr with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr h)

theorem sz_ept (p a : U64) (m : Bool) (b c : U64) : (sizeA (.Ept p a m b c)).val = 13 := by
  rw [sizeA_of rfl]; first | rfl | (unfold fl4_abi.consts.bits.STAGE2_VSPACE; rfl)
theorem sz_hvs (p : U64) (m : Bool) (a : U64) : (sizeA (.HighVSpace p m a)).val = 13 := by
  rw [sizeA_of rfl]; first | rfl | (unfold fl4_abi.consts.bits.HIGH_VSPACE; rfl)
theorem sz_vcpu (p : U64) : (sizeA (.Vcpu p)).val = 12 := by
  rw [sizeA_of rfl]; first | rfl | (unfold fl4_abi.consts.bits.VCPU; rfl)
theorem sz_frL (p r : U64) (d x1 x2 : Bool) (x3 x4 : U64) :
    (sizeA (.Frame p .Large r d x1 x2 x3 x4)).val = 21 := by rw [sizeA_of rfl]; rfl
theorem sz_utd (p i : U64) (d : Bool) : (sizeA (.Untyped p 12#u64 i d)).val = 12 := by rw [sizeA_of rfl]; rfl

set_option hygiene false in
/-- `PhysR` of a concrete cap, with the new kinds. -/
macro "physx" : tactic => `(tactic| first
  | physr
  | (refine physR_of (ptrA_of rfl) (sz_ept _ _ _ _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physR_of (ptrA_of rfl) (sz_hvs _ _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physR_of (ptrA_of rfl) (sz_vcpu _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physR_of (ptrA_of rfl) (sz_frL _ _ _ _ _ _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | exact physR_of (ptrA_of rfl) (sz_utd _ _ _) (by decide) (by decide) (Or.inl rfl))

set_option hygiene false in
/-- `PhysD` of a concrete cap. -/
macro "physd" : tactic => `(tactic| first
  | exact physD_np (physA_of rfl)
  | (refine physD_of (ptrA_of rfl) (sz_th _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physD_of (ptrA_of rfl) (sz_cn _ _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physD_of (ptrA_of rfl) (sz_vs _ _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physD_of (ptrA_of rfl) (sz_ap _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physD_of (ptrA_of rfl) (sz_sc _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physD_of (ptrA_of rfl) (sz_pt _ _ _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physD_of (ptrA_of rfl) (sz_fr _ _ _ _ _ _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physD_of (ptrA_of rfl) (sz_ept _ _ _ _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physD_of (ptrA_of rfl) (sz_hvs _ _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physD_of (ptrA_of rfl) (sz_vcpu _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physD_of (ptrA_of rfl) (sz_frL _ _ _ _ _ _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | exact physD_of (ptrA_of rfl) (sz_ut _ _ _) (by decide) (by decide) (Or.inl rfl)
  | exact physD_of (ptrA_of rfl) (sz_utd _ _ _) (by decide) (by decide) (Or.inl rfl))

set_option maxHeartbeats 4000000 in
theorem capOf_physD (nc i : Nat) : PhysD (capOf nc i) := by
  capsplit physd

theorem bufC_physD : PhysD bufC := by physd

theorem newC_phys (k : Nat) (hk : k < 5) : PhysR (newC k) ∧ PhysD (newC k) := by
  interval_cases k
  · exact ⟨by show PhysR (capability.Cap.Ept (bwv S2n) 0#u64 true 2#u64 0#u64); physx,
      by show PhysD (capability.Cap.Ept (bwv S2n) 0#u64 true 2#u64 0#u64); physd⟩
  · exact ⟨by show PhysR (capability.Cap.HighVSpace (bwv HWn) true 3#u64); physx,
      by show PhysD (capability.Cap.HighVSpace (bwv HWn) true 3#u64); physd⟩
  · exact ⟨by show PhysR (capability.Cap.PageTable (bwv T2n) true 2#u64 0#u64); physx,
      by show PhysD (capability.Cap.PageTable (bwv T2n) true 2#u64 0#u64); physd⟩
  · exact ⟨by show PhysR (capability.Cap.PageTable (bwv UPn) false 0#u64 0#u64); physx,
      by show PhysD (capability.Cap.PageTable (bwv UPn) false 0#u64 0#u64); physd⟩
  · exact ⟨by show PhysR (capability.Cap.Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64); physx,
      by show PhysD (capability.Cap.Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64); physd⟩

theorem vcC_phys (k : Nat) : PhysR (vcC k) ∧ PhysD (vcC k) := by
  unfold vcC; split_ifs
  · exact ⟨by physx, by physd⟩
  · exact ⟨by physx, by physd⟩

theorem tvC_phys : PhysR tvC ∧ PhysD tvC := by unfold tvC; exact ⟨by physx, by physd⟩
theorem devC_phys : PhysR devC ∧ PhysD devC := by unfold devC; exact ⟨by physx, by physd⟩

theorem rcapOf_phys (nc i : Nat) : PhysR (rcapOf nc i) ∧ PhysD (rcapOf nc i) := by
  unfold rcapOf
  split_ifs with a1 a2 a3 a4
  · exact newC_phys _ (by omega)
  · exact vcC_phys _
  · exact tvC_phys
  · exact devC_phys
  · exact ⟨capOf_physR nc i, capOf_physD nc i⟩

theorem rcapOf_ut {nc i : Nat} {p b j : U64} {d : Bool} (h : rcapOf nc i = .Untyped p b j d) :
    (i = 52 + nc ∧ p = bwv UTb ∧ b = 20#u64 ∧ j = 0#u64 ∧ d = false) ∨
    (i = 63 + nc ∧ p = bwv DVn ∧ b = 12#u64 ∧ j = 0#u64 ∧ d = true) := by
  unfold rcapOf at h
  split_ifs at h with a1 a2 a3 a4
  · unfold newC at h; split_ifs at h <;> cases h
  · unfold vcC at h; split_ifs at h <;> cases h
  · unfold tvC at h; cases h
  · right; unfold devC at h; cases h; exact ⟨by omega, rfl, rfl, rfl, rfl⟩
  · exact Or.inl (capOf_ut h)

theorem isUt_ex (c : capability.Cap) (hc : isUtA c = true) : ∃ p b i d, c = .Untyped p b i d := by
  cases c <;> first | exact ⟨_, _, _, _, rfl⟩ | cases hc

section utR
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

set_option hygiene false in
local notation "SR" => richS kb ib nc r now mt sl uw
set_option hygiene false in
local notation "OSR" => richOS kb ib nc

theorem rich_phys (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ OSR) :
    PhysR (capA bst SR y) ∧ PhysD (capA bst SR y) := by
  rcases rich_capS P hy with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h]
  · exact ⟨physR_np physA_null, physD_np physA_null⟩
  · exact rcapOf_phys nc i
  · exact ⟨capOf_physR nc 2, capOf_physD nc 2⟩
  · exact ⟨capOf_physR nc 3, capOf_physD nc 3⟩
  · exact ⟨bufC_physR, bufC_physD⟩
  · exact ⟨physR_np physA_null, physD_np physA_null⟩

/-- Every untyped cap of `w1r` is the RAM untyped (root slot `52 + nc`) or the device untyped (`63 + nc`). -/
theorem rich_ut_sl (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ OSR) {p b j : U64} {d : Bool}
    (h : capA bst SR y = .Untyped p b j d) :
    (y = rs (52 + nc) ∧ p = bwv UTb ∧ b = 20#u64 ∧ j = 0#u64 ∧ d = false) ∨
    (y = rs (63 + nc) ∧ p = bwv DVn ∧ b = 12#u64 ∧ j = 0#u64 ∧ d = true) := by
  rcases rich_capS P hy with h' | ⟨i, -, rfl, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, -, -, -, h'⟩ <;> rw [h'] at h
  · cases h
  · rcases rcapOf_ut h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact Or.inl ⟨rfl, h2⟩
    · exact Or.inr ⟨rfl, h2⟩
  · rw [cap2] at h; cases h
  · rw [cap3] at h; cases h
  · cases h
  · cases h

theorem rich_utRng (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ OSR) {p b i : U64} {d : Bool}
    (h : capA bst SR x = .Untyped p b i d) :
    (x = rs (52 + nc) ∧ p = bwv UTb ∧ b = 20#u64 ∧ i = 0#u64 ∧ baseA (capA bst SR x) = UTb ∧
      topA (capA bst SR x) = UTb + 1048575) ∨
    (x = rs (63 + nc) ∧ p = bwv DVn ∧ b = 12#u64 ∧ i = 0#u64 ∧ baseA (capA bst SR x) = DVn ∧
      topA (capA bst SR x) = DVn + 4095) := by
  have e1 : ptrA (.Untyped (bwv UTb) 20#u64 0#u64 false) = bwv UTb := ptrA_of rfl
  have e2 : sizeA (.Untyped (bwv UTb) 20#u64 0#u64 false) = 20#u64 := sizeA_of rfl
  have hm := mskA_val (b := 20#u64) (by decide)
  have e1d : ptrA (.Untyped (bwv DVn) 12#u64 0#u64 true) = bwv DVn := ptrA_of rfl
  have e2d : sizeA (.Untyped (bwv DVn) 12#u64 0#u64 true) = 12#u64 := sizeA_of rfl
  have hmd := mskA_val (b := 12#u64) (by decide)
  rcases rich_ut_sl P hx h with ⟨hxe, rfl, rfl, rfl, rfl⟩ | ⟨hxe, rfl, rfl, rfl, rfl⟩
  · refine Or.inl ⟨hxe, rfl, rfl, rfl, ?_, ?_⟩
    · unfold baseA; rw [h, e1, vUT]
    · unfold topA; rw [h, e1, e2, wadd_val (by rw [hm, vUT]; decide), hm, vUT]; rfl
  · refine Or.inr ⟨hxe, rfl, rfl, rfl, ?_, ?_⟩
    · unfold baseA; rw [h, e1d, vDV]
    · unfold topA; rw [h, e1d, e2d, wadd_val (by rw [hmd, vDV]; decide), hmd, vDV]; rfl

/-- A physical slot's cap is either apart from both untypeds' ranges (and not untyped), or one of the two untypeds. -/
theorem rich_phys3 (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ OSR) (hp : physA (capA bst SR y) = true) :
    baseA (capA bst SR y) ≤ topA (capA bst SR y) ∧
    ((isUtA (capA bst SR y) = false ∧ (topA (capA bst SR y) < UTb ∨ UTb + 1048576 ≤ baseA (capA bst SR y)) ∧
        (topA (capA bst SR y) < DVn ∨ DVn + 4096 ≤ baseA (capA bst SR y))) ∨
      (isUtA (capA bst SR y) = true ∧ y = rs (52 + nc) ∧ baseA (capA bst SR y) = UTb ∧
        topA (capA bst SR y) = UTb + 1048575) ∨
      (isUtA (capA bst SR y) = true ∧ y = rs (63 + nc) ∧ baseA (capA bst SR y) = DVn ∧
        topA (capA bst SR y) = DVn + 4095)) := by
  have hph := rich_phys (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy
  obtain ⟨hle, hR⟩ := hph.1 hp
  have hD := hph.2 hp
  refine ⟨hle, ?_⟩
  by_cases hu : isUtA (capA bst SR y) = true
  · obtain ⟨p, b, i, d, hc⟩ := isUt_ex _ hu
    rcases rich_utRng P hy hc with ⟨hye, -, -, -, hb, ht⟩ | ⟨hye, -, -, -, hb, ht⟩
    · exact Or.inr (Or.inl ⟨hu, hye, hb, ht⟩)
    · exact Or.inr (Or.inr ⟨hu, hye, hb, ht⟩)
  · have hf : isUtA (capA bst SR y) = false := by simpa using hu
    exact Or.inl ⟨hf, hR.resolve_left hu, hD.resolve_left hu⟩

/-- **`UtInvA` at `w1r`** at the empty parent map (two untypeds: the RAM one and the device one). -/
theorem rich_utInvA (P : BootLay1 kb ib nc) : UtInvA bst OSR (fun _ => none) SR := by
  have nd : ∀ y x : U64, ¬ Fl4Proofs.P3.Mdb.Desc (fun _ : U64 => (none : Option U64)) y x :=
    fun y x => Fl4Proofs.P3.Mdb.not_desc_of_none rfl
  have hv0 : (0#u64 : U64).val = 0 := rfl
  have h20 : (2 : Nat) ^ (20#u64 : U64).val = 1048576 := rfl
  have h12 : (2 : Nat) ^ (12#u64 : U64).val = 4096 := rfl
  refine ⟨fun x hx hp => (rich_phys3 P hx hp).1, fun x _ _ _ _ _ _ y hd => absurd hd (nd _ _),
    fun x hx p b i d h y hy hp => ?_, fun x hx y hy hne p b i i' d d' h h' => ?_,
    fun x hx p b i d h => ?_, fun x hx p b i d h y hy hne hp hd => ?_, fun x y hd => absurd hd (nd _ _)⟩
  · obtain ⟨-, hy3⟩ := rich_phys3 P hy hp
    rcases rich_utRng P hx h with ⟨-, rfl, rfl, rfl, hbx, htx⟩ | ⟨-, rfl, rfl, rfl, hbx, htx⟩
    · rw [vUT, hv0, h20]
      unfold DisjRA WithinA
      rcases hy3 with ⟨hf, h1, h2⟩ | ⟨hu, -, hby, hty⟩ | ⟨hu, -, hby, hty⟩ <;>
        first | (left; omega) | (right; exact ⟨hu, by omega, by omega⟩)
    · rw [vDV, hv0, h12]
      unfold DisjRA WithinA
      rcases hy3 with ⟨hf, h1, h2⟩ | ⟨hu, -, hby, hty⟩ | ⟨hu, -, hby, hty⟩ <;>
        first | (left; omega) | (right; exact ⟨hu, by omega, by omega⟩)
  · rcases rich_utRng P hx h with ⟨hxe, rfl, -, -, -, -⟩ | ⟨hxe, rfl, -, -, -, -⟩ <;>
    rcases rich_utRng P hy h' with ⟨hye, hp', -, -, -, -⟩ | ⟨hye, hp', -, -, -, -⟩ <;>
    first
    | exact absurd (hxe.trans hye.symm) hne
    | (exfalso; have := congrArg (fun z : U64 => z.val) hp'; simp only [vUT, vDV] at this <;> omega)
  · rcases rich_utRng P hx h with ⟨-, -, rfl, rfl, -, -⟩ | ⟨-, -, rfl, rfl, -, -⟩ <;>
      (rw [hv0]; exact Nat.zero_le _)
  · exfalso
    apply hd
    obtain ⟨-, hy3⟩ := rich_phys3 P hy hp
    unfold DisjA
    rcases rich_utRng P hx h with ⟨hxe, -, -, -, hbx, htx⟩ | ⟨hxe, -, -, -, hbx, htx⟩ <;>
    rcases hy3 with ⟨hf, h1, h2⟩ | ⟨hu, hye, hby, hty⟩ | ⟨hu, hye, hby, hty⟩ <;>
    first | omega | exact absurd (hye.trans hxe.symm) hne

/-- **`TreeA` at `w1r`** over the ghost `richG` and the empty parent map. -/
theorem rich_treeA (P : BootLay1 kb ib nc) : TreeA bst OSR (richG nc) (fun _ => none) SR :=
  ⟨rich_mdbLk P, mdbOK_none (richG_nodup P.w0.nc128), rich_utInvA P⟩

/-- **The MDB facts and the tree at `w1r`** (`MdbST`). -/
theorem rich_mdbST (P : BootLay1 kb ib nc) : MdbST bst OSR SR :=
  ⟨richG nc, fun _ => none, rich_mdbLk P, rich_rngOne P, rich_kindA P, rich_nullLk P, rich_clsA P,
    mdbOK_none (richG_nodup P.w0.nc128), rich_utInvA P⟩

end utR

end

end Fl4ProofsA64.P3.Wit
