/-
P1 (aarch64, A64-Boot gen 3): **S1A gen 6's boot list `BootItemsU` at the post-`create_root_task` witness `w1`**
(`BootW1`), at the root task's user frames `Ub` (`w1Ub`), page-table pages `Pt` (`w1Pt`), tables `Tb` (`w1Tb`, levels
`w1Lv`) and the trivial cap predicate.

* **The table** (`w1_tab`): the one nonzero ASID-table entry is the root pool, a **`BootPool`** (`w1_pool`: a 4 KiB
  `other` object off the nodes, the block, the slots and the user frames, named by root CNode slot 6, its one nonzero
  word the VSpace root at `ROOT_S1`); **`w1_dsc`**: the tables' closure (`pml4[0] → l1`, `l1[0] → l2`,
  `l2[2] → l3`, through `it_table_entry`'s address bits and `PPTR_BASE`).
* **The caps** (`RootCap`, `w1_rootCap`): every slot's cap is no VCPU, its only pool cap is the root pool's at base 0,
  its frames are `Small` frames of the user pages, its untyped is the RAM untyped; so **`BootCaps`** (`w1_caps`),
  **`FrameOK`** (`w1_frameOK`), and **`UbFr`** (`w1_ubFr`: each user word in a frame cap's page).
* **`VrOK`** at `Ub`, `Pt` (`w1_vrOK`) through S1A's `VrOK.bootU`, from the table-only record (`w1_vr0`).
* **`w1_items`**: `BootItemsU bst H (bootCs nc) OS Ub Tb Pt Lv (fun _ => True) (w1S …)`; **`w1_column`**: S1A's column
  at it (`BootItemsU.column`).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.BootW1Bxi
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST
namespace BootWit

noncomputable section

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "H1" => w1H kb ib nc
set_option hygiene false in
local notation "OS1" => w1OS kb ib nc

theorem vL1 : (bwv L1b).val = L1b := wv (by norm_num)
theorem vL2 : (bwv L2b).val = L2b := wv (by norm_num)
theorem vL3 : (bwv L3b).val = L3b := wv (by norm_num)
theorem vBI : (bwv BIb).val = BIb := wv (by norm_num)
theorem vIM : (bwv IMb).val = IMb := wv (by norm_num)
theorem vUT : (bwv UTb).val = UTb := wv (by norm_num)

/-! ## The root VSpace objects' words -/

theorem rootW_vs {o : Nat} (ho : o < 4096) (b : U64) :
    rootW ib nc now sl uw (393216 + o) b = if o = 0 then bwv (tabE L1b) else 0#u64 := by
  unfold rootW
  by_cases h : o = 0
  · subst h; rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos rfl]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h]

theorem rootW_pl {o : Nat} (ho : o < 4096) (b : U64) :
    rootW ib nc now sl uw (397312 + o) b = if o = 8 then bwv VSb else 0#u64 := by
  unfold rootW
  by_cases h : o = 8
  · subst h; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos rfl]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h]

theorem rootW_l1 {o : Nat} (ho : o < 4096) (b : U64) :
    rootW ib nc now sl uw (413696 + o) b = if o = 0 then bwv (tabE L2b) else 0#u64 := by
  unfold rootW
  by_cases h : o = 0
  · subst h
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl, if_pos rfl]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h]

theorem rootW_l2 {o : Nat} (ho : o < 4096) (b : U64) :
    rootW ib nc now sl uw (417792 + o) b = if o = 16 then bwv (tabE L3b) else 0#u64 := by
  unfold rootW
  by_cases h : o = 16
  · subst h
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos rfl]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h]

theorem pgv {p o : U64} {n : Nat} (hp : p.val = n) (h : n + 4096 ≤ 2 ^ 64) (ho : o.val < 4096) :
    (wa p o).val = n + o.val := by
  have := wadd_val (x := p) (y := o) (by omega); omega

/-! ## The table -/

theorem slotN {i : Nat} (hi : i < 8192) : (bwv (RRb + 32 * i)).val = RRb + 32 * i := wv (by omega)

theorem slot_os {i : Nat} (hi : i < 8192) : bwv (RRb + 32 * i) ∈ OS1 := Or.inr ⟨i, hi, slotN hi⟩

theorem capOf_lo {i : Nat} (hi : i < 16) : capOf nc i = (fixC i).1 := by unfold capOf; rw [slotC_lo hi]

theorem and3z : ¬ ((0#u64 : U64) &&& 3#u64) = 3#u64 := by
  intro h; have := congrArg UScalar.val h; simp at this

/-- One step of the tables' closure. -/
theorem dsc_step {p : U64} {k : Nat} {nx : Nat}
    (hrd : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → bL.mem S1 (wa p o) = if o.val = k then bwv (tabE nx) else 0#u64)
    (hn : core.num.U64.wrapping_add (bwv (tabE nx) &&& vspace.ADDR_MASK) layout.PPTR_BASE = bwv nx)
    (h3 : (bwv (tabE nx) &&& 3#u64) = 3#u64) (Q : U64 → Prop) (hQ : Q (bwv nx)) :
    ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (bL.mem S1 (wa p o) &&& 3#u64) = 3#u64 →
      Q (wa (bL.mem S1 (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE) := by
  intro o ho h8 h
  rw [hrd o ho h8] at h ⊢
  by_cases e : o.val = k
  · rw [if_pos e, hn]; exact hQ
  · rw [if_neg e] at h; exact absurd h and3z

theorem tabE1 : core.num.U64.wrapping_add (bwv (tabE L1b) &&& vspace.ADDR_MASK) layout.PPTR_BASE = bwv L1b := by
  unfold vspace.ADDR_MASK layout.PPTR_BASE; rfl
theorem tabE2 : core.num.U64.wrapping_add (bwv (tabE L2b) &&& vspace.ADDR_MASK) layout.PPTR_BASE = bwv L2b := by
  unfold vspace.ADDR_MASK layout.PPTR_BASE; rfl
theorem tabE3 : core.num.U64.wrapping_add (bwv (tabE L3b) &&& vspace.ADDR_MASK) layout.PPTR_BASE = bwv L3b := by
  unfold vspace.ADDR_MASK layout.PPTR_BASE; rfl

theorem lv_vs : w1Lv (bwv VSb) = 0 := by unfold w1Lv; rw [vVS]; simp
theorem lv_l1 : w1Lv (bwv L1b) = 1 := by unfold w1Lv; rw [vL1]; simp
theorem lv_l2 : w1Lv (bwv L2b) = 2 := by unfold w1Lv; rw [vL2]; simp
theorem lv_l3 : w1Lv (bwv L3b) = 3 := by unfold w1Lv; rw [vL3]; simp

section tab
variable (P : BootLay1 kb ib nc)
include P

/-- **The ASID table's one nonzero entry is the root pool.** -/
theorem w1_tab : ∀ b, AsW kb b → bL.mem S1 b ≠ 0#u64 → bL.mem S1 b = bwv PLb := by
  rintro b ⟨o, h1, h2, h8, rfl⟩ hne
  have hk := P.w0.kbw
  have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
  have hal : Aligned (wa kb o) := by have := P.w0.kb64; show (wa kb o).val % 8 = 0; omega
  by_cases e : o.val = 772352
  · show (w1S kb ib nc r now mt sl uw).m (wa kb o) = _
    rw [w1S_m hal, w1M_ks P (by omega) hv]
    unfold ksW1; rw [if_neg (by omega), if_pos e]
  · exfalso; apply hne
    show (w1S kb ib nc r now mt sl uw).m (wa kb o) = _
    rw [w1S_m hal, w1M_ksOld P (by omega) hv (by omega) e (by omega)]
    exact (bootS_m hal).symm.trans (boot_asZero (r := r) (now := now) (mt := mt) P.w0 _ ⟨o, h1, h2, h8, rfl⟩)

/-- **The root pool is a boot pool** (`BootPool`). -/
theorem w1_pool : BootPool bst H1 (bootCs nc) OS1 ∅ w1Ub w1Tb w1Lv S1 (bwv PLb) := by
  have := P.kbR; have := P.ibR; have := P.w0.nc128; have := P.w0.apart
  refine ⟨w1H_pg (j := 97) (by omega) (by omega) (by omega) vPL, ⟨fun c hc => ?_, ?_⟩, fun y hy => ?_,
    fun v hv => absurd hv (Set.notMem_empty v), fun b hb => ?_, ⟨_, slot_os (i := 6) (by omega), 0#u64, ?_⟩,
    fun o ho h8 hne => ?_⟩
  · have hc' : c.val < nc := hc
    show kb.val + 223488 + c.val * 4288 + 4288 ≤ (bwv PLb).val ∨ _
    rw [vPL]; omega
  · show kb.val + 788736 ≤ (bwv PLb).val ∨ _
    rw [vPL]; omega
  · rw [vPL]
    rcases w1OS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩ <;>
      omega
  · rw [vPL]; obtain ⟨-, hb⟩ := hb; omega
  · rw [cap_root P (by omega) (slotN (i := 6) (by omega)), capOf_lo (by omega)]; rfl
  · have hv := pgv vPL (by norm_num) ho
    have hm : bL.mem S1 (wa (bwv PLb) o) = if o.val = 8 then bwv VSb else 0#u64 :=
      (w1S_m (a := wa (bwv PLb) o) (by show (wa (bwv PLb) o).val % 8 = 0; rw [hv]; omega)).trans
        ((w1M_root P (o := 397312 + o.val) (by omega) (by omega)).trans (rootW_pl ho _))
    rw [hm] at hne ⊢
    by_cases e : o.val = 8
    · rw [if_pos e]
      refine ⟨by rw [rs1]; rfl, w1H_pg (j := 96) (by omega) (by omega) (by omega) vVS, Or.inl vVS, ?_⟩
      unfold w1Lv; rw [vVS]; simp
    · rw [if_neg e] at hne; exact absurd rfl hne

/-- **(1') `BootTab` at `w1`.** -/
theorem w1_bootTab : BootTab bst H1 (bootCs nc) OS1 ∅ w1Ub w1Tb w1Lv S1 := fun b hb hne => by
  rw [w1_tab P b hb hne]; exact w1_pool P

/-- **The tables' closure** (`BootItemsU.dsc`, `VsTy.desc`). -/
theorem w1_dsc : ∀ p ∈ w1Tb, w1Lv p < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
    (bL.mem S1 (wa p o) &&& 3#u64) = 3#u64 →
    wa (bL.mem S1 (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ w1Tb ∧
      w1Lv (wa (bL.mem S1 (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE) = w1Lv p + 1 := by
  intro p hp hl
  have hpe : ∀ {n : Nat}, p.val = n → n < 2 ^ 64 → p = bwv n := fun e h => UScalar.eq_of_val_eq (by rw [e, wv h])
  rcases hp with e | e | e | e
  · obtain rfl := hpe e (by norm_num)
    exact dsc_step (fun o ho h8 => (w1S_m (a := wa (bwv VSb) o) (by show (wa (bwv VSb) o).val % 8 = 0; rw [pgv vVS (by norm_num) ho]; omega)).trans
      ((w1M_root P (o := 393216 + o.val) (by omega)
      (pgv vVS (by norm_num) ho |>.trans (by omega))).trans (rootW_vs ho _))) tabE1 rfl
      (fun x => x ∈ w1Tb ∧ w1Lv x = w1Lv (bwv VSb) + 1) ⟨Or.inr (Or.inl vL1), by rw [lv_vs, lv_l1]⟩
  · obtain rfl := hpe e (by norm_num)
    exact dsc_step (fun o ho h8 => (w1S_m (a := wa (bwv L1b) o) (by show (wa (bwv L1b) o).val % 8 = 0; rw [pgv vL1 (by norm_num) ho]; omega)).trans
      ((w1M_root P (o := 413696 + o.val) (by omega)
      (pgv vL1 (by norm_num) ho |>.trans (by omega))).trans (rootW_l1 ho _))) tabE2 rfl
      (fun x => x ∈ w1Tb ∧ w1Lv x = w1Lv (bwv L1b) + 1) ⟨Or.inr (Or.inr (Or.inl vL2)), by rw [lv_l1, lv_l2]⟩
  · obtain rfl := hpe e (by norm_num)
    exact dsc_step (fun o ho h8 => (w1S_m (a := wa (bwv L2b) o) (by show (wa (bwv L2b) o).val % 8 = 0; rw [pgv vL2 (by norm_num) ho]; omega)).trans
      ((w1M_root P (o := 417792 + o.val) (by omega)
      (pgv vL2 (by norm_num) ho |>.trans (by omega))).trans (rootW_l2 ho _))) tabE3 rfl
      (fun x => x ∈ w1Tb ∧ w1Lv x = w1Lv (bwv L2b) + 1) ⟨Or.inr (Or.inr (Or.inr vL3)), by rw [lv_l2, lv_l3]⟩
  · obtain rfl := hpe e (by norm_num)
    rw [lv_l3] at hl; omega

end tab

/-! ## The caps -/

/-- The user pages: the 32 extra-BootInfo frames, the IPC buffer, the BootInfo frame, the image page. -/
def FrPg (n : Nat) : Prop := (EFb ≤ n ∧ n < EFb + 131072 ∧ n % 4096 = 0) ∨ n = IPb ∨ n = BIb ∨ n = IMb

/-- **What every root-task slot's cap is** (module docstring). -/
structure RootCap (c : capability.Cap) : Prop where
  nv : ∀ v, c ≠ .Vcpu v
  ap : ∀ p b, c = .AsidPool p b → p = bwv PLb ∧ b = 0#u64
  fr : ∀ p sz rt dv x1 x2 x3 x4, c = .Frame p sz rt dv x1 x2 x3 x4 → sz = .Small ∧ FrPg p.val
  ut : ∀ p b i d, c = .Untyped p b i d → p = bwv UTb ∧ b = 20#u64

/-- `RootCap` of a concrete cap. -/
macro "rcap" : tactic => `(tactic|
  (refine ⟨fun v h => ?_, fun p b h => ?_, fun p sz rt dv x1 x2 x3 x4 h => ?_, fun p b i d h => ?_⟩ <;>
    first
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl⟩)
    | (cases h; exact ⟨rfl, by rw [bwv_val (by norm_num)]; unfold FrPg; omega⟩)))

theorem rootCap_of (nc i : Nat) : RootCap (capOf nc i) := by
  unfold capOf
  by_cases h1 : i < 16
  · rw [slotC_lo h1]; interval_cases i <;> rcap
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]; rcap
  rw [slotC_hi (by omega)]
  generalize i - (16 + nc) = k
  by_cases h3 : k < 37
  · interval_cases k <;> rcap
  · rw [tailC_big (by omega)]; rcap

theorem rootCap_null : RootCap .Null := by rcap

/-- **Every slot's cap of `w1` is a `RootCap`.** -/
theorem w1_rootCap (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ OS1) : RootCap (capA bst S1 y) := by
  rcases hy with (hy | ⟨i, hi, rfl⟩) | ⟨i, hi, e⟩
  · rw [cap_idle P hy]; exact rootCap_null
  · rw [cap_rt P hi]
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
    rcases this with e | e | e | e | e | e | e <;> simp only [e] <;> rcap
  · rw [cap_root P hi e]; exact rootCap_of nc i

/-- A user page is a 4 KiB `other` object. -/
theorem frPg_obj {p : U64} (h : FrPg p.val) : H1 p = some (.other 12) := by
  rcases h with ⟨h1, h2, h3⟩ | e | e | e
  · exact w1H_pg (j := (p.val - RRb) / 4096) (by omega) (by omega) (by omega) (by omega)
  · exact w1H_pg (j := 98) (by omega) (by omega) (by omega) (by omega)
  · exact w1H_pg (j := 99) (by omega) (by omega) (by omega) (by omega)
  · exact w1H_im e

theorem small_bits {bits : U64} (h : capability.FrameSize.Small.bits = ok bits) : bits.val = 12 := by
  have : bits = 12#u64 := (okinj h).symm
  rw [this]; rfl

theorem atOff_v {i : U64} (hi : i.val < 128) : (AtOff i).val = 772352 + 8 * i.val := by
  have ha : (i &&& 127#u64).val = i.val := by
    have : (i &&& 127#u64).val = i.val % 128 := by simp; exact Nat.and_two_pow_sub_one_eq_mod i.val 7
    omega
  unfold AtOff
  have hm : (core.num.U64.wrapping_mul (i &&& 127#u64) 8#u64).val = 8 * i.val := by
    rw [core.num.U64.wrapping_mul_val_eq, ha]; simp [U64.size_def, U64.numBits]; omega
  have h2 : (wa 772352#u64 (core.num.U64.wrapping_mul (i &&& 127#u64) 8#u64)).val =
      (772352#u64 : U64).val + (core.num.U64.wrapping_mul (i &&& 127#u64) 8#u64).val := wadd_val (by rw [hm]; simp; omega)
  rw [h2, hm]; simp

theorem capOf_ef {m : Nat} (hm : m < 32) :
    capOf nc (19 + nc + m) = frC (EFb + 4096 * m) (4206592 + 4096 * m) := by
  unfold capOf
  rw [slotC_hi (by omega), show 19 + nc + m - (16 + nc) = m + 3 by omega]
  unfold tailC
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show m + 3 - 3 = m by omega]

theorem capOf_im : capOf nc (51 + nc) = frC IMb 4194304 := by
  unfold capOf; rw [slotC_hi (by omega), show 51 + nc - (16 + nc) = 35 by omega]; rfl

/-- The page-table pages are 4 KiB `other` objects. -/
theorem w1_pt : ∀ p ∈ w1Pt, H1 p = some (.other 12) := by
  rintro p (e | e | e | e | e)
  · exact w1H_pg (j := 96) (by omega) (by omega) (by omega) (by omega)
  · exact w1H_pg (j := 97) (by omega) (by omega) (by omega) (by omega)
  · exact w1H_pg (j := 101) (by omega) (by omega) (by omega) (by omega)
  · exact w1H_pg (j := 102) (by omega) (by omega) (by omega) (by omega)
  · exact w1H_pg (j := 103) (by omega) (by omega) (by omega) (by omega)

theorem w1_ptPos {p : U64} (hp : p ∈ w1Pt) : ∃ j, (j = 96 ∨ j = 97 ∨ j = 101 ∨ j = 102 ∨ j = 103) ∧
    p.val = RRb + 4096 * j := by
  rcases hp with e | e | e | e | e
  · exact ⟨96, by omega, by omega⟩
  · exact ⟨97, by omega, by omega⟩
  · exact ⟨101, by omega, by omega⟩
  · exact ⟨102, by omega, by omega⟩
  · exact ⟨103, by omega, by omega⟩

section caps
variable (P : BootLay1 kb ib nc)
include P

/-- **The exact objects of the `w1` frames** (boot: every frame is exactly its heap object). -/
theorem w1_frameObj {y : U64} (hy : y ∈ OS1) {ptr : U64} {size : capability.FrameSize} {rights : U64} {x1 x2 : Bool} {x3 x4 : U64}
    (hc : capA bst S1 y = .Frame ptr size rights false x1 x2 x3 x4) {bits : U64} (hb : size.bits = ok bits) :
    H1 ptr = some (.other bits.val) := by
  obtain ⟨rfl, hF⟩ := (w1_rootCap P hy).fr _ _ _ _ _ _ _ _ hc
  rw [small_bits hb]; exact frPg_obj hF

/-- **`FrameOK` at `w1`.** -/
theorem w1_frameOK : FrameOK bst H1 OS1 S1 := by
  intro y hy ptr size rights x1 x2 x3 x4 hc bits hb
  exact FrAt.ofObj (w1_frameObj P hy hc hb)

/-- **`UserOffFr` at `w1`**: the frame words are off the RAM untyped. -/
theorem w1_userOffFr : UserOffFr bst OS1 S1 := by
  have hoff : ∀ u ∈ OS1, ∀ p b i, capA bst S1 u = .Untyped p b i false → ∀ w ∈ FrameWords bst OS1 S1,
      ¬ (p.val ≤ w.val ∧ w.val < p.val + 2 ^ b.val) := by
    intro u hu p b i hc w hw ⟨g1, g2⟩
    obtain ⟨rfl, rfl⟩ := (w1_rootCap P hu).ut _ _ _ _ hc
    obtain ⟨-, y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc', hbits, h1, h2⟩ := hw
    obtain ⟨rfl, hF⟩ := (w1_rootCap P hy).fr _ _ _ _ _ _ _ _ hc'
    rw [small_bits hbits] at h2
    rw [vUT] at g1
    rw [vUT, show (20#u64 : U64).val = 20 by rfl, show (2 : Nat) ^ 20 = 1048576 by norm_num] at g2
    rw [bw_two12] at h2
    unfold FrPg at hF
    rcases hF with ⟨f1, f2, -⟩ | e | e | e <;> omega
  exact ⟨fun u hu p b i hc w hw h => hoff u hu p b i hc w hw ⟨by omega, h.2⟩,
    fun u hu p b i hc _ w hw => hoff u hu p b i hc w hw⟩

/-- **(9') `BootCaps` at `w1`.** -/
theorem w1_caps : BootCaps bst (fun _ => True) OS1 S1 := by
  refine ⟨fun _ _ => trivial, fun y hy v => (w1_rootCap P hy).nv v, w1_userOffFr P, fun y hy p base hc => ?_⟩
  obtain ⟨rfl, rfl⟩ := (w1_rootCap P hy).ap _ _ hc
  refine ⟨by simp, fun i hi he _ => ?_⟩
  have hk := P.w0.kbw
  have hv0 := atOff_v hi
  have hv' : (wa kb (AtOff i)).val = kb.val + (AtOff i).val := wadd_val (by omega)
  have hv : (wa kb (AtOff i)).val = kb.val + (772352 + 8 * i.val) := by rw [hv', hv0]
  by_contra hne
  have h0 : i.val ≠ 0 := by simpa using hne
  have hal : Aligned (wa kb (AtOff i)) := by have := P.w0.kb64; show (wa kb (AtOff i)).val % 8 = 0; omega
  have hz : bL.mem S1 (wa kb (AtOff i)) = 0#u64 := by
    show (w1S kb ib nc r now mt sl uw).m (wa kb (AtOff i)) = _
    rw [w1S_m hal, w1M_ksOld P (by omega) hv (by omega) (by omega) (by omega)]
    exact (bootS_m hal).symm.trans (boot_asZero (r := r) (now := now) (mt := mt) P.w0 _ (asW_at kb i))
  have he' : bL.mem S1 (wa kb (AtOff i)) = bwv PLb := he
  rw [hz] at he'
  have := congrArg UScalar.val he'; rw [vPL] at this; simp at this

/-- A frame cap's slot covers a page. -/
theorem fr_cov {b : U64} {i : Nat} (hi : i < 8192) {p v : Nat} (hc : capOf nc i = frC p v)
    (hp : p < 2 ^ 64) (h1 : p ≤ b.val) (h2 : b.val < p + 4096) :
    ∃ y ∈ OS1, ∃ ptr size rights x1 x2 x3 x4 bits,
      capA bst S1 y = .Frame ptr size rights false x1 x2 x3 x4 ∧ size.bits = ok bits ∧
      ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ bits.val :=
  ⟨_, slot_os hi, bwv p, .Small, 3#u64, true, false, 1#u64, bwv v, 12#u64,
    by rw [cap_root P hi (slotN hi), hc]; rfl, rfl, by rw [wv hp]; exact h1,
    by rw [wv hp, show (12#u64 : U64).val = 12 by rfl, bw_two12]; omega⟩

/-- **`UbFr` at `w1`**: each user word lies in a frame cap's page. -/
theorem w1_ubFr : UbFr bst OS1 w1Ub S1 := by
  have := P.w0.nc128
  rintro b ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · obtain ⟨m, hm, e⟩ : ∃ m, m < 32 ∧ (b.val - EFb) / 4096 = m := ⟨_, by omega, rfl⟩
    exact fr_cov P (i := 19 + nc + m) (by omega) (capOf_ef hm) (by omega) (by omega) (by omega)
  · by_cases h3 : b.val < BIb
    · exact fr_cov P (i := 10) (by omega) (by rw [capOf_lo (by omega)]; rfl) (by norm_num) h1 (by omega)
    · exact fr_cov P (i := 9) (by omega) (by rw [capOf_lo (by omega)]; rfl) (by norm_num) (by omega) h2
  · exact fr_cov P (i := 51 + nc) (by omega) capOf_im (by norm_num) h1 h2

/-- **`KsU` at `w1`.** -/
theorem w1_ksU : KsU w1Ub kb := by
  have := P.kbR
  rintro b ⟨-, h⟩
  right; omega

/-! ## `VrOK` -/

theorem asW_v {b : U64} (hb : VsR kb ∅ b) : ∃ o : U64, 772352 ≤ o.val ∧ o.val < 773376 ∧ o.val % 8 = 0 ∧
    b = wa kb o ∧ b.val = kb.val + o.val := by
  have hk := P.w0.kbw
  rcases hb with ⟨p, hp, -⟩ | ⟨o, h1, h2, h8, rfl⟩
  · exact absurd hp (Set.notMem_empty p)
  · exact ⟨o, h1, h2, h8, rfl, wadd_val (by omega)⟩

/-- **The table-only `VrOK` at `w1`** (A64-Boot's item 6 form). -/
theorem w1_vr0 : VrOK (H1).omega (H1).frame (H1).scs (H1).scBits OS1 ∅ ∅ kb ∅ := by
  have hA := P.w0.apart
  have hk := P.w0.kbw
  have := P.kbR; have := P.ibR
  have W := boot_vrOK P.w0
  refine ⟨fun b hb => W.al b hb, fun b hb => om_old P (W.om b hb), fun b hb => ?_, fun b hb c hc => ?_,
    fun b hb => ?_, fun b hb => ?_, fun b _ => Set.notMem_empty b, fun b hb o ho => W.ks b hb o ho⟩
  · intro hf
    rcases frame1_pos P hf with h | ⟨h1, h2⟩
    · exact W.sg b hb h
    · obtain ⟨o, o1, o2, -, -, hv⟩ := asW_v P hb; omega
  · rcases w1Sc P hc with ⟨h, -⟩ | ⟨rfl, hz⟩
    · have := W.sc b hb c h
      obtain ⟨-, -, -, h8⟩ := memS P.w0 h
      rwa [show (bootH kb ib nc).scBits c = (H1).scBits c by
        rw [Heap.scBits_eq h8, Heap.scBits_eq (w1_idleS P h).2]] at this
    · rintro ⟨g1, g2⟩
      rw [hz, bw_two7, vSC] at g2; rw [vSC] at g1
      obtain ⟨o, o1, o2, -, -, hv⟩ := asW_v P hb; omega
  · rintro ⟨y, hy, g1, g2⟩
    obtain ⟨o, o1, h2, -, -, hv⟩ := asW_v P hb
    rcases w1OS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩ <;>
      omega
  · rintro ⟨v, hv, -⟩; exact absurd hv (Set.notMem_empty v)

/-- **(6') `VrOK` at `w1`'s `Ub` and `Pt`** (S1A gen 6's `VrOK.bootU`). -/
theorem w1_vrOK : VrOK (H1).omega (H1).frame (H1).scs (H1).scBits OS1 ∅ w1Ub kb w1Pt := by
  have := P.kbR; have := P.ibR; have hA := P.w0.apart
  refine VrOK.bootU (w1H_ok P) (w1_vr0 P) P.w0.kbw (w1_pt (kb := kb) (ib := ib) (nc := nc)) (fun p hp y hy => ?_)
    (fun p hp => ?_) (w1_ksU P) (fun b hb hpt => ?_)
  · obtain ⟨j, hj, e⟩ := w1_ptPos hp
    rcases w1OS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩ <;>
      omega
  · obtain ⟨j, hj, e⟩ := w1_ptPos hp; omega
  · obtain ⟨p, hp, o, ho, -, rfl⟩ := hpt
    obtain ⟨j, hj, e⟩ := w1_ptPos hp
    have hv : (wa p o).val = p.val + o.val := wadd_val (by omega)
    obtain ⟨-, h⟩ := hb
    omega

/-! ## The boot list -/

/-- **`BootItemsU` at `w1`** (module docstring). -/
theorem w1_items :
    BootItemsU bst (w1H kb ib nc) (bootCs nc) OS1 w1Ub w1Tb w1Pt w1Lv (fun _ => True) S1 where
  tab := w1_bootTab P
  dsc := w1_dsc P
  sp := w1_slotPlaced P
  ts := w1_tcbSlots P
  hk := w1H_ksOff P
  sk := w1_slotKs P
  vr := w1_vrOK P
  sb := w1_sbW P
  vw t ht := ⟨m1_vc P ht, m1_run P ht⟩
  caps := w1_caps P
  ku := w1_ksU P
  uf := w1_ubFr P

/-- **S1A's boot column at `w1`** (`BootItemsU.column`). -/
theorem w1_column (Pp : Set U64) :
    (S1aCase bst H1 (bootCs nc) OS1 S1 ∧ PlaceNU H1 OS1 (PoolSet bst Pp S1) S1 ∧ PoolNamed bst OS1 S1 ∧
      PoolIdx bst OS1 S1 ∧ VsTy bst kb (PoolSet bst Set.univ S1) w1Tb w1Lv S1 ∧
      VcOK (H1).tcbs (H1).scs (H1).scBits OS1 ∅ ∅ ∧
      VcTy bst (H1).tcbs (bootCs nc) (H1).omega H1 (H1).frame (H1).scs (H1).scBits ∅ ∅ S1 ∧ KsBridge bst H1 OS1 ∅ S1 ∧
      VcCap bst ∅ OS1 S1 ∧ CapInv bst (fun _ => True) OS1 S1 ∧ UserOffFr bst OS1 S1 ∧ UbPoolT bst ∅ S1) ∧
    KsBridge bst H1 OS1 w1Ub S1 ∧ UbPoolT bst w1Ub S1 ∧ UserKsOff w1Ub kb ∧ NtOffU H1 w1Ub :=
  (w1_items P).column (w1H_ok P) (w1_frameOK P) Pp

end caps

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
