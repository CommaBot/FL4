/-
P1 (aarch64, A64-Boot gen 6, Architect ruling 11:25Z item 1): **the MDB tree facts at the post-`create_root_task`
witness `w1`** over its slot set `w1OS` (idle TCB slots, IRQ-node slots, root TCB slots, root CNode slots), read off
the slots' MDB words BootW1 models (gen 4: `mdbR`, `rtW` at 16 / 48 / 80).

**The ghost `w1G nc`**: the three chains `cdt::insert` builds in `init_root_thread` — `[CNode slot 2, TCB CTABLE]`,
`[slot 3, TCB VTABLE]`, `[slot 10, TCB BUFFER]` (the TCB slot's `PREV` the source, the source's `NEXT` the TCB slot) —
and one singleton chain per other non-null root CNode slot (`write_slot` leaves `PREV = 0` and `NEXT =
REVOCABLE | FIRST_BADGED`, whose 48-bit link is null). The parent map is empty (`cdt::insert` with
`is_cap_revocable` false makes no CDT child; FL4's `par` is a ghost, A64 P1 only asks `MdbOK par G`).

* **`w1_mdbLk`** (`MdbLk`), **`w1_rngOne`** (`RngOneA64`: the `RngKeyA` caps are the root thread, CNode, VSpace
  root, pool, SC and three tables, with distinct bases, the two copies in their chain), **`w1_kindA`**, **`w1_clsA`**,
  **`w1_nullLk`**, **`w1_utInvA`** (`UtInvA` at the empty parent map: every physical cap's range fits, and only the
  RAM untyped meets its own region), **`w1_treeA`** (`TreeA bst (w1OS …) (w1G nc) (fun _ => none)`), and
  **`w1_mdbST`**.

(gen 9, window placement) The `NEXT` links now store the root TCB slot's low 48 bits (`RTb % 2^48`, `MDB_PTR_MASK`);
`sx_rt0w` / `sx_rt1w` / `sx_rt2w` read them back (the gen-6 `sx_rt0` … stay, true at the window address too).

Named premises: none. Case facts: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P1.BootSysL0
import Fl4ProofsA64.P1.BootW1Items
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST
namespace BootWit

noncomputable section

/-! ## Root CNode slots and their caps -/

/-- Root CNode slot `i`. -/
abbrev rs (i : Nat) : U64 := bwv (RRb + 32 * i)

/-- Root TCB slot `i`. -/
abbrev ts (i : U64) : U64 := slotIdx (bwv RTb) i

/-- **A root CNode slot is `Null` exactly when its first cap word is zero.** -/
theorem capOf_null (nc i : Nat) : capOf nc i = .Null ↔ cw0 nc i = 0 := by
  unfold capOf cw0
  by_cases h1 : i < 16
  · rw [slotC_lo h1]; interval_cases i <;> simp [fixC, frC, frW0]
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]; simp
  rw [slotC_hi (by omega)]
  generalize i - (16 + nc) = k
  by_cases h3 : k < 37
  · interval_cases k <;> simp [tailC, frC, frW0]
  · rw [tailC_big (by omega)]; simp

/-- Root CNode slots past the untyped are `Null`. -/
theorem capOf_big {nc i : Nat} (h : 53 + nc ≤ i) : cw0 nc i = 0 := by
  unfold cw0; rw [slotC_hi (by omega), tailC_big (by omega)]

/-- The root slots `write_slot` fills apart from 2 / 3 / 10, as indices. -/
def w1Single (nc : Nat) : List Nat :=
  (List.range (53 + nc)).filter fun i => decide (cw0 nc i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 10)

/-- **The ghost** (module docstring). -/
def w1G (nc : Nat) : List (List U64) :=
  [[rs 2, ts 0#u64], [rs 3, ts 1#u64], [rs 10, ts 2#u64]] ++ (w1Single nc).map fun i => [rs i]

theorem w1Single_mem {nc i : Nat} : i ∈ w1Single nc ↔ i < 53 + nc ∧ cw0 nc i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 10 := by
  simp [w1Single]

theorem rs_val {i : Nat} (hi : i < 8192) : (rs i).val = RRb + 32 * i := slotN hi

theorem ts_val {i : U64} (hi : i.val < 7) : (ts i).val = RTb + i.val * 32 := slotRT hi

theorem rs_inj {i j : Nat} (hi : i < 8192) (hj : j < 8192) (e : rs i = rs j) : i = j := by
  have := congrArg UScalar.val e; rw [rs_val hi, rs_val hj] at this; omega

theorem rs_ne_ts {i : Nat} {k : U64} (hi : i < 8192) (hk : k.val < 7) : rs i ≠ ts k := fun e => by
  have := congrArg UScalar.val e; rw [rs_val hi, ts_val hk] at this; omega

theorem flat_single (l : List Nat) : (l.map fun i => [rs i]).flatten = l.map rs := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

/-- The ghost's slots, in order. -/
theorem w1G_flat {nc : Nat} :
    (w1G nc).flatten = [rs 2, ts 0#u64, rs 3, ts 1#u64, rs 10, ts 2#u64] ++ (w1Single nc).map rs := by
  simp only [w1G, List.flatten_append, flat_single]; rfl

/-- **The ghost's members.** -/
theorem w1G_mem {nc : Nat} {x : U64} : x ∈ (w1G nc).flatten ↔
    x ∈ [rs 2, ts 0#u64, rs 3, ts 1#u64, rs 10, ts 2#u64] ∨ ∃ i ∈ w1Single nc, rs i = x := by
  rw [w1G_flat, List.mem_append, List.mem_map]

/-- Every chain has at most two slots. -/
theorem w1G_len {nc : Nat} : ∀ ch ∈ w1G nc, ch.length ≤ 2 := by
  intro ch h
  simp only [w1G, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at h
  rcases h with (rfl | rfl | rfl) | ⟨i, -, rfl⟩ <;> simp


/-! ## The MDB words -/

theorem sx_rt0 : sxF (bwv (3 * P48b + RTb)) = ts 0#u64 := by decide
theorem sx_rt1 : sxF (bwv (3 * P48b + RTb + 32)) = ts 1#u64 := by decide
theorem sx_rt2 : sxF (bwv (3 * P48b + RTb + 64)) = ts 2#u64 := by decide
theorem sx_flag : sxF (bwv (3 * P48b)) = 0#u64 := by decide
/-- (gen 9) The `NEXT` words as `mdbR` writes them: the link's low 48 bits (`MDB_PTR_MASK`), sign-extended back. -/
theorem sx_rt0w : sxF (bwv (3 * P48b + RTb % P48b)) = ts 0#u64 := by decide
theorem sx_rt1w : sxF (bwv (3 * P48b + RTb % P48b + 32)) = ts 1#u64 := by decide
theorem sx_rt2w : sxF (bwv (3 * P48b + RTb % P48b + 64)) = ts 2#u64 := by decide
theorem sx_zero : sxF 0#u64 = 0#u64 := by decide

theorem cw0_2 (nc : Nat) : cw0 nc 2 ≠ 0 := by unfold cw0; rw [slotC_lo (by omega)]; simp [fixC]
theorem cw0_3 (nc : Nat) : cw0 nc 3 ≠ 0 := by unfold cw0; rw [slotC_lo (by omega)]; simp [fixC]
theorem cw0_10 (nc : Nat) : cw0 nc 10 ≠ 0 := by unfold cw0; rw [slotC_lo (by omega)]; simp [fixC, frW0]

theorem rootW_md {ib now sl : U64} {nc : Nat} {uw : U64 → U64} {i k : Nat} (hi : i < 8192) (hk1 : 16 ≤ k)
    (hk2 : k < 32) (b : U64) : rootW ib nc now sl uw (32 * i + k) b = mdbR nc i k := by
  unfold rootW
  rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), show (32 * i + k) / 32 = i by omega,
    show (32 * i + k) % 32 = k by omega]

section mem
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- A root CNode slot's MDB word. -/
theorem rs_md {i : Nat} (hi : i < 8192) {K : U64} {k : Nat} (hK : K.val = k) (hk1 : 16 ≤ k) (hk2 : k < 32)
    (hk8 : k % 8 = 0 := by omega) : bL.mem S1 (wa (rs i) K) = mdbR nc i k := by
  have hv : (wa (rs i) K).val = RRb + (32 * i + k) := by rw [wadd_val (by rw [rs_val hi, hK]; omega), rs_val hi, hK]; omega
  show (w1S kb ib nc r now mt sl uw).m (wa (rs i) K) = _
  rw [w1S_m (by show (wa (rs i) K).val % 8 = 0; omega)]
  rw [w1M_root P (o := 32 * i + k) (by omega) hv, rootW_md hi hk1 hk2]

/-- A root TCB slot's word. -/
theorem ts_w {i : U64} (hi : i.val < 7) {K : U64} {k : Nat} (hK : K.val = k) (hk : k < 32)
    (hk8 : k % 8 = 0 := by omega) :
    bL.mem S1 (wa (ts i) K) = rtW ib (i.val * 32 + k) := by
  have hv : (wa (ts i) K).val = RTb + (i.val * 32 + k) := by
    rw [wadd_val (by rw [ts_val hi, hK]; omega), ts_val hi, hK]; omega
  show (w1S kb ib nc r now mt sl uw).m (wa (ts i) K) = _
  rw [w1S_m (by show (wa (ts i) K).val % 8 = 0; omega)]
  exact w1M_rt P (by omega) hv

theorem rs_prev {i : Nat} (hi : i < 8192) : bL.mem S1 (wa (rs i) 16#u64) = 0#u64 := by
  rw [rs_md P hi (k := 16) rfl (by omega) (by omega)]; unfold mdbR; rw [if_pos (Or.inl (by omega))]

theorem rs_nx {i : Nat} (hi : i < 8192) : NxA bst S1 (rs i) = sxF (mdbR nc i 24) := by
  unfold NxA; rw [rs_md P hi (k := 24) rfl (by omega) (by omega)]

theorem nx_2 : NxA bst S1 (rs 2) = ts 0#u64 := by
  rw [rs_nx P (by omega)]; unfold mdbR; rw [if_neg (by have := cw0_2 nc; omega), if_pos rfl, sx_rt0w]
theorem nx_3 : NxA bst S1 (rs 3) = ts 1#u64 := by
  rw [rs_nx P (by omega)]; unfold mdbR; rw [if_neg (by have := cw0_3 nc; omega), if_neg (by omega), if_pos rfl, sx_rt1w]
theorem nx_10 : NxA bst S1 (rs 10) = ts 2#u64 := by
  rw [rs_nx P (by omega)]; unfold mdbR
  rw [if_neg (by have := cw0_10 nc; omega), if_neg (by omega), if_neg (by omega), if_pos rfl, sx_rt2w]

theorem nx_single {i : Nat} (hi : i ∈ w1Single nc) : NxA bst S1 (rs i) = 0#u64 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := w1Single_mem.1 hi
  have := P.w0.nc128
  rw [rs_nx P (by omega)]; unfold mdbR
  rw [if_neg (by omega), if_neg h3, if_neg h4, if_neg h5, sx_flag]

theorem nx_null {i : Nat} (hi : i < 8192) (h0 : cw0 nc i = 0) :
    bL.mem S1 (wa (rs i) 16#u64) = 0#u64 ∧ NxA bst S1 (rs i) = 0#u64 := by
  refine ⟨rs_prev P hi, ?_⟩
  rw [rs_nx P hi]; unfold mdbR; rw [if_pos (Or.inr h0), sx_zero]

theorem ts_prev0 : bL.mem S1 (wa (ts 0#u64) 16#u64) = rs 2 := by
  rw [ts_w P (by simp) (k := 16) rfl (by omega)]; simp [rtW]
theorem ts_prev1 : bL.mem S1 (wa (ts 1#u64) 16#u64) = rs 3 := by
  rw [ts_w P (by simp) (k := 16) rfl (by omega)]; simp [rtW]
theorem ts_prev2 : bL.mem S1 (wa (ts 2#u64) 16#u64) = rs 10 := by
  rw [ts_w P (by simp) (k := 16) rfl (by omega)]; simp [rtW]

theorem ts_nx {i : U64} (hi : i.val < 7) : NxA bst S1 (ts i) = 0#u64 := by
  apply nxA_zero
  rw [ts_w P hi (k := 24) rfl (by omega)]
  have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases this with e | e | e | e | e | e | e <;> simp [e, rtW]

theorem ts_prevN {i : U64} (h1 : 3 ≤ i.val) (hi : i.val < 7) : bL.mem S1 (wa (ts i) 16#u64) = 0#u64 := by
  rw [ts_w P hi (k := 16) rfl (by omega)]
  have : i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases this with e | e | e | e <;> simp [e, rtW]

end mem


/-! ## The root caps by kind -/

set_option hygiene false in
/-- Case split over root CNode slot `i`'s cap (`rootCap_of`'s pattern), each case closed by the given tactic. -/
macro "capsplit " t:tactic : tactic => `(tactic| (
  unfold capOf
  by_cases h1 : i < 16
  · rw [slotC_lo h1]; interval_cases i <;> $t
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]; $t
  obtain ⟨k, rfl⟩ : ∃ k, i = 16 + nc + k := ⟨i - (16 + nc), by omega⟩
  rw [slotC_hi (by omega), show 16 + nc + k - (16 + nc) = k by omega]
  by_cases h3 : k < 37
  · interval_cases k <;> $t
  · rw [tailC_big (by omega)]; $t))

/-- The root slots holding `RngKeyA` caps: the TCB, the CNode, the VSpace root, the pool, the SC, the three tables. -/
def IsRk (nc i : Nat) : Prop :=
  i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 14 ∨ i = 16 + nc ∨ i = 17 + nc ∨ i = 18 + nc

/-- **Only the `IsRk` slots hold `RngKeyA` caps.** -/
theorem capOf_rk {nc i : Nat} : RngKeyA (capOf nc i) → IsRk nc i := by
  capsplit (intro h; first
    | (unfold IsRk; omega)
    | (exfalso; obtain ⟨g1, g2, g3⟩ := h
       first
       | (rw [physA_of rfl] at g1; exact Bool.false_ne_true g1)
       | exact absurd g2 (by decide)
       | exact absurd g3 (by decide)))

/-- The bases of the `IsRk` caps. -/
def rkP (nc i : Nat) : Nat :=
  if i = 1 then RTb else if i = 2 then RRb else if i = 3 then VSb else if i = 6 then PLb else if i = 14 then SCb
  else if i = 16 + nc then L1b else if i = 17 + nc then L2b else L3b

theorem capOf_rkP {nc i : Nat} (h : IsRk nc i) : ptrA (capOf nc i) = bwv (rkP nc i) := by
  have hlo : ∀ j, j < 16 → capOf nc j = (fixC j).1 := fun j hj => capOf_lo hj
  have hhi : ∀ k, capOf nc (16 + nc + k) = (tailC k).1 := fun k => by
    unfold capOf; rw [slotC_hi (by omega), show 16 + nc + k - (16 + nc) = k by omega]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hlo 1 (by omega), show rkP nc 1 = RTb by unfold rkP; split_ifs <;> omega]; exact ptrA_of rfl
  · rw [hlo 2 (by omega), show rkP nc 2 = RRb by unfold rkP; split_ifs <;> omega]; exact ptrA_of rfl
  · rw [hlo 3 (by omega), show rkP nc 3 = VSb by unfold rkP; split_ifs <;> omega]; exact ptrA_of rfl
  · rw [hlo 6 (by omega), show rkP nc 6 = PLb by unfold rkP; split_ifs <;> omega]; exact ptrA_of rfl
  · rw [hlo 14 (by omega), show rkP nc 14 = SCb by unfold rkP; split_ifs <;> omega]; exact ptrA_of rfl
  · rw [show 16 + nc = 16 + nc + 0 from rfl, hhi 0, show rkP nc (16 + nc + 0) = L1b by unfold rkP; split_ifs <;> omega]
    exact ptrA_of rfl
  · rw [show 17 + nc = 16 + nc + 1 by omega, hhi 1,
      show rkP nc (16 + nc + 1) = L2b by unfold rkP; split_ifs <;> omega]
    exact ptrA_of rfl
  · rw [show 18 + nc = 16 + nc + 2 by omega, hhi 2,
      show rkP nc (16 + nc + 2) = L3b by unfold rkP; split_ifs <;> omega]
    exact ptrA_of rfl

/-- The slot of an `IsRk` base. -/
def rkI (nc v : Nat) : Nat :=
  if v = RTb then 1 else if v = RRb then 2 else if v = VSb then 3 else if v = PLb then 6 else if v = SCb then 14
  else if v = L1b then 16 + nc else if v = L2b then 17 + nc else 18 + nc

theorem rkI_rkP {nc i : Nat} (h : IsRk nc i) : rkI nc (rkP nc i) = i := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold rkP; split_ifs <;> (try omega) <;> (unfold rkI; split_ifs <;> omega))

theorem rkP_lt (nc i : Nat) : rkP nc i < 2 ^ 64 := by unfold rkP; split_ifs <;> norm_num

/-- **The `IsRk` bases are distinct.** -/
theorem rkP_inj {nc i j : Nat} (hi : IsRk nc i) (hj : IsRk nc j) (e : bwv (rkP nc i) = bwv (rkP nc j)) : i = j := by
  have hv : rkP nc i = rkP nc j := by
    have := congrArg UScalar.val e
    rwa [BootWit.wv (rkP_lt nc i), BootWit.wv (rkP_lt nc j)] at this
  rw [← rkI_rkP hi, ← rkI_rkP hj, hv]


/-- The chain of an `IsRk` slot. -/
def rkC (i : Nat) : List U64 := if i = 2 then [rs 2, ts 0#u64] else if i = 3 then [rs 3, ts 1#u64] else [rs i]

theorem capOf_ne {nc i : Nat} (h : capOf nc i ≠ .Null) : i < 53 + nc ∧ cw0 nc i ≠ 0 := by
  have h0 : cw0 nc i ≠ 0 := fun e => h ((capOf_null nc i).2 e)
  exact ⟨by by_contra hc; exact h0 (capOf_big (by omega)), h0⟩

theorem rkC_mem {nc i : Nat} (hi : IsRk nc i) (hn : capOf nc i ≠ .Null) : rkC i ∈ w1G nc := by
  obtain ⟨h1, h2⟩ := capOf_ne hn
  unfold rkC w1G
  by_cases e2 : i = 2
  · rw [if_pos e2]; simp
  by_cases e3 : i = 3
  · rw [if_neg e2, if_pos e3]; simp
  rw [if_neg e2, if_neg e3]
  have e10 : i ≠ 10 := by unfold IsRk at hi; omega
  refine List.mem_append_right _ (List.mem_map.2 ⟨i, w1Single_mem.2 ⟨h1, h2, e2, e3, e10⟩, rfl⟩)

section slots
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "OS1" => w1OS kb ib nc

omit P in
theorem cap2 : capOf nc 2 = .CNode (bwv RRb) 13#u64 51#u64 0#u64 := by rw [capOf_lo (by omega)]; rfl
omit P in
theorem cap3 : capOf nc 3 = .Pml4 (bwv VSb) true 1#u64 := by rw [capOf_lo (by omega)]; rfl

omit P in
/-- The derived IPC-buffer cap of the root TCB. -/
abbrev bufC : capability.Cap := .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 (bwv 0)

/-- **Every `w1` slot's cap, by slot.** -/
theorem w1_capS {y : U64} (hy : y ∈ OS1) :
    capA bst S1 y = .Null ∨ (∃ i < 8192, y = rs i ∧ capA bst S1 y = capOf nc i) ∨
    (y = ts 0#u64 ∧ capA bst S1 y = capOf nc 2) ∨ (y = ts 1#u64 ∧ capA bst S1 y = capOf nc 3) ∨
    (y = ts 2#u64 ∧ capA bst S1 y = bufC) ∨ (∃ i : U64, 3 ≤ i.val ∧ i.val < 7 ∧ y = ts i ∧ capA bst S1 y = .Null) := by
  rcases hy with (hy | ⟨i, hi, rfl⟩) | ⟨i, hi, e⟩
  · exact Or.inl (cap_idle P hy)
  · have hc := cap_rt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hi
    by_cases e0 : i.val = 0
    · have : i = 0#u64 := UScalar.eq_of_val_eq (by simp [e0])
      subst this; rw [if_pos e0, ← cap2 (nc := nc)] at hc; exact Or.inr (Or.inr (Or.inl ⟨rfl, hc⟩))
    by_cases e1 : i.val = 1
    · have : i = 1#u64 := UScalar.eq_of_val_eq (by simp [e1])
      subst this; rw [if_neg e0, if_pos e1, ← cap3 (nc := nc)] at hc; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hc⟩)))
    by_cases e2 : i.val = 2
    · have : i = 2#u64 := UScalar.eq_of_val_eq (by simp [e2])
      subst this; rw [if_neg e0, if_neg e1, if_pos e2] at hc
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hc⟩))))
    rw [if_neg e0, if_neg e1, if_neg e2] at hc
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, by omega, hi, rfl, hc⟩))))
  · have hy : y = rs i := UScalar.eq_of_val_eq (by rw [e, rs_val hi])
    exact Or.inr (Or.inl ⟨i, hi, hy, cap_root P hi e⟩)

/-- **An `RngKeyA` cap of `w1` sits in its `IsRk` slot's chain and is that slot's cap.** -/
theorem w1_rkSlot {y : U64} (hy : y ∈ OS1) (hk : RngKeyA (capA bst S1 y)) :
    ∃ i, IsRk nc i ∧ capA bst S1 y = capOf nc i ∧ y ∈ rkC i ∧ rkC i ∈ w1G nc := by
  have hn : ∀ i, RngKeyA (capOf nc i) → capOf nc i ≠ .Null := fun i h e => RngKeyA.not_null (e ▸ h)
  rcases w1_capS P hy with h | ⟨i, -, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨i, -, -, rfl, h⟩
  · rw [h] at hk; exact absurd hk RngKeyA.not_null
  · rw [h] at hk
    refine ⟨i, capOf_rk hk, h, ?_, rkC_mem (capOf_rk hk) (hn i hk)⟩
    unfold rkC; split_ifs <;> simp_all
  · rw [h] at hk
    exact ⟨2, Or.inr (Or.inl rfl), h, by simp [rkC], rkC_mem (Or.inr (Or.inl rfl)) (hn 2 hk)⟩
  · rw [h] at hk
    exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), h, by simp [rkC], rkC_mem (Or.inr (Or.inr (Or.inl rfl))) (hn 3 hk)⟩
  · rw [h] at hk; exact absurd hk.2.2 (by decide)
  · rw [h] at hk; exact absurd hk RngKeyA.not_null

/-- Two `RngKeyA` caps of `w1` with one base are in one slot's chain and are equal. -/
theorem w1_rkSame {x y : U64} (hx : x ∈ OS1) (hy : y ∈ OS1) (kx : RngKeyA (capA bst S1 x))
    (ky : RngKeyA (capA bst S1 y)) (e : ptrA (capA bst S1 x) = ptrA (capA bst S1 y)) :
    ∃ i, capA bst S1 x = capOf nc i ∧ capA bst S1 y = capOf nc i ∧ x ∈ rkC i ∧ y ∈ rkC i ∧ rkC i ∈ w1G nc := by
  obtain ⟨i, hi, cx, mx, gi⟩ := w1_rkSlot P hx kx
  obtain ⟨j, hj, cy, my, -⟩ := w1_rkSlot P hy ky
  rw [cx, cy, capOf_rkP hi, capOf_rkP hj] at e
  obtain rfl := rkP_inj hi hj e
  exact ⟨i, cx, cy, mx, my, gi⟩

/-- **`RngOneA64` at `w1`.** -/
theorem w1_rngOne : RngOneA64 bst (w1G nc) S1 := by
  have hos : ∀ y ∈ (w1G nc).flatten, y ∈ OS1 := fun y hy => by
    rcases w1G_mem.1 hy with h | ⟨i, hi, rfl⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact slot_os (by omega)
        | exact Or.inl (Or.inr ⟨_, by simp, rfl⟩)
    · exact slot_os (by have := (w1Single_mem.1 hi).1; have := P.w0.nc128; omega)
  refine ⟨fun y hy y' hy' k k' e => ?_, fun ch hch i j k y z y' hi hj hk hij hjk _ _ _ => ?_⟩
  · obtain ⟨i, -, -, mx, my, gi⟩ := w1_rkSame P (hos y hy) (hos y' hy') k k' (congrArg Prod.fst e)
    exact ⟨rkC i, gi, mx, my⟩
  · have := w1G_len ch hch
    have : k < ch.length := (List.getElem?_eq_some_iff.1 hk).1
    omega

/-- **`KindA` at `w1`.** -/
theorem w1_kindA : KindA bst OS1 S1 :=
  ⟨fun x hx y hy kx ky e => by
    obtain ⟨i, cx, cy, -⟩ := w1_rkSame P hx hy kx ky e
    rw [cx, cy]⟩

/-- **`ClsA` at `w1`.** -/
theorem w1_clsA : ClsA bst OS1 S1 :=
  ⟨fun x hx y hy kx ky e => by
    obtain ⟨i, cx, cy, -⟩ := w1_rkSame P hx hy kx ky e
    rw [cx, cy]⟩

end slots


/-- The six slots of the three `cdt::insert` chains, apart from the singletons. -/
theorem six_dis {nc : Nat} (h128 : nc ≤ 128) : ∀ a ∈ [rs 2, ts 0#u64, rs 3, ts 1#u64, rs 10, ts 2#u64], ∀ b ∈ (w1Single nc).map rs,
    a ≠ b := by
  intro a ha b hb e
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
  obtain ⟨h1, -, h3, h4, h5⟩ := w1Single_mem.1 hi
  have hi' : i < 8192 := by omega
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h3 (rs_inj (by omega) hi' e).symm
  · exact rs_ne_ts hi' (by simp) e.symm
  · exact h4 (rs_inj (by omega) hi' e).symm
  · exact rs_ne_ts hi' (by simp) e.symm
  · exact h5 (rs_inj (by omega) hi' e).symm
  · exact rs_ne_ts hi' (by simp) e.symm

/-- **The ghost has no repeated slot.** -/
theorem w1G_nodup {nc : Nat} (h128 : nc ≤ 128) : (w1G nc).flatten.Nodup := by
  rw [w1G_flat, List.nodup_append]
  refine ⟨by decide, List.Nodup.map_on (fun a ha b hb e => rs_inj (by have := (w1Single_mem.1 ha).1; omega)
    (by have := (w1Single_mem.1 hb).1; omega) e) (List.nodup_range.filter _), ?_⟩
  first
    | exact six_dis h128
    | exact fun a ha hb => six_dis h128 a ha a hb rfl
    | exact fun a ha b hb => six_dis h128 a ha b hb

/-- `MdbOK` at the empty parent map. -/
theorem mdbOK_none {G : List (List U64)} (hnd : G.flatten.Nodup) : Mdb.MdbOK (fun _ : U64 => (none : Option U64)) G :=
  ⟨hnd, fun _ _ _ _ post _ => ⟨[], post, rfl, fun _ => ⟨fun hd => absurd hd (Mdb.not_desc_of_none rfl),
    fun h => by cases h⟩⟩, fun _ _ e => by cases e⟩

section lk
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "OS1" => w1OS kb ib nc

/-- **`MdbLk` at `w1`** over the ghost `w1G`. -/
theorem w1_mdbLk : MdbLk bst OS1 (w1G nc) S1 := by
  have h128 := P.w0.nc128
  have hG : ∀ ch ∈ w1G nc, ch = [rs 2, ts 0#u64] ∨ ch = [rs 3, ts 1#u64] ∨ ch = [rs 10, ts 2#u64] ∨
      ∃ j ∈ w1Single nc, ch = [rs j] := by
    intro ch h
    simp only [w1G, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at h
    rcases h with (h | h | h) | ⟨j, hj, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, h.symm⟩))
  refine ⟨w1G_nodup h128, fun ch hch => ?_, fun ch hch i a b ha hb => ?_, fun ch hch a ha => ?_,
    fun ch hch a ha => ?_, fun x => ⟨fun hx => ?_, fun ⟨hx, hn⟩ => ?_⟩⟩
  · rcases hG ch hch with rfl | rfl | rfl | ⟨j, -, rfl⟩ <;> simp
  · rcases hG ch hch with rfl | rfl | rfl | ⟨j, -, rfl⟩ <;> rcases i with _ | i <;> simp at ha hb
    · subst ha hb; exact ⟨nx_2 P, ts_prev0 P⟩
    · subst ha hb; exact ⟨nx_3 P, ts_prev1 P⟩
    · subst ha hb; exact ⟨nx_10 P, ts_prev2 P⟩
  · rcases hG ch hch with rfl | rfl | rfl | ⟨j, hj, rfl⟩ <;> simp at ha <;> subst ha
    · exact rs_prev P (by omega)
    · exact rs_prev P (by omega)
    · exact rs_prev P (by omega)
    · exact rs_prev P (by have := (w1Single_mem.1 hj).1; omega)
  · rcases hG ch hch with rfl | rfl | rfl | ⟨j, hj, rfl⟩ <;> simp at ha <;> subst ha
    · exact ts_nx P (by simp)
    · exact ts_nx P (by simp)
    · exact ts_nx P (by simp)
    · exact nx_single P hj
  · rcases w1G_mem.1 hx with h | ⟨i, hi, rfl⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨slot_os (by omega), by
          rw [cap_root P (i := 2) (by omega) (rs_val (by omega))]
          exact fun e => cw0_2 nc ((capOf_null nc 2).1 e)⟩
      · exact ⟨Or.inl (Or.inr ⟨0#u64, by simp, rfl⟩), by rw [cap_rt P (by simp)]; simp⟩
      · exact ⟨slot_os (by omega), by
          rw [cap_root P (i := 3) (by omega) (rs_val (by omega))]
          exact fun e => cw0_3 nc ((capOf_null nc 3).1 e)⟩
      · exact ⟨Or.inl (Or.inr ⟨1#u64, by simp, rfl⟩), by rw [cap_rt P (by simp)]; simp⟩
      · exact ⟨slot_os (by omega), by
          rw [cap_root P (i := 10) (by omega) (rs_val (by omega))]
          exact fun e => cw0_10 nc ((capOf_null nc 10).1 e)⟩
      · exact ⟨Or.inl (Or.inr ⟨2#u64, by simp, rfl⟩), by rw [cap_rt P (by simp)]; simp⟩
    · obtain ⟨h1, h2, -⟩ := w1Single_mem.1 hi
      exact ⟨slot_os (by omega), by
        rw [cap_root P (i := i) (by omega) (rs_val (by omega))]
        exact fun e => h2 ((capOf_null nc i).1 e)⟩
  · rcases w1_capS P hx with h | ⟨i, hi, rfl, h⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨i, -, -, rfl, h⟩
    · exact absurd h hn
    · rw [h] at hn
      obtain ⟨h1, h2⟩ := capOf_ne hn
      apply w1G_mem.2
      by_cases e2 : i = 2
      · subst e2; exact Or.inl (by simp)
      by_cases e3 : i = 3
      · subst e3; exact Or.inl (by simp)
      by_cases e10 : i = 10
      · subst e10; exact Or.inl (by simp)
      exact Or.inr ⟨i, w1Single_mem.2 ⟨h1, h2, e2, e3, e10⟩, rfl⟩
    · exact w1G_mem.2 (Or.inl (by simp))
    · exact w1G_mem.2 (Or.inl (by simp))
    · exact w1G_mem.2 (Or.inl (by simp))
    · exact absurd h hn

/-- A `w0` slot's link words are `w0`'s at `w1`. -/
theorem w1_oldLk {x : U64} (hx : x ∈ bootOS kb ib nc) {K : U64} (hK : K.val = 16 ∨ K.val = 24) :
    bL.mem S1 (wa x K) = bL.mem (bootS kb ib nc r now mt) (wa x K) := by
  have hw := P.w0.ibw; have hk := P.w0.kbw; have hA := P.w0.apart
  refine BS.of_m_congr _ (fun _ => ?_)
  show w1M kb ib nc r now mt sl uw _ = bootM kb ib nc r now mt _
  rcases bootOS_val P.w0 hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨j, hj, -, ex⟩
  · have hv : (wa x K).val = x.val + K.val := wadd_val (by omega)
    exact w1M_idle P (by omega) (by omega) (by omega)
  · have hv : (wa x K).val = kb.val + (43232 + 32 * j.val + K.val) := by rw [wadd_val (by omega)]; omega
    exact w1M_ksOld P (by omega) hv (by omega) (by omega) (by omega)

/-- **`NullLk` at `w1`.** -/
theorem w1_nullLk : NullLk bst OS1 S1 := by
  intro x hx hn
  rcases hx with (hx | ⟨i, hi, rfl⟩) | ⟨i, hi, e⟩
  · have h := boot_lk0 (r := r) (now := now) (mt := mt) P.w0 x hx
    refine ⟨by rw [w1_oldLk P hx (Or.inl rfl)]; exact h.1, nxA_zero _ _ ?_⟩
    rw [w1_oldLk P hx (Or.inr rfl)]; exact h.2
  · rw [cap_rt P hi] at hn
    have h3 : 3 ≤ i.val := by
      by_contra hc
      split_ifs at hn <;> first | omega | cases hn
    exact ⟨ts_prevN P h3 hi, ts_nx P hi⟩
  · have hy : x = rs i := UScalar.eq_of_val_eq (by rw [e, rs_val hi])
    subst hy
    rw [cap_root P hi e] at hn
    exact nx_null P hi ((capOf_null nc i).1 hn)

end lk


/-! ## The untyped invariant -/

/-- A physical cap's range fits in the address space and, unless it is untyped, misses the RAM untyped's. -/
def PhysR (c : capability.Cap) : Prop :=
  physA c = true → baseA c ≤ topA c ∧ (isUtA c = true ∨ topA c < UTb ∨ UTb + 1048576 ≤ baseA c)

theorem physR_np {c : capability.Cap} (h : physA c = false) : PhysR c := fun h' => absurd (h.symm.trans h') (by decide)

theorem physR_of {c : capability.Cap} {p : U64} {n : Nat} (hp : ptrA c = p) (hs : (sizeA c).val = n) (h64 : n < 64)
    (hw : p.val + 2 ^ n ≤ 2 ^ 64)
    (hr : isUtA c = true ∨ p.val + 2 ^ n ≤ UTb ∨ UTb + 1048576 ≤ p.val) : PhysR c := by
  intro _
  have hm := mskA_val (b := sizeA c) (by omega)
  rw [hs] at hm
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hb : baseA c = p.val := by unfold baseA; rw [hp]
  have ht : topA c = p.val + (2 ^ n - 1) := by
    unfold topA; rw [hp, wadd_val (by rw [hm]; omega), hm]
  rw [ht, hb]
  generalize 2 ^ n = M at *
  refine ⟨by omega, ?_⟩
  rcases hr with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

/-! The size exponents of the root caps' kinds. -/
theorem sz_th (p : U64) : (sizeA (.Thread p)).val = 12 := by rw [sizeA_of rfl]; unfold fl4_abi.consts.bits.TCB; rfl
theorem sz_cn (p g b : U64) : (sizeA (.CNode p 13#u64 g b)).val = 18 := by
  rw [sizeA_of rfl]; unfold fl4_abi.consts.bits.SLOT; rfl
theorem sz_vs (p : U64) (m : Bool) (a : U64) : (sizeA (.Pml4 p m a)).val = 12 := by rw [sizeA_of rfl]; rfl
theorem sz_ap (p b : U64) : (sizeA (.AsidPool p b)).val = 12 := by
  rw [sizeA_of rfl]; unfold fl4_abi.consts.bits.ASID_POOL; rfl
theorem sz_sc (p : U64) : (sizeA (.SchedContext p 7#u64)).val = 7 := by rw [sizeA_of rfl]; rfl
theorem sz_pt (p : U64) (m : Bool) (a v : U64) : (sizeA (.PageTable p m a v)).val = 12 := by rw [sizeA_of rfl]; rfl
theorem sz_fr (p r : U64) (d x1 x2 : Bool) (x3 x4 : U64) :
    (sizeA (.Frame p .Small r d x1 x2 x3 x4)).val = 12 := by rw [sizeA_of rfl]; rfl
theorem sz_ut (p i : U64) (d : Bool) : (sizeA (.Untyped p 20#u64 i d)).val = 20 := by rw [sizeA_of rfl]; rfl

set_option hygiene false in
/-- `PhysR` of a concrete cap. -/
macro "physr" : tactic => `(tactic| first
  | exact physR_np (physA_of rfl)
  | (refine physR_of (ptrA_of rfl) (sz_th _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physR_of (ptrA_of rfl) (sz_cn _ _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physR_of (ptrA_of rfl) (sz_vs _ _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physR_of (ptrA_of rfl) (sz_ap _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physR_of (ptrA_of rfl) (sz_sc _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physR_of (ptrA_of rfl) (sz_pt _ _ _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | (refine physR_of (ptrA_of rfl) (sz_fr _ _ _ _ _ _ _) (by decide) (by decide) ?_; first | exact Or.inr (Or.inl (by decide)) | exact Or.inr (Or.inr (by decide)))
  | exact physR_of (ptrA_of rfl) (sz_ut _ _ _) (by decide) (by decide) (Or.inl rfl))

set_option maxHeartbeats 4000000 in
/-- **Every root CNode slot's cap is `PhysR`.** -/
theorem capOf_physR (nc i : Nat) : PhysR (capOf nc i) := by
  capsplit physr

theorem bufC_physR : PhysR bufC := by physr

/-- **The RAM untyped is the only untyped cap of the root CNode.** -/
theorem capOf_ut {nc i : Nat} {p b j : U64} {d : Bool} :
    capOf nc i = .Untyped p b j d → i = 52 + nc ∧ p = bwv UTb ∧ b = 20#u64 ∧ j = 0#u64 ∧ d = false := by
  capsplit (first | (intro h; cases h; done) | (intro h; cases h; exact ⟨by omega, rfl, rfl, rfl, rfl⟩))

section ut
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "OS1" => w1OS kb ib nc

/-- Every `w1` slot's cap is `PhysR`. -/
theorem w1_physR {y : U64} (hy : y ∈ OS1) : PhysR (capA bst S1 y) := by
  rcases w1_capS P hy with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h]
  · exact physR_np physA_null
  · exact capOf_physR nc i
  · exact capOf_physR nc 2
  · exact capOf_physR nc 3
  · exact bufC_physR
  · exact physR_np physA_null

/-- An untyped cap of `w1` is the RAM untyped, in root slot `52 + nc`. -/
theorem w1_ut {y : U64} (hy : y ∈ OS1) {p b j : U64} {d : Bool} (h : capA bst S1 y = .Untyped p b j d) :
    y = rs (52 + nc) ∧ p = bwv UTb ∧ b = 20#u64 ∧ j = 0#u64 ∧ d = false := by
  rcases w1_capS P hy with h' | ⟨i, -, rfl, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, -, -, -, h'⟩ <;> rw [h'] at h
  · cases h
  · obtain ⟨rfl, h2⟩ := capOf_ut h; exact ⟨rfl, h2⟩
  · rw [cap2] at h; cases h
  · rw [cap3] at h; cases h
  · cases h
  · cases h

/-- **`UtInvA` at `w1`** at the empty parent map. -/
theorem w1_utInvA : UtInvA bst OS1 (fun _ => none) S1 := by
  have nd : ∀ y x : U64, ¬ Mdb.Desc (fun _ : U64 => (none : Option U64)) y x :=
    fun y x => Mdb.not_desc_of_none rfl
  have e1 : ptrA (.Untyped (bwv UTb) 20#u64 0#u64 false) = bwv UTb := ptrA_of rfl
  have e2 : sizeA (.Untyped (bwv UTb) 20#u64 0#u64 false) = 20#u64 := sizeA_of rfl
  have hm := mskA_val (b := 20#u64) (by decide)
  have hut : ∀ x ∈ OS1, ∀ p b i d, capA bst S1 x = .Untyped p b i d →
      baseA (capA bst S1 x) = UTb ∧ topA (capA bst S1 x) = UTb + 1048575 := by
    intro x hx p b i d h
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := w1_ut P hx h
    refine ⟨by unfold baseA; rw [h, e1, vUT], ?_⟩
    unfold topA; rw [h, e1, e2, wadd_val (by rw [hm, vUT]; decide), hm, vUT]; rfl
  refine ⟨fun x hx hp => (w1_physR P hx hp).1, fun x _ _ _ _ _ _ y hd => absurd hd (nd _ _),
    fun x hx p b i d h y hy hp => ?_, fun x hx y hy hne p b i i' d d' h h' => ?_,
    fun x hx p b i d h => ?_, fun x hx p b i d h y hy hne hp hd => ?_, fun x y hd => absurd hd (nd _ _)⟩
  · obtain ⟨-, rfl, rfl, rfl, rfl⟩ := w1_ut P hx h
    obtain ⟨-, hr⟩ := w1_physR P hy hp
    rcases hr with hu | hr
    · right
      refine ⟨hu, ?_⟩
      cases hc : capA bst S1 y <;> rw [hc] at hu <;> try cases hu
      obtain ⟨rfl, -⟩ := w1_ut P hy hc
      obtain ⟨rfl, -⟩ := w1_ut P hx h
      rw [← hc]
      exact ⟨le_refl _, le_refl _⟩
    · left
      unfold DisjRA
      rw [vUT, show (2 : Nat) ^ (20#u64 : U64).val = 1048576 from rfl, show (0#u64 : U64).val = 0 from rfl]
      omega
  · exact absurd ((w1_ut P hx h).1.trans (w1_ut P hy h').1.symm) hne
  · obtain ⟨-, -, rfl, rfl, -⟩ := w1_ut P hx h; decide
  · exfalso
    apply hd
    obtain ⟨hb, ht⟩ := hut x hx p b i d h
    obtain ⟨-, hr⟩ := w1_physR P hy hp
    unfold DisjA
    rcases hr with hu | hr
    · cases hc : capA bst S1 y <;> rw [hc] at hu <;> try cases hu
      exact absurd ((w1_ut P hy hc).1.trans (w1_ut P hx h).1.symm) hne
    · rw [hb, ht]; omega

/-- **`TreeA` at `w1`** over the ghost `w1G` and the empty parent map. -/
theorem w1_treeA : TreeA bst OS1 (w1G nc) (fun _ => none) S1 :=
  ⟨w1_mdbLk P, mdbOK_none (w1G_nodup P.w0.nc128), w1_utInvA P⟩

/-- **The MDB facts and the tree at `w1`** (`MdbST`: `MdbLk`, `RngOneA64`, `KindA`, `NullLk`, `ClsA`, `MdbOK`,
`UtInvA` on the one ghost `w1G`). -/
theorem w1_mdbST : MdbST bst OS1 S1 :=
  ⟨w1G nc, fun _ => none, w1_mdbLk P, w1_rngOne P, w1_kindA P, w1_nullLk P, w1_clsA P,
    mdbOK_none (w1G_nodup P.w0.nc128), w1_utInvA P⟩

end ut

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
