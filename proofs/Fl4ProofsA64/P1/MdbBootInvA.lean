/-
P1 (aarch64, A64-P1-MDB wave 4): **boot satisfaction of `MdbInvA` / `ParentAdjA`, `DelInvP1`, `IrqRunA`, and
`HandlersActiveA` at `w0` and `w1`** (Architect ruling F1: `BootMdb1.lean` untouched).

* **`w1Par`** (F1): the true post-`create_root_task` parent map (`ts 0 ↦ some (rs 2)`, `ts 1 ↦ some (rs 3)`,
  `ts 2 ↦ some (rs 10)`, `none` elsewhere), matching `init_root_thread`'s three `cdt::insert` calls from
  revocable root CNode slots.
* **`w1_treeA_par`**: `TreeA bst (w1OS …) (w1G nc) w1Par (w1S …)`.
* **`w1_mdbInvA`** / **`w1_parentAdjA`**, **`w1_delInvP1`**, **`w1_irqRunA`**, **`w1_handlersActiveA`**
  (and their `w0` counterparts `w0_mdbInvA`, `w0_parentAdjA`, `w0_delInvP1`, `w0_irqRunA`, `w0_handlersActiveA`).

No named premise. New P1 module; zero edits to `BootMdb1.lean` or any other existing file.
-/
import Fl4ProofsA64.P1.BootSysL1
import Fl4ProofsA64.P1.MdbInvA
import Fl4ProofsA64.P1.MdbIrqInvA
import Fl4ProofsA64.P1.MdbDelInvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST
namespace BootWit

noncomputable section

/-! ## `w0` boot witnesses (all `bootOS` slots `Null`, empty ghost `[]`) -/

section w0
variable {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc)
include P

theorem w0_mdbInvA : MdbInvA bst [] (fun _ => none) (bootS kb ib nc r now mt) where
  orig _ _ h := by cases h
  desc _ _ h := (Mdb.not_desc_of_none rfl h).elim
  after _ hy := by simp at hy
  chunk _ hch := by cases hch
  badges _ hy := by simp at hy
  utrev _ hx := by simp at hx
  self _ hx := by simp at hx

theorem w0_parentAdjA : ParentAdjA bst [] (fun _ => none) (bootS kb ib nc r now mt) :=
  (w0_mdbInvA P).parentAdj

theorem w0_delInvP1 (isTcb : U64 → Prop) (isCnode : U64 → Nat → Prop) :
    DelInvP1 bst isTcb isCnode (bootOS kb ib nc) (bootS kb ib nc r now mt) :=
  DelInvP1.empty (boot_null P)

theorem w0_irqRunA : IrqRunA bst [] (bootS kb ib nc r now mt) := IrqRunA.empty

theorem w0_handlersActiveA : HandlersActiveA bst [] (bootS kb ib nc r now mt) := HandlersActiveA.empty

end w0

/-! ## `w1` true boot parent map `w1Par` (F1) -/

/-- **The true `w1` parent map** (Architect ruling F1): the three `cdt::insert` pairs in `init_root_thread`. -/
def w1Par (x : U64) : Option U64 :=
  if x = ts 0#u64 then some (rs 2)
  else if x = ts 1#u64 then some (rs 3)
  else if x = ts 2#u64 then some (rs 10)
  else none

private theorem ts0_ne_ts1 : ts 0#u64 ≠ ts 1#u64 := by decide
private theorem ts0_ne_ts2 : ts 0#u64 ≠ ts 2#u64 := by decide
private theorem ts1_ne_ts2 : ts 1#u64 ≠ ts 2#u64 := by decide

theorem w1Par_ts0 : w1Par (ts 0#u64) = some (rs 2) := rfl
theorem w1Par_ts1 : w1Par (ts 1#u64) = some (rs 3) := by unfold w1Par; rw [if_neg ts0_ne_ts1.symm, if_pos rfl]
theorem w1Par_ts2 : w1Par (ts 2#u64) = some (rs 10) := by
  unfold w1Par; rw [if_neg ts0_ne_ts2.symm, if_neg ts1_ne_ts2.symm, if_pos rfl]

theorem w1Par_rs {i : Nat} (hi : i < 8192) : w1Par (rs i) = none := by
  unfold w1Par
  rw [if_neg (rs_ne_ts hi (by simp)), if_neg (rs_ne_ts hi (by simp)), if_neg (rs_ne_ts hi (by simp))]

theorem w1Par_some_iff {y x : U64} :
    w1Par y = some x ↔ (y = ts 0#u64 ∧ x = rs 2) ∨ (y = ts 1#u64 ∧ x = rs 3) ∨ (y = ts 2#u64 ∧ x = rs 10) := by
  unfold w1Par
  by_cases h0 : y = ts 0#u64
  · subst h0; simp [ts0_ne_ts1, ts0_ne_ts2, eq_comm]
  · by_cases h1 : y = ts 1#u64
    · subst h1; simp [ts0_ne_ts1.symm, ts1_ne_ts2, eq_comm]
    · by_cases h2 : y = ts 2#u64
      · subst h2; simp [ts0_ne_ts2.symm, ts1_ne_ts2.symm, eq_comm]
      · simp [h0, h1, h2]

theorem w1Par_desc_iff {y x : U64} :
    Mdb.Desc w1Par y x ↔ (y = ts 0#u64 ∧ x = rs 2) ∨ (y = ts 1#u64 ∧ x = rs 3) ∨ (y = ts 2#u64 ∧ x = rs 10) := by
  constructor
  · intro h
    induction h with
    | single h1 => exact w1Par_some_iff.1 h1
    | tail _ h2 ih =>
      rcases ih with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rw [w1Par_rs (by omega)] at h2; cases h2
      · rw [w1Par_rs (by omega)] at h2; cases h2
      · rw [w1Par_rs (by omega)] at h2; cases h2
  · intro h; exact Relation.TransGen.single (w1Par_some_iff.2 h)

theorem w1_mdbOK_par {nc : Nat} (hnc : nc ≤ 128) : Mdb.MdbOK w1Par (w1G nc) where
  nodup := w1G_nodup hnc
  par_mem y x h := by
    rcases w1Par_some_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨w1G_mem.2 (Or.inl (by simp)), w1G_mem.2 (Or.inl (by simp))⟩
  seg ch hch A u B hsp := by
    simp only [w1G, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at hch
    rcases hch with (rfl | rfl | rfl) | ⟨i, hi, rfl⟩
    · -- `ch = [rs 2, ts 0]`
      rcases A with _ | ⟨a, A⟩
      · simp only [List.nil_append, List.cons.injEq] at hsp
        obtain ⟨rfl, rfl⟩ := hsp
        refine ⟨[ts 0#u64], [], rfl, fun v => ?_⟩
        rw [w1Par_desc_iff]
        have h23 : rs 2 ≠ rs 3 := fun e => by have := rs_inj (by omega) (by omega) e; omega
        have h210 : rs 2 ≠ rs 10 := fun e => by have := rs_inj (by omega) (by omega) e; omega
        simp [h23, h210]
      · rcases A with _ | ⟨a2, A⟩
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsp
          obtain ⟨-, rfl, rfl⟩ := hsp
          refine ⟨[], [], rfl, fun v => ?_⟩
          rw [w1Par_desc_iff]
          have h0 : ts 0#u64 ≠ rs 2 := (rs_ne_ts (by omega) (by simp)).symm
          have h1 : ts 0#u64 ≠ rs 3 := (rs_ne_ts (by omega) (by simp)).symm
          have h2 : ts 0#u64 ≠ rs 10 := (rs_ne_ts (by omega) (by simp)).symm
          simp [h0, h1, h2]
        · simp at hsp
    · -- `ch = [rs 3, ts 1]`
      rcases A with _ | ⟨a, A⟩
      · simp only [List.nil_append, List.cons.injEq] at hsp
        obtain ⟨rfl, rfl⟩ := hsp
        refine ⟨[ts 1#u64], [], rfl, fun v => ?_⟩
        rw [w1Par_desc_iff]
        have h32 : rs 3 ≠ rs 2 := fun e => by have := rs_inj (by omega) (by omega) e; omega
        have h310 : rs 3 ≠ rs 10 := fun e => by have := rs_inj (by omega) (by omega) e; omega
        simp [h32, h310]
      · rcases A with _ | ⟨a2, A⟩
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsp
          obtain ⟨-, rfl, rfl⟩ := hsp
          refine ⟨[], [], rfl, fun v => ?_⟩
          rw [w1Par_desc_iff]
          have h0 : ts 1#u64 ≠ rs 2 := (rs_ne_ts (by omega) (by simp)).symm
          have h1 : ts 1#u64 ≠ rs 3 := (rs_ne_ts (by omega) (by simp)).symm
          have h2 : ts 1#u64 ≠ rs 10 := (rs_ne_ts (by omega) (by simp)).symm
          simp [h0, h1, h2]
        · simp at hsp
    · -- `ch = [rs 10, ts 2]`
      rcases A with _ | ⟨a, A⟩
      · simp only [List.nil_append, List.cons.injEq] at hsp
        obtain ⟨rfl, rfl⟩ := hsp
        refine ⟨[ts 2#u64], [], rfl, fun v => ?_⟩
        rw [w1Par_desc_iff]
        have h102 : rs 10 ≠ rs 2 := fun e => by have := rs_inj (by omega) (by omega) e; omega
        have h103 : rs 10 ≠ rs 3 := fun e => by have := rs_inj (by omega) (by omega) e; omega
        simp [h102, h103]
      · rcases A with _ | ⟨a2, A⟩
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsp
          obtain ⟨-, rfl, rfl⟩ := hsp
          refine ⟨[], [], rfl, fun v => ?_⟩
          rw [w1Par_desc_iff]
          have h0 : ts 2#u64 ≠ rs 2 := (rs_ne_ts (by omega) (by simp)).symm
          have h1 : ts 2#u64 ≠ rs 3 := (rs_ne_ts (by omega) (by simp)).symm
          have h2 : ts 2#u64 ≠ rs 10 := (rs_ne_ts (by omega) (by simp)).symm
          simp [h0, h1, h2]
        · simp at hsp
    · -- `ch = [rs i]`, `i ∈ w1Single nc`
      obtain ⟨h1, -, h3, h4, h5⟩ := w1Single_mem.1 hi
      rcases A with _ | ⟨a, A⟩
      · simp only [List.nil_append, List.cons.injEq] at hsp
        obtain ⟨rfl, rfl⟩ := hsp
        refine ⟨[], [], rfl, fun v => ?_⟩
        rw [w1Par_desc_iff]
        have hi2 : rs i ≠ rs 2 := fun e => h3 (rs_inj (by omega) (by omega) e)
        have hi3 : rs i ≠ rs 3 := fun e => h4 (rs_inj (by omega) (by omega) e)
        have hi10 : rs i ≠ rs 10 := fun e => h5 (rs_inj (by omega) (by omega) e)
        simp [hi2, hi3, hi10]
      · simp at hsp

/-! ## Pure `capOf` helpers (independent of `BootLay1`) -/

private theorem rev_flag_true : ((bwv (3 * P48b) &&& 281474976710656#u64) != 0#u64) = true := by decide
private theorem rev_rt0_true : ((bwv (3 * P48b + RTb % P48b) &&& 281474976710656#u64) != 0#u64) = true := by decide
private theorem rev_rt1_true : ((bwv (3 * P48b + RTb % P48b + 32) &&& 281474976710656#u64) != 0#u64) = true := by decide
private theorem rev_rt2_true : ((bwv (3 * P48b + RTb % P48b + 64) &&& 281474976710656#u64) != 0#u64) = true := by decide

private theorem capOf_no_badged (nc i : Nat) : isBadgedA (capOf nc i) = false := by
  capsplit (simp [fixC, tailC, frC, isBadgedA])

private theorem capOf_no_irq (nc i : Nat) (j : U64) : capOf nc i ≠ .IrqHandler j := by
  capsplit (intro h; simp [fixC, tailC, frC] at h)

private theorem frame_small_bits : capability.FrameSize.Small.bits = ok 12#u64 := rfl

private theorem sraA_small_frame (ptr r1 r2 : U64) (d1 d2 m1 m2 e1 e2 : Bool) (a1 a2 v1 v2 : U64)
    (hno : ptr.val + 4095 < 2 ^ 64) :
    sraA (.Frame ptr .Small r1 d1 m1 e1 a1 v1) (.Frame ptr .Small r2 d2 m2 e2 a2 v2) = true := by
  apply sraA_of_eq
  unfold objects.same_region_as
  dsimp only
  simp only [frame_small_bits, mskA_eq 12#u64, lift, bind_ok, le_refl, ↓reduceIte, ge_iff_le]
  have hm : (mskA 12#u64).val = 4095 := by rw [mskA_val (by decide)]; decide
  have hle : ptr ≤ wa ptr (mskA 12#u64) := by
    change ptr.val ≤ (ptr.val + (mskA 12#u64).val) % 2 ^ 64
    rw [hm, Nat.mod_eq_of_lt hno]; omega
  simp [hle]

private theorem sraA_ut_self (p b i : U64) (d : Bool) (hb : b.val < 64)
    (hno : p.val + (2 ^ b.val - 1) < 2 ^ 64) :
    sraA (.Untyped p b i d) (.Untyped p b i d) = true := by
  rw [sraA_ut]
  have hp : physA (.Untyped p b i d) = true := by
    have h := physA_eq (.Untyped p b i d); simp only [objects.cap_is_physical] at h; exact (okinj h).symm
  have hptr : ptrA (.Untyped p b i d) = p := by
    have h := ptrA_eq (.Untyped p b i d); simp only [capability.Cap.ptr] at h; exact (okinj h).symm
  have hsz : sizeA (.Untyped p b i d) = b := by
    have h := sizeA_eq (.Untyped p b i d); simp only [objects.cap_size_bits] at h; exact (okinj h).symm
  have hm := mskA_val hb
  have hle : p ≤ wa p (mskA b) := by
    change p.val ≤ (p.val + (mskA b).val) % 2 ^ 64
    rw [hm, Nat.mod_eq_of_lt hno]; omega
  simp [hp, hptr, hsz, hle]

private theorem sraA_frC (p v : Nat) (hno : p % 2 ^ 64 + 4095 < 2 ^ 64) :
    sraA (frC p v) (frC p v) = true :=
  sraA_small_frame (bwv p) 3#u64 3#u64 false false true true false false 1#u64 1#u64 (bwv v) (bwv v) hno

private theorem capOf_self_sra (nc i : Nat) (hnc : nc ≤ 128) (h0 : cw0 nc i ≠ 0) :
    sraA (capOf nc i) (capOf nc i) = true := by
  have hnn : capOf nc i ≠ .Null := fun e => h0 ((capOf_null nc i).1 e)
  capsplit (first
    | exact absurd rfl hnn
    | exact absurd (capOf_big (by omega)) h0
    | (simp only [fixC, tailC]; exact sraA_frC _ _ (by omega))
    | (simp only [fixC, tailC]; exact sraA_ut_self _ _ _ _ (by decide) (by decide))
    | (apply sraA_of_eq; decide)
    | (apply sraA_of_eq; simp [objects.same_region_as, fixC, tailC, frC]))

/-! ## `w1` boot witnesses -/

section w1
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "OS1" => w1OS kb ib nc

/-- **`UtInvA` at `w1` with `w1Par`**. -/
theorem w1_utInvA_par : UtInvA bst OS1 w1Par S1 := by
  have h0 : UtInvA bst OS1 (fun _ => none) S1 := w1_utInvA P
  have hts0 : capA bst S1 (ts 0#u64) = capOf nc 2 := by
    have hc := cap_rt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 0#u64) (by simp)
    simpa [cap2] using hc
  have hts1 : capA bst S1 (ts 1#u64) = capOf nc 3 := by
    have hc := cap_rt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 1#u64) (by simp)
    simpa [cap3] using hc
  have hts2 : capA bst S1 (ts 2#u64) = bufC := by
    have hc := cap_rt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 2#u64) (by simp)
    simpa using hc
  refine ⟨h0.reg, fun x hx p b i d hcx y hd => ?_, h0.noov, h0.excl, h0.fib,
    (fun x hx p b i d hcx y hy hne hp hnd => by
      rcases h0.drange x hx p b i d hcx y hy hne hp hnd with h | h <;>
        (cases h with | single h1 => cases h1 | tail _ h1 => cases h1)),
    fun x y hd hu => ?_⟩
  · -- `x = rs (52 + nc)` cannot be `rs 2`, `rs 3`, or `rs 10`.
    obtain ⟨rfl, -⟩ := w1_ut P hx hcx
    have hnc := P.w0.nc128
    rcases w1Par_desc_iff.1 hd with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
      · have := rs_inj (by omega) (by omega) e; omega
  · -- `x ∈ {ts 0, ts 1, ts 2}`, none of which holds an `Untyped` cap.
    rcases w1Par_desc_iff.1 hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [hts0, cap2] at hu; cases hu
    · rw [hts1, cap3] at hu; cases hu
    · rw [hts2] at hu; cases hu

private theorem w1_cap_rs {i : Nat} (hi : i < 8192) : capA bst S1 (rs i) = capOf nc i :=
  cap_root P hi (rs_val hi)

private theorem w1_cap_ts0 : capA bst S1 (ts 0#u64) = capOf nc 2 := by
  have hc := cap_rt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 0#u64) (by simp)
  simpa [cap2] using hc

private theorem w1_cap_ts1 : capA bst S1 (ts 1#u64) = capOf nc 3 := by
  have hc := cap_rt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 1#u64) (by simp)
  simpa [cap3] using hc

private theorem w1_cap_ts2 : capA bst S1 (ts 2#u64) = bufC := by
  have hc := cap_rt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 2#u64) (by simp)
  simpa using hc

/-- **`TreeA` at `w1` with `w1Par`** (Architect ruling F1). -/
theorem w1_treeA_par : TreeA bst OS1 (w1G nc) w1Par S1 :=
  ⟨w1_mdbLk P, w1_mdbOK_par P.w0.nc128, w1_utInvA_par P⟩

private theorem w1_rev_rs {i : Nat} (hi : i < 8192) (hcw : cw0 nc i ≠ 0) : revA bst S1 (rs i) = true := by
  unfold revA
  rw [rs_md P hi (k := 24) rfl (by omega) (by omega)]
  unfold mdbR
  rw [if_neg (by omega)]
  by_cases h2 : i = 2
  · rw [if_pos h2]; exact rev_rt0_true
  · rw [if_neg h2]
    by_cases h3 : i = 3
    · rw [if_pos h3]; exact rev_rt1_true
    · rw [if_neg h3]
      by_cases h10 : i = 10
      · rw [if_pos h10]; exact rev_rt2_true
      · rw [if_neg h10]; exact rev_flag_true

private theorem w1_no_badged {y : U64} (hy : y ∈ OS1) : isBadgedA (capA bst S1 y) = false := by
  rcases w1_capS P hy with h | ⟨i, -, rfl, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h]
  · rfl
  · exact capOf_no_badged nc i
  · exact capOf_no_badged nc 2
  · exact capOf_no_badged nc 3
  · rfl
  · rfl

/-- No `w1` slot holds an `IrqHandler` cap. -/
theorem w1_no_irq {y : U64} (hy : y ∈ OS1) (j : U64) : capA bst S1 y ≠ .IrqHandler j := by
  rcases w1_capS P hy with h | ⟨i, -, rfl, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h]
  · intro e; cases e
  · exact capOf_no_irq nc i j
  · exact capOf_no_irq nc 2 j
  · exact capOf_no_irq nc 3 j
  · intro e; cases e
  · intro e; cases e

/-- No `w1` slot holds a `Zombie` cap. -/
theorem w1_no_zombie {y : U64} (hy : y ∈ OS1) (p zt n : U64) : capA bst S1 y ≠ .Zombie p zt n := by
  rcases w1_capS P hy with h | ⟨i, -, rfl, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h]
  · intro e; cases e
  · exact (rootK_of nc i).nz p zt n
  · exact (rootK_of nc 2).nz p zt n
  · exact (rootK_of nc 3).nz p zt n
  · exact rootK_buf.nz p zt n
  · intro e; cases e

/-- **`MdbInvA` at `w1` with `w1Par`**. -/
theorem w1_mdbInvA : MdbInvA bst (w1G nc) w1Par S1 := by
  have hnc := P.w0.nc128
  have hLk : MdbLk bst OS1 (w1G nc) S1 := w1_mdbLk P
  have hmemOS : ∀ x ∈ (w1G nc).flatten, x ∈ OS1 := fun x hx => ((hLk.members x).1 hx).1
  refine ⟨fun c p h => ?_, fun x y h => ?_, fun y hy hn x hx hnd => ?_, fun ch hch => ?_,
    fun y hy _ hb => ?_, fun x hx hu => ?_, fun x hx _ => ?_⟩
  · -- `orig`
    rcases w1Par_some_iff.1 h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact w1_rev_rs P (by omega) (cw0_2 nc)
    · exact w1_rev_rs P (by omega) (cw0_3 nc)
    · exact w1_rev_rs P (by omega) (cw0_10 nc)
  · -- `desc`
    rcases w1Par_desc_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold isPMA isPFA
      rw [w1_rev_rs P (by omega) (cw0_2 nc), w1_cap_rs P (by omega), w1_cap_ts0 P, cap2]
      have hs : sraA (capOf nc 2) (capOf nc 2) = true := capOf_self_sra nc 2 hnc (cw0_2 nc)
      rw [cap2] at hs
      simp [hs, isBadgedA]
    · unfold isPMA isPFA
      rw [w1_rev_rs P (by omega) (cw0_3 nc), w1_cap_rs P (by omega), w1_cap_ts1 P, cap3]
      have hs : sraA (capOf nc 3) (capOf nc 3) = true := capOf_self_sra nc 3 hnc (cw0_3 nc)
      rw [cap3] at hs
      simp [hs, isBadgedA]
    · unfold isPMA isPFA
      rw [w1_rev_rs P (by omega) (cw0_10 nc), w1_cap_rs P (by omega), w1_cap_ts2 P]
      have h10 : capOf nc 10 = (fixC 10).1 := capOf_lo (by omega)
      rw [h10]
      have hs : sraA (fixC 10).1 bufC = true := by
        simp only [fixC, frC, bufC]
        exact sraA_small_frame _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
      rw [hs]
      simp [fixC, frC, isBadgedA]
  · -- `after`: only `rs 2`, `rs 3`, `rs 10` have `NxA ≠ 0`, and each has `Desc w1Par (NxA y) y`!
    rcases w1G_mem.1 hy with hy6 | ⟨i, hi, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy6
      rcases hy6 with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [nx_2 P] at hnd
        rcases hx with rfl | hx
        · exact absurd (w1Par_desc_iff.2 (Or.inl ⟨rfl, rfl⟩)) hnd
        · exfalso; rcases w1Par_desc_iff.1 hx with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;>
            exact rs_ne_ts (by omega) (by simp) e
      · exact absurd (ts_nx P (by simp)) hn
      · rw [nx_3 P] at hnd
        rcases hx with rfl | hx
        · exact absurd (w1Par_desc_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))) hnd
        · exfalso; rcases w1Par_desc_iff.1 hx with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;>
            exact rs_ne_ts (by omega) (by simp) e
      · exact absurd (ts_nx P (by simp)) hn
      · rw [nx_10 P] at hnd
        rcases hx with rfl | hx
        · exact absurd (w1Par_desc_iff.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))) hnd
        · exfalso; rcases w1Par_desc_iff.1 hx with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;>
            exact rs_ne_ts (by omega) (by simp) e
      · exact absurd (ts_nx P (by simp)) hn
    · exact absurd (nx_single P hi) hn
  · -- `chunk`: every chain has length ≤ 2, so `ChunkL` is trivially true.
    have hlen := w1G_len ch hch
    rcases ch with _ | ⟨a, _ | ⟨b, _ | ⟨c, L⟩⟩⟩
    · trivial
    · exact ⟨trivial, trivial⟩
    · simp [Mdb.ChunkL, Mdb.CA]
    · simp at hlen
  · -- `badges`: no badged cap in `w1`.
    rw [w1_no_badged P (hmemOS y hy)] at hb; cases hb
  · -- `utrev`: only `rs (52 + nc)` holds `Untyped`.
    have hxu : ∃ p b j d, capA bst S1 x = .Untyped p b j d := by
      cases hc : capA bst S1 x <;> rw [hc] at hu <;> try cases hu
      exact ⟨_, _, _, _, rfl⟩
    obtain ⟨p, b, j, d, hc⟩ := hxu
    obtain ⟨rfl, -⟩ := w1_ut P (hmemOS x hx) hc
    have hcw : cw0 nc (52 + nc) ≠ 0 := by
      intro h0
      have e := (capOf_null nc (52 + nc)).2 h0
      rw [w1_cap_rs P (by omega), e] at hc; cases hc
    exact w1_rev_rs P (by omega) hcw
  · -- `self`
    unfold srMA
    rcases w1G_mem.1 hx with hx6 | ⟨i, hi, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx6
      rcases hx6 with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [w1_cap_rs P (by omega)]; exact capOf_self_sra nc 2 hnc (cw0_2 nc)
      · rw [w1_cap_ts0 P]; exact capOf_self_sra nc 2 hnc (cw0_2 nc)
      · rw [w1_cap_rs P (by omega)]; exact capOf_self_sra nc 3 hnc (cw0_3 nc)
      · rw [w1_cap_ts1 P]; exact capOf_self_sra nc 3 hnc (cw0_3 nc)
      · rw [w1_cap_rs P (by omega)]; exact capOf_self_sra nc 10 hnc (cw0_10 nc)
      · rw [w1_cap_ts2 P]; simp only [bufC]; exact sraA_small_frame _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
    · obtain ⟨h1, h2, -⟩ := w1Single_mem.1 hi
      rw [w1_cap_rs P (by omega)]
      exact capOf_self_sra nc i hnc h2

/-- **`ParentAdjA` at `w1` with `w1Par`**. -/
theorem w1_parentAdjA : ParentAdjA bst (w1G nc) w1Par S1 := (w1_mdbInvA P).parentAdj

/-- **`DelInvP1` at `w1`** (any `(isTcb, isCnode)`). -/
theorem w1_delInvP1 (isTcb : U64 → Prop) (isCnode : U64 → Nat → Prop) : DelInvP1 bst isTcb isCnode OS1 S1 :=
  DelInvP1.of_no_zombie fun y hy p zt n => w1_no_zombie P hy p zt n

/-- **`IrqRunA` at `w1`**. -/
theorem w1_irqRunA : IrqRunA bst (w1G nc) S1 := by
  have hLk : MdbLk bst OS1 (w1G nc) S1 := w1_mdbLk P
  exact IrqRunA.of_no_irq fun y hy i => w1_no_irq P ((hLk.members y).1 hy).1 i

/-- **`HandlersActiveA` at `w1`**. -/
theorem w1_handlersActiveA : HandlersActiveA bst (w1G nc) S1 := by
  have hLk : MdbLk bst OS1 (w1G nc) S1 := w1_mdbLk P
  exact HandlersActiveA.of_no_irq fun y hy i => w1_no_irq P ((hLk.members y).1 hy).1 i

end w1

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
