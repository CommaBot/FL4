/-
P1 (aarch64, A64-S1A gen 26): **S1aVsUnm's `VsLk` at the boot witness `w1`**, with and without the kernel table
`kt` of S1aBootK (over A64-Boot's definitions only; no Boot file edited).

* **`capOf_vs`** (BootMdb1's `capsplit`, as S1aBootW1's `capOf_ptK`): no root CNode slot holds an unmapped
  `PageTable` / level-0 `Ept` cap, and every table a root CNode cap names is a page of `w1Pt`; **`w1_capV`** the same
  for every `w1` slot (`w1_capS`).
* **`w1_backed`**: the four tables of `w1Tb` are backed by mapped caps (root slot 3 the `Pml4` of the VSpace root,
  slots `16 + nc … 18 + nc` the mapped `PageTable`s `L1`, `L2`, `L3`).
* **`w1_vsLk`**: `VsLk` at `w1` with `Kt = ∅` and no Stage-2 objects (`Te = ∅`); **`w1K_vsLk`**: with `Kt = {kt}`
  over S1aBootK's `w1K_vs` table set `insert kt w1Tb` (levels with `kt` at 1): `kt` is reachable only through kernel
  TTBR1 copies and named by no cap.
* (gen 27) **`w1Tb_h`**: the four `w1Tb` tables are `other 12` objects of `w1H` (BootW1Items' `w1_pt`), giving
  `VsLk.vh` at both witnesses (`KtH`'s `Heap.add_of_not` off `kt`).

Named premises: none. Case facts: none.
-/
import Fl4ProofsA64.P1.S1aVsUnm
import Fl4ProofsA64.P1.S1aBootK
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST
namespace BootWit

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **No root CNode slot holds an unmapped VSpace cap, and the tables its caps name are `w1Pt` pages.** -/
theorem capOf_vs (nc i : Nat) :
    (∀ p n, ¬ UnmCap (capOf nc i) p n) ∧ ∀ t, NamesV (capOf nc i) t → t ∈ w1Pt := by
  capsplit (refine ⟨fun p n h => ?_, fun t h => ?_⟩ <;>
    first
    | (rcases h with ⟨-, a, v, h⟩ | ⟨-, a, v, h⟩ <;> cases h; done)
    | (rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨m, a, h⟩ | ⟨R, m, a, h, -⟩ | ⟨l, m, a, v, h⟩ <;> cases h <;>
        first | exact Or.inl vVS | exact w1Pt_l1 | exact w1Pt_l2 | exact w1Pt_l3))

section w1
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "OS1" => w1OS kb ib nc

omit P in
/-- (gen 27) **The `w1Tb` tables are `other 12` objects of `w1H`** (BootW1Items' `w1_pt`). -/
theorem w1Tb_h {t : U64} (ht : t ∈ w1Tb) : w1H kb ib nc t = some (.other 12) := by
  rcases ht with e | e | e | e
  · exact w1_pt t (Or.inl e)
  · exact w1_pt t (Or.inr (Or.inr (Or.inl e)))
  · exact w1_pt t (Or.inr (Or.inr (Or.inr (Or.inl e))))
  · exact w1_pt t (Or.inr (Or.inr (Or.inr (Or.inr e))))

omit P in
/-- A cap that is no `PageTable`, `Pml4`, `HighVSpace` or `Ept` cap names no table. -/
theorem vs_triv (c : capability.Cap) (h1 : ∀ t m a v, c ≠ .PageTable t m a v) (h2 : ∀ t m a, c ≠ .Pml4 t m a)
    (h3 : ∀ t m a, c ≠ .HighVSpace t m a) (h4 : ∀ t l m a v, c ≠ .Ept t l m a v) :
    (∀ p n, ¬ UnmCap c p n) ∧ ∀ t, NamesV c t → t ∈ w1Pt := by
  refine ⟨fun p n h => ?_, fun t h => ?_⟩
  · rcases h with ⟨-, a, v, h⟩ | ⟨-, a, v, h⟩
    · exact h1 _ _ _ _ h
    · exact h4 _ _ _ _ _ h
  · rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨m, a, h⟩ | ⟨R, m, a, h, -⟩ | ⟨l, m, a, v, h⟩
    · exact absurd h (h1 _ _ _ _)
    · exact absurd h (h2 _ _ _)
    · exact absurd h (h3 _ _ _)
    · exact absurd h (h3 _ _ _)
    · exact absurd h (h4 _ _ _ _ _)

/-- **Every `w1` slot: no unmapped VSpace cap, named tables in `w1Pt`.** -/
theorem w1_capV {y : U64} (hy : y ∈ OS1) :
    (∀ p n, ¬ UnmCap (capA bst S1 y) p n) ∧ ∀ t, NamesV (capA bst S1 y) t → t ∈ w1Pt := by
  rcases w1_capS P hy with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h]
  · exact vs_triv _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)
  · exact capOf_vs nc i
  · exact capOf_vs nc 2
  · exact capOf_vs nc 3
  · exact vs_triv _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)
  · exact vs_triv _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)

/-- A root CNode slot `i` and its cap. -/
theorem w1_slotCap {i : Nat} (hi : i < 8192) :
    bwv (RRb + 32 * i) ∈ OS1 ∧ capA bst S1 (bwv (RRb + 32 * i)) = capOf nc i :=
  ⟨slot_os hi, cap_root P hi (slotN hi)⟩

omit P in
theorem capOf_tail (k : Nat) : capOf nc (16 + nc + k) = (tailC k).1 := by
  unfold capOf; rw [slotC_hi (by omega), show 16 + nc + k - (16 + nc) = k by omega]

/-- **The four `w1Tb` tables are backed by mapped caps** (module docstring). -/
theorem w1_backed {t : U64} (ht : t ∈ w1Tb) : ∃ y ∈ OS1, MapV (capA bst S1 y) t := by
  have h128 := P.w0.nc128
  have hpe : ∀ {n : Nat}, t.val = n → n < 2 ^ 64 → t = bwv n := fun e h => UScalar.eq_of_val_eq (by rw [e, wv h])
  rcases ht with e | e | e | e
  · obtain rfl := hpe e (by norm_num)
    obtain ⟨hy, hc⟩ := w1_slotCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 3) (by omega)
    exact ⟨_, hy, by rw [hc, cap3]; exact Or.inr (Or.inl ⟨1#u64, rfl⟩)⟩
  · obtain rfl := hpe e (by norm_num)
    obtain ⟨hy, hc⟩ := w1_slotCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 16 + nc + 0)
      (by omega)
    exact ⟨_, hy, by rw [hc, capOf_tail]; exact Or.inl ⟨1#u64, 0#u64, rfl⟩⟩
  · obtain rfl := hpe e (by norm_num)
    obtain ⟨hy, hc⟩ := w1_slotCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 16 + nc + 1)
      (by omega)
    exact ⟨_, hy, by rw [hc, capOf_tail]; exact Or.inl ⟨1#u64, 0#u64, rfl⟩⟩
  · obtain rfl := hpe e (by norm_num)
    obtain ⟨hy, hc⟩ := w1_slotCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 16 + nc + 2)
      (by omega)
    exact ⟨_, hy, by rw [hc, capOf_tail]; exact Or.inl ⟨1#u64, bwv 4194304, rfl⟩⟩

/-- **`VsLk` at `w1`** (module docstring; no kernel table, no Stage-2 object). -/
theorem w1_vsLk (Re bits : U64 → Nat) :
    VsLk bst (w1H kb ib nc) OS1 (PoolSet bst Set.univ S1) w1Tb ∅ ∅ w1Lv Re bits S1 where
  bk1 t hr ht _ := w1_backed P ht
  bk2 t _ ht := absurd ht (by simp)
  kt t ht := absurd ht (by simp)
  ex x hx _ _ p n hu := absurd hu ((w1_capV P hx).1 p n)
  zr x hx p n hu := absurd hu ((w1_capV P hx).1 p n)
  vh := ⟨fun x hx p n hu => absurd hu ((w1_capV P hx).1 p n), fun t _ ht _ => Or.inl (w1Tb_h ht),
    fun t _ ht => absurd ht (by simp)⟩

/-- **`VsLk` at `w1` with the kernel table `kt`** (module docstring). -/
theorem w1K_vsLk (Re bits : U64 → Nat) :
    VsLk bst (KtH (w1H kb ib nc) {bwv KTb}) OS1 (PoolSet bst Set.univ S1) (insert (bwv KTb) w1Tb) ∅ {bwv KTb}
      (Function.update w1Lv (bwv KTb) 1) Re bits S1 where
  bk1 t hr ht hk := by
    rcases ht with rfl | ht
    · exact absurd rfl hk
    · exact w1_backed P ht
  bk2 t _ ht := absurd ht (by simp)
  kt t ht y hy hn := by
    have := (w1_capV P hy).2 t hn
    rw [Set.mem_singleton_iff.1 ht] at this
    rcases this with e | e | e | e | e <;> rw [vKT] at e <;> norm_num at e
  ex x hx _ _ p n hu := absurd hu ((w1_capV P hx).1 p n)
  zr x hx p n hu := absurd hu ((w1_capV P hx).1 p n)
  vh := ⟨fun x hx p n hu => absurd hu ((w1_capV P hx).1 p n), fun t _ ht hk => by
      rcases ht with rfl | ht
      · exact absurd rfl hk
      · exact Or.inl ((Heap.add_of_not (N := (· ∈ ({bwv KTb} : Set U64))) (kd := .other 12) hk).trans (w1Tb_h ht)),
    fun t _ ht => absurd ht (by simp)⟩

end w1

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
