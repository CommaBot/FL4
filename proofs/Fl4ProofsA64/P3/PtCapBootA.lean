/-
P3 (aarch64, A64-P3 S3 gen 29, ruling 00:45Z item 3): **`PtCapInA` (`P3/FinKeepA`) at the boot witnesses `w0` and
`w1`** (x86 `EptCore.capTbl` at `JBootCs.w0` / `JBoot1Cs.w1`).

* `w0`: every relation slot is null (`boot_null`), so no slot holds a mapped page-table cap: **`ptCapIn_w0A`**, at
  the concrete layout **`ptCapIn_w0A_ex`** (the `Z` and memory of `boot_jEntA_ex`).
* `w1`: the only mapped page-table caps are the root CNode's tail slots 0–2, the root task's level-1 / -2 / -3 tables
  (`capOf_ptA`: their pointers are `L1b`, `L2b`, `L3b`), which are `w1Tb` tables at depth 1, 2, 3 (`lvL1` …):
  **`ptCapIn_w1A`**, at the concrete layout **`ptCapIn_w1A_ex`** (the `Z` and memory of `w1_jEntA_ex`).

No named premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.FinBootA
import Fl4ProofsA64.P3.BootAddrA
import Fl4ProofsA64.P3.FinKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

/-! ## `w0` -/

section w0
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {kb ib now : U64} {nc : Nat}

/-- **`PtCapInA` at `w0`** (module docstring). -/
theorem ptCapIn_w0A {s : S} (hL : BootLayA ib nc) (hW : BootWordsA st s kb ib now nc) :
    PtCapInA (bootZA kb ib nc) (L.mem s) := by
  intro y hy ptr asid va e
  rw [boot_null hL hW hy] at e
  cases e

end w0

/-- **`PtCapInA` at A64-Boot's concrete `w0`** (the ghosts and memory of `boot_jEntA_ex`). -/
theorem ptCapIn_w0A_ex (r now mt : U64) :
    PtCapInA (bootZA 18446603337294938112#u64 18446603338368679936#u64 128) (bL.mem (bootS 18446603337294938112#u64 18446603338368679936#u64 128 r now mt)) := by
  have hi : (18446603338368679936#u64 : U64).val = 18446603338368679936 := by simp
  have hk : (18446603337294938112#u64 : U64).val = 18446603337294938112 := by simp
  exact ptCapIn_w0A (bootLayA_of bootLayC_ex (Or.inl (by rw [hi]; omega)))
    (bootWordsA_w0 (r := r) (mt := mt) bootLayC_ex (Or.inl (by rw [hi]; omega)) (Or.inl (by rw [hk]; omega)))

/-! ## `w1` -/

/-- **The mapped page-table caps of the root CNode name the root task's level-1 / -2 / -3 tables.** -/
theorem capOf_ptA {nc i : Nat} {ptr asid va : U64} (e : capOf nc i = .PageTable ptr true asid va) :
    ptr = bwv L1b ∨ ptr = bwv L2b ∨ ptr = bwv L3b := by
  unfold capOf at e
  by_cases h1 : i < 16
  · rw [slotC_lo h1] at e
    unfold fixC at e
    split_ifs at e <;> first | cases e | simp [frC] at e
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2] at e; cases e
  rw [slotC_hi (by omega)] at e
  unfold tailC at e
  split_ifs at e <;> first
    | (cases e; first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    | cases e
    | simp [frC] at e

/-- The three tables are `w1Tb` tables below the root. -/
theorem w1_ptTabA {ptr : U64} (h : ptr = bwv L1b ∨ ptr = bwv L2b ∨ ptr = bwv L3b) :
    ptr ∈ w1Tb ∧ 1 ≤ w1Lv ptr := by
  rcases h with rfl | rfl | rfl
  · exact ⟨Or.inr (Or.inl vL1), by rw [lvL1 vL1]⟩
  · exact ⟨Or.inr (Or.inr (Or.inl vL2)), by rw [lvL2 vL2]; omega⟩
  · exact ⟨Or.inr (Or.inr (Or.inr vL3)), by rw [lvL3 vL3]; omega⟩

section w1
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

/-- **`PtCapInA` at `w1`** (module docstring). -/
theorem ptCapIn_w1A (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    PtCapInA (w1ZA kb ib nc) (bL.mem (w1S kb ib nc r now mt sl uw)) := by
  intro y hy ptr asid va e
  have hy' : y ∈ w1OS kb ib nc := by rw [← w1OS_eqA hL hK P]; exact hy
  change capA bst (w1S kb ib nc r now mt sl uw) y = _ at e
  refine Or.inl (w1_ptTabA ?_)
  rcases w1_capS P hy' with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨i, -, -, -, h⟩ <;> rw [h] at e
  · cases e
  · exact capOf_ptA e
  · exact capOf_ptA e
  · exact capOf_ptA e
  · cases e
  · cases e

end w1

/-- **`PtCapInA` at A64-Boot's concrete `w1`** (the ghosts and memory of `w1_jEntA_ex`). -/
theorem ptCapIn_w1A_ex (r now mt sl : U64) (uw : U64 → U64) :
    PtCapInA (w1ZA 18446603337294938112#u64 18446603338368679936#u64 128)
      (bL.mem (w1S 18446603337294938112#u64 18446603338368679936#u64 128 r now mt sl uw)) := by
  have hi : (18446603338368679936#u64 : U64).val = 18446603338368679936 := by simp
  have hk : (18446603337294938112#u64 : U64).val = 18446603337294938112 := by simp
  have P := bootLay1C_ex
  exact ptCapIn_w1A (bootLayA_of P.w0 (Or.inl (by rw [hi]; omega))) (bootKsA_of P.w0 (Or.inl (by rw [hk]; omega))) P

end

end Fl4ProofsA64.P3
