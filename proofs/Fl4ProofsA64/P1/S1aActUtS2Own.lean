import Fl4ProofsA64.P1.S1aEntryW20S2Dec
import Fl4ProofsA64.P3.A64WitUtMsgA
import Fl4ProofsA64.P1.S1aR2RetypeFrame

/-!
P1 (aarch64, Wave 32 slot 4, S2 instance 1): **every table word of the boot footprint `w1Pt` is owned at the Retype state** (`ut_hown`).

`untyped.decode.vsKeep` (S1aActUtGrowTy) keeps every `VsR` word of a Retype under the case fact `hown`: each `PtW Pt` word lies in an object held by a live range-keyed cap or is a kernel table.
`hown` is not a chain invariant (deleting the last cap to a table leaves the table in the ghost set), but at the concrete state it holds:
the five pages of `w1Pt` (the VSpace root, the ASID pool and the three page tables) are the 4 KiB `other 12` objects of `w1H`, and the root CNode's slots 3, 6, 17, 18, 19 hold
the `Pml4`, `AsidPool` and three `PageTable` caps naming them (`BootW1.fixC`, `tailC`).

* **`w1H_page_other`**: a root-block page other than the TCB's is an `other 12` object of `w1H`;
* **`ut_hown`**: at `witSuN mn mu r wNow mt sl uw` (any message `c0`, here the Retype message) every `PtW w1Pt` word is `S1aRetypeWordOwner` (kernel tables `Kt = ∅`).

No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
local notation "H1" => w1H KB IB 1

variable {mn mu r mt sl : U64} {uw : U64 → U64}

/-- **A root-block page other than the TCB's is an `other 12` object of `w1H`.** -/
theorem w1H_page_other {j : Nat} (h1 : 64 ≤ j) (h2 : j < 104) (hne : RRb + 4096 * j ≠ RTb) :
    (H1) (bwv (RRb + 4096 * j)) = some (.other 12) := by
  have v : (bwv (RRb + 4096 * j)).val = RRb + 4096 * j := bwv_val (by omega)
  unfold w1H
  rw [if_neg (by rw [v]; omega), if_neg (by rw [v]; exact hne)]
  exact if_pos ⟨j, h1, h2, v⟩

set_option maxHeartbeats 8000000 in
/-- **Every table word of `w1Pt` is owned at the Retype state** (module docstring). -/
theorem ut_hown :
    ∀ b, PtW w1Pt b → S1aRetypeWordOwner bst (H1) (w1OS KB IB 1) ∅ (witSuN mn mu r wNow mt sl uw) b := by
  rintro b ⟨p, hp, o, ho, h8, rfl⟩
  have key : ∀ (j i : Nat), p.val = RRb + 4096 * j → 64 ≤ j → j < 104 → RRb + 4096 * j ≠ RTb → i < 8192 →
      RngKeyA (capOf 1 i) → ptrA (capOf 1 i) = p →
      S1aRetypeWordOwner bst (H1) (w1OS KB IB 1) ∅ (witSuN mn mu r wNow mt sl uw) (wa p o) := by
    intro j i hpj hj1 hj2 hne hi hkey hptr
    have hpe : p = bwv (RRb + 4096 * j) := UScalar.eq_of_val_eq (by rw [hpj, bwv_val (by omega)])
    have obj : (H1) p = some (.other 12) := by rw [hpe]; exact w1H_page_other hj1 hj2 hne
    have hv : (wa p o).val = p.val + o.val := wadd_val (by omega)
    refine ⟨p, .other 12, obj, ?_, Or.inr ⟨bwv (RRb + 32 * i), Or.inr ⟨i, hi, bwv_val (by omega)⟩, ?_, ?_⟩⟩
    · unfold InObj
      simp only [HKind.bits]
      omega
    · rw [capS2_rs (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) hi
        (bwv_val (by omega))]
      exact hkey
    · rw [capS2_rs (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) hi
        (bwv_val (by omega))]
      exact hptr
  rcases hp with h | h | h | h | h
  · have hpe : p = bwv VSb := UScalar.eq_of_val_eq (by rw [h, bwv_val (by norm_num)])
    exact key 96 3 (by rw [h] <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (show RngKeyA (capability.Cap.Pml4 (bwv VSb) true 1#u64) from RngKeyA.pml4 _ _ _)
      (by show ptrA (capability.Cap.Pml4 (bwv VSb) true 1#u64) = p; rw [ptrA_pml4]; exact hpe.symm)
  · have hpe : p = bwv PLb := UScalar.eq_of_val_eq (by rw [h, bwv_val (by norm_num)])
    exact key 97 6 (by rw [h] <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (show RngKeyA (capability.Cap.AsidPool (bwv PLb) 0#u64) from RngKeyA.ap _ _)
      (by show ptrA (capability.Cap.AsidPool (bwv PLb) 0#u64) = p; rw [ptrA_ap]; exact hpe.symm)
  · have hpe : p = bwv L1b := UScalar.eq_of_val_eq (by rw [h, bwv_val (by norm_num)])
    exact key 101 17 (by rw [h] <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (show RngKeyA (capability.Cap.PageTable (bwv L1b) true 1#u64 0#u64) from RngKeyA.pt _ _ _ _)
      (by show ptrA (capability.Cap.PageTable (bwv L1b) true 1#u64 0#u64) = p; rw [ptrA_pt]; exact hpe.symm)
  · have hpe : p = bwv L2b := UScalar.eq_of_val_eq (by rw [h, bwv_val (by norm_num)])
    exact key 102 18 (by rw [h] <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (show RngKeyA (capability.Cap.PageTable (bwv L2b) true 1#u64 0#u64) from RngKeyA.pt _ _ _ _)
      (by show ptrA (capability.Cap.PageTable (bwv L2b) true 1#u64 0#u64) = p; rw [ptrA_pt]; exact hpe.symm)
  · have hpe : p = bwv L3b := UScalar.eq_of_val_eq (by rw [h, bwv_val (by norm_num)])
    exact key 103 19 (by rw [h] <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (show RngKeyA (capability.Cap.PageTable (bwv L3b) true 1#u64 (bwv 4194304)) from RngKeyA.pt _ _ _ _)
      (by show ptrA (capability.Cap.PageTable (bwv L3b) true 1#u64 (bwv 4194304)) = p; rw [ptrA_pt]; exact hpe.symm)

/-- **Every TCB of `w1H` lies off the RAM untyped `[UTb, UTb + 2^20)`** (`hresT` of `untyped.decode.growChain`, any `dev`, any `sb = 20`). -/
theorem ut_hresT : ∀ t ∈ (H1).tcbs, t.val + 4096 ≤ UTb ∨ UTb + 2 ^ (20#u64).val ≤ t.val := by
  intro t ht
  rcases w1_tcbV lay1 ht with h | h
  · left; omega
  · left; omega

/-- **`hresV` at `S2`: no VCPU** (`Vc = ∅`). -/
theorem ut_hresV : ∀ v ∈ (∅ : Set U64), v.val + 4096 ≤ UTb ∨ UTb + 2 ^ (20#u64).val ≤ v.val :=
  fun v hv => hv.elim

end

end Fl4ProofsA64.P3.Wit
