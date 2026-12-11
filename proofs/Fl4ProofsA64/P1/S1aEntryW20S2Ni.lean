/-
P1 (aarch64, A64-P1 Wave-20 slot 1, part 1): **`hNI` for the root CNode cap** (prefix `s2ni_`).

`SnDecC`'s last conjunct (`S1aCnVC`): a CNode cap's target lookup returns no IRQ-node slot (`IslN`). At the root-task state the only CNode cap is the root
CNode cap `RC = CNode RRb 13 51 0` (`BootW1.fixC`), so every walk of `RC` stays in the root CNode's window `[RRb, RRb + 8192 * 32)`, which is disjoint
from the IRQ node's slots `KB + 43232 + 32 i` (`i < 5376`).

* **`capOf_cn`**: a CNode cap in a root CNode slot `k < 8192` is `RC` (`p = RRb`, radix 13).
* **`w20_hNI`**: at any state `s` with kernel base `KB` whose root CNode slots read as `capOf 1 k` (`hc`; `capS2_rs` at `S2`),
  `lookup_target_slot s RC i d` is `ok` with a slot outside the IRQ node, for every `i d` (totality from P0, the window from `rab_loop_slot`).

Named premises: none beyond the explicit state hypotheses `hk` / `hc` (both hold at `S2`). New file only.
-/
import Fl4ProofsA64.P3.A64WitReadA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64

/-- **A CNode cap in a root CNode slot is the root CNode cap's pointer and radix.** -/
theorem capOf_cn {k : Nat} {p r gs g : U64} (hk : k < 8192) (h : capOf 1 k = .CNode p r gs g) :
    p = bwv RRb ∧ r = 13#u64 := by
  unfold capOf at h
  by_cases h1 : k < 16
  · rw [slotC_lo h1] at h
    interval_cases k <;> simp [fixC, frC] at h <;> exact ⟨h.1.symm, h.2.1.symm⟩
  by_cases h2 : k < 16 + 1
  · rw [slotC_sch (by omega) h2] at h
    simp at h
  rw [slotC_hi (by omega)] at h
  generalize k - (16 + 1) = j at h
  by_cases h3 : j < 37
  · interval_cases j <;> simp [tailC, frC] at h
  · rw [tailC_big (by omega)] at h
    simp at h

theorem mask13 : cspace.mask 13#u64 = ok 8191#u64 := by
  have a : (13#u64 : U64) &&& 63#u64 = 13#u64 := by rfl
  have b : (1#u64 : U64) <<< (13#u64 : U64) = ok 8192#u64 := by rfl
  unfold cspace.mask
  rw [if_neg (by scalar_tac)]
  simp only [lift, bind_ok, a]
  rw [b, bind_ok]
  rfl

theorem and8191_lt (x : U64) : (x &&& 8191#u64).val < 8192 := by
  rw [UScalar.val_and]
  have : (8191#u64 : U64).val = 2 ^ 13 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem cnSlot_val (k : U64) (hk : k.val < 8192) : (cnSlot (bwv RRb) k).val = RRb + 32 * k.val := by
  have z : layout.cte.SIZE.val = 32 := by simp [layout.cte.SIZE]
  have sz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
  unfold cnSlot
  rw [wa_valm, core.num.U64.wrapping_mul_val_eq, vRR, z, sz]
  have h1 : k.val * 32 % 2 ^ 64 = k.val * 32 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have h2 : (RRb + k.val * 32) % 2 ^ 64 = RRb + k.val * 32 := Nat.mod_eq_of_lt (by omega)
  omega

theorem irq_val (i : U64) (hi : i.val < 5376) : (irqSlotA KB i).val = KBn + 43232 + 32 * i.val := by
  unfold irqSlotA
  have h32 : (32#u64 : U64).val = 32 := rfl
  have h4 : (43232#u64 : U64).val = 43232 := rfl
  have sz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
  rw [wa_valm, wa_valm, core.num.U64.wrapping_mul_val_eq, kbv, h32, h4, sz]
  omega

variable {r now mt sl : U64} {uw : U64 → U64}

/-- **`hNI` for the root CNode cap** (module docstring). -/
theorem w20_hNI (s : BS) (hk : bL.ksb s = KB)
    (hc : ∀ (x : U64) (k : Nat), k < 8192 → x.val = RRb + 32 * k → capA bst s x = capOf 1 k) (i d : U64) :
    cspace.lookup_target_slot bst s RC i d ⦃ x => ∀ y, x = .Ok y → ¬ IslN (bL.ksb s) y ⦄ := by
  obtain ⟨v, hv, -⟩ := spec_ex_fd (Fl4ProofsA64.P0.cspace.lookup_target_slot.p0 bst s RC i d bstTotal)
  rw [hv]
  refine (WP.spec_ok _).2 fun y hy => ?_
  -- the found slot lies in the root CNode window
  have win : ∃ k : Nat, k < 8192 ∧ y.val = RRb + 32 * k := by
    unfold cspace.lookup_target_slot cspace.lookup_slot_for_cnode_op at hv
    simp only [bind_ok, if_true] at hv
    rw [hy] at hv
    split at hv
    · simp at hv
    split at hv
    · simp at hv
    obtain ⟨res, hres, hk2⟩ := bind_eq_ok hv
    cases res with
    | Err lf => simp at hk2
    | Ok r1 =>
      simp only at hk2
      split at hk2
      · simp at hk2
      have e : r1.slot = y := by
        have := ok_inj_ff hk2
        injection this
      obtain ⟨p, r, m, x, hCr, hm, hs⟩ := rab_loop_slot bst (s := s) (cptr := i)
        (fun p r => p = bwv RRb ∧ r = 13#u64)
        (fun p r m x p' r' gs' g' C hm hcap => by
          obtain ⟨rfl, rfl⟩ := C
          rw [mask13] at hm
          have hm' := ok_inj_ff hm
          subst hm'
          rw [capA_eq] at hcap
          have hcap' := ok_inj_ff hcap
          have hl := and8191_lt x
          have := hc (cnSlot (bwv RRb) (x &&& 8191#u64)) (x &&& 8191#u64).val hl (cnSlot_val _ (by omega))
          rw [this] at hcap'
          exact capOf_cn hl hcap')
        66 RC d 65#u64 r1 (by simp) (fun p r gs g e => by injection e with e1 e2; exact ⟨e1.symm, e2.symm⟩) hres
      obtain ⟨rfl, rfl⟩ := hCr
      rw [mask13] at hm
      have hm' := ok_inj_ff hm
      subst hm'
      have hl := and8191_lt x
      refine ⟨(x &&& 8191#u64).val, hl, ?_⟩
      rw [← e, hs]
      exact cnSlot_val _ (by omega)
  obtain ⟨k, hkl, hyv⟩ := win
  rintro ⟨j, hj, hjy⟩
  rw [hk] at hjy
  rw [hjy, irq_val j hj] at hyv
  omega

end

end Fl4ProofsA64.P3.Wit
