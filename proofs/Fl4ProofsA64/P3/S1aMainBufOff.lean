import Fl4ProofsA64.P3.S1aMainSeg4
import Fl4ProofsA64.P3.S1aMainOldBoot

/-!
P3 (aarch64, W36 slot 5, for slot 4): **the root thread's IPC buffer page is off every region the main line reads, on the boot parameters**.
* `bufOff_boot`: any word of the page `IPb` is `BufOff` at `mainBootP t sl`, for `t` in the RAM untyped past its first 128 bytes, on core 0 with the boot kernel base;
* `bufOff_bl4`: the three extra-cap words of step 4 (`UsrApart.off`).
Premises: hypotheses only (boot numbers). No [P]/[S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

theorem bufOff_boot {t sl b : U64} {y : BS} (hk : bL.ksb y = KB) (hc : bL.cpu y = 0#u64) (ht : UTb + 128 ≤ t.val)
    (h1 : IPb ≤ b.val) (h2 : b.val < IPb + 4096) : BufOff (mainBootP t sl) y b := by
  have eR : (bwv RTb).val = RTb := bwv_val (by norm_num)
  have eU : (bwv UTb).val = UTb := bwv_val (by norm_num)
  have eS : (bwv SCb).val = SCb := bwv_val (by norm_num)
  have eC : (bwv RRb).val = RRb := bwv_val (by norm_num)
  have eI : (bwv (IB : U64).val).val = IBn := by rw [bwv_val (by rw [ibv]; norm_num), ibv]
  refine { r := ?_, t := ?_, idl := ?_, sc := ?_, rsc := ?_, cn := ?_, node := ?_, dt := ?_, cd := ?_ }
  · show b.val < (bwv RTb).val ∨ _
    rw [eR]; omega
  · show b.val < t.val ∨ _
    omega
  · show b.val < (bwv (IB : U64).val).val ∨ (bwv (IB : U64).val).val + 4096 ≤ b.val
    rw [eI]; omega
  · show b.val < (bwv UTb).val ∨ _
    rw [eU]; omega
  · show b.val < (bwv SCb).val ∨ _
    rw [eS]; omega
  · show b.val < (bwv RRb).val ∨ (bwv RRb).val + 2 ^ 18 ≤ b.val
    rw [eC]; omega
  · intro o ho e
    have hv := congrArg UScalar.val e
    rw [hc] at hv
    change (wa (wa (wa (bL.ksb y) 223488#u64) (core.num.U64.wrapping_mul 0#u64 4288#u64)) o).val = b.val at hv
    rw [hk] at hv
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits,
      UScalar.size] at hv
    omega
  · intro e
    have hv := congrArg UScalar.val e
    rw [hk] at hv
    simp [layout.ks.DOMAIN_TIME, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, UScalar.size] at hv
    omega
  · intro e
    have hv := congrArg UScalar.val e
    rw [hk] at hv
    simp [layout.ks.CUR_DOMAIN, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, UScalar.size] at hv
    omega

theorem bufOff_bl4 {t sl : U64} {y : BS} (hk : bL.ksb y = KB) (hc : bL.cpu y = 0#u64) (ht : UTb + 128 ≤ t.val) :
    ∀ q ∈ bl4 (bwv IPb), BufOff (mainBootP t sl) y q.1 := by
  intro q hq
  have eI : (bwv IPb).val = IPb := bwv_val (by norm_num)
  have at_ : ∀ k : U64, k.val < 4096 → BufOff (mainBootP t sl) y (wa (bwv IPb) k) := by
    intro k hk'
    have e : (wa (bwv IPb) k).val = IPb + k.val := by
      rw [core.num.U64.wrapping_add_val_eq, eI]
      exact Nat.mod_eq_of_lt (by simp only [U64.size_def, U64.numBits, UScalar.size, UScalarTy.numBits]; omega)
    exact bufOff_boot hk hc ht (by omega) (by omega)
  simp only [bl4, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> exact at_ _ (by simp)

end Fl4ProofsA64.P3.Wit
