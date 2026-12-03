/-
P3 (aarch64): **the kernel-window addresses of the P3 boot witnesses** (record edit #5 step A). `w0` / `w1` sit at
`kb = PPTR_BASE + 2^30`, `ib = PPTR_BASE + 2^31`, 128 cores, so every object of the boot heaps lies in
`[PPTR_BASE, PPTR_BASE + 2^44)` (the [P] kernel-window bound of `Fl4SpecA64/PORTING.md`, "Platform"). A64-Boot's
low-address `bootLay_ex` / `bootLay1_ex` stay for P1 / P2.
-/
import Fl4ProofsA64.P1.BootW1
import Fl4ProofsA64.P1.S1aBootDel0
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

theorem kbC_val : (18446603337294938112#u64 : U64).val = 18446603337294938112 := by simp
theorem ibC_val : (18446603338368679936#u64 : U64).val = 18446603338368679936 := by simp

/-- **`BootLay` at the P3 witness addresses.** -/
theorem bootLayC_ex : BootLay 18446603337294938112#u64 18446603338368679936#u64 128 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [kbC_val, ibC_val]) <;> omega

/-- **`BootLay1` at the P3 witness addresses.** -/
theorem bootLay1C_ex : BootLay1 18446603337294938112#u64 18446603338368679936#u64 128 :=
  ⟨bootLayC_ex, by rw [kbC_val]; norm_num, by rw [ibC_val]; norm_num⟩

/-- **`BootCanon` and the `2^44` kernel-window bound at the P3 witness addresses**: what a generic `w0` takes as [P]. -/
theorem bootWinC_ex :
    BootCanon 18446603337294938112#u64 18446603338368679936#u64 128 ∧
      (18446603337294938112#u64 : U64).val + 788736 ≤ layout.PPTR_BASE.val + 2 ^ 44 ∧
      (18446603338368679936#u64 : U64).val + 128 * 8192 ≤ layout.PPTR_BASE.val + 2 ^ 44 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals (try simp only [kbC_val, ibC_val, layout.PPTR_BASE.val_eq, layout.PPTR_TOP.val_eq])
  all_goals (try norm_num)
  all_goals (try omega)

end Fl4ProofsA64.P3
