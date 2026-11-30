/-
P1 (aarch64, A64-Boot gen 9, Architect ruling 16:38Z item 3): **`w1`'s root task lies in the kernel window, and its
page-table entries carry physical addresses below `2^44`** — over BootW1's definitions only (no P3 import).

* **`w1_win`**: `PPTR_BASE ≤ RR`, the root-server block, the RAM untyped and the image page are ordered and end below
  `PPTR_TOP` (aarch64 layout.rs), so every root-task address `p` lies in `[PPTR_BASE, PPTR_TOP)` with no 64-bit wrap.
* **`w1_paddr`**: `layout::paddr p = p - PPTR_BASE` without wrap for every `p` there, and it is `< 2^44`.
* **`w1_tabE_addr`**: the three table entries `tabE L1b / L2b / L3b` (`pml4[0]`, `l1[0]`, `l2[2]`): their address bits
  (`vspace::ADDR_MASK`) are the table's `paddr`, `< 2^44`.
* **`w1_l3W_addr`**: every word of the level-3 table (`l3W`: the image, IPC-buffer, BootInfo and 32 extra-BootInfo
  `pgE` entries, else 0) has address bits `< 2^44` — the bound l4v's 32-bit `ppn` (P3's `PteRelA`) needs.

Named premises: none. Case facts: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P1.BootW1
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

namespace W7
namespace R
namespace ST
namespace BootWit

/-- **The root task's regions lie in the kernel window `[PPTR_BASE, PPTR_TOP)`**, in order. -/
theorem w1_win : layout.PPTR_BASE.val ≤ RRb ∧ RRb + 688256 ≤ UTb ∧ UTb + 1048576 ≤ IMb ∧
    IMb + 4096 ≤ layout.PPTR_TOP.val := by
  rw [layout.PPTR_BASE.val_eq, layout.PPTR_TOP.val_eq]
  omega

/-- **`paddr` of a root-task address**: no wrap, below `2^44`. -/
theorem w1_paddr {p : Nat} (h1 : RRb ≤ p) (h2 : p < IMb + 4096) :
    layout.paddr (bwv p) = ok (bwv (p - PPb)) ∧ p - PPb < 2 ^ 44 := by
  refine ⟨?_, by omega⟩
  have e : core.num.U64.wrapping_sub (bwv p) layout.PPTR_BASE = bwv (p - PPb) := by
    apply UScalar.eq_of_val_eq
    rw [core.num.U64.wrapping_sub_val_eq, bwv_val (by omega), bwv_val (by omega), layout.PPTR_BASE.val_eq]
    simp [U64.size_def, U64.numBits] <;> omega
  unfold layout.paddr
  rw [e]

theorem addr_lt {w : U64} {n : Nat} (h : (w &&& vspace.ADDR_MASK) = bwv n) (hn : n < 2 ^ 44) :
    (w &&& vspace.ADDR_MASK).val < 2 ^ 44 := by
  rw [h, bwv_val (by omega)]; exact hn

theorem pg_lt {f : Nat} (h : (bwv (pgE f) &&& vspace.ADDR_MASK) = bwv (f - PPb)) (hn : f - PPb < 2 ^ 44) :
    (bwv (pgE f) &&& vspace.ADDR_MASK).val < 2 ^ 44 := addr_lt h hn

theorem tab_eq {t : Nat} (h : (bwv (tabE t) &&& vspace.ADDR_MASK) = bwv (t - PPb)) (ht : t - PPb < 2 ^ 44) :
    (bwv (tabE t) &&& vspace.ADDR_MASK).val = t - PPb ∧ t - PPb < 2 ^ 44 :=
  ⟨by rw [h, bwv_val (by omega)], ht⟩

/-- **The three table entries' address bits are the tables' physical addresses, `< 2^44`.** -/
theorem w1_tabE_addr (t : Nat) (ht : t = L1b ∨ t = L2b ∨ t = L3b) :
    (bwv (tabE t) &&& vspace.ADDR_MASK).val = t - PPb ∧ t - PPb < 2 ^ 44 := by
  rcases ht with rfl | rfl | rfl <;> exact tab_eq (by unfold vspace.ADDR_MASK; rfl) (by norm_num)

/-- **Every level-3 word's address bits are `< 2^44`.** -/
theorem w1_l3W_addr (o : Nat) : (l3W o &&& vspace.ADDR_MASK).val < 2 ^ 44 := by
  unfold l3W
  by_cases h0 : o = 0
  · rw [if_pos h0]; exact pg_lt (by unfold vspace.ADDR_MASK; rfl) (by norm_num)
  rw [if_neg h0]
  by_cases h8 : o = 8
  · rw [if_pos h8]; exact pg_lt (by unfold vspace.ADDR_MASK; rfl) (by norm_num)
  rw [if_neg h8]
  by_cases h16 : o = 16
  · rw [if_pos h16]; exact pg_lt (by unfold vspace.ADDR_MASK; rfl) (by norm_num)
  rw [if_neg h16]
  by_cases h : 24 ≤ o ∧ o < 280
  · rw [if_pos h]
    have hk : (o - 24) / 8 < 32 := by omega
    generalize (o - 24) / 8 = k at hk ⊢
    interval_cases k <;>
      exact pg_lt (by unfold vspace.ADDR_MASK; rfl) (by norm_num)
  · rw [if_neg h]; exact addr_lt (n := 0) (by unfold vspace.ADDR_MASK; rfl) (by norm_num)

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
