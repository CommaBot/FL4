/-
P1 (aarch64, A64-S1A gen 30, Architect 22:19Z ruling item 2): **the written values of the VSpace map records**
(MdbArmVs's `leaf` / `tab`: `DescTo v p`, the descriptor's output address is the mapped object).

* **`nat_or_offM`**, **`nat_small_offM`**: an `|||` with a word that has no bit in `[12, 48)` (`ADDR_MASK`) keeps
  the address bits (QueueS2Map's `tb_M`).
* **`paddr_ok`**: the physical address `p - PPTR_BASE` (wrapping) of a canonical 4 KiB-aligned pointer is 4 KiB-aligned
  below `2 ^ 48` — both halves: `p ≥ PPTR_BASE` gives `p - PPTR_BASE < 2 ^ 47`, `p < 2 ^ 47` gives `p + 2 ^ 47`.
  **`descTo_of`**: a descriptor whose address bits are `p - PPTR_BASE` is `DescTo v p` (the Stage-1 mask; wrapping
  `(p - B) + B = p`).
* **`s1page_v`**: `make_user_page x …` (vspace.rs `make_user_page`: `(x & ADDR_MASK) | VALID [| PAGE] | attr idx << 2
  | AP << 6 | SH | AF | nG | PXN [| UXN]`) has the address bits of `x`; **`s1page_desc`** (Page Map's leaf:
  `DescTo e p` for `x = paddr p`), **`s1tab_desc`** (PageTable Map's table descriptor, from QueueS1Map's `s1tab_v`).
* MdbVsMapB's **`vspace.install_page.slotE`** (the body of `install_page.ptw`, moved) gives the slot's final value `e`.

Named premises: none. Case facts: none (the pointer's `Canonical` is the cap's `EncWf`, its alignment the heap's).
-/
import Fl4ProofsA64.P1.MdbArmVsW
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section

local notation "wa" => core.num.U64.wrapping_add
local notation "ws" => core.num.U64.wrapping_sub

namespace W7
namespace R
namespace ST

/-! ## Address bits -/

/-- **An `|||` with a word off `ADDR_MASK` keeps the address bits** (module docstring). -/
theorem nat_or_offM (y c : Nat) (hc : c &&& 281474976706560 = 0) :
    (y ||| c) &&& 281474976706560 = y &&& 281474976706560 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun n => n.testBit i) hc
  simp only [Nat.testBit_and, Nat.zero_testBit] at h
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or]
  cases h1 : y.testBit i <;> cases h2 : c.testBit i <;> cases h3 : (281474976706560 : Nat).testBit i <;>
    simp_all

/-- A word below `2 ^ 12` is off `ADDR_MASK`. -/
theorem nat_small_offM {c : Nat} (h : c < 4096) : c &&& 281474976706560 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, tb_M i, Nat.zero_testBit]
  by_cases hi : 12 ≤ i
  · have h' : c < 2 ^ i := lt_of_lt_of_le h (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hi))
    rw [Nat.testBit_eq_false_of_lt h']
    rfl
  · simp [hi]

/-- **The physical address of a canonical 4 KiB-aligned pointer** (module docstring). -/
theorem paddr_ok {p : U64} (hp : CapRt.Canonical p) (ha : p.val % 4096 = 0) :
    (ws p layout.PPTR_BASE).val % 4096 = 0 ∧ (ws p layout.PPTR_BASE).val < 2 ^ 48 := by
  have hc := canon_lt hp
  have e : p.bv.toNat = p.val := rfl
  have hl := p.bv.isLt
  simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]
  omega

/-- The address bits of `p - PPTR_BASE` are itself. -/
theorem paddr_andM {p : U64} (hp : CapRt.Canonical p) (ha : p.val % 4096 = 0) :
    (ws p layout.PPTR_BASE &&& vspace.ADDR_MASK) = ws p layout.PPTR_BASE := by
  obtain ⟨h1, h2⟩ := paddr_ok hp ha
  exact UScalar.eq_of_val_eq (by rw [UScalar.val_and, vspace.ADDR_MASK.val_eq]; exact nat_and_M h1 h2)

/-- **A descriptor with the address bits of `p - PPTR_BASE` names `p`** (module docstring). -/
theorem descTo_of {v p : U64} (hv : (v &&& vspace.ADDR_MASK) = ws p layout.PPTR_BASE) : DescTo v p := by
  left
  rw [hv]
  apply UScalar.eq_of_val_eq
  have e : p.bv.toNat = p.val := rfl
  have hl := p.bv.isLt
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]
  omega

/-! ## The descriptors -/

set_option maxHeartbeats 1000000 in
/-- **`make_user_page x …` keeps the address bits of `x`** (module docstring). -/
theorem s1page_v (x rights : U64) (cr : Bool) (attr shift : U64) :
    vspace.make_user_page x rights cr attr shift ⦃ v => (v &&& vspace.ADDR_MASK) = (x &&& vspace.ADDR_MASK) ⦄ := by
  unfold vspace.make_user_page
  rw [eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec,
    eq_of_spec_fd P0.Consts.vspace.D_SH_INNER.spec, eq_of_spec_fd P0.Consts.vspace.D_AF.spec,
    eq_of_spec_fd P0.Consts.vspace.D_NG.spec, eq_of_spec_fd P0.Consts.vspace.D_PXN.spec,
    eq_of_spec_fd P0.Consts.vspace.D_UXN.spec]
  simp only [lift, bind_ok]
  refine WP.spec_bind (P0.vspace.exec_never.p0 _ _) fun xn _ => ?_
  refine WP.spec_bind (Pₘ := fun p : U64 × U64 => p.1.val ≤ 1 ∧ p.2.val < 4096) ?_ ?_
  · split <;> exact (WP.spec_ok _).2 ⟨by simp, by decide⟩
  rintro ⟨idx, sh⟩ ⟨hidx, hsh⟩
  change idx.val ≤ 1 at hidx
  change sh.val < 4096 at hsh
  try dsimp only
  refine WP.spec_bind (Pₘ := fun v : U64 => v.val < 4096) ?_ fun i2 hi2 => ?_
  · split <;> exact (WP.spec_ok _).2 (by decide)
  have e64 : (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl
  refine WP.spec_bind (U64.ShiftLeft_spec idx vspace.D_ATTR_SHIFT (by simp)) fun i4 hi4 => ?_
  have h4 : i4.val < 4096 := by
    rw [hi4.1]
    simp only [vspace.D_ATTR_SHIFT.val_eq, Nat.shiftLeft_eq, U64.size, U64.numBits]
    rw [e64]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by have : (2 : Nat) ^ 2 = 4 := rfl; rw [this]; omega)
  refine WP.spec_bind (Pₘ := fun v : U64 => v.val < 4) ?_ fun i6 hi6 => ?_
  · unfold vspace.ap_bits
    split
    · exact (WP.spec_ok _).2 (by decide)
    · split <;> exact (WP.spec_ok _).2 (by decide)
  refine WP.spec_bind (U64.ShiftLeft_spec i6 vspace.D_AP_SHIFT (by simp)) fun i7 hi7 => ?_
  have h7 : i7.val < 4096 := by
    rw [hi7.1]
    simp only [vspace.D_AP_SHIFT.val_eq, Nat.shiftLeft_eq, U64.size, U64.numBits]
    rw [e64]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by have : (2 : Nat) ^ 6 = 64 := rfl; rw [this]; omega)
  refine WP.spec_bind (Pₘ := fun v : U64 => v.val &&& 281474976706560 = 0) ?_ fun i16 hi16 => ?_
  · split <;> exact (WP.spec_ok _).2 (by decide)
  refine (WP.spec_ok _).2 (UScalar.eq_of_val_eq ?_)
  have c1 : ((1024#u64 : U64).val) = 1024 := rfl
  have c2 : ((2048#u64 : U64).val) = 2048 := rfl
  have c3 : ((9007199254740992#u64 : U64).val) = 9007199254740992 := rfl
  simp only [UScalar.val_and, UScalar.val_or, vspace.ADDR_MASK.val_eq, c1, c2, c3]
  rw [nat_or_offM _ _ hi16, nat_or_offM _ _ (by decide), nat_or_offM _ _ (by decide),
    nat_or_offM _ _ (by decide), nat_or_offM _ _ (nat_small_offM hsh), nat_or_offM _ _ (nat_small_offM h7),
    nat_or_offM _ _ (nat_small_offM h4), nat_or_offM _ _ (nat_small_offM hi2), Nat.and_assoc, Nat.and_self]

/-- **Page Map's leaf descriptor names the frame** (module docstring). -/
theorem s1page_desc {p : U64} (hp : CapRt.Canonical p) (ha : p.val % 4096 = 0) (rights : U64) (cr : Bool)
    (attr shift : U64) :
    vspace.make_user_page (ws p layout.PPTR_BASE) rights cr attr shift ⦃ v => DescTo v p ⦄ :=
  WP.spec_mono (s1page_v _ rights cr attr shift) fun _ h => descTo_of (h.trans (paddr_andM hp ha))

/-- **PageTable Map's table descriptor names the table** (module docstring). -/
theorem s1tab_desc {q : U64} (hp : CapRt.Canonical q) (ha : q.val % 4096 = 0) :
    vspace.make_user_table (ws q layout.PPTR_BASE) ⦃ v => DescTo v q ⦄ :=
  WP.spec_mono (s1tab_v _ (paddr_ok hp ha).1 (paddr_ok hp ha).2) fun _ h => descTo_of h.2

end ST
end R
end W7

end

end Fl4ProofsA64.P1
