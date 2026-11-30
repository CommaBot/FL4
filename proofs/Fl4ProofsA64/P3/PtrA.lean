/-
P3 (aarch64, A64-P3 VS gen 2): **the pointer base shift `specPtr`** (Architect ruling 13:38Z, Q1) — the uniform
additive renaming of FL4's kernel-window pointers into l4v's AArch64 kernel window, so that l4v's
`ptrFromPAddr` / `addrFromPPtr` (`Fl4SpecA64/Machine`, `Platform.AARCH64`) compute on FL4's objects exactly.

FL4's kernel window starts at `PPTR_BASE = 0xffff_8000_0000_0000` (`layout.rs`, `fl4PptrBaseA`); l4v's at
`pptrBase = 0x80_0000_0000` (2^39) with `paddrBase = 0`, so `pptrBaseOffset = pptrBase`. The shift is
`pptrShiftA = pptrBase - PPTR_BASE` (mod 2^64) **`= 0x0000_8080_0000_0000`** (2^47 + 2^39, `pptrShiftA_eq`; the
ruling's figure `0x0001_0080_0000_0000` is 2^48 + 2^39, which would be the shift from a base of
`0xffff_0000_0000_0000`; the ruling's formula with the real constants gives this one). It is a multiple of 2^39.

* `specPtr p = p.bv + pptrShiftA`, `fl4Ptr q = q - pptrShiftA`: **`fl4Ptr_specPtr`**, **`specPtr_fl4Ptr`**
  (a bijection of `U64` and `Word`), `specPtr_inj`;
* **`specPtr_wa`**: `specPtr (p ⊕ k) = specPtr p + k` (FL4's `wrapping_add`), `specPtr_toNat`;
* **`specPtr_mod`**: alignment kept for every power `2^n`, `n ≤ 39` (`specPtr_aligned`: l4v's `is_aligned`);
* **`addrFromPPtr_specPtr`**: `addrFromPPtr (specPtr p) = p - PPTR_BASE` (FL4's `layout::paddr`);
  **`ptrFromPAddr_eq`**: `ptrFromPAddr pa = specPtr (pa + PPTR_BASE)` (FL4's `layout::pptr`); both exact in
  64-bit arithmetic, no side condition;
* **The windows** (`specPtr_window`): an FL4 kernel-window pointer `p` (`PPTR_BASE ≤ p < PPTR_TOP`) lands in
  l4v's `[pptrBase, pptrTop)` **iff** its physical address `p - PPTR_BASE` is below l4v's `paddrTop =
  2^39 - 2^30`. FL4's window is 127 TiB (`PPTR_TOP = 0xffff_ff00_0000_0000`), l4v's 511 GiB, so the full
  window does **not** map into l4v's (`specPtr_window_not`: the pointer of physical address `paddrTop` is
  FL4-window but lands at `pptrTop`). The identities above do not need the window; the open design question is
  in the handoff (an l4v-side `pspace_in_kernel_window` would need FL4's RAM below `paddrTop`, a [P]).

No named premise. No `Fl4SpecA64` edit.
-/
import Fl4ProofsA64.P1.QueueCapRt
import Fl4SpecA64
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- `wrapping_add` by value (gen 12: here, so that `CapRelA` can import this module; `FrameA.wa_valm` is this lemma). -/
theorem wa_valP (x k : U64) : (wa x k).val = (x.val + k.val) % 2 ^ 64 := by
  simp only [core.num.U64.wrapping_add_val_eq, UScalar.size_UScalarTyU64, U64.size_def, U64.numBits,
    UScalarTy.U64_numBits_eq]

/-- FL4's `PPTR_BASE` as a spec word. -/
def fl4PptrBaseA : Fl4SpecA64.Word := 0xffff800000000000#64

/-- FL4's `PPTR_TOP` as a spec word. -/
def fl4PptrTopA : Fl4SpecA64.Word := 0xffffff0000000000#64

theorem pptrBase_fl4A : layout.PPTR_BASE.bv = fl4PptrBaseA := by
  unfold layout.PPTR_BASE fl4PptrBaseA; rfl

/-- **The shift** (module docstring): l4v's `pptrBase` minus FL4's `PPTR_BASE`. -/
def pptrShiftA : Fl4SpecA64.Word := Fl4SpecA64.pptrBase - fl4PptrBaseA

theorem pptrShiftA_eq : pptrShiftA = 0x0000808000000000#64 := by
  unfold pptrShiftA Fl4SpecA64.pptrBase fl4PptrBaseA; decide

theorem pptrShiftA_toNat : pptrShiftA.toNat = 141287244169216 := by
  rw [pptrShiftA_eq]; rfl

/-- **An FL4 pointer as l4v's** (module docstring). -/
def specPtr (p : U64) : Fl4SpecA64.Word := p.bv + pptrShiftA

/-- **l4v's pointer as FL4's** (module docstring). -/
def fl4Ptr (q : Fl4SpecA64.Word) : U64 := ⟨q - pptrShiftA⟩

theorem specPtr_def (p : U64) : specPtr p = p.bv + pptrShiftA := rfl

theorem fl4Ptr_def (q : Fl4SpecA64.Word) : fl4Ptr q = ⟨q - pptrShiftA⟩ := rfl

theorem fl4Ptr_specPtr (p : U64) : fl4Ptr (specPtr p) = p := by
  apply UScalar.eq_of_val_eq
  show (p.bv + pptrShiftA - pptrShiftA).toNat = p.bv.toNat
  rw [BitVec.add_sub_cancel]

theorem specPtr_fl4Ptr (q : Fl4SpecA64.Word) : specPtr (fl4Ptr q) = q := by
  show q - pptrShiftA + pptrShiftA = q
  rw [BitVec.sub_add_cancel]

theorem specPtr_inj {p q : U64} (h : specPtr p = specPtr q) : p = q := by
  rw [← fl4Ptr_specPtr p, h, fl4Ptr_specPtr]

theorem specPtr_iff {p q : U64} : specPtr p = specPtr q ↔ p = q := ⟨specPtr_inj, fun h => h ▸ rfl⟩

theorem specPtr_toNat (p : U64) : (specPtr p).toNat = (p.val + 141287244169216) % 2 ^ 64 := by
  unfold specPtr
  rw [BitVec.toNat_add, pptrShiftA_toNat]
  rfl

/-- (gen 12) The shift commutes with a spec-side offset of a raw word. -/
theorem specPtr_mk_add (x k : BitVec 64) : specPtr ⟨x + k⟩ = specPtr ⟨x⟩ + k := by
  show x + k + pptrShiftA = x + pptrShiftA + k
  rw [BitVec.add_assoc, BitVec.add_comm k, ← BitVec.add_assoc]

/-- (gen 12) **The FL4 pointer l4v's `idle_sc_ptr` names**: `0xffff_8000_0000_3000` (physical `0x3000`). -/
theorem fl4Ptr_idleSc : (fl4Ptr Fl4SpecA64.idleScPtr).val = 18446603336221208576 := by decide

theorem specPtr_eq_idleSc {p : U64} : specPtr p = Fl4SpecA64.idleScPtr ↔ p.val = 18446603336221208576 := by
  constructor
  · intro h; rw [← fl4Ptr_specPtr p, h]; exact fl4Ptr_idleSc
  · intro h
    rw [show p = fl4Ptr Fl4SpecA64.idleScPtr from UScalar.eq_of_val_eq (h.trans fl4Ptr_idleSc.symm),
      specPtr_fl4Ptr]

/-- **The shift commutes with offsets** (module docstring). -/
theorem specPtr_wa (p k : U64) : specPtr (wa p k) = specPtr p + k.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [specPtr_toNat, BitVec.toNat_add, specPtr_toNat, wa_valP]
  have : k.bv.toNat = k.val := rfl
  rw [this]
  omega

/-- **Alignment is kept** below 2^39 (module docstring). -/
theorem specPtr_mod (p : U64) {n : Nat} (hn : n ≤ 39) : (specPtr p).toNat % 2 ^ n = p.val % 2 ^ n := by
  rw [specPtr_toNat]
  have h1 : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  have h2 : 2 ^ n ∣ 141287244169216 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 hn) ⟨257, by decide⟩
  rw [Nat.mod_mod_of_dvd _ h1, Nat.add_mod, Nat.mod_eq_zero_of_dvd h2, Nat.add_zero, Nat.mod_mod]

theorem specPtr_aligned (p : U64) {n : Nat} (hn : n ≤ 39) :
    Fl4SpecA64.isAligned (specPtr p) n ↔ p.val % 2 ^ n = 0 := by
  unfold Fl4SpecA64.isAligned
  rw [Nat.dvd_iff_mod_eq_zero, specPtr_mod p hn]

/-- **l4v's `addrFromPPtr` of a shifted pointer** is FL4's physical address (module docstring). -/
theorem addrFromPPtr_specPtr (p : U64) : Fl4SpecA64.addrFromPPtr (specPtr p) = p.bv - fl4PptrBaseA := by
  unfold Fl4SpecA64.addrFromPPtr Fl4SpecA64.pptrBaseOffset Fl4SpecA64.paddrBase specPtr pptrShiftA
  generalize Fl4SpecA64.pptrBase = b
  bv_omega

/-- **l4v's `ptrFromPAddr`** is the shift of FL4's `pptr` (module docstring). -/
theorem ptrFromPAddr_eq (pa : Fl4SpecA64.Paddr) :
    Fl4SpecA64.ptrFromPAddr pa = specPtr ⟨pa + fl4PptrBaseA⟩ := by
  unfold Fl4SpecA64.ptrFromPAddr Fl4SpecA64.pptrBaseOffset Fl4SpecA64.paddrBase specPtr pptrShiftA
  show pa + (Fl4SpecA64.pptrBase - 0) = pa + fl4PptrBaseA + (Fl4SpecA64.pptrBase - fl4PptrBaseA)
  generalize Fl4SpecA64.pptrBase = b
  bv_omega

/-- `ptrFromPAddr` of FL4's `pptr` argument: FL4's `layout::pptr pa = pa ⊕ PPTR_BASE`. -/
theorem ptrFromPAddr_wa (pa : U64) :
    Fl4SpecA64.ptrFromPAddr pa.bv = specPtr (wa pa layout.PPTR_BASE) := by
  rw [ptrFromPAddr_eq]
  apply congrArg specPtr
  apply UScalar.eq_of_val_eq
  rw [wa_valP]
  show (pa.bv + fl4PptrBaseA).toNat = _
  rw [BitVec.toNat_add, ← pptrBase_fl4A]
  rfl

theorem pptrBase_toNatA : Fl4SpecA64.pptrBase.toNat = 549755813888 := by unfold Fl4SpecA64.pptrBase; rfl

theorem pptrTop_toNatA : Fl4SpecA64.pptrTop.toNat = 1098437885952 := by unfold Fl4SpecA64.pptrTop; rfl

/-- **The windows** (module docstring): an FL4 kernel-window pointer is in l4v's window iff its physical address is
below `paddrTop = 2^39 - 2^30`. -/
theorem specPtr_window (p : U64) (h1 : 18446603336221196288 ≤ p.val) (h2 : p.val < 18446742974197923840) :
    (Fl4SpecA64.pptrBase.toNat ≤ (specPtr p).toNat ∧ (specPtr p).toNat < Fl4SpecA64.pptrTop.toNat) ↔
      p.val - 18446603336221196288 < 549755813888 - 1073741824 := by
  rw [specPtr_toNat, pptrBase_toNatA, pptrTop_toNatA]
  omega

/-- **FL4's window does not fit l4v's** (module docstring): the FL4-window pointer of physical address `paddrTop`
lands on l4v's `pptrTop`. -/
theorem specPtr_window_not :
    (specPtr ⟨fl4PptrBaseA + 548682072064#64⟩).toNat = Fl4SpecA64.pptrTop.toNat ∧
      (⟨fl4PptrBaseA + 548682072064#64⟩ : U64).val < 18446742974197923840 := by
  rw [specPtr_toNat, pptrTop_toNatA]
  exact ⟨by decide, by decide⟩

/-! (gen 12) `specPtr` / `fl4Ptr` are opaque to the unifier: a `kheap` lookup or a `Function.update` at a shifted
pointer would otherwise evaluate `(p + shift) % 2^64` symbolically (maximum recursion); proofs use the lemmas above
(`specPtr_def`, `fl4Ptr_def`). -/
attribute [irreducible] specPtr fl4Ptr

end

end Fl4ProofsA64.P3
