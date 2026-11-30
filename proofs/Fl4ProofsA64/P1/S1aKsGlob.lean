/-
P1 (aarch64, gen 135; restated gen 136): **the restated `HeapKsOff` is jointly satisfiable with the `H.omega` records**
(Architect ruling of gen 136, item 1: non-vacuity note).

Gen 135 proved `bxi_heapKsOff_false` / `DecPre.heapKsOff_false` here (and gen 134 `vrOK_heapKsOff_false` in S1aUser):
`BXI`'s `SgOK.ksΩ` puts every aligned global word `kb + o` (`o < 223488`) and `VrOK.om` every ASID-table word
(`AsW kb`, offsets 772352..773376) into `Ω = H.omega`, i.e. inside a heap object, which gen 132's `HeapKsOff` (no heap
object meets `[kb, kb + 788736)`) forbade. Gen 136 restated `HeapKsOff` to the x86 `JKern.hks` / `JKern.hksIn` shape
(S1aPlace: `other` objects may lie inside the block), so those three lemmas became false and were removed.

* **`ksWitH kb`**: the heap of 256-byte `other 8` objects tiling the static globals `[kb, kb + 223488)`
  (`223488 = 873·256`) and the ASID table `[kb + 772352, kb + 773376)` (`772352 = 3017·256`, `1024 = 4·256`).
* **`heapKsOff_witness`** (for a 256-aligned, non-wrapping `kb`): `HeapOK (ksWitH kb)`, `HeapKsOff (ksWitH kb) kb`,
  every aligned global word is in `(ksWitH kb).omega` (`SgOK.ksΩ` / `SCsOK.ksΩ` at `H.omega`) and every `AsW kb` word
  is (`VrOK.om` on the table words). These are the clauses of `HeapOK H ∧ BXI … H.omega … ∧ VrOK H.omega … ∧
  HeapKsOff H kb` that read both the heap's `Ω` and the block; the other clauses of `BXI` / `VrOK` do not mention
  `HeapKsOff`'s objects (dynamic `other` sets are placed off the block by explicit facts, the ruling's guardrail).

Named premises: none. Case facts: none new (S1aPlace's `HeapKsOff`).
-/
import Fl4ProofsA64.P1.S1aUser
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-- **The witness heap** (module docstring): 256-byte `other 8` objects tiling the globals and the ASID table. -/
def ksWitH (kb : U64) : Heap := fun q =>
  if q.val % 256 = 0 ∧ kb.val ≤ q.val ∧
      (q.val < kb.val + 223488 ∨ (kb.val + 772352 ≤ q.val ∧ q.val < kb.val + 773376)) then some (.other 8)
  else none

theorem ksWitH_eq {kb q : U64} {k : HKind} (h : ksWitH kb q = some k) :
    k = .other 8 ∧ q.val % 256 = 0 ∧ kb.val ≤ q.val ∧
      (q.val < kb.val + 223488 ∨ (kb.val + 772352 ≤ q.val ∧ q.val < kb.val + 773376)) := by
  unfold ksWitH at h
  by_cases hc : q.val % 256 = 0 ∧ kb.val ≤ q.val ∧
      (q.val < kb.val + 223488 ∨ (kb.val + 772352 ≤ q.val ∧ q.val < kb.val + 773376))
  · rw [if_pos hc] at h
    cases h
    exact ⟨rfl, hc⟩
  · rw [if_neg hc] at h
    cases h

theorem ksWitH_omega {kb b : U64} (hb8 : b.val % 8 = 0) (h1 : kb.val ≤ b.val)
    (h2 : b.val < kb.val + 223488 ∨ (kb.val + 772352 ≤ b.val ∧ b.val < kb.val + 773376)) (h256 : kb.val % 256 = 0) :
    b ∈ (ksWitH kb).omega := by
  have hbb : b.val < 2 ^ 64 := by have := b.hBounds; simpa [U64.size_def, U64.numBits] using this
  let p : U64 := ⟨BitVec.ofNat 64 (b.val / 256 * 256)⟩
  have hp : p.val = b.val / 256 * 256 := by
    show (BitVec.ofNat 64 _).toNat = _
    simp only [BitVec.toNat_ofNat]; omega
  have e8 : (2 : Nat) ^ 8 = 256 := by norm_num
  refine ⟨hb8, p, .other 8, ?_, Or.inr (Or.inr (Or.inl ⟨8, rfl⟩)), ?_⟩
  · unfold ksWitH
    rw [if_pos (by rw [hp]; omega)]
  · unfold InObj
    simp only [HKind.bits, e8]
    rw [hp]; omega

/-- **Non-vacuity of the restated `HeapKsOff`** (module docstring). -/
theorem heapKsOff_witness (kb : U64) (h256 : kb.val % 256 = 0) (hkw : kb.val + 788736 ≤ 2 ^ 64) :
    HeapOK (ksWitH kb) ∧ HeapKsOff (ksWitH kb) kb ∧
      (∀ o : U64, o.val < 223488 → o.val % 8 = 0 → wa kb o ∈ (ksWitH kb).omega) ∧
      (∀ b, AsW kb b → b ∈ (ksWitH kb).omega) := by
  have e8 : (2 : Nat) ^ 8 = 256 := by norm_num
  refine ⟨⟨fun q k hq => ?_, fun q k hq => ?_, fun q k hq => ?_, fun q z hq => ?_, fun q k q' k' hq hq' hne => ?_⟩,
    ⟨fun q k hq hk => ?_, fun q z hq => ?_⟩, fun o ho h8 => ?_, fun b hb => ?_⟩
  · obtain ⟨rfl, h⟩ := ksWitH_eq hq
    simp only [HKind.bits, e8]; omega
  · obtain ⟨rfl, h⟩ := ksWitH_eq hq
    simp only [HKind.bits, e8]; omega
  · obtain ⟨rfl, -⟩ := ksWitH_eq hq
    simp only [HKind.bits]; omega
  · cases (ksWitH_eq hq).1
  · obtain ⟨rfl, h⟩ := ksWitH_eq hq
    obtain ⟨rfl, h'⟩ := ksWitH_eq hq'
    have hv : q.val ≠ q'.val := fun e => hne (UScalar.eq_of_val_eq e)
    simp only [HKind.bits, e8]; omega
  · obtain ⟨rfl, -⟩ := ksWitH_eq hq
    exact absurd rfl (hk 8)
  · obtain ⟨e, h⟩ := ksWitH_eq hq
    cases e
    rw [e8]; omega
  · have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    exact ksWitH_omega (by rw [hv]; omega) (by rw [hv]; omega) (by rw [hv]; omega) h256
  · obtain ⟨o, h1, h2, h8, rfl⟩ := hb
    have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    exact ksWitH_omega (by rw [hv]; omega) (by rw [hv]; omega) (by rw [hv]; omega) h256

end ST
end R
end W7

end

end Fl4ProofsA64.P1
