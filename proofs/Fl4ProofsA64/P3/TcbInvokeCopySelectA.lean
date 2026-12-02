/-
P3 (AArch64): correspondence of the four CopyRegisters selection bits
and the accepted abstract decoder result.
-/
import Fl4ProofsA64.P3.TcbInvokeRegisterSelectA
import Fl4ProofsA64.P3.DelSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4ProofsA64.P1 Fl4SpecA64

private theorem tcbRegisterFlagBitA (flags mask : U64) (bit : Nat) (hBit : bit < 64)
    (hMask : mask.bv = (1#u64).bv <<< bit) :
    (flags &&& mask != 0#u64) = testBit flags.bv bit := by
  have hSelect (j : Nat) :
      (flags &&& mask).bv.getLsbD j = (flags.bv.getLsbD j && decide (j = bit)) := by
    simp only [UScalar.bv_and, BitVec.getLsbD_and, hMask, BitVec.getLsbD_shiftLeft,
      one_bit, UScalarTy.U64_numBits_eq]
    congr 1
    by_cases hj : j = bit <;> simp [hj] <;> omega
  change _ = flags.bv.getLsbD bit
  cases h : flags.bv.getLsbD bit with
  | false =>
    have hz : (flags &&& mask) = 0#u64 := by
      rw [UScalar.eq_equiv_bv_eq]
      apply BitVec.eq_of_getLsbD_eq
      intro j _
      rw [hSelect]
      by_cases hj : j = bit <;> simp [hj, h, BitVec.getLsbD_zero]
    simp [hz, h]
  | true =>
    have hz : (flags &&& mask) ≠ 0#u64 := by
      intro he
      have hf := congrArg (fun w : U64 => w.bv.getLsbD bit) he
      rw [hSelect, h] at hf
      simp [BitVec.getLsbD_zero] at hf
    simp [hz, h]

/-- The extracted masks and the abstract decode inspect the same four bits. -/
theorem tcbCopyRegisters_flagBitsA (flags : U64) :
    (flags &&& 1#u64 != 0#u64) = testBit flags.bv 0 ∧
    (flags &&& 2#u64 != 0#u64) = testBit flags.bv 1 ∧
    (flags &&& 4#u64 != 0#u64) = testBit flags.bv 2 ∧
    (flags &&& 8#u64 != 0#u64) = testBit flags.bv 3 :=
  ⟨tcbRegisterFlagBitA flags 1#u64 0 (by decide) rfl,
    tcbRegisterFlagBitA flags 2#u64 1 (by decide) rfl,
    tcbRegisterFlagBitA flags 4#u64 2 (by decide) rfl,
    tcbRegisterFlagBitA flags 8#u64 3 (by decide) rfl⟩

set_option maxHeartbeats 1200000 in
private theorem tcbCopyRegisters_decodeEqA (dest src : ObjRef)
    (flags : Word) (args : List Word) (caps : List Cap) :
    decodeCopyRegisters (Z := Unit) (flags :: args) (.threadCap dest) (.threadCap src :: caps) =
      Fl4Spec.NonDetE.returnOk (.copyRegisters dest src (testBit flags 0) (testBit flags 1)
        (testBit flags 2) (testBit flags 3) ArchDefaultExtraRegisters) := by
  unfold decodeCopyRegisters
  simp only [Fl4Spec.NonDetE.whenE, List.cons_ne_nil, if_false, Fl4Spec.NonDetE.returnOk]
  rw [ndE_pure_bindD, ndE_pure_bindD, ndE_pure_bindD, ndE_pure_bindD,
    ndE_pure_bindD, ndE_pure_bindD, ndE_pure_bindD]

/-- The accepted abstract decoder selects the source and all four flags. -/
theorem tcbCopyRegisters_selectedSpecA (σ : State Unit) (dest src : ObjRef)
    (flags : Word) (args : List Word) (caps : List Cap) :
    (decodeCopyRegisters (Z := Unit) (flags :: args) (.threadCap dest) (.threadCap src :: caps)).run σ =
      ({(.ok (.copyRegisters dest src (testBit flags 0) (testBit flags 1)
        (testBit flags 2) (testBit flags 3) ArchDefaultExtraRegisters), σ)}, False) := by
  rw [tcbCopyRegisters_decodeEqA, run_returnOkD]

private theorem whenE_posA {σ ε : Type} {P : Prop} [Decidable P] (h : P)
    (m : Fl4Spec.NonDetE σ ε Unit) : Fl4Spec.NonDetE.whenE P m = m := if_pos h

private theorem whenE_negA {σ ε : Type} {P : Prop} [Decidable P] (h : ¬ P)
    (m : Fl4Spec.NonDetE σ ε Unit) : Fl4Spec.NonDetE.whenE P m = pure () := if_neg h

/-- Both ways the abstract CopyRegisters arguments can be truncated. -/
theorem tcbCopyRegisters_truncatedSpecA (σ : State Unit) (dest : ObjRef)
    (flags : Word) (args : List Word) (caps : List Cap) :
    (decodeCopyRegisters (Z := Unit) [] (.threadCap dest) caps).run σ =
        ({(.error .truncatedMessage, σ)}, False) ∧
    (decodeCopyRegisters (Z := Unit) (flags :: args) (.threadCap dest) []).run σ =
        ({(.error .truncatedMessage, σ)}, False) := by
  refine ⟨?_, ?_⟩
  · unfold decodeCopyRegisters
    exact run_throwErrorD _ _
  · unfold decodeCopyRegisters
    dsimp only [Fl4Spec.NonDetE.returnOk]
    rw [ndE_pure_bindD, ndE_pure_bindD, ndE_pure_bindD, ndE_pure_bindD]
    rw [whenE_posA rfl]
    exact run_bind_errorD (run_throwErrorD _ σ) _

/-- A present extra cap of the wrong kind is an invalid cap at index one. -/
theorem tcbCopyRegisters_badSourceSpecA (σ : State Unit) (dest : ObjRef)
    (flags : Word) (args : List Word) (cap : Cap) (caps : List Cap)
    (hKind : ∀ p, cap ≠ .threadCap p) :
    (decodeCopyRegisters (Z := Unit) (flags :: args) (.threadCap dest) (cap :: caps)).run σ =
        ({(.error (.invalidCapability 1), σ)}, False) := by
  unfold decodeCopyRegisters
  dsimp only [Fl4Spec.NonDetE.returnOk]
  rw [ndE_pure_bindD, ndE_pure_bindD, ndE_pure_bindD, ndE_pure_bindD]
  rw [whenE_negA (List.cons_ne_nil cap caps), ndE_pure_bindD]
  cases cap with
  | threadCap p => exact (hKind p rfl).elim
  | _ => exact run_bind_errorD (run_throwErrorD (SyscallError.invalidCapability 1) σ) _

end Fl4ProofsA64.P3
