/-
P3 (AArch64): CopyRegisters walks the complete frame or GP register list.
[J] The invariant holds across each actual source read and sanitising write.
-/
import Fl4ProofsA64.P3.TcbInvokeCopyOrderA
import Fl4ProofsA64.P3.TcbInvokeWriteLoopsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {I : Nat → S → Prop} {s : S} {dest src : U64}

private theorem tcbCopyRegisters_loopA {n : Usize} (a : Aeneas.Std.Array U64 n) (limit : U64)
    (rs : List Register) (hLen : limit.val = rs.length) (hSmall : rs.length < 2 ^ 32)
    (hMap : a.val = rs.map Endp.regIdxA) (hStart : I 0 s)
    (hStep : ∀ (s' : S) (j : U64) (hj : j.val < rs.length), I j.val s' →
      (do
        let r := Endp.regIdxA rs[j.val]
        let raw ← obj.Tcb.reg st src s' r
        let v ← regs.sanitise_for_tcb st s' dest r raw
        obj.Tcb.set_reg st dest s' r v) ⦃ s'' => I (j.val + 1) s'' ⦄) :
    loop (fun (s', j) =>
      if j < limit then do
        let k ← lift (UScalar.cast .Usize j)
        let r ← Aeneas.Std.Array.index_usize a k
        let raw ← obj.Tcb.reg st src s' r
        let v ← regs.sanitise_for_tcb st s' dest r raw
        let s'' ← obj.Tcb.set_reg st dest s' r v
        let j' ← j + 1#u64
        ok (ControlFlow.cont (s'', j'))
      else ok (ControlFlow.done s')) (s, 0#u64) ⦃ s' => I rs.length s' ⦄ := by
  apply loop.spec_decr_nat (measure := fun y => rs.length - y.2.val)
    (inv := fun y => I y.2.val y.1 ∧ y.2.val ≤ rs.length)
  · rintro ⟨s', j⟩ ⟨hI, hBound⟩
    dsimp only
    change j.val ≤ rs.length at hBound
    change I j.val s' at hI
    by_cases h : j < limit
    · rw [if_pos h]
      have hj : j.val < rs.length := by rw [← hLen]; exact h
      simp only [lift, bind_ok, tcbRegArray_indexA a rs hMap j hj (by omega)]
      refine tcbRegWriteThenA _ _ _ _ (hStep s' j hj hI) ?_
      intro s'' hJ
      step as ⟨j', hj'⟩
      refine ⟨?_, ?_, ?_⟩
      · change I j'.val s''
        rw [show j'.val = j.val + 1 by omega]
        exact hJ
      · omega
      · omega
    · rw [if_neg h]
      change ¬j.val < limit.val at h
      have e : j.val = rs.length := by omega
      exact (WP.spec_ok _).2 (e ▸ hI)
  · exact ⟨hStart, Nat.zero_le _⟩

/-- Frame transfer iterates to the end of the same frame list as the spec. -/
theorem tcbCopyRegisters_frameLoopA (hStart : I 0 s)
    (hStep : ∀ (s' : S) (j : U64) (hj : j.val < frameRegisters.length), I j.val s' →
      (do
        let r := Endp.regIdxA frameRegisters[j.val]
        let raw ← obj.Tcb.reg st src s' r
        let v ← regs.sanitise_for_tcb st s' dest r raw
        obj.Tcb.set_reg st dest s' r v) ⦃ s'' => I (j.val + 1) s'' ⦄) :
    tcb.copy_registers_loop0 st s dest src 0#u64 ⦃ s' => I frameRegisters.length s' ⦄ := by
  have e : tcb.N_FRAME.val = frameRegisters.length := by rw [tcb.N_FRAME]; rfl
  have he : frameRegisters.length < 2 ^ 32 := by decide
  exact tcbCopyRegisters_loopA regs.FRAME_REGISTERS tcb.N_FRAME frameRegisters e he tcbFrameRegisters_eqA hStart hStep

/-- GP transfer iterates to the end of the same GP list as the spec. -/
theorem tcbCopyRegisters_gpLoopA (hStart : I 0 s)
    (hStep : ∀ (s' : S) (j : U64) (hj : j.val < gpRegisters.length), I j.val s' →
      (do
        let r := Endp.regIdxA gpRegisters[j.val]
        let raw ← obj.Tcb.reg st src s' r
        let v ← regs.sanitise_for_tcb st s' dest r raw
        obj.Tcb.set_reg st dest s' r v) ⦃ s'' => I (j.val + 1) s'' ⦄) :
    tcb.copy_registers_loop1 st s dest src 0#u64 ⦃ s' => I gpRegisters.length s' ⦄ := by
  have e : tcb.N_GP.val = gpRegisters.length := by rw [tcb.N_GP]; rfl
  have he : gpRegisters.length < 2 ^ 32 := by decide
  exact tcbCopyRegisters_loopA regs.GP_REGISTERS tcb.N_GP gpRegisters e he tcbGpRegisters_eqA hStart hStep

end
end Fl4ProofsA64.P3
