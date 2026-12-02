/-
P3 (AArch64): exact count and index rules for the two WriteRegisters loops.
[J] An intermediate-state relation carries each caller argument read,
sanitising write, and updated prefix through the loop.
-/
import Fl4ProofsA64.P3.TcbInvokeRegOrderA
import Fl4ProofsA64.P1.QueueDecTcb

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

set_option trace.profiler true in
private theorem tcbRegArray_indexA {n : Usize} (arr : Aeneas.Std.Array U64 n)
    (rs : List Register) (hMap : arr.val = rs.map Endp.regIdxA)
    (j : U64) (hj : j.val < rs.length) (hSmall : j.val < 2 ^ 32) :
    Aeneas.Std.Array.index_usize arr (UScalar.cast .Usize j) = ok (Endp.regIdxA rs[j.val]) := by
  have hc := cast_usize_small hSmall
  have hi : (UScalar.cast .Usize j : Usize).val < arr.val.length := by
    rw [hc, hMap, List.length_map]
    exact hj
  have he : arr.val[(UScalar.cast .Usize j : Usize).val]? = some (Endp.regIdxA rs[j.val]) := by
    rw [hMap, hc, List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  rw [List.getElem?_eq_getElem hi] at he
  rw [eq_of_spec_fd (Aeneas.Std.Array.index_usize_spec arr _ hi), Option.some.inj he]

private theorem writeRegsLoop_bindA {S R : Type} (arg : Result U64)
    (sanitise : U64 → Result U64) (write : U64 → Result S) (next : S → Result R)
    {P : S → Prop} {Q : R → Prop}
    (h : (do let raw ← arg; let val ← sanitise raw; write val) ⦃ P ⦄)
    (hNext : ∀ s, P s → next s ⦃ Q ⦄) :
    (do let raw ← arg; let val ← sanitise raw; let s ← write val; next s) ⦃ Q ⦄ := by
  have eq : Aeneas.Std.bind arg (fun raw => Aeneas.Std.bind (sanitise raw) (fun val =>
      Aeneas.Std.bind (write val) next)) =
      Aeneas.Std.bind (Aeneas.Std.bind arg (fun raw => Aeneas.Std.bind (sanitise raw) write)) next := by
    simp only [Std.bind_assoc]
  change Aeneas.Std.bind arg (fun raw => Aeneas.Std.bind (sanitise raw) (fun val =>
    Aeneas.Std.bind (write val) next)) ⦃ Q ⦄
  rw [eq]
  exact WP.spec_bind h hNext

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {I : Nat → S → Prop}
variable {s : S} {dest buf caller count : U64}

set_option trace.profiler true in
/-- The frame loop reads syscall arguments at register index plus two and
stops at the lesser of the requested count and the frame list length. -/
theorem tcbWriteRegisters_frameLoopA (hStart : I 0 s)
    (hWrite : ∀ (s' : S) (j arg : U64) (hj : j.val < frameRegisters.length),
      j.val < count.val → arg.val = j.val + 2 → I j.val s' →
      (do
        let raw ← msg.syscall_arg st s' caller buf arg
        let reg := Endp.regIdxA frameRegisters[j.val]
        let sanitised ← regs.sanitise_for_tcb st s' dest reg raw
        obj.Tcb.set_reg st dest s' reg sanitised) ⦃ s'' => I (j.val + 1) s'' ⦄) :
    tcb.write_registers_loop0 st s dest buf caller count 0#u64 ⦃ s' =>
      I (min frameRegisters.length count.val) s' ⦄ := by
  have hFrame : frameRegisters.length = 17 := rfl
  have hN : tcb.N_FRAME.val = 17 := by rw [tcb.N_FRAME]; rfl
  unfold tcb.write_registers_loop0
  apply loop.spec_decr_nat (measure := fun x => 17 - x.2.val)
    (inv := fun x => I x.2.val x.1 ∧ x.2.val ≤ min frameRegisters.length count.val)
  · rintro ⟨s', j⟩ ⟨hI, hLimit⟩
    change j.val ≤ min frameRegisters.length count.val at hLimit
    change I j.val s' at hI
    unfold tcb.write_registers_loop0.body
    dsimp only
    by_cases hFirst : j < tcb.N_FRAME
    · rw [if_pos hFirst]
      by_cases hCount : j < count
      · rw [if_pos hCount]
        have hj : j.val < frameRegisters.length := by rw [hFrame, ← hN]; exact hFirst
        have hj17 : j.val < 17 := hFrame ▸ hj
        have hCountVal : j.val < count.val := hCount
        have hSmall : j.val < 2 ^ 32 := by omega
        simp only [lift, bind_ok, tcbRegArray_indexA _ _ tcbFrameRegisters_eqA j hj hSmall]
        step as ⟨arg, hArg⟩
        refine writeRegsLoop_bindA _ _ _ _ (hWrite s' j arg hj hCountVal (by omega) hI) ?_
        intro s'' hJ
        step as ⟨j', hJ'⟩
        refine ⟨?_, ?_, ?_⟩
        · change I j'.val s''
          rw [show j'.val = j.val + 1 by omega]
          exact hJ
        · omega
        · omega
      · rw [if_neg hCount]
        have he : j.val = min frameRegisters.length count.val := by
          change ¬j.val < count.val at hCount
          omega
        exact (WP.spec_ok _).2 (he ▸ hI)
    · rw [if_neg hFirst]
      have he : j.val = min frameRegisters.length count.val := by
        change ¬j.val < tcb.N_FRAME.val at hFirst
        omega
      exact (WP.spec_ok _).2 (he ▸ hI)
  · exact ⟨hStart, Nat.zero_le _⟩

set_option trace.profiler true in
/-- The GP loop follows the frame prefix. Its first argument has index 19,
and each accepted iteration writes the corresponding GP register. -/
theorem tcbWriteRegisters_gpLoopA (hStart : I 0 s)
    (hWrite : ∀ (s' : S) (j arg : U64) (hj : j.val < gpRegisters.length),
      j.val + 17 < count.val → arg.val = j.val + 19 → I j.val s' →
      (do
        let raw ← msg.syscall_arg st s' caller buf arg
        let reg := Endp.regIdxA gpRegisters[j.val]
        let sanitised ← regs.sanitise_for_tcb st s' dest reg raw
        obj.Tcb.set_reg st dest s' reg sanitised) ⦃ s'' => I (j.val + 1) s'' ⦄) :
    tcb.write_registers_loop1 st s dest buf caller count 0#u64 ⦃ s' =>
      I (min gpRegisters.length (count.val - 17)) s' ⦄ := by
  have hGp : gpRegisters.length = 19 := rfl
  have hN : tcb.N_GP.val = 19 := by rw [tcb.N_GP]; rfl
  have hFrame : tcb.N_FRAME.val = 17 := by rw [tcb.N_FRAME]; rfl
  unfold tcb.write_registers_loop1
  apply loop.spec_decr_nat (measure := fun x => 19 - x.2.val)
    (inv := fun x => I x.2.val x.1 ∧ x.2.val ≤ min gpRegisters.length (count.val - 17))
  · rintro ⟨s', j⟩ ⟨hI, hLimit⟩
    change j.val ≤ min gpRegisters.length (count.val - 17) at hLimit
    change I j.val s' at hI
    unfold tcb.write_registers_loop1.body
    dsimp only
    by_cases hFirst : j < tcb.N_GP
    · rw [if_pos hFirst]
      have hj : j.val < gpRegisters.length := by rw [hGp, ← hN]; exact hFirst
      have hj19 : j.val < 19 := hGp ▸ hj
      step as ⟨i, hi⟩
      by_cases hCount : i < count
      · rw [if_pos hCount]
        have hiCount : i.val < count.val := hCount
        have hSmall : j.val < 2 ^ 32 := by omega
        simp only [lift, bind_ok, tcbRegArray_indexA _ _ tcbGpRegisters_eqA j hj hSmall]
        step as ⟨arg, hArg⟩
        refine writeRegsLoop_bindA _ _ _ _ (hWrite s' j arg hj (by omega) (by omega) hI) ?_
        intro s'' hJ
        step as ⟨j', hJ'⟩
        refine ⟨?_, ?_, ?_⟩
        · change I j'.val s''
          rw [show j'.val = j.val + 1 by omega]
          exact hJ
        · omega
        · omega
      · rw [if_neg hCount]
        have he : j.val = min gpRegisters.length (count.val - 17) := by
          change ¬i.val < count.val at hCount
          omega
        exact (WP.spec_ok _).2 (he ▸ hI)
    · rw [if_neg hFirst]
      have he : j.val = min gpRegisters.length (count.val - 17) := by
        change ¬j.val < tcb.N_GP.val at hFirst
        omega
      exact (WP.spec_ok _).2 (he ▸ hI)
  · exact ⟨hStart, Nat.zero_le _⟩

end
end Fl4ProofsA64.P3
