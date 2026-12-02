/-
P3 (AArch64): the inline part of a ReadRegisters Call reply.
[J] Read each source register from the state at that iteration and apply
the existing message-register relation to each destination write.
-/
import Fl4ProofsA64.P3.TcbInvokeWriteLoopsA
import Fl4ProofsA64.P3.EpMrsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- Only the beginning of the frame list can fit into the inline reply. -/
theorem tcbReadRegisters_frameInlineA {I : Nat → S → Prop} {s : S} {src caller n : U64}
    (hStart : I 0 s)
    (hWrite : ∀ (s' : S) (i : U64) (hi : i.val < frameRegisters.length),
      i.val < min n.val 4 → I i.val s' →
      (do
        let r ← msg.msg_register i
        obj.Tcb.set_reg st caller s' r
          (L.mem s' (Endp.regA src (Endp.regIdxA frameRegisters[i.val]))))
      ⦃ s'' => I (i.val + 1) s'' ⦄) :
    tcb.read_registers_loop0 st s src n caller 0#u64 ⦃ r =>
      r.2.val = min n.val 4 ∧ I r.2.val r.1 ⦄ := by
  have hFrame : frameRegisters.length = 17 := rfl
  have hNF : tcb.N_FRAME.val = 17 := by rw [tcb.N_FRAME]; rfl
  have hNM : msg.N_MSG_REGISTERS.val = 4 := by rw [msg.N_MSG_REGISTERS]; rfl
  unfold tcb.read_registers_loop0
  apply loop.spec_decr_nat (measure := fun r => min n.val 4 - r.2.val)
    (inv := fun r => I r.2.val r.1 ∧ r.2.val ≤ min n.val 4)
  · rintro ⟨s', i⟩ ⟨hI, hLimit⟩
    change i.val ≤ min n.val 4 at hLimit
    change I i.val s' at hI
    unfold tcb.read_registers_loop0.body
    dsimp only
    by_cases hi : i.val < min n.val 4
    · have hn : i < n := show i.val < n.val from by omega
      have hf : i < tcb.N_FRAME := show i.val < tcb.N_FRAME.val from by omega
      have hm : i < msg.N_MSG_REGISTERS := show i.val < msg.N_MSG_REGISTERS.val from by omega
      have hr : i.val < frameRegisters.length := by omega
      have hSmall : i.val < 2 ^ 32 := by omega
      rw [ite_eq_left hn, ite_eq_left hf, ite_eq_left hm]
      simp only [lift, bind_ok, tcbRegArray_indexA _ _ tcbFrameRegisters_eqA _ hr hSmall,
        tcb_reg_eqA, show regWA src (Endp.regIdxA frameRegisters[i.val]) =
          Endp.regA src (Endp.regIdxA frameRegisters[i.val]) from rfl]
      rw [← Std.bind_assoc]
      refine WP.spec_bind (hWrite s' i hr hi hI) ?_
      intro s'' hJ
      step as ⟨j, hj⟩
      refine ⟨?_, ?_, ?_⟩
      · change I j.val s''
        rw [show j.val = i.val + 1 by omega]
        exact hJ
      · omega
      · omega
    · have hEq : i.val = min n.val 4 := by omega
      have hDone : i.val = min n.val 4 ∧ I i.val s' := ⟨hEq, hI⟩
      by_cases hn : i < n
      · have hN : i.val < n.val := hn
        have hf : i < tcb.N_FRAME := show i.val < tcb.N_FRAME.val from by omega
        have hm : ¬i < msg.N_MSG_REGISTERS := show ¬i.val < msg.N_MSG_REGISTERS.val from by omega
        rw [ite_eq_left hn, ite_eq_left hf, ite_eq_right hm]
        exact (WP.spec_ok _).2 hDone
      · rw [ite_eq_right hn]
        exact (WP.spec_ok _).2 hDone
  · exact ⟨hStart, Nat.zero_le _⟩

set_option maxHeartbeats 800000 in
/-- Continue the frame prefix in the receive buffer, whose first word is
reserved for the tag. The input index is the number of inline words. -/
theorem tcbReadRegisters_frameBufferA {I : Nat → S → Prop} {s : S} {src n buf start : U64}
    (hStart : I start.val s) (hStartBound : start.val ≤ min n.val frameRegisters.length)
    (hWrite : ∀ (s' : S) (i j : U64) (hi : i.val < frameRegisters.length),
      i.val < n.val → j.val = i.val + 1 → I i.val s' →
      msg.buf_set st s' buf j
        (L.mem s' (Endp.regA src (Endp.regIdxA frameRegisters[i.val])))
      ⦃ s'' => I j.val s'' ⦄) :
    tcb.read_registers_loop1 st s src n buf start ⦃ r =>
      r.2.val = min n.val frameRegisters.length ∧ I r.2.val r.1 ⦄ := by
  have hFrame : frameRegisters.length = 17 := rfl
  have hNF : tcb.N_FRAME.val = 17 := by rw [tcb.N_FRAME]; rfl
  unfold tcb.read_registers_loop1
  apply loop.spec_decr_nat (measure := fun r => min n.val frameRegisters.length - r.2.val)
    (inv := fun r => I r.2.val r.1 ∧ r.2.val ≤ min n.val frameRegisters.length)
  · rintro ⟨s', i⟩ ⟨hI, hLimit⟩
    change i.val ≤ min n.val frameRegisters.length at hLimit
    change I i.val s' at hI
    unfold tcb.read_registers_loop1.body
    dsimp only
    by_cases hn : i < n
    · rw [ite_eq_left hn]
      have hn' : i.val < n.val := hn
      by_cases hf : i < tcb.N_FRAME
      · rw [ite_eq_left hf]
        have hf' : i.val < tcb.N_FRAME.val := hf
        have hr : i.val < frameRegisters.length := by omega
        have hSmall : i.val < 2 ^ 32 := by omega
        simp only [lift, bind_ok, tcbRegArray_indexA _ _ tcbFrameRegisters_eqA _ hr hSmall,
          tcb_reg_eqA, show regWA src (Endp.regIdxA frameRegisters[i.val]) =
            Endp.regA src (Endp.regIdxA frameRegisters[i.val]) from rfl]
        step as ⟨j, hj⟩
        have hNext : j.val = i.val + 1 := by omega
        refine WP.spec_bind (hWrite s' i j hr hn' hNext hI) ?_
        intro s'' hJ
        have hBound : j.val ≤ min n.val frameRegisters.length := by omega
        have hDecrease : min n.val frameRegisters.length - j.val <
            min n.val frameRegisters.length - i.val := by omega
        exact (WP.spec_ok _).2 ⟨hJ, hBound, hDecrease⟩
      · rw [ite_eq_right hf]
        have hf' : ¬i.val < tcb.N_FRAME.val := hf
        have he : i.val = min n.val frameRegisters.length := by omega
        exact (WP.spec_ok _).2 ⟨he, hI⟩
    · rw [ite_eq_right hn]
      have hn' : ¬i.val < n.val := hn
      have he : i.val = min n.val frameRegisters.length := by omega
      exact (WP.spec_ok _).2 ⟨he, hI⟩
  · exact ⟨hStart, hStartBound⟩

set_option maxHeartbeats 800000 in
/-- GP words follow the seventeen frame words in the receive buffer. The
returned index counts GP words only, and each write skips the tag word. -/
theorem tcbReadRegisters_gpBufferA {I : Nat → S → Prop} {s : S} {src n buf : U64}
    (hStart : I 0 s)
    (hWrite : ∀ (s' : S) (k j : U64) (hk : k.val < gpRegisters.length),
      k.val + 17 < n.val → j.val = k.val + 18 → I k.val s' →
      msg.buf_set st s' buf j
        (L.mem s' (Endp.regA src (Endp.regIdxA gpRegisters[k.val])))
      ⦃ s'' => I (k.val + 1) s'' ⦄) :
    tcb.read_registers_loop3 st s src n buf 0#u64 ⦃ r =>
      r.2.val = min gpRegisters.length (n.val - 17) ∧ I r.2.val r.1 ⦄ := by
  have hGp : gpRegisters.length = 19 := rfl
  have hNG : tcb.N_GP.val = 19 := by rw [tcb.N_GP]; rfl
  have hNF : tcb.N_FRAME.val = 17 := by rw [tcb.N_FRAME]; rfl
  unfold tcb.read_registers_loop3
  apply loop.spec_decr_nat (measure := fun r => min gpRegisters.length (n.val - 17) - r.2.val)
    (inv := fun r => I r.2.val r.1 ∧ r.2.val ≤ min gpRegisters.length (n.val - 17))
  · rintro ⟨s', k⟩ ⟨hI, hLimit⟩
    change k.val ≤ min gpRegisters.length (n.val - 17) at hLimit
    change I k.val s' at hI
    unfold tcb.read_registers_loop3.body
    dsimp only
    by_cases hg : k < tcb.N_GP
    · rw [ite_eq_left hg]
      have hg' : k.val < tcb.N_GP.val := hg
      have hk : k.val < gpRegisters.length := by omega
      step as ⟨i, hi⟩
      by_cases hn : i < n
      · rw [ite_eq_left hn]
        have hn' : i.val < n.val := hn
        have hSmall : k.val < 2 ^ 32 := by omega
        simp only [lift, bind_ok, tcbRegArray_indexA _ _ tcbGpRegisters_eqA _ hk hSmall,
          tcb_reg_eqA, show regWA src (Endp.regIdxA gpRegisters[k.val]) =
            Endp.regA src (Endp.regIdxA gpRegisters[k.val]) from rfl]
        step as ⟨j, hj⟩
        have hIndex : j.val = k.val + 18 := by omega
        refine WP.spec_bind (hWrite s' k j hk (by omega) hIndex hI) ?_
        intro s'' hJ
        step as ⟨k', hk'⟩
        refine ⟨?_, ?_, ?_⟩
        · change I k'.val s''
          rw [show k'.val = k.val + 1 by omega]
          exact hJ
        · omega
        · omega
      · rw [ite_eq_right hn]
        have hn' : ¬i.val < n.val := hn
        have he : k.val = min gpRegisters.length (n.val - 17) := by omega
        exact (WP.spec_ok _).2 ⟨he, hI⟩
    · rw [ite_eq_right hg]
      have hg' : ¬k.val < tcb.N_GP.val := hg
      have he : k.val = min gpRegisters.length (n.val - 17) := by omega
      exact (WP.spec_ok _).2 ⟨he, hI⟩
  · exact ⟨hStart, Nat.zero_le _⟩

/-- The extracted GP inline variants all start after the four inline words. -/
theorem tcbReadRegisters_gpInlineEqA (s : S) (src n caller i : U64) :
    tcb.read_registers_loop4 st s src n caller i = tcb.read_registers_loop2 st s src n caller i ∧
    tcb.read_registers_loop6 st s src n caller i = tcb.read_registers_loop2 st s src n caller i ∧
    tcb.read_registers_loop8 st s src n caller i = tcb.read_registers_loop2 st s src n caller i :=
  ⟨rfl, rfl, rfl⟩

/-- All three alternatives for buffered GP reply use the same loop. -/
theorem tcbReadRegisters_gpBufferEqA (s : S) (src n buf i : U64) :
    tcb.read_registers_loop5 st s src n buf i = tcb.read_registers_loop3 st s src n buf i ∧
    tcb.read_registers_loop7 st s src n buf i = tcb.read_registers_loop3 st s src n buf i ∧
    tcb.read_registers_loop9 st s src n buf i = tcb.read_registers_loop3 st s src n buf i :=
  ⟨rfl, rfl, rfl⟩

/-- On A64 no GP source word can occupy an inline message register. -/
theorem tcbReadRegisters_gpInlineEmptyA (s : S) (src n caller : U64) :
    tcb.read_registers_loop2 st s src n caller 0#u64 = ok (s, 0#u64) := by
  have hZero : 0#u64 < tcb.N_GP := by rw [tcb.N_GP]; decide
  have hAdd : 0#u64 + tcb.N_FRAME = ok 17#u64 := by rw [tcb.N_FRAME]; rfl
  have hMR : ¬17#u64 < msg.N_MSG_REGISTERS := by rw [msg.N_MSG_REGISTERS]; decide
  have hLoop : tcb.read_registers_loop2 st s src n caller 0#u64 ⦃ r => r = (s, 0#u64) ⦄ := by
    unfold tcb.read_registers_loop2
    apply loop.spec_decr_nat (measure := fun _ => 0) (inv := fun r => r = (s, 0#u64))
    · rintro r rfl
      unfold tcb.read_registers_loop2.body
      simp only [ite_eq_left hZero, hAdd, bind_ok, ite_eq_right hMR, ite_self]
      exact (WP.spec_ok _).2 rfl
    · rfl
  exact eq_of_spec_fd hLoop

end
end Fl4ProofsA64.P3
