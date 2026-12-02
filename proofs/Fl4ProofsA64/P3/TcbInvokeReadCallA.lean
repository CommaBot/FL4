/-
P3 (AArch64): concrete Call reply of ReadRegisters. The inline loop
runs first. The receive buffer can carry the remaining frame and GP
words. The final badge, message tag and Running actions are explicit.
-/
import Fl4ProofsA64.P3.TcbInvokeReadLoopsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

/-- ReadRegisters payload after the badge has been cleared. -/
def tcbReadRegisters_dataProgramA (s : S) (src caller n buf : U64) : Result (S × U64) := do
  let (sInline, i) ← tcb.read_registers_loop0 st s src n caller 0#u64
  let (sFrame, frameCount) ←
    if buf != 0#u64 then
      if i < n ∧ i < tcb.N_FRAME then tcb.read_registers_loop1 st sInline src n buf i
      else ok (sInline, i)
    else ok (sInline, i)
  let (sGp, gpCount) ←
    if buf != 0#u64 then
      if 17#u64 < n then tcb.read_registers_loop3 st sFrame src n buf 0#u64
      else ok (sFrame, 0#u64)
    else ok (sFrame, 0#u64)
  ok (sGp, core.num.U64.wrapping_add gpCount frameCount)

set_option maxHeartbeats 1400000 in
/-- The extracted Call sends a zero badge and a zero-label, no-caps reply.
The caller used for all of these writes is captured before source suspension. -/
theorem tcbReadRegisters_callProgramA (s : S) (a : A) (src n : U64) (suspendSource : Bool) :
    tcb.read_registers st ar s a src suspendSource n true = (do
      let caller := L.curW s
      let (sSuspend, aSuspend) ←
        if suspendSource then sched.suspend st ar s a src else ok (s, a)
      let buf ← msg.lookup_ipc_buffer st sSuspend true caller
      let sBadge ← obj.Tcb.set_reg st caller sSuspend layout.reg.BADGE 0#u64
      let (sGp, count) ← tcbReadRegisters_dataProgramA (st := st) sBadge src caller n buf
      let tag ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 count
      let sTag ← msg.set_msg_info st sGp caller tag
      let sRun ← sched.set_thread_state st sTag caller sched.TS_RUNNING
      ok (sRun, aSuspend)) := by
  simp only [tcb.read_registers, tcbReadRegisters_dataProgramA, cur_thread_ok,
    Std.bind_assoc, bind_ok, uncurry_apply_pair, ite_true]
  congr 1
  funext suspended
  obtain ⟨sSuspend, aSuspend⟩ := suspended
  simp only [uncurry_apply_pair]
  congr 1
  funext buf
  congr 1
  funext sBadge
  congr 1
  funext inline
  obtain ⟨sInline, i⟩ := inline
  simp only [uncurry_apply_pair]
  have h2 (u : S) := tcbReadRegisters_gpInlineEmptyA (st := st) u src n (L.curW s)
  have h4 (u : S) := (tcbReadRegisters_gpInlineEqA (st := st) u src n (L.curW s) 0#u64).1
  have h6 (u : S) := (tcbReadRegisters_gpInlineEqA (st := st) u src n (L.curW s) 0#u64).2.1
  have h8 (u : S) := (tcbReadRegisters_gpInlineEqA (st := st) u src n (L.curW s) 0#u64).2.2
  have h5 (u : S) := (tcbReadRegisters_gpBufferEqA (st := st) u src n buf 0#u64).1
  have h7 (u : S) := (tcbReadRegisters_gpBufferEqA (st := st) u src n buf 0#u64).2.1
  have h9 (u : S) := (tcbReadRegisters_gpBufferEqA (st := st) u src n buf 0#u64).2.2
  have hGP : 0#u64 < tcb.N_GP := by rw [tcb.N_GP]; decide
  have hAdd : 0#u64 + tcb.N_FRAME = ok 17#u64 := by rw [tcb.N_FRAME]; rfl
  by_cases hBuf : (buf != 0#u64) = true
  · by_cases hCount : i < n
    · by_cases hFrame : i < tcb.N_FRAME
      · simp only [hBuf, hCount, hFrame, and_self, ite_true, h2, bind_ok, uncurry_apply_pair,
          hGP, hAdd, lift]
        by_cases hMore : 17#u64 < n <;>
          simp only [hMore, ite_true, ite_false, Std.bind_assoc, bind_ok, uncurry_apply_pair] <;>
          (congr 1; funext q; obtain ⟨q, j⟩ := q; simp only [Std.bind_assoc, bind_ok, uncurry_apply_pair]) <;>
          (congr 1; funext q; obtain ⟨q, j⟩ := q; simp only [bind_ok, uncurry_apply_pair])
      · simp only [hBuf, hCount, hFrame, and_false, ite_true, ite_false, h4, h2, bind_ok,
          uncurry_apply_pair, hGP, hAdd, h5, lift]
        by_cases hMore : 17#u64 < n <;>
          simp only [hMore, ite_true, ite_false, Std.bind_assoc, bind_ok, uncurry_apply_pair] <;>
          (congr 1; funext q; obtain ⟨q, j⟩ := q; simp only [bind_ok, uncurry_apply_pair])
    · simp only [hBuf, hCount, false_and, ite_true, ite_false, h6, h2, bind_ok,
        uncurry_apply_pair, hGP, hAdd, h7, lift]
      by_cases hMore : 17#u64 < n <;>
        simp only [hMore, ite_true, ite_false, Std.bind_assoc, bind_ok, uncurry_apply_pair] <;>
        (congr 1; funext q; obtain ⟨q, j⟩ := q; simp only [bind_ok, uncurry_apply_pair])
  · simp only [ite_eq_right hBuf, h8, h2, bind_ok, uncurry_apply_pair, lift]

/-- A bounded ReadRegisters count fits the tag field. With a buffer the
frame and GP counts sum to the requested count. Without one the inline
count is the whole reply. -/
theorem tcbReadRegisters_replyCountA {n frameCount gpCount : U64}
    (hBound : n.val ≤ 36) (hasBuffer : Bool)
    (hFrame : frameCount.val = if hasBuffer then min n.val 17 else min n.val 4)
    (hGp : gpCount.val = if hasBuffer then min 19 (n.val - 17) else 0) :
    (core.num.U64.wrapping_add gpCount frameCount).val =
      (if hasBuffer then n.val else min n.val 4) := by
  have hSmall : gpCount.val + frameCount.val < 2 ^ 64 := by
    cases hasBuffer <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hFrame hGp <;> omega
  have hWrap : (core.num.U64.wrapping_add gpCount frameCount).val =
      gpCount.val + frameCount.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]
    omega
  rw [hWrap]
  cases hasBuffer <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hFrame hGp ⊢ <;> omega

end
end Fl4ProofsA64.P3
