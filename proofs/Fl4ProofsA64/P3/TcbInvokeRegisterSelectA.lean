/-
P3 (AArch64): the ReadRegisters, WriteRegisters and CopyRegisters
selectors, with the actual pre-Restart error order.
[S] Where a target or source stall is executed, it leaves the states unchanged.
-/
import Fl4ProofsA64.P3.TcbInvokeRegsA
import Fl4ProofsA64.P1.VcpuHooks

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
variable {s sRestart : S} {a : A} {target src flags count tailLength srcSlot : U64} {ctx : tcb.Ctx}

private theorem tcbRegCountA : tcb.N_FRAME + tcb.N_GP = ok 36#u64 := by
  rw [tcb.N_FRAME, tcb.N_GP]
  rfl

theorem tcbReadRegisters_countErrorA
    (hst : smp.remote_tcb_stall st ar s a target = ok (s, a))
    (hlen : ¬ctx.length < 2#u64)
    (hf : tcb.arg st s ctx 0#u64 = ok flags) (hn : tcb.arg st s ctx 1#u64 = ok count)
    (hrange : count < 1#u64 ∨ 36#u64 < count) :
    tcb.decode st ar s a fl4_abi.label.TCBReadRegisters target ctx =
      ok (.Err (.Sys (.RangeError 1#u64 36#u64)), s, a) := by
  rw [tcbReadRegisters_programA hst]
  simp only [tcb.decode_read_registers, if_neg hlen, hf, hn, bind_ok, tcbRegCountA]
  by_cases hlo : count < 1#u64
  · simp only [if_pos hlo, error.range, bind_ok]
  · simp only [if_neg hlo, if_pos (hrange.resolve_left hlo), error.range, bind_ok]

theorem tcbReadRegisters_acceptedA
    (hst : smp.remote_tcb_stall st ar s a target = ok (s, a))
    (hlen : ¬ctx.length < 2#u64)
    (hf : tcb.arg st s ctx 0#u64 = ok flags) (hn : tcb.arg st s ctx 1#u64 = ok count)
    (hlo : ¬count < 1#u64) (hhi : ¬36#u64 < count) (hself : target ≠ L.curW s)
    (hr : tcb.restart_caller st s = ok sRestart) :
    tcb.decode st ar s a fl4_abi.label.TCBReadRegisters target ctx = (do
      let (sFinal, aFinal) ← tcb.read_registers st ar sRestart a target
        ((flags &&& 1#u64) != 0#u64) count ctx.call
      ok (.Ok (), sFinal, aFinal)) := by
  rw [tcbReadRegisters_programA hst]
  simp only [tcb.decode_read_registers, if_neg hlen, hf, hn, bind_ok, tcbRegCountA, if_neg hlo,
    if_neg hhi, cur_thread_ok, obj.Tcb.Insts.CoreCmpPartialEqTcb.eq,
    decide_eq_false hself, Bool.false_eq_true, ite_false, hr, lift]

/-- A Send performs optional source suspension and sets the caller Running.
It takes the caller from before source suspension. -/
theorem tcbReadRegisters_sendA (s : S) (a : A) (src count : U64) (suspend : Bool) :
    tcb.read_registers st ar s a src suspend count false = (do
      let (sSuspended, aSuspended) ← if suspend then sched.suspend st ar s a src else ok (s, a)
      let sFinal ← sched.set_thread_state st sSuspended (L.curW s) sched.TS_RUNNING
      ok (sFinal, aSuspended)) := by
  simp only [tcb.read_registers, cur_thread_ok, bind_ok, Bool.false_eq_true, ite_false]

/-- The raw count is compared with the actual remaining message length
before any self-target check or Restart. -/
theorem tcbWriteRegisters_countErrorA
    (hst : smp.remote_tcb_stall st ar s a target = ok (s, a))
    (hlen : ¬ctx.length < 2#u64)
    (hf : tcb.arg st s ctx 0#u64 = ok flags) (hn : tcb.arg st s ctx 1#u64 = ok count)
    (htail : ctx.length - 2#u64 = ok tailLength) (hshort : tailLength < count) :
    tcb.decode st ar s a fl4_abi.label.TCBWriteRegisters target ctx =
      ok (.Err (.Sys .TruncatedMessage), s, a) := by
  rw [tcbWriteRegisters_programA hst]
  simp only [tcb.decode_write_registers, if_neg hlen, hf, hn, htail, bind_ok, if_pos hshort, error.truncated]

theorem tcbWriteRegisters_acceptedA
    (hst : smp.remote_tcb_stall st ar s a target = ok (s, a))
    (hlen : ¬ctx.length < 2#u64)
    (hf : tcb.arg st s ctx 0#u64 = ok flags) (hn : tcb.arg st s ctx 1#u64 = ok count)
    (htail : ctx.length - 2#u64 = ok tailLength) (henough : ¬tailLength < count)
    (hself : target ≠ L.curW s) (hr : tcb.restart_caller st s = ok sRestart) :
    tcb.decode st ar s a fl4_abi.label.TCBWriteRegisters target ctx = (do
      let (sFinal, aFinal) ← tcb.write_registers st ar sRestart a target
        ((flags &&& 1#u64) != 0#u64) count ctx.buf
      ok (.Ok (), sFinal, aFinal)) := by
  rw [tcbWriteRegisters_programA hst]
  simp only [tcb.decode_write_registers, if_neg hlen, hf, hn, htail, bind_ok, if_neg henough,
    cur_thread_ok, obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, decide_eq_false hself, Bool.false_eq_true,
    ite_false, hr, lift]

/-- The source Thread-cap check precedes the source stall. The actual
caller Restart then hands the unchanged flag word to the copy body. -/
theorem tcbCopyRegisters_acceptedA
    (hst : smp.remote_tcb_stall st ar s a target = ok (s, a))
    (he : tcb.extra_with_length ctx 0#usize 1#u64 = ok (.Ok srcSlot))
    (hf : tcb.arg st s ctx 0#u64 = ok flags)
    (hc : obj.Slot.cap st srcSlot s = ok (.Thread src))
    (hsrc : smp.remote_tcb_stall st ar s a src = ok (s, a))
    (hr : tcb.restart_caller st s = ok sRestart) :
    tcb.decode st ar s a fl4_abi.label.TCBCopyRegisters target ctx =
      tcb.copy_registers st ar sRestart a target src flags := by
  rw [tcbCopyRegisters_programA hst]
  simp only [tcb.decode_copy_registers, he, hf, tcb.thread_arg, hc, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, hsrc, uncurry_apply_pair, hr]

/-- ReadRegisters rejects a short message before reading either argument. -/
theorem tcbReadRegisters_truncatedA
    (hst : smp.remote_tcb_stall st ar s a target = ok (s, a))
    (hlen : ctx.length < 2#u64) :
    tcb.decode st ar s a fl4_abi.label.TCBReadRegisters target ctx =
      ok (.Err (.Sys .TruncatedMessage), s, a) := by
  rw [tcbReadRegisters_programA hst]
  simp only [tcb.decode_read_registers, if_pos hlen, error.truncated, bind_ok]

/-- ReadRegisters rejects self only after the count passes both bounds. -/
theorem tcbReadRegisters_selfA
    (hst : smp.remote_tcb_stall st ar s a target = ok (s, a))
    (hlen : ¬ctx.length < 2#u64)
    (hf : tcb.arg st s ctx 0#u64 = ok flags) (hn : tcb.arg st s ctx 1#u64 = ok count)
    (hlo : ¬count < 1#u64) (hhi : ¬36#u64 < count) (hself : target = L.curW s) :
    tcb.decode st ar s a fl4_abi.label.TCBReadRegisters target ctx =
      ok (.Err (.Sys .IllegalOperation), s, a) := by
  rw [tcbReadRegisters_programA hst]
  simp only [tcb.decode_read_registers, if_neg hlen, hf, hn, bind_ok, tcbRegCountA,
    if_neg hlo, if_neg hhi, cur_thread_ok, obj.Tcb.Insts.CoreCmpPartialEqTcb.eq,
    hself, decide_eq_true_eq, ite_true, error.illegal]

/-- WriteRegisters requires both its flag and count words. -/
theorem tcbWriteRegisters_truncatedA
    (hst : smp.remote_tcb_stall st ar s a target = ok (s, a))
    (hlen : ctx.length < 2#u64) :
    tcb.decode st ar s a fl4_abi.label.TCBWriteRegisters target ctx =
      ok (.Err (.Sys .TruncatedMessage), s, a) := by
  rw [tcbWriteRegisters_programA hst]
  simp only [tcb.decode_write_registers, if_pos hlen, error.truncated, bind_ok]

/-- A complete WriteRegisters payload still rejects the current thread. -/
theorem tcbWriteRegisters_selfA
    (hst : smp.remote_tcb_stall st ar s a target = ok (s, a))
    (hlen : ¬ctx.length < 2#u64)
    (hf : tcb.arg st s ctx 0#u64 = ok flags) (hn : tcb.arg st s ctx 1#u64 = ok count)
    (htail : ctx.length - 2#u64 = ok tailLength) (henough : ¬tailLength < count)
    (hself : target = L.curW s) :
    tcb.decode st ar s a fl4_abi.label.TCBWriteRegisters target ctx =
      ok (.Err (.Sys .IllegalOperation), s, a) := by
  rw [tcbWriteRegisters_programA hst]
  simp only [tcb.decode_write_registers, if_neg hlen, hf, hn, htail, bind_ok, if_neg henough,
    cur_thread_ok, obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, hself, decide_eq_true_eq, ite_true, error.illegal]

/-- CopyRegisters checks the extra slot and message length before reading flags. -/
theorem tcbCopyRegisters_truncatedA
    (hst : smp.remote_tcb_stall st ar s a target = ok (s, a))
    (he : tcb.extra_with_length ctx 0#usize 1#u64 = ok (.Err (.Sys .TruncatedMessage))) :
    tcb.decode st ar s a fl4_abi.label.TCBCopyRegisters target ctx =
      ok (.Err (.Sys .TruncatedMessage), s, a) := by
  rw [tcbCopyRegisters_programA hst]
  simp only [tcb.decode_copy_registers, he, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, Std.bind_tc_ok]

/-- A non-Thread extra capability fails before either source stall or caller Restart. -/
theorem tcbCopyRegisters_badSourceA {cap : capability.Cap}
    (hst : smp.remote_tcb_stall st ar s a target = ok (s, a))
    (he : tcb.extra_with_length ctx 0#usize 1#u64 = ok (.Ok srcSlot))
    (hf : tcb.arg st s ctx 0#u64 = ok flags) (hc : obj.Slot.cap st srcSlot s = ok cap)
    (hKind : ∀ p, cap ≠ .Thread p) :
    tcb.decode st ar s a fl4_abi.label.TCBCopyRegisters target ctx =
      ok (.Err (.Sys (.InvalidCapability 1#u64)), s, a) := by
  rw [tcbCopyRegisters_programA hst]
  cases cap with
  | Thread p => exact (hKind p rfl).elim
  | _ =>
    simp only [tcb.decode_copy_registers, he, hf, tcb.thread_arg, hc, bind_ok, error.invalid_cap,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok]

end
end Fl4ProofsA64.P3
