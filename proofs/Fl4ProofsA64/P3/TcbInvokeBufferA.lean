/-
P3 (AArch64): SetIPCBuffer derivation, accepted dispatch, and local install.
[S] The dispatch stall is quiet.
[J] The live checks use the named state after slot deletion and buffer write.
-/
import Fl4ProofsA64.P3.TcbInvokeTimeoutA
import Fl4ProofsA64.P1.MdbIpcBuf

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
variable {s sRestart : S} {a : A} {t baddr src : U64} {ctx : tcb.Ctx}

set_option trace.profiler true in
/-- A zero buffer still reads the extra slot. It selects a null source
without deriving the cap so the installation clears the old buffer slot. -/
theorem tcbDeriveBuffer_zeroA {cap : capability.Cap} (hc : obj.Slot.cap st src s = ok cap) :
    tcb.derive_for_buffer st s 0#u64 src = ok (.Ok (cap, 0#u64)) := by
  simp only [tcb.derive_for_buffer, if_pos rfl, ite_true, hc, bind_ok]

set_option trace.profiler true in
/-- For a nonzero address, the concrete validity guard is applied to the
derived native, unmapped frame, even when the source frame was Stage 2. -/
theorem tcbDeriveBuffer_frameA {p rights asid va : U64} {size : capability.FrameSize}
    {dev mapped stage2 : Bool} (hn : baddr ≠ 0#u64)
    (hc : obj.Slot.cap st src s = ok (.Frame p size rights dev mapped stage2 asid va)) :
    tcb.derive_for_buffer st s baddr src = (do
      let frame := capability.Cap.Frame p size rights dev false false 0#u64 0#u64
      let r ← vspace.check_valid_ipc_buffer baddr frame
      match r with
      | .Ok _ => ok (.Ok (frame, src))
      | .Err e => ok (.Err e)) := by
  simp only [tcb.derive_for_buffer, if_neg hn, hc, bind_ok, objects.derive_cap,
    core.result.Result.Insts.CoreOpsTry.branch]
  congr 1
  funext r
  cases r <;> simp only [bind_ok, Std.bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

set_option trace.profiler true in
/-- A successful decode performs Restart and installs the selected buffer.
A full install error is returned with the state it reached. -/
theorem tcbSetIPCBuffer_selectedA {sel : capability.Cap × obj.Slot}
    (hStall : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hExtra : tcb.extra_with_length ctx 0#usize 1#u64 = ok (.Ok src))
    (hArg : tcb.arg st s ctx 0#u64 = ok baddr)
    (hDerive : tcb.derive_for_buffer st s baddr src = ok (.Ok sel))
    (hRestart : tcb.restart_caller st s = ok sRestart) :
    tcb.decode st ar s a fl4_abi.label.TCBSetIPCBuffer t ctx =
      tcb.install_buffer st ar sRestart a t ctx.slot baddr sel := by
  rw [tcbSetIPCBuffer_programA hStall]
  simp only [tcb.decode_set_ipc_buffer, hExtra, hArg, hDerive, hRestart,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have h1 : ((tcb.UPDATE_IPC_BUFFER &&& tcb.UPDATE_FAULT) != 0#u64) = false := by
    rw [tcb.UPDATE_IPC_BUFFER, tcb.UPDATE_FAULT]; decide
  have h2 : ((tcb.UPDATE_IPC_BUFFER &&& tcb.UPDATE_TIMEOUT) != 0#u64) = false := by
    rw [tcb.UPDATE_IPC_BUFFER, tcb.UPDATE_TIMEOUT]; decide
  have h3 : ((tcb.UPDATE_IPC_BUFFER &&& tcb.UPDATE_SPACE) != 0#u64) = false := by
    rw [tcb.UPDATE_IPC_BUFFER, tcb.UPDATE_SPACE]; decide
  have h4 : ((tcb.UPDATE_IPC_BUFFER &&& tcb.UPDATE_IPC_BUFFER) != 0#u64) = true := by
    rw [tcb.UPDATE_IPC_BUFFER]; decide
  simp only [tcb.thread_control_caps, lift, bind_ok, h1, h2, h3, h4,
    Bool.false_eq_true, ite_false, ite_true]
  calc
    _ = Aeneas.Std.bind (tcb.install_buffer st ar sRestart a t ctx.slot baddr sel) ok := by
      change Aeneas.Std.bind (tcb.install_buffer st ar sRestart a t ctx.slot baddr sel) _ = _
      congr 1
      funext r
      rcases r with ⟨r, sFinal, aFinal⟩
      exact tcbCapControl_returnA r sFinal aFinal
    _ = _ := Std.bind_pure _

set_option trace.profiler true in
/-- With source zero the successful clear writes the raw zero buffer
address after deletion and skips both live cap reads and insertion. -/
theorem tcbInstallBuffer_clearA {sDeleted sBuffer : S} {aDeleted : A}
    {invSlot dest : U64} {cap : capability.Cap}
    (hSlot : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok dest)
    (hDelete : cdt.delete st ar s a dest true = ok (.Ok (), sDeleted, aDeleted))
    (hBuffer : obj.Tcb.set_ipc_buffer st t sDeleted 0#u64 = ok sBuffer) :
    tcb.install_buffer st ar s a t invSlot 0#u64 (cap, 0#u64) = (do
      let sFinal ← if t = L.curW sBuffer then sched.reschedule_required st sBuffer else ok sBuffer
      ok (.Ok (), sFinal, aDeleted)) := by
  have h0 : obj.Slot.is_null (0#u64) = ok true := rfl
  rw [tcb.install_buffer]
  simp only [hSlot, hDelete, bind_ok, uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch, hBuffer]
  simp only [tcb.still_valid, h0, bind_ok, ite_true, Bool.false_eq_true, ite_false,
    cur_thread_ok, obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, decide_eq_true_eq]
  by_cases h : t = L.curW sBuffer
  · simp only [if_pos h, Std.bind_assoc, bind_ok]
  · simp only [if_neg h, bind_ok]

end
end Fl4ProofsA64.P3
