/-
P3 (AArch64): SetTimeoutEndpoint and the shared fault-handler cap check.
[S] Target stall is quiet.
[J] The typed extra cap and Restart are observed at decode. The slot-4
installation relation is supplied at the post-Restart state.
-/
import Fl4ProofsA64.P3.TcbInvokeSlotPostA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

private theorem timeoutRightsA (send recv grant grantReply : Bool) :
    hasHandlerRights (.endpointCap p b (rightsOfA send recv grant grantReply)) ↔
      send = true ∧ (grant = true ∨ grantReply = true) := by
  unfold hasHandlerRights
  rw [← Set.nonempty_iff_ne_empty]
  change (send = true ∧ ({Rights.allowGrant, .allowGrantReply} ∩
    rightsOfA send recv grant grantReply).Nonempty) ↔ _
  constructor
  · rintro ⟨hs, r, hr, hrights⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with (rfl | rfl)
    · exact ⟨hs, Or.inl hrights⟩
    · exact ⟨hs, Or.inr hrights⟩
  · rintro ⟨hs, hg | hgr⟩
    · exact ⟨hs, .allowGrant, Set.mem_insert _ _, hg⟩
    · exact ⟨hs, .allowGrantReply, Set.mem_insert_of_mem _ rfl, hgr⟩

set_option trace.profiler true in
/-- Supported capabilities give the same result in both fault-handler checks. -/
theorem tcbValidFaultHandlerA (c : capability.Cap) (hw : CapWfA c) :
    faults.valid_fault_handler c = ok true ↔ validFaultHandler (absCapA c) := by
  have hne : (ok false : Result Bool) ≠ ok true := fun h => Bool.noConfusion (ok_inj_ff h)
  cases c <;> try exact hw.elim
  all_goals simp only [faults.valid_fault_handler, validFaultHandler, absCapA, isEpCap,
    Bool.false_eq_true, false_and, false_or, true_or, true_and, reduceCtorEq, hne, iff_self]
  case Endpoint p b send recv grant grantReply =>
    rw [timeoutRightsA]
    cases send <;> cases grant <;> cases grantReply <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, eq_self, hne, true_and,
        false_and, true_or, false_or, or_false, iff_self]

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A}
variable {s sRestart : S} {a : A} {t src : U64} {ctx : tcb.Ctx} {cap : capability.Cap}

private theorem timeoutControl_returnA (r : core.result.Result Unit error.Exc) (sFinal : S) (aFinal : A) :
    (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => ok (core.result.Result.Ok (), sFinal, aFinal)
      | .Break residual =>
        let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame error.Exc) residual
        ok (r', sFinal, aFinal)) = ok (r, sFinal, aFinal) := by
  cases r with
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

set_option trace.profiler true in
theorem tcbSetTimeoutEndpoint_invalidA
    (hStall : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hExtra : tcb.extra_with_length ctx 0#usize 0#u64 = ok (.Ok src))
    (hCap : obj.Slot.cap st src s = ok cap)
    (hValid : faults.valid_fault_handler cap = ok false) :
    tcb.decode st ar s a fl4_abi.label.TCBSetTimeoutEndpoint t ctx =
      ok (.Err (.Sys (.InvalidCapability 1#u64)), s, a) := by
  rw [tcbSetTimeoutEndpoint_programA hStall]
  simp only [tcb.decode_set_timeout_endpoint, hExtra, hCap, hValid, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ite_false, error.invalid_cap]

set_option trace.profiler true in
/-- Acceptance exposes the actual timeout slot installation after Restart. -/
theorem tcbSetTimeoutEndpoint_selectedA
    (hStall : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hExtra : tcb.extra_with_length ctx 0#usize 0#u64 = ok (.Ok src))
    (hCap : obj.Slot.cap st src s = ok cap)
    (hValid : faults.valid_fault_handler cap = ok true)
    (hRestart : tcb.restart_caller st s = ok sRestart) :
    tcb.decode st ar s a fl4_abi.label.TCBSetTimeoutEndpoint t ctx = (do
      let (r, sFinal, aFinal) ← tcb.install_tcb_cap st ar sRestart a t ctx.slot
        layout.tcb.SLOT_TIMEOUT_HANDLER cap src
      ok (r, sFinal, aFinal)) := by
  rw [tcbSetTimeoutEndpoint_programA hStall]
  simp only [tcb.decode_set_timeout_endpoint, hExtra, hCap, hValid, hRestart, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, ite_true]
  have hn0 : ((tcb.UPDATE_TIMEOUT &&& tcb.UPDATE_FAULT) != 0#u64) = false := by
    rw [tcb.UPDATE_TIMEOUT, tcb.UPDATE_FAULT]; decide
  have hn1 : ((tcb.UPDATE_TIMEOUT &&& tcb.UPDATE_SPACE) != 0#u64) = false := by
    rw [tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE]; decide
  have hn2 : ((tcb.UPDATE_TIMEOUT &&& tcb.UPDATE_IPC_BUFFER) != 0#u64) = false := by
    rw [tcb.UPDATE_TIMEOUT, tcb.UPDATE_IPC_BUFFER]; decide
  have ht : ((tcb.UPDATE_TIMEOUT &&& tcb.UPDATE_TIMEOUT) != 0#u64) = true := by
    rw [tcb.UPDATE_TIMEOUT]; decide
  simp only [tcb.thread_control_caps, lift, bind_ok, hn0, hn1, hn2, ht,
    Bool.false_eq_true, ite_false, ite_true]
  change Aeneas.Std.bind (tcb.install_tcb_cap st ar sRestart a t ctx.slot
    layout.tcb.SLOT_TIMEOUT_HANDLER cap src) _ = Aeneas.Std.bind _ _
  congr 1
  funext r
  rcases r with ⟨r, sFinal, aFinal⟩
  exact timeoutControl_returnA r sFinal aFinal

end

set_option trace.profiler true in
/-- The slot-4 outcome is an outcome of the actual abstract TCB invocation. -/
theorem tcbSetTimeoutEndpoint_specPostA {σRestart σFinal : State Unit}
    {t : ObjRef} {slot src : CslotPtr} {cap : Cap}
    (hInstall : (.ok (), σFinal) ∈ ((fl4InstallTcbCap t slot 4 (some (cap, src))).run σRestart).1) :
    (.ok [], σFinal) ∈
      ((fl4InvokeTcb (.threadControlCaps t slot none (some (cap, src)) none none none)).run σRestart).1 := by
  have hSkip (n : Nat) : fl4InstallTcbCap (Z := Unit) t slot n none = Fl4Spec.NonDetE.returnOk () := rfl
  have hFrame : fl4InstallTcbFrameCap (Z := Unit) t slot none = Fl4Spec.NonDetE.returnOk () := rfl
  simp only [fl4InvokeTcb, hSkip, hFrame]
  rw [run_bind_okD (run_returnOkD () σRestart)]
  refine mem_bindE_okD hInstall ?_
  rw [run_bind_okD (run_returnOkD () σFinal), run_bind_okD (run_returnOkD () σFinal),
    run_bind_okD (run_returnOkD () σFinal)]
  rfl

end Fl4ProofsA64.P3
