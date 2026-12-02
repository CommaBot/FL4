/-
P3 (AArch64): SC selection and control-word decoding for SetSchedParams.
[S] The accepted dispatch uses the quiet stall.
[J] The slot, SC, blocked-state and release observations are provided at decode.
-/
import Fl4ProofsA64.P3.TcbInvokeThreadFieldsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
variable {s sRestart : S} {a : A} {t slot sc old : U64} {ctx : tcb.Ctx}

set_option trace.profiler true in
/-- Null detaches an SC only from a TCB other than the current thread. -/
theorem tcbSchedParamsSc_nullA (hc : obj.Slot.cap st slot s = ok .Null) :
    tcb.sched_params_sc st s t slot =
      if t = L.curW s then ok (.Err (.Sys .IllegalOperation)) else ok (.Ok 0#u64) := by
  simp only [tcb.sched_params_sc, hc, bind_ok, cur_thread_ok,
    obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, decide_eq_true_eq, error.illegal]

set_option trace.profiler true in
/-- Selection checks the two backlinks before inspecting the blocked state.
The release test is shared by the new-SC and same-SC arms. -/
theorem tcbSchedParamsSc_contextA {badge : U64}
    (hc : obj.Slot.cap st slot s = ok (.SchedContext sc badge))
    (hOld : obj.Tcb.sc st t s = ok old) :
    tcb.sched_params_sc st s t slot = (do
      let checkRelease : Result (core.result.Result obj.Sc error.Exc) := do
        let blocked ← sched.is_blocked st s t
        if blocked then
          let released ← sporadic.sc_released st s sc
          if released then ok (.Ok sc) else error.illegal obj.Sc
        else ok (.Ok sc)
      if old = sc then checkRelease
      else if old = 0#u64 then
        let bound ← obj.Sc.tcb st sc s
        if bound = 0#u64 then checkRelease else error.illegal obj.Sc
      else error.illegal obj.Sc) := by
  simp only [tcb.sched_params_sc, hc, bind_ok, hOld, bne_iff_ne, ite_not]

set_option trace.profiler true in
/-- A cap outside the Null and SchedContext cases is rejected at extra 2. -/
theorem tcbSchedParamsSc_badCapA {c : capability.Cap}
    (hc : obj.Slot.cap st slot s = ok c) (hn : c ≠ .Null)
    (hsc : ∀ p b, c ≠ .SchedContext p b) :
    tcb.sched_params_sc st s t slot = ok (.Err (.Sys (.InvalidCapability 2#u64))) := by
  rw [tcb.sched_params_sc, hc, bind_ok]
  cases c
  all_goals first | exact (hn rfl).elim | exact (hsc _ _ rfl).elim | rfl

set_option trace.profiler true in
/-- After the four ordered validations and the fault-handler check, the
decoder restarts the caller and selects the SC-update bit by comparing the
two SC pointers. The control phase starts in the named Restart state. -/
theorem tcbSetSchedParams_controlA {authSlot scSlot faultSlot auth mcp prio : U64}
    {fh : capability.Cap} (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hExtra0 : tcb.extra_with_length ctx 0#usize 2#u64 = ok (.Ok authSlot))
    (hExtra1 : tcb.extra_with_length ctx 1#usize 2#u64 = ok (.Ok scSlot))
    (hExtra2 : tcb.extra_with_length ctx 2#usize 2#u64 = ok (.Ok faultSlot))
    (hMcp : tcb.arg st s ctx 0#u64 = ok mcp)
    (hPrio : tcb.arg st s ctx 1#u64 = ok prio)
    (hAuth : tcb.thread_arg st s authSlot 1#u64 = ok (.Ok auth))
    (hMcpCheck : tcb.check_prio st s mcp auth = ok (.Ok ()))
    (hPrioCheck : tcb.check_prio st s prio auth = ok (.Ok ()))
    (hSc : tcb.sched_params_sc st s t scSlot = ok (.Ok sc))
    (hOld : obj.Tcb.sc st t s = ok old)
    (hFault : obj.Slot.cap st faultSlot s = ok fh)
    (hAllowed : faults.valid_fault_handler fh = ok true)
    (hRestart : tcb.restart_caller st s = ok sRestart) :
    tcb.decode st ar s a fl4_abi.label.TCBSetSchedParams t ctx =
      tcb.thread_control_sched st ar sRestart a t ctx.slot (fh, faultSlot) mcp prio sc
        (if old = sc then 14#u64 else 15#u64) := by
  rw [tcbSetSchedParams_programA hst]
  by_cases h : old = sc
  · simp only [tcb.decode_set_sched_params, hExtra0, hExtra1, hExtra2, hMcp, hPrio, hAuth,
      hMcpCheck, hPrioCheck, hSc, hOld, hFault, hAllowed, hRestart,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, h, bne_self_eq_false,
      Bool.false_eq_true, ite_false, ite_true, tcb.SCHED_UPDATE_MCP, tcb.SCHED_UPDATE_PRIO,
      tcb.SCHED_UPDATE_FAULT] <;> rfl
  · have hb : (old != sc) = true := bne_iff_ne.mpr h
    simp only [tcb.decode_set_sched_params, hExtra0, hExtra1, hExtra2, hMcp, hPrio, hAuth,
      hMcpCheck, hPrioCheck, hSc, hOld, hFault, hAllowed, hRestart,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, hb, if_neg h, ite_true,
      tcb.SCHED_UPDATE_MCP, tcb.SCHED_UPDATE_PRIO, tcb.SCHED_UPDATE_FAULT, tcb.SCHED_UPDATE_SC] <;> rfl

end
end Fl4ProofsA64.P3
