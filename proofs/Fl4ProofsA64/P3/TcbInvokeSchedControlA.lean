/-
P3 (AArch64): the SetSchedParams control path after Restart.
[J] The actual fault-handler installation and priority updates supply the
named successor states. The SC backlink is read after both priority updates.
-/
import Fl4ProofsA64.P3.TcbInvokeSchedSelectA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1
section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A}

set_option trace.profiler true in
/-- A successful fault-handler installation is followed by MCP and priority.
When changed, a null selection reads the current SC and detaches it if
present. A non-null selection reaches the actual bind operation. -/
theorem tcbSetSchedParams_effectsA (changeSc : Bool)
    {sRestart sInstalled sMcp sPriority : S} {a aInstalled : A}
    {t invSlot faultSlot mcp prio sc : U64} {fh : capability.Cap}
    (hInstall : tcb.install_tcb_cap st ar sRestart a t invSlot
      layout.tcb.SLOT_FAULT_HANDLER fh faultSlot = ok (core.result.Result.Ok (), sInstalled, aInstalled))
    (hMcp : obj.Tcb.set_mcp st t sInstalled mcp = ok sMcp)
    (hPriority : sched.set_priority st sMcp t prio = ok sPriority) :
    tcb.thread_control_sched st ar sRestart a t invSlot (fh, faultSlot) mcp prio sc
      (if changeSc then 15#u64 else 14#u64) =
      (if changeSc then
        if sc = 0#u64 then do
          let boundSc ← obj.Tcb.sc st t sPriority
          if boundSc = 0#u64 then ok (core.result.Result.Ok (), sPriority, aInstalled)
          else
            let sFinal ← schedcontext.unbind_tcb st sPriority boundSc
            ok (core.result.Result.Ok (), sFinal, aInstalled)
        else do
          let (sFinal, aFinal) ← schedcontext.bind_tcb st ar sPriority aInstalled sc t
          ok (core.result.Result.Ok (), sFinal, aFinal)
      else ok (core.result.Result.Ok (), sPriority, aInstalled)) := by
  have hNull (p : U64) : obj.Sc.is_null p = ok (decide (p = 0#u64)) :=
    eq_of_spec_fd (obj.Sc.is_null.spec p)
  have hMask (f : U64) (hf : f = 14#u64 ∨ f = 15#u64) :
      ((f &&& tcb.SCHED_UPDATE_FAULT) != 0#u64) = true ∧
      ((f &&& tcb.SCHED_UPDATE_MCP) != 0#u64) = true ∧
      ((f &&& tcb.SCHED_UPDATE_PRIO) != 0#u64) = true := by
    rcases hf with (rfl | rfl) <;>
      rw [tcb.SCHED_UPDATE_FAULT, tcb.SCHED_UPDATE_MCP, tcb.SCHED_UPDATE_PRIO] <;> decide
  have h0 : ((14#u64 &&& tcb.SCHED_UPDATE_SC) != 0#u64) = false := by
    rw [tcb.SCHED_UPDATE_SC]
    decide
  have h1 : ((15#u64 &&& tcb.SCHED_UPDATE_SC) != 0#u64) = true := by
    rw [tcb.SCHED_UPDATE_SC]
    decide
  obtain ⟨hf0, hm0, hp0⟩ := hMask 14#u64 (Or.inl rfl)
  obtain ⟨hf1, hm1, hp1⟩ := hMask 15#u64 (Or.inr rfl)
  clear hMask
  cases changeSc <;>
    simp only [tcb.thread_control_sched, Bool.false_eq_true,
      ite_false, ite_true, lift, bind_ok, hInstall, hMcp, hPriority,
      core.result.Result.Insts.CoreOpsTry.branch, hf0, hm0, hp0, hf1, hm1, hp1,
      h0, h1, hNull, decide_eq_true_eq] <;>
    (try dsimp only) <;>
    simp only [hInstall, hMcp, hPriority, bind_ok, uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch]

end
end Fl4ProofsA64.P3
