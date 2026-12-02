/-
P3 (AArch64): TLS and priority word operations at the TCB dispatch.
[S] The dispatch stall leaves the Store and Arch states unchanged.
-/
import Fl4ProofsA64.P3.TcbInvokeRegsA
import Fl4ProofsA64.P3.ScYieldRelA
import Fl4ProofsA64.P1.VcpuHooks

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
variable {s s1 : S} {a : A} {t p auth argSlot : U64} {ctx : tcb.Ctx}

theorem tcbSetTLSBase_truncatedA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ctx.length < 1#u64) :
    tcb.decode st ar s a fl4_abi.label.TCBSetTLSBase t ctx =
      ok (.Err (.Sys .TruncatedMessage), s, a) := by
  simp only [tcbSetTLSBase_programA hst, tcb.decode_set_tls_base, if_pos hlen, error.truncated,
    bind_ok, uncurry_apply_pair]

/-- SetTLSBase writes the raw argument to TPIDR_EL0 and reschedules precisely
when the target is the current TCB after the register write. -/
theorem tcbSetTLSBase_postA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ¬ctx.length < 1#u64) (hp : tcb.arg st s ctx 0#u64 = ok p)
    (hr : tcb.restart_caller st s = ok s1) :
    tcb.decode st ar s a fl4_abi.label.TCBSetTLSBase t ctx = (do
      let s2 := L.wr s1 (Endp.regA t layout.reg.TLS_BASE) p
      let s3 ← if t = L.curW s2 then sched.reschedule_required st s2 else ok s2
      ok (.Ok (), s3, a)) := by
  have htls : layout.reg.TLS_BASE ≠ layout.reg.SPSR_EL1 := by
    simp [layout.reg.TLS_BASE, layout.reg.TPIDR_EL0, layout.reg.SPSR_EL1]
  rw [tcbSetTLSBase_programA hst]
  simp only [tcb.decode_set_tls_base, if_neg hlen, hp, hr, bind_ok, regs.sanitise, if_neg htls,
    Endp.set_reg_eqA, cur_thread_ok, obj.Tcb.Insts.CoreCmpPartialEqTcb.eq]
  by_cases h : t = L.curW (L.wr s1 (Endp.regA t layout.reg.TLS_BASE) p)
  · have hb := decide_eq_true h
    simp only [hb, ite_true, if_pos h, bind_ok, Std.bind_assoc, uncurry_apply_pair]
  · have hb := decide_eq_false h
    simp only [hb, Bool.false_eq_true, ite_false, if_neg h, bind_ok, uncurry_apply_pair]

private theorem setMcp_wordA (s : S) (t p : U64) :
    obj.Tcb.set_mcp st t s p = ok (L.wr s (mcpA t) p) := by
  unfold obj.Tcb.set_mcp
  rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.MCP.spec, bind_ok]
  simp only [lift, bind_ok]
  exact L.write_eq s (mcpA t) p

theorem tcbSetMCPriority_postA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (he : tcb.extra_with_length ctx 0#usize 1#u64 = ok (.Ok argSlot))
    (hp : tcb.arg st s ctx 0#u64 = ok p)
    (ha : tcb.thread_arg st s argSlot 1#u64 = ok (.Ok auth))
    (hle : ¬L.mem s (mcpA auth) < p) (hr : tcb.restart_caller st s = ok s1) :
    tcb.decode st ar s a fl4_abi.label.TCBSetMCPriority t ctx =
      ok (.Ok (), L.wr s1 (mcpA t) p, a) := by
  rw [tcbSetMCPriority_programA hst]
  simp only [tcb.decode_set_priority, he, hp, ha, tcb.check_prio, Fl4ProofsA64.P3.Sched.obj.Tcb.mcp.specA, hle, ite_false,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hr, Bool.false_eq_true,
    tcb.thread_control_sched, lift, tcb.SCHED_UPDATE_FAULT, tcb.SCHED_UPDATE_MCP,
    tcb.SCHED_UPDATE_PRIO, tcb.SCHED_UPDATE_SC, setMcp_wordA] <;> simp

/-- Both priority labels use the authority TCB's raw MCP as the upper bound
and return the exact FL4 range error before Restart if validation fails. -/
theorem tcbPriority_rangeA (prio : Bool)
    (he : tcb.extra_with_length ctx 0#usize 1#u64 = ok (.Ok argSlot))
    (hp : tcb.arg st s ctx 0#u64 = ok p)
    (ha : tcb.thread_arg st s argSlot 1#u64 = ok (.Ok auth))
    (hlt : L.mem s (mcpA auth) < p) :
    tcb.decode_set_priority st ar s a t ctx prio =
      ok (.Err (.Sys (.RangeError 0#u64 (L.mem s (mcpA auth)))), s, a) := by
  simp only [tcb.decode_set_priority, he, hp, ha, tcb.check_prio, Fl4ProofsA64.P3.Sched.obj.Tcb.mcp.specA,
    if_pos hlt, error.range, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, Std.bind_assoc, Std.bind_tc_ok]

theorem tcbSetPriority_postA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (he : tcb.extra_with_length ctx 0#usize 1#u64 = ok (.Ok argSlot))
    (hp : tcb.arg st s ctx 0#u64 = ok p)
    (ha : tcb.thread_arg st s argSlot 1#u64 = ok (.Ok auth))
    (hle : ¬L.mem s (mcpA auth) < p) (hr : tcb.restart_caller st s = ok s1) :
    tcb.decode st ar s a fl4_abi.label.TCBSetPriority t ctx = (do
      let s2 ← sched.set_priority st s1 t p
      ok (.Ok (), s2, a)) := by
  rw [tcbSetPriority_programA hst]
  simp only [tcb.decode_set_priority, he, hp, ha, tcb.check_prio, Fl4ProofsA64.P3.Sched.obj.Tcb.mcp.specA, hle, ite_false,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hr, ite_true,
    tcb.thread_control_sched, lift, tcb.SCHED_UPDATE_FAULT, tcb.SCHED_UPDATE_MCP,
    tcb.SCHED_UPDATE_PRIO, tcb.SCHED_UPDATE_SC] <;> simp

end
end Fl4ProofsA64.P3
