/-
P3 (AArch64): the SetPriority update for an inactive target.
[S] Target stall is quiet.
[J] The typed target and state relation are observed after caller Restart.
The pre-Restart raw MCP comparison authorises the new priority.
-/
import Fl4ProofsA64.P3.TcbInvokeMcpA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]

set_option trace.profiler true in
private theorem schedPriority_inactiveA {s : S} {t prio : U64}
    (hState : L.mem s (stA t) = 0#u64) :
    sched.set_priority st s t prio = ok (L.wr s (prioA t) prio) := by
  rw [sched.set_priority, eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.state.spec s t), bind_ok, hState]
  simp (config := {decide := true}) only [sched.TS_RUNNING, sched.TS_RESTART,
    sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_SEND,
    sched.TS_BLOCKED_ON_NTFN, ite_false]
  exact eq_of_spec_fd (obj.Tcb.set_prio.spec s t prio)

set_option trace.profiler true in
private theorem tcbPriority_inactiveSpecA {σ : State Unit} {t auth : ObjRef} {slot : CslotPtr}
    {x : Tcb} (prio : Priority) (hk : σ.kheap t = some (.tcb x)) (hState : x.tcbState = .inactive) :
    (fl4InvokeTcb (.threadControlSched t slot none none (some (prio, auth)) none)).run σ =
      ({(.ok [], updKSc σ t (.tcb {x with tcbPriority := prio}))}, False) := by
  have hGet := Notif.getThreadState_eq hk
  rw [hState] at hGet
  have hSet : setPriority t prio σ =
      ({((), updKSc σ t (.tcb {x with tcbPriority := prio}))}, False) := by
    unfold setPriority
    rw [nd_bind_oneSc hGet]
    rw [if_neg (show ¬ runnable (.inactive : ThreadState) = true by decide)]
    change (threadSet (Z := Unit) (fun y => {y with tcbPriority := prio}) t >>= _) σ = _
    rw [nd_bind_oneSc (threadSet_eqSc (fun y => {y with tcbPriority := prio}) hk)]
    change (Fl4Spec.NonDet.pure () >>= fun _ => Fl4Spec.NonDet.pure ()) _ = _
    exact nd_bind_oneSc (m := Fl4Spec.NonDet.pure ()) (a := ()) rfl _
  simp only [fl4InvokeTcb, fl4InstallTcbCap, Fl4Spec.NonDet.maybeM]
  rw [run_bind_okD (run_returnOkD () σ),
    run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.pure ()) rfl),
    run_bind_okD (run_liftE_stD hSet),
    run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.pure ()) rfl)]
  rfl

set_option trace.profiler true in
/-- SetPriority on an inactive target updates the raw word and the matching
abstract TCB field. MCP authorisation ensures the abstract value fits. -/
theorem tcbSetPriority_inactivePerformA {ar : machine.Arch A} {s sRestart : S} {a : A}
    {σ σRestart : State Unit} {T : Set U64} {t p auth argSlot : U64}
    {slot : CslotPtr} {ctx : tcb.Ctx} {x : Tcb}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (he : tcb.extra_with_length ctx 0#usize 1#u64 = ok (.Ok argSlot))
    (hp : tcb.arg st s ctx 0#u64 = ok p)
    (ha : tcb.thread_arg st s argSlot 1#u64 = ok (.Ok auth))
    (hle : ¬L.mem s (mcpA auth) < p) (hr : tcb.restart_caller st s = ok sRestart)
    (hPre : McpRelA T m (L.mem s) σ) (haT : auth ∈ T)
    (hSt : StEqA T (L.mem sRestart) σRestart) (ht : t ∈ T)
    (hk : σRestart.kheap (specPtr t) = some (.tcb x)) (hInactive : x.tcbState = .inactive) :
    let p' := BitVec.ofNat 8 p.val
    let σFinal := updKSc σRestart (specPtr t) (.tcb {x with tcbPriority := p'})
    tcb.decode st ar s a fl4_abi.label.TCBSetPriority t ctx =
      ok (.Ok (), L.wr sRestart (prioA t) p, a) ∧
    (fl4InvokeTcb (.threadControlSched (specPtr t) slot none none (some (p', specPtr auth)) none)).run
      σRestart = ({(.ok [], σFinal)}, False) ∧ p'.toNat = p.val := by
  dsimp only
  have hWord := hSt t ht x hk
  rw [hInactive, tsCodeA] at hWord
  have hZero : L.mem sRestart (stA t) = 0#u64 := UScalar.eq_of_val_eq hWord
  obtain ⟨authority, _, hMcp, -⟩ := hPre auth haT
  have hpBound : p.val ≤ (L.mem s (mcpA auth)).val := Nat.le_of_not_lt hle
  rw [hMcp] at hpBound
  have hWidth : p.val < 256 := Nat.lt_of_le_of_lt hpBound authority.tcbMcpriority.isLt
  refine ⟨?_, tcbPriority_inactiveSpecA _ hk hInactive, Nat.mod_eq_of_lt hWidth⟩
  rw [tcbSetPriority_postA hst he hp ha hle hr, schedPriority_inactiveA hZero, bind_ok]

end
end Fl4ProofsA64.P3
