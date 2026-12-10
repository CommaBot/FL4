/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 TCB, the witness for `threadControlSched` and the unbind**, on the world of `ConfWitTcbX`.
`xwtcbb_sched_witness` sets the MCP and priority of `xwtcb_t3`; `xwtcbb_unbind_witness` unbinds the current thread's notification.
Not covered: the context bind / unbind stage of `threadControlSched`, and a priority change of a queued or current thread. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitTcb2X
import Fl4Proofs.P4.ConfInvTcbSchedX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-! ### MCP and priority -/

def xwtcbb_w : Tcb := { xwtcb_tcb3 with tcbMcpriority := 7, tcbPriority := 5 }

theorem xwtcbb_schedRun (q : Priority) (o : ObjRef) (slot : CslotPtr) : (Except.ok [], xwtcbb_E q xwtcbb_w) ∈
    ((invokeTcb (.threadControlSched xwtcb_t3 slot none (some (7, o)) (some (5, o)) none) : PMonad DetExt (List Data))
      (xwtcb_S q)).1 := by
  set m := xwtcbb_E q { xwtcb_tcb3 with tcbMcpriority := 7 } with hm
  have km : m.kheap xwtcb_t3 = some (.tcb { xwtcb_tcb3 with tcbMcpriority := 7 }) := by simp [hm, xwtcbb_E, updHeap]
  have r1 : (setMcpriority xwtcb_t3 7 : SMonad DetExt Unit) (xwtcb_S q) = ({((), m)}, False) :=
    threadSet_eq (fun tcb => { tcb with tcbMcpriority := 7 }) (xwtcbb_k3 q)
  have r2 : (setPriority xwtcb_t3 5 : SMonad DetExt Unit) m = ({((), xwtcbb_E q xwtcbb_w)}, False) := by
    rw [xts_run km rfl, if_neg]
    · have e : updK m xwtcb_t3 (.tcb { { xwtcb_tcb3 with tcbMcpriority := 7 } with tcbPriority := 5 }) = xwtcbb_E q xwtcbb_w := by
        show ({ xwtcb_S q with kheap := Function.update (Function.update _ _ _) _ _ } : State DetExt) = _
        rw [Function.update_idem]; rfl
      rw [e]
    · rintro (h | h)
      · cases h
      · exact absurd h (show xwtcb_t3 ≠ xwp_t1 by decide)
  unfold invokeTcb installTcbCap
  refine bind_ex (Except.ok (), xwtcb_S q) rfl ?_
  refine bind_ex (Except.ok (), m) ⟨((), m), by show _ ∈ ((setMcpriority _ _ : SMonad DetExt Unit) _).1; rw [r1]; rfl, rfl⟩ ?_
  refine bind_ex (Except.ok (), xwtcbb_E q xwtcbb_w)
    ⟨((), _), by show _ ∈ ((setPriority _ _ : SMonad DetExt Unit) _).1; rw [r2]; rfl, rfl⟩ ?_
  exact bind_ex (Except.ok (), xwtcbb_E q xwtcbb_w) ⟨((), _), rfl, rfl⟩ rfl

/-- **The `threadControlSched` witness** (MCP and priority). -/
theorem xwtcbb_sched_witness (o : ObjRef) (slot : CslotPtr) :
    xwtcbb_Runs (invokeTcb (.threadControlSched xwtcb_t3 slot none (some (7, o)) (some (5, o)) none)) (xwtcb_S 0) (xwtcb_S 1)
      (xwtcbb_E 0 xwtcbb_w) (xwtcbb_E 1 xwtcbb_w) := by
  have j := xwtcb_joint
  have rs : RschPre wAagSX (xwtcb_S 0) := ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  have h := invokeTcb_sched_rr (l := ExL.lo) j.2.2.1 j.2.2.2.1 (xwp_read (p := xwtcb_t3) (by decide)) (xwtcbb_k3 0)
    (j.1.domMap _ _ (xwtcbb_k3 0)) slot (some (7, o)) (some (5, o)) none (fun _ => ⟨rfl, rs⟩) (fun _ h => absurd rfl h)
    trivial trivial
  have p : ∀ q, PasRefined wAagSX (xwtcbb_E q xwtcbb_w) := fun q => by
    obtain ⟨-, -, -, a4, -⟩ := xwtcb_lo
    have ok : xws_Ok xwtcb_t3 (.tcb xwtcbb_w) := by
      refine ⟨by simp [xww_ObjL, xwtcbb_w, xwtcb_tcb3, defaultTcb, tcbStToAuth, xwp_domLo, a4], fun i c e => ?_⟩
      rw [xwtcbb_caps (z := xwtcbb_w) (fun _ => rfl) i c e]
      exact xws_null _
    exact xws_refined (xwtcb_upd (fun _ _ h => xwtcb_ok h) ok) rfl rfl rfl
  exact xwtcbb_runs h (xwtcbb_schedRun 0 o slot) (xwtcbb_schedRun 1 o slot) (p 0) (p 1) (xwtcbb_ne _)

/-! ### Unbind the current thread's notification -/

def xwtcbb_n : Notification := ntfnBoundTcbUpdate (fun _ => none) (xww_ntfn xwp_t1)
def xwtcbb_t1 : Tcb := tcbBoundNotificationUpdate (fun _ => none) xwtcb_tcb1
def xwtcbb_U (q : Priority) : State DetExt :=
  updHeap (updHeap (xwtcb_S q) xwp_n1 (.notification xwtcbb_n)) xwp_t1 (.tcb xwtcbb_t1)

theorem xwtcbb_unbindRun (q : Priority) : (Except.ok [], xwtcbb_U q) ∈
    ((invokeTcb (.notificationControl xwp_t1 none) : PMonad DetExt (List Data)) (xwtcb_S q)).1 := by
  have h1 : (xwtcb_S q).kheap xwp_t1 = some (.tcb xwtcb_tcb1) := rfl
  have hn : (xwtcb_S q).kheap xwp_n1 = some (.notification (xww_ntfn xwp_t1)) := rfl
  have ht : (updHeap (xwtcb_S q) xwp_n1 (.notification xwtcbb_n)).kheap xwp_t1 = some (.tcb xwtcb_tcb1) := rfl
  unfold invokeTcb
  refine ⟨([], xwtcbb_U q), ?_, rfl⟩
  refine bind_ex ((), xwtcbb_U q) ?_ rfl
  unfold unbindNotification
  refine bind_ex (some xwp_n1, xwtcb_S q) (by rw [show getTcbObjRef (Z := DetExt) Tcb.tcbBoundNotification xwp_t1 (xwtcb_S q) =
    ({(some xwp_n1, xwtcb_S q)}, False) from threadGet_eq _ h1]; rfl) ?_
  show _ ∈ ((doUnbindNotification xwp_n1 xwp_t1 : SMonad DetExt Unit) (xwtcb_S q)).1
  refine bind_ex ((), updHeap (xwtcb_S q) xwp_n1 (.notification xwtcbb_n)) ?_ ?_
  · unfold setNtfnObjRef updateSkObjRef getSimpleKo setSimpleKo
    refine bind_ex (xww_ntfn xwp_t1, xwtcb_S q)
      (bind_ex (_, _) (getObject_mk hn) (bind_ex ((), xwtcb_S q) ⟨by simp [isSimpleType, aType], rfl⟩
        (by dsimp only; rw [Fl4Proofs.P3.Notif.partialInv_ntfn]; exact rfl))) ?_
    refine bind_ex (_, _) (getObject_mk hn) (bind_ex ((), xwtcb_S q) ⟨by simp [isSimpleType, aType], rfl⟩ ?_)
    exact bind_ex ((), xwtcb_S q) ⟨by simp [Fl4Proofs.P3.Notif.partialInv_ntfn], rfl⟩ (setObject_mk hn rfl)
  unfold setTcbObjRef threadSet
  refine bind_ex (xwtcb_tcb1, _) ?_ (setObject_mk ht rfl)
  unfold NonDet.getsThe getTcb readObject
  rw [ht]; rfl

theorem xwtcbb_unbindRefined (q : Priority) : PasRefined wAagSX (xwtcbb_U q) := by
  obtain ⟨a1, a2, a3, -, -⟩ := xwtcb_lo
  have okn : xws_Ok xwp_n1 (.notification xwtcbb_n) :=
    ⟨by simp [xww_ObjL, xwtcbb_n, ntfnBoundTcbUpdate, xww_ntfn, defaultNotification], fun i c e => by cases e⟩
  have okt : xws_Ok xwp_t1 (.tcb xwtcbb_t1) := by
    refine ⟨by simp [xww_ObjL, xwtcbb_t1, tcbBoundNotificationUpdate, xwtcb_tcb1, xww_tcb, defaultTcb, tcbStToAuth, xwp_domLo, a1, a2],
      fun i c e => ?_⟩
    have : c = .nullCap := by
      simp only [capOf, tcbCnodeMap, Function.update_apply, xwtcbb_t1, tcbBoundNotificationUpdate, xwtcb_tcb1, xww_tcb, defaultTcb] at e
      split_ifs at e <;> simp_all
    subst this
    exact xws_null _
  exact xws_refined (xwtcb_upd (xwtcb_upd (fun _ _ h => xwtcb_ok h) okn) okt) rfl rfl rfl

/-- **The unbind witness.** -/
theorem xwtcbb_unbind_witness :
    xwtcbb_Runs (invokeTcb (.notificationControl xwp_t1 none)) (xwtcb_S 0) (xwtcb_S 1) (xwtcbb_U 0) (xwtcbb_U 1) := by
  have j := xwtcb_joint
  have h := invokeTcb_unbindNtfn_rr (l := ExL.lo) j.2.2.1 j.2.2.2.1 (xwp_read (p := xwp_t1) (by decide))
  exact xwtcbb_runs h (xwtcbb_unbindRun 0) (xwtcbb_unbindRun 1) (xwtcbb_unbindRefined 0) (xwtcbb_unbindRefined 1)
    (xwtcb_ne rfl rfl)

end

end Fl4Proofs.P4
