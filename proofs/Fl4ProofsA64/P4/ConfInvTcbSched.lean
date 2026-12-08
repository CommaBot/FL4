/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: `setPriority`** (`invokeTcb`'s `threadControlSched`, l4v `set_priority_reads_respects`), for a **runnable target**.

`setPriority t prio` of a runnable thread: when it is in its ready queue or is the current thread, dequeue it from `(d, p)`, set the priority, enqueue it at `(d, prio)`
and `rescheduleRequired`; otherwise only set the priority. One outcome (`setPriority_out`: `spStep`). The target is the subject's (a thread cap confers `control`, which stays in one
label) and so are its domain's queues (`PasRefined.domMap`: the thread's label is one of the domain's labels), hence the queue is equal in two related runs, the branch is the same,
and every write is a function of equal data (`rqMap_equiv`, `write2_equiv`).

**Scope [S]**: `NoSwitch` (removed by C5); a **non-runnable** target (`reorderEp` / `reorderNtfn` of the queue it waits in) is not covered. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvTcbRegs

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The state after `setPriority t prio` of a runnable thread. -/
def spStep (σ : State Unit) (t : ObjRef) (x : Tcb) (prio : Priority) : State Unit :=
  if t ∈ σ.readyQueues x.tcbDomain x.tcbPriority ∨ t = σ.curThread then
    schedUpd (rqMap (updK (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) t (.tcb { x with tcbPriority := prio }))
      x.tcbDomain prio (tcbSchedEnqueue t)) .chooseNewThread
  else updK σ t (.tcb { x with tcbPriority := prio })

theorem setPriority_out {σ : State Unit} {t : ObjRef} {x : Tcb} {prio : Priority} (hk : σ.kheap t = some (.tcb x))
    (hr : runnable x.tcbState) (hs : NoSwitch σ) :
    setPriority (Z := Unit) t prio σ = ({((), spStep σ t x prio)}, False) := by
  unfold setPriority
  rw [nd_bind_one (getThreadState_eq hk), if_pos hr]
  rw [nd_bind_one (threadGet_eq _ hk), nd_bind_one (threadGet_eq _ hk)]
  have g : getTcbQueue (Z := Unit) x.tcbDomain x.tcbPriority σ = ({(σ.readyQueues x.tcbDomain x.tcbPriority, σ)}, False) := by
    unfold getTcbQueue; rw [nd_gets_bind]; rfl
  rw [nd_bind_one g, nd_gets_bind]
  unfold spStep
  by_cases h : t ∈ σ.readyQueues x.tcbDomain x.tcbPriority ∨ t = σ.curThread
  · rw [if_pos h, if_pos h]
    have k1 : (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)).kheap t = some (.tcb x) := hk
    rw [nd_bind_one (tcbSchedAction_eq _ hk)]
    rw [nd_bind_one (show threadSetPriority (Z := Unit) t prio (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) =
      ({((), updK (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) t (.tcb { x with tcbPriority := prio }))}, False) from
      threadSet_eq (fun tcb => { tcb with tcbPriority := prio }) k1)]
    have k2 : (updK (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) t (.tcb { x with tcbPriority := prio })).kheap t =
        some (.tcb { x with tcbPriority := prio }) := by rw [updK_kheap, Function.update_self]
    rw [nd_bind_one (tcbSchedAction_eq _ k2)]
    exact rescheduleRequired_eq (fun p => hs p)
  · rw [if_neg h, if_neg h]
    exact threadSet_eq (fun tcb => { tcb with tcbPriority := prio }) hk

end

end Fl4ProofsA64.P4
