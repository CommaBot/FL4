/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: `suspend`** (`invokeTcb`'s `suspend`, l4v `suspend_reads_respects`).

`suspend t` is `cancelIpc t` (E2's `cancelIpc_reads_respects`, all five blocked-state classes) followed by a deterministic rest: update the restart PC when the thread is running
(`faultIP := nextIP`), dequeue it from its ready queue, remove it from the release queue, cancel a pending `yieldTo` (clears the context's `yieldFrom` and the thread's `yieldTo`),
and set it `inactive`. The rest is one outcome (`suspendRest_out`: `susMid` then `susEnd`); the thread is the subject's (a thread cap confers `control`), so its TCB is equal in two
related runs, its domain's ready queue is observed or not alike (`rqMap_equiv`), the release queue is compared on the observed part (`ReadsEquiv.relDeq`, with the
unobserved `reprogramTimer`), the context written by the `yieldTo` cancel is written with the same change (`write2_equiv`).

No scheduler premise (`suspend` calls no `rescheduleRequired`). The composition with `cancelIpc` needs the thread's TCB to survive it (`CancelAlive`, [P]: `cancelIpc` only rewrites
objects of the same type). No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfInvTcbRegs
import Fl4ProofsA64.P4.ConfCancelIpc
import Fl4ProofsA64.P4.ConfRelease
import Fl4ProofsA64.P4.ConfIpcWait

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- `update_restart_pc`'s TCB. -/
def xRpc (x : Tcb) : Tcb :=
  { x with tcbArch := archTcbContextSet (setRegUc (archTcbContextGet x.tcbArch) faultRegister
    ((archTcbContextGet x.tcbArch).userRegs nextInstructionRegister)) x.tcbArch }

def xa (x : Tcb) : Tcb := if x.tcbState = .running then xRpc x else x

theorem xa_keep (x : Tcb) : (xa x).tcbDomain = x.tcbDomain ∧ (xa x).tcbPriority = x.tcbPriority ∧ (xa x).tcbYieldTo = x.tcbYieldTo ∧
    (xa x).tcbSchedContext = x.tcbSchedContext := by
  unfold xa; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem updateRestartPc_out {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    updateRestartPc (Z := Unit) t σ = ({((), updK σ t (.tcb (xRpc x)))}, False) := by
  unfold updateRestartPc
  exact asUser_writeA hk (f := (getRegister nextInstructionRegister).bind (setRegister faultRegister))
    (u := setRegUc (archTcbContextGet x.tcbArch) faultRegister ((archTcbContextGet x.tcbArch).userRegs nextInstructionRegister))
    (by
      rw [nd_bind_one' (show getRegister nextInstructionRegister (archTcbContextGet x.tcbArch) =
        ({((archTcbContextGet x.tcbArch).userRegs nextInstructionRegister, archTcbContextGet x.tcbArch)}, False) from rfl)]
      rfl)

/-- The state after the update, the ready-queue dequeue and the release-queue removal. -/
def susMid (σ : State Unit) (t : ObjRef) (x : Tcb) : State Unit :=
  relDeq (rqMap (updK σ t (.tcb (xa x))) x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) t
    (if (rqMap (updK σ t (.tcb (xa x))) x.tcbDomain x.tcbPriority (tcbSchedDequeue t)).releaseQueue ≠ [] ∧
      the (rqMap (updK σ t (.tcb (xa x))) x.tcbDomain x.tcbPriority (tcbSchedDequeue t)).releaseQueue.head? = t then true
    else (rqMap (updK σ t (.tcb (xa x))) x.tcbDomain x.tcbPriority (tcbSchedDequeue t)).reprogramTimer)

/-- The end: the `yieldTo` cancel (when there is one) and `setThreadState inactive`. -/
def susEnd (σc : State Unit) (t : ObjRef) (x : Tcb) : Option (ObjRef × SchedContext × Nat) → State Unit
  | none => blockStep σc t (xa x) .inactive
  | some (scp, c, n) =>
    blockStep (updK σc scp (.schedContext { c with scYieldFrom := none } n)) t { xa x with tcbYieldTo := none } .inactive

end

end Fl4ProofsA64.P4
