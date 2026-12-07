/-
P4 (DESIGN.md §9), S1, AArch64: **the wake-up of a thread blocked on a notification, part 1: state and registers.**
`wake_chain`: a thread blocked on a notification may, with `notify` authority to it from the subject and `receive`
authority from its own label, become running with new registers and a kept fault / scheduling context: one
`tcbNtfnWake` step. `wakeRegs_ivh`: `setThreadState d running` followed by `asUser d (setRegister badge_register badge)`
(two writes to the same TCB, the second from a running thread) is such a chain from the *initial* state's TCB, and keeps
`SigInv` and `NotQueued`. Tags: [J] `NtfnQueueBlockedA` (inside `SigInv`), [S] `Inv0`; `hauth`, `hrecv` are the authority
facts. No other premises.
-/
import Fl4ProofsA64.P4.AcSignal5

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L} {S : Set ObjRef}

theorem wake_chain {d n : ObjRef} (hauth : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy)
    (hrecv : (aag.objAbs d, .receive, aag.objAbs n) ∈ aag.policy) {t0 : Tcb}
    (hb : t0.tcbState = .blockedOnNotification n) (regs : UserRegs) (sc' : Option ObjRef) (f' : Option Fault)
    (hsc : sc' = t0.tcbSchedContext ∨ (t0.tcbSchedContext = none ∧ ∃ sc, sc' = some sc ∧
      (aag.objAbs n, .sigDonate, aag.objAbs sc) ∈ aag.policy))
    (hf : f' = t0.tcbFault ∨ f' = none) :
    IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs d)) (some (.tcb t0))
      (some (.tcb { t0 with tcbArch := setRegs t0.tcbArch regs, tcbState := .running, tcbFault := f',
                            tcbSchedContext := sc' })) :=
  Relation.ReflTransGen.single
    (IntegrityAtomic.tcbNtfnWake t0 regs n sc' f' aag.subject rfl hauth hrecv hb hsc hf)

/-- The blocked-on-notification edge of a thread is in the policy. -/
theorem recv_edge {σ : State Z} (hp : PasRefined aag σ) {d n : ObjRef} {t : Tcb}
    (hk : σ.kheap d = some (.tcb t)) (hb : t.tcbState = .blockedOnNotification n) :
    (aag.objAbs d, .receive, aag.objAbs n) ∈ aag.policy :=
  hp.objs d .receive n (.threadSt d n (.blockedOnNotification n) .receive
    (by unfold tcbStates tcbOf; rw [hk]; simp [hb]) (by simp [tcbStToAuth]))

end

end Fl4ProofsA64.P4
