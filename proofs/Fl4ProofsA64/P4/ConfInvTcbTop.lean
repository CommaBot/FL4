/-
P4 (DESIGN.md §9), confidentiality **C4, `perform_invocation`, `invokeTCB`: the dispatch (first slice)** on `State DetExt`.

`TcbCov` is the arms of `invokeTcb` proved here: `suspend`, `resume` (`restart`) and `notificationControl` (bind / unbind). Each arm is a `PerfArm`
(`ConfInvTop`): equal result lists, `ReadsEquiv`, `AffectsEquiv`. The thread is the subject's (`canRead`, from the thread cap's `control`), and the arms keep their
scope premises from `suspend_reads_respects` / `restart_reads_respects`: `hkeep` [P] (`cancelIpc` keeps the TCB and its context). The other arms
(`threadControlCaps` / `threadControlSched` stages, `copyRegisters`, `writeRegisters`, `setTLSBase`, ...) are the next slices.
-/
import Fl4ProofsA64.P4.ConfInvTop
import Fl4ProofsA64.P4.ConfInvTcbSusp
import Fl4ProofsA64.P4.ConfInvTcbRestart
import Fl4ProofsA64.P4.ConfInvTcbNtfn

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The arms of `invokeTcb` covered so far. -/
def TcbCov (aag : PASA L) : TcbInvocation → Prop
  | .suspend t => aag.canRead t
  | .resume t => aag.canRead t
  | .notificationControl t _ => aag.objAbs t = aag.subject
  | _ => False

/-- **`invokeTcb suspend`** (`hkeep` [P], as `suspend_reads_respects`). -/
theorem perf_tcb_suspend (aag : PASA L) (l : L) (block call canDonate : Bool) {t : ObjRef} (hsub : aag.canRead t)
    (hkeep : ∀ s, CancelPre aag t s → ∀ r ∈ ((cancelIpc t : SMonad DetExt Unit) s).1, SuspPre t r.2) :
    PerfArm aag l (CancelPre aag t) (performInvocation block call canDonate (.invokeTCB (.suspend t))) := by
  intro s s' hI hA hs hs'
  exact perfLiftRet_rr aag l (n := suspend t) fun x hx y hy =>
    let h := suspend_reads_respects aag l t hsub hkeep s s' hI hA hs hs' x hx y hy
    ⟨h.2.1, h.2.2⟩

/-- **`invokeTcb resume`** (`restart`; `hkeep` [P], as `restart_reads_respects`). -/
theorem perf_tcb_resume (aag : PASA L) (l : L) (block call canDonate : Bool) {t : ObjRef} (hsub : aag.canRead t)
    (hkeep : ∀ s x, s.kheap t = some (.tcb x) → (¬runnable x.tcbState = true ∧ ¬idle x.tcbState) → CancelPre aag t s →
      ∀ r ∈ ((cancelIpc t : SMonad DetExt Unit) s).1, RestPre aag t x.tcbSchedContext r.2) :
    PerfArm aag l (fun s => ∃ x, s.kheap t = some (.tcb x) ∧ ((¬runnable x.tcbState = true ∧ ¬idle x.tcbState) → CancelPre aag t s))
      (performInvocation block call canDonate (.invokeTCB (.resume t))) := by
  intro s s' hI hA hs hs'
  exact perfLiftRet_rr aag l (n := restart t) fun x hx y hy =>
    let h := restart_reads_respects aag l t hsub hkeep s s' hI hA hs hs' x hx y hy
    ⟨h.2.1, h.2.2⟩

/-- **`invokeTcb notificationControl`** (bind / unbind the thread's notification). -/
theorem perf_tcb_ntfn (aag : PASA L) (l : L) (block call canDonate : Bool) {t : ObjRef} (hs : aag.objAbs t = aag.subject) (n : Option ObjRef) :
    PerfArm aag l (fun _ => True) (performInvocation block call canDonate (.invokeTCB (.notificationControl t n))) := by
  intro s s' hI hA _ _
  cases n with
  | none => exact perfLiftRet_rr aag l (n := unbindNotification t) fun x hx y hy => unbindNotification_rr aag l hI hA hs hx hy
  | some p => exact perfLiftRet_rr aag l (n := bindNotification t p) fun x hx y hy => bindNotification_rr aag l hI hA hs hx hy

end

end Fl4ProofsA64.P4
