/-
P4 (DESIGN.md §9), confidentiality **C3c/C3f, `receiveIpc` without the bound-notification prefix**: `receiveIpc` reads the receiver's
bound notification, completes a pending signal, or (when blocking) returns a scheduling context (`maybeReturnSc`) before it looks
at the endpoint queue. For a thread that is **quiet** (`NtfnQuiet`: no bound notification, or bound to a notification that is not
active, with no scheduling context on either side) that prefix does nothing, and the rest is `recvAfter`: the endpoint match,
copied from the spec. `receiveIpc_quiet_null` / `receiveIpc_quiet_reply` reduce `receiveIpc` to `recvAfter` (same state, same
result), so the proofs of the endpoint branches do not depend on the binding.
The part with a scheduling context (`maybeReturnSc` acts) is the donation line. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfIpcWait

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

theorem getNtfnObjRef_eqC {σ : State Z} {np : ObjRef} {y : Notification} (hk : σ.kheap np = some (.notification y))
    (f : Notification → Option ObjRef) : getNtfnObjRef (Z := Z) f np σ = ({(f y, σ)}, False) := by
  unfold getNtfnObjRef getSkObjRef
  show (getNotification np >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hk)]
  rfl

/-- The part of `receive_ipc` after the bound-notification prefix: the endpoint match (copied from `Fl4SpecA64.receiveIpc`). -/
def recvAfter (thread epptr : ObjRef) (isBlocking : Bool) (reply : Option ObjRef) (ep : Endpoint) : SMonad Z Unit :=
  match ep with
  | .sendEP q => do
    NonDet.assert (q ≠ [])
    let sender ← pure (the q.head?)
    tcbEpDequeue sender epptr
    let senderState ← getThreadState sender
    let data ← match senderState with
      | .blockedOnSend _ref data => pure data
      | _ => NonDet.fail
    doIpcTransfer sender (some epptr)
      data.senderBadge data.senderCanGrant
      thread
    let scPtr ← getTcbObjRef Tcb.tcbSchedContext sender
    ifSporadicCurScAssertRefillUnblockCheck scPtr
    let fault ← threadGet Tcb.tcbFault sender
    if data.senderIsCall ∨ fault ≠ none
    then
      if (data.senderCanGrant ∨ data.senderCanGrantReply) ∧ reply ≠ none
      then do
        let senderSc ← getTcbObjRef Tcb.tcbSchedContext sender
        let donate ← pure (decide (senderSc ≠ none ∧ ¬(fault.elim false isTimeoutFault = true)))
        replyPush sender thread (the reply) donate
      else setThreadState sender .inactive
    else do
      setThreadState sender .running
      possibleSwitchTo sender
  | _ => receiveIpcBlocked isBlocking thread epptr reply

/-- The thread is a TCB with no bound notification, or bound to a notification that is not active, and neither has a scheduling context. -/
def NtfnQuiet (p : ObjRef) (σ : State Z) : Prop :=
  ∀ x, σ.kheap p = some (.tcb x) → x.tcbBoundNotification = none ∨
    ∃ n nt, x.tcbBoundNotification = some n ∧ x.tcbSchedContext = none ∧ σ.kheap n = some (.notification nt) ∧
      (∀ b, nt.ntfnObj ≠ .activeNtfn b) ∧ nt.ntfnSc = none

theorem maybeReturnSc_noop {σ : State Z} {n p : ObjRef} {x : Tcb} {nt : Notification} (hx : σ.kheap p = some (.tcb x))
    (hn : σ.kheap n = some (.notification nt)) (hsc : x.tcbSchedContext = none) (hns : nt.ntfnSc = none) :
    maybeReturnSc (Z := Z) n p σ = ({((), σ)}, False) := by
  unfold maybeReturnSc
  refine (nd_bind_one (getNtfnObjRef_eqC hn Notification.ntfnSc) _).trans ?_
  rw [hns]
  refine (nd_bind_one (show getTcbObjRef (Z := Z) Tcb.tcbSchedContext p σ = ({(none, σ)}, False) by
    rw [← hsc]; exact threadGet_eq _ hx) _).trans ?_
  simp only [NonDet.when, ne_eq, not_true_eq_false, and_false, if_false]
  rfl

theorem quiet_hia {nt : Notification} (hna : ∀ b, nt.ntfnObj ≠ .activeNtfn b) : isActive nt = false := by
  unfold isActive
  cases h : nt.ntfnObj with
  | activeNtfn b => exact absurd h (hna b)
  | _ => rfl

/-- `receiveIpc` of a quiet thread without a Reply cap is `recvAfter`. -/
theorem receiveIpc_eq_after_null {σ : State Z} {p e : ObjRef} (hQ : NtfnQuiet p σ) {x : Tcb} (hx : σ.kheap p = some (.tcb x))
    {q : Endpoint} (hq : σ.kheap e = some (.endpoint q)) (badge : Badge) (R : CapRights) (block : Bool) :
    receiveIpc (Z := Z) p (.endpointCap e badge R) block .nullCap σ = recvAfter p e block none q σ := by
  unfold receiveIpc
  simp only [nd_pure_bind']
  rw [nd_bind_one (getEndpoint_eq hq)]
  rcases hQ x hx with hb | ⟨n, nt, hb, hsc, hn, hna, hns⟩
  · rw [nd_bind_one (show getTcbObjRef (Z := Z) Tcb.tcbBoundNotification p σ = ({(none, σ)}, False) by
      rw [← hb]; exact threadGet_eq _ hx)]
    simp only [nd_pure_bind', ne_eq, not_true_eq_false, false_and, if_false, NonDet.when]
    refine (nd_pure_bind' () _ σ).trans ?_
    rfl
  · rw [nd_bind_one (show getTcbObjRef (Z := Z) Tcb.tcbBoundNotification p σ = ({(some n, σ)}, False) by
      rw [← hb]; exact threadGet_eq _ hx)]
    simp only [nd_pure_bind']
    rw [nd_bind_one (getNotification_eq hn)]
    have hia := quiet_hia hna
    simp only [hia, Bool.false_eq_true, and_false, if_false, ne_eq, reduceCtorEq, not_false_eq_true, true_and, NonDet.when]
    by_cases hbl : block = true
    · simp only [hbl, if_true]
      have hnoop : maybeReturnSc (Z := Z) (the (some n)) p σ = ({((), σ)}, False) := maybeReturnSc_noop hx hn hsc hns
      rw [nd_bind_one hnoop]
      first | rfl | simp only [recvAfter, ne_eq, reduceCtorEq, not_false_eq_true, true_and, not_true_eq_false, false_and, and_false, if_false, Bool.false_eq_true] | simp [recvAfter]
    · simp only [hbl, if_false]
      refine (nd_pure_bind' () _ σ).trans ?_
      first | rfl | simp only [recvAfter, ne_eq, reduceCtorEq, not_false_eq_true, true_and, not_true_eq_false, false_and, and_false, if_false, Bool.false_eq_true] | simp [recvAfter]

/-- With a free Reply object `r`. -/
theorem receiveIpc_eq_after_reply {σ : State Z} {p e r : ObjRef} (hQ : NtfnQuiet p σ) {x : Tcb} (hx : σ.kheap p = some (.tcb x))
    {q : Endpoint} (hq : σ.kheap e = some (.endpoint q)) (hrt : getReplyTcb (Z := Z) r σ = ({(none, σ)}, False))
    (badge : Badge) (R m : CapRights) (block : Bool) :
    receiveIpc (Z := Z) p (.endpointCap e badge R) block (.replyCap r m) σ = recvAfter p e block (some r) q σ := by
  unfold receiveIpc
  simp only [nd_pure_bind']
  rw [nd_bind_one hrt]
  simp only [nd_pure_bind', ne_eq, not_true_eq_false, false_and, if_false, NonDet.when]
  refine (nd_pure_bind' () _ σ).trans ?_
  simp only [nd_pure_bind']
  rw [nd_bind_one (getEndpoint_eq hq)]
  rcases hQ x hx with hb | ⟨n, nt, hb, hsc, hn, hna, hns⟩
  · rw [nd_bind_one (show getTcbObjRef (Z := Z) Tcb.tcbBoundNotification p σ = ({(none, σ)}, False) by
      rw [← hb]; exact threadGet_eq _ hx)]
    simp only [nd_pure_bind', ne_eq, not_true_eq_false, false_and, if_false, NonDet.when]
    refine (nd_pure_bind' () _ σ).trans ?_
    rfl
  · rw [nd_bind_one (show getTcbObjRef (Z := Z) Tcb.tcbBoundNotification p σ = ({(some n, σ)}, False) by
      rw [← hb]; exact threadGet_eq _ hx)]
    simp only [nd_pure_bind']
    rw [nd_bind_one (getNotification_eq hn)]
    have hia := quiet_hia hna
    simp only [hia, Bool.false_eq_true, and_false, if_false, ne_eq, reduceCtorEq, not_false_eq_true, true_and, NonDet.when]
    by_cases hbl : block = true
    · simp only [hbl, if_true]
      have hnoop : maybeReturnSc (Z := Z) (the (some n)) p σ = ({((), σ)}, False) := maybeReturnSc_noop hx hn hsc hns
      rw [nd_bind_one hnoop]
      first | rfl | simp only [recvAfter, ne_eq, reduceCtorEq, not_false_eq_true, true_and, not_true_eq_false, false_and, and_false, if_false, Bool.false_eq_true] | simp [recvAfter]
    · simp only [hbl, if_false]
      refine (nd_pure_bind' () _ σ).trans ?_
      first | rfl | simp only [recvAfter, ne_eq, reduceCtorEq, not_false_eq_true, true_and, not_true_eq_false, false_and, and_false, if_false, Bool.false_eq_true] | simp [recvAfter]

end

end Fl4ProofsA64.P4
