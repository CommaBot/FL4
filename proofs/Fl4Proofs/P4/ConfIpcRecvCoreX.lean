/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: `receiveIpc` without the bound-notification prefix** (port of the A64
`ConfRecvCore`): for a **quiet** thread (`XrcQuiet`: no bound notification, or bound to one that is not active, with no
scheduling context on either side) the prefix does nothing and `receiveIpc` is the endpoint match `xrcAfter`, copied from the
spec. A thread with an active bound notification or a returnable scheduling context is not covered here. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcSendPartnerX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {Z : Type} [StateExt Z]

theorem xrc_getNtfnObjRef {σ : State Z} {np : ObjRef} {y : Notification} (hk : σ.kheap np = some (.notification y))
    (f : Notification → Option ObjRef) : getNtfnObjRef (Z := Z) f np σ = ({(f y, σ)}, False) := by
  unfold getNtfnObjRef getSkObjRef
  show (getNotification np >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hk)]
  rfl

/-- The part of `receive_ipc` after the bound-notification prefix: the endpoint match (copied from `Fl4Spec.receiveIpc`). -/
def xrcAfter (thread epptr : ObjRef) (isBlocking : Bool) (reply : Option ObjRef) (ep : Endpoint) : SMonad Z Unit :=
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
def XrcQuiet (p : ObjRef) (σ : State Z) : Prop :=
  ∀ x, σ.kheap p = some (.tcb x) → x.tcbBoundNotification = none ∨
    ∃ n nt, x.tcbBoundNotification = some n ∧ x.tcbSchedContext = none ∧ σ.kheap n = some (.notification nt) ∧
      (∀ b, nt.ntfnObj ≠ .activeNtfn b) ∧ nt.ntfnSc = none

theorem xrc_returnSc_noop {σ : State Z} {n p : ObjRef} {x : Tcb} {nt : Notification} (hx : σ.kheap p = some (.tcb x))
    (hn : σ.kheap n = some (.notification nt)) (hsc : x.tcbSchedContext = none) (hns : nt.ntfnSc = none) :
    maybeReturnSc (Z := Z) n p σ = ({((), σ)}, False) := by
  unfold maybeReturnSc
  refine (nd_bind_one (xrc_getNtfnObjRef hn Notification.ntfnSc) _).trans ?_
  rw [hns]
  refine (nd_bind_one (show getTcbObjRef (Z := Z) Tcb.tcbSchedContext p σ = ({(none, σ)}, False) by
    rw [← hsc]; exact threadGet_eq _ hx) _).trans ?_
  simp only [NonDet.when, ne_eq, not_true_eq_false, and_false, if_false]
  rfl

theorem xrc_isActive_false {nt : Notification} (hna : ∀ b, nt.ntfnObj ≠ .activeNtfn b) : isActive nt = false := by
  unfold isActive
  cases h : nt.ntfnObj with
  | activeNtfn b => exact absurd h (hna b)
  | _ => rfl

/-- `receiveIpc` of a quiet thread without a Reply cap is `xrcAfter`. -/
theorem xrc_eq_after_null {σ : State Z} {p e : ObjRef} (hQ : XrcQuiet p σ) {x : Tcb} (hx : σ.kheap p = some (.tcb x))
    {q : Endpoint} (hq : σ.kheap e = some (.endpoint q)) (badge : Badge) (R : CapRights) (block : Bool) :
    receiveIpc (Z := Z) p (.endpointCap e badge R) block .nullCap σ = xrcAfter p e block none q σ := by
  unfold receiveIpc
  simp only [nd_pure_bind']
  rw [nd_bind_one (getEndpoint_eq hq)]
  rcases hQ x hx with hb | ⟨n, nt, hb, hsc, hn, hna, hns⟩
  · rw [nd_bind_one (show getTcbObjRef (Z := Z) Tcb.tcbBoundNotification p σ = ({(none, σ)}, False) by
      rw [← hb]; exact threadGet_eq _ hx)]
    simp only [nd_pure_bind']
    rw [if_neg (show ¬ ((none : Option ObjRef) ≠ none ∧ isActive defaultNotification = true) by simp)]
    try simp only [NonDet.when]
    rw [if_neg (show ¬ ((none : Option ObjRef) ≠ none ∧ block = true) by simp)]
    refine (nd_pure_bind' () _ σ).trans ?_
    rfl
  · rw [nd_bind_one (show getTcbObjRef (Z := Z) Tcb.tcbBoundNotification p σ = ({(some n, σ)}, False) by
      rw [← hb]; exact threadGet_eq _ hx)]
    simp only [nd_pure_bind']
    rw [nd_bind_one (getNotification_eq hn)]
    have hia := xrc_isActive_false hna
    rw [if_neg (show ¬ ((some n : Option ObjRef) ≠ none ∧ isActive nt = true) by simp [hia])]
    simp only [NonDet.when]
    by_cases hbl : block = true
    · have hnoop : maybeReturnSc (Z := Z) (the (some n)) p σ = ({((), σ)}, False) := xrc_returnSc_noop hx hn hsc hns
      rw [if_pos (show (some n : Option ObjRef) ≠ none ∧ block = true from ⟨by simp, hbl⟩), nd_bind_one hnoop]
      rfl
    · rw [if_neg (show ¬ ((some n : Option ObjRef) ≠ none ∧ block = true) from fun h => hbl h.2)]
      refine (nd_pure_bind' () _ σ).trans ?_
      rfl

/-- With a free Reply object `r`. -/
theorem xrc_eq_after_reply {σ : State Z} {p e r : ObjRef} (hQ : XrcQuiet p σ) {x : Tcb} (hx : σ.kheap p = some (.tcb x))
    {q : Endpoint} (hq : σ.kheap e = some (.endpoint q)) (hrt : getReplyTcb (Z := Z) r σ = ({(none, σ)}, False))
    (badge : Badge) (R m : CapRights) (block : Bool) :
    receiveIpc (Z := Z) p (.endpointCap e badge R) block (.replyCap r m) σ = xrcAfter p e block (some r) q σ := by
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
    simp only [nd_pure_bind']
    rw [if_neg (show ¬ (¬True ∧ isActive defaultNotification = true) by simp)]
    try simp only [NonDet.when]
    rw [if_neg (show ¬ (¬True ∧ block = true) by simp)]
    refine (nd_pure_bind' () _ σ).trans ?_
    rfl
  · rw [nd_bind_one (show getTcbObjRef (Z := Z) Tcb.tcbBoundNotification p σ = ({(some n, σ)}, False) by
      rw [← hb]; exact threadGet_eq _ hx)]
    simp only [nd_pure_bind']
    rw [nd_bind_one (getNotification_eq hn)]
    have hia := xrc_isActive_false hna
    rw [if_neg (show ¬ (¬ ((some n : Option ObjRef) = none) ∧ isActive nt = true) by simp [hia])]
    by_cases hbl : block = true
    · have hnoop : maybeReturnSc (Z := Z) (the (some n)) p σ = ({((), σ)}, False) := xrc_returnSc_noop hx hn hsc hns
      rw [if_pos (show ¬ ((some n : Option ObjRef) = none) ∧ block = true from ⟨by simp, hbl⟩), nd_bind_one hnoop]
      rfl
    · rw [if_neg (show ¬ (¬ ((some n : Option ObjRef) = none) ∧ block = true) from fun h => hbl h.2)]
      refine (nd_pure_bind' () _ σ).trans ?_
      rfl

end

end Fl4Proofs.P4
