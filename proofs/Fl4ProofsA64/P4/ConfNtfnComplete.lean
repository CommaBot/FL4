/-
P4 (DESIGN.md §9), confidentiality **C3c/C3f, `receiveIpc` of a thread with an active bound notification** (l4v `receive_ipc`,
the arm `complete_signal`): the badge goes to the receiver's badge register, the notification becomes idle, and `receiveIpc`
returns without touching the endpoint or the Reply object.

`BoundActive p e n`: `p` is a TCB with bound notification `n` and no scheduling context, `n` is an active notification without a
scheduling context, `e` is an endpoint. No scheduling context on either side means `maybeDonateSc` and the refill check are
no-ops: they are the donation line (C3d). The notification is read through the bound edge (`ntfnBind`): `hn : canRead n`.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWait
import Fl4ProofsA64.P4.ConfIpcNoPartner

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

theorem getNtfnObjRef_eqC {σ : State Unit} {np : ObjRef} {y : Notification} (hk : σ.kheap np = some (.notification y))
    (f : Notification → Option ObjRef) : getNtfnObjRef (Z := Unit) f np σ = ({(f y, σ)}, False) := by
  unfold getNtfnObjRef getSkObjRef
  show (getNotification np >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hk)]
  rfl

/-- The state after `complete_signal n p` on an active notification with badge `b`. -/
def csStep (σ : State Unit) (n p : ObjRef) (b : Badge) (nt : Notification) (x : Tcb) : State Unit :=
  updK (updK σ p (.tcb (setReg x badge_register b))) n (.notification (ntfnObjUpdate (fun _ => .idleNtfn) nt))

theorem completeSignal_out {σ : State Unit} {n p : ObjRef} {x : Tcb} {nt : Notification} {b : Badge}
    (hx : σ.kheap p = some (.tcb x)) (hsc : x.tcbSchedContext = none) (hn : σ.kheap n = some (.notification nt))
    (hact : nt.ntfnObj = .activeNtfn b) (hns : nt.ntfnSc = none) :
    completeSignal (Z := Unit) n p σ = ({((), csStep σ n p b nt x)}, False) := by
  have hnp : n ≠ p := fun c => by rw [c, hx] at hn; cases hn
  have hk1 : (updK σ p (.tcb (setReg x badge_register b))).kheap n = some (.notification nt) := by
    simp [updK_kheap, Function.update_of_ne hnp, hn]
  have hx2 : (csStep σ n p b nt x).kheap p = some (.tcb (setReg x badge_register b)) := by
    unfold csStep; simp [updK_kheap, Function.update_of_ne hnp.symm]
  have hn2 : (csStep σ n p b nt x).kheap n = some (.notification (ntfnObjUpdate (fun _ => .idleNtfn) nt)) := by
    unfold csStep; simp [updK_kheap]
  have hsc2 : (setReg x badge_register b).tcbSchedContext = none := by simpa [setReg] using hsc
  have sc2 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext p (csStep σ n p b nt x) =
      ({(none, csStep σ n p b nt x)}, False) := by
    rw [← hsc2]; exact threadGet_eq _ hx2
  have md : maybeDonateSc (Z := Unit) p n (csStep σ n p b nt x) = ({((), csStep σ n p b nt x)}, False) := by
    unfold maybeDonateSc
    rw [nd_bind_one sc2]
    simp only [NonDet.when, if_true]
    refine (nd_bind_one (getNtfnObjRef_eqC hn2 Notification.ntfnSc) _).trans ?_
    have : Notification.ntfnSc (ntfnObjUpdate (fun _ => .idleNtfn) nt) = none := hns
    rw [this]
    rfl
  simp only [csStep] at md sc2
  unfold completeSignal
  rw [nd_bind_one (getNotification_eq hn)]
  simp only [hact]
  rw [nd_bind_one (asUser_setRegister_eq _ _ hx), nd_bind_one (setNotification_eq _ hk1)]
  rw [nd_bind_one md, nd_bind_one sc2]
  rfl

end

end Fl4ProofsA64.P4
