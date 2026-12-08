/-
P4 (DESIGN.md §9), confidentiality **C4, `State Z` copies of the P3 `State Unit` closed-form lemmas the C3 chain uses** (the cancelIpc chain: `ConfWake`, `ConfWaitBlock`, `ConfReplyRemove`, `ConfCancel`, `ConfCancelReply`, `ConfCancelIpc`).
Mechanical copies (suffix `D`; same proofs, none of the accessors touches the extension): P3 stays unchanged to keep the unmerged PR stack conflict-free; once #160-#164 are merged they are folded into one P3 generalisation (`{Z} [StateExt Z]`) and
deleted. No premise; no `sorry`.
-/
import Fl4ProofsA64.P3.CancelIpcReplyProgA
import Fl4ProofsA64.P3.EpCancelIpcA
import Fl4ProofsA64.P3.EpFaultTmoA
import Fl4ProofsA64.P3.EpRecvBndA
import Fl4ProofsA64.P3.NtfnBlockA
import Fl4ProofsA64.P3.ScCheckA
import Fl4ProofsA64.P3.ScPopA
import Fl4ProofsA64.P3.ScRelA
import Fl4ProofsA64.P3.ScReplyA
import Fl4ProofsA64.P3.ScSpecA
import Fl4ProofsA64.P3.ScSwitchA
import Fl4ProofsA64.P3.Stage3WakeInvA

noncomputable section

open Classical

-- Z copy of P3 `getNtfnObjRef_eqA` (file `P3/Stage3WakeInvA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3
open Aeneas Aeneas.Std Result
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif
theorem getNtfnObjRef_eqAD {σ : State Z} {np : ObjRef} {y : Notification} (hk : σ.kheap np = some (.notification y))
    (f : Notification → Option ObjRef) : getNtfnObjRef (Z := Z) f np σ = ({(f y, σ)}, False) := by
  unfold getNtfnObjRef getSkObjRef
  show (getNotification np >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hk)]
  rfl
end Fl4ProofsA64.P3
end

-- Z copy of P3 `threadGet_eqSc` (file `P3/ScCheckA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Sched
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3
open Fl4SpecA64
theorem threadGet_eqScD {γ : Type} {σ : State Z} {t : ObjRef} {x : Tcb} (f : Tcb → γ)
    (hk : σ.kheap t = some (.tcb x)) : threadGet (Z := Z) f t σ = ({(f x, σ)}, False) := by
  unfold threadGet
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.getsThe (getTcb (Z := Z) t) σ = ({(x, σ)}, False) by
    simp [Fl4Spec.NonDet.getsThe, getTcb, readObject, hk, Fl4Spec.NonDet.assertOpt]; rfl)]
  rfl
end Fl4ProofsA64.P3.Sched
end

-- Z copy of P3 `possibleSwitchTo_unfoldA` (file `P3/ScSwitchA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Sched
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3
open Fl4SpecA64
open Fl4Spec in
theorem possibleSwitchTo_unfoldAD {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    possibleSwitchTo (Z := Z) t σ =
      (if x.tcbSchedContext ≠ none ∧ ¬ inReleaseQueue t σ = true then
        (if x.tcbDomain ≠ σ.curDomain then tcbSchedAction tcbSchedEnqueue t
         else if σ.schedulerAction ≠ .resumeCurThread then (do
           rescheduleRequired
           tcbSchedAction tcbSchedEnqueue t)
         else setSchedulerAction (.switchThread t)) σ
      else ({((), σ)}, False)) := by
  unfold possibleSwitchTo getTcbObjRef
  rw [nd_bind_oneSc (threadGet_eqScD _ hk), nd_gets_bindSc]
  unfold Fl4Spec.NonDet.when
  by_cases h : x.tcbSchedContext ≠ none ∧ ¬ inReleaseQueue t σ = true
  · simp only [eq_true h, ↓reduceIte]
    rw [nd_gets_bindSc, nd_bind_oneSc (threadGet_eqScD _ hk), nd_gets_bindSc]
  · simp only [eq_false h, ↓reduceIte]
    rfl
end Fl4ProofsA64.P3.Sched
end

-- Z copy of P3 `getNtfnSc_eqA` (file `P3/EpRecvBndA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec
open Classical
theorem getNtfnSc_eqAD {σ : State Z} {p : ObjRef} {x : Notification} (hk : σ.kheap p = some (.notification x)) :
    getNtfnObjRef (Z := Z) Notification.ntfnSc p σ = ({(x.ntfnSc, σ)}, False) := by
  show getSkObjRef KernelObject.notification Notification.ntfnSc p σ = _
  unfold getSkObjRef
  rw [nd_bind_one (getNotification_eq hk)]; rfl
end Fl4ProofsA64.P3.Endp
end

-- Z copy of P3 `maybeReturnSc_noopA` (file `P3/EpRecvBndA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec
open Classical
/-- The spec's `maybe_return_sc` when the notification's SC is not the thread's: nothing (x86
`maybeReturnSc_noop`). -/
theorem maybeReturnSc_noopAD {σ : State Z} {n t : ObjRef} {xn : Notification} {xt : Tcb}
    (hkn : σ.kheap n = some (.notification xn)) (hkt : σ.kheap t = some (.tcb xt))
    (h : ¬ (xn.ntfnSc = xt.tcbSchedContext ∧ xn.ntfnSc ≠ none)) :
    maybeReturnSc (Z := Z) n t σ = ({((), σ)}, False) := by
  unfold maybeReturnSc getTcbObjRef
  rw [nd_bind_one (getNtfnSc_eqAD hkn), nd_bind_one (threadGet_eq _ hkt), NonDet.when, if_neg h]
  rfl
end Fl4ProofsA64.P3.Endp
end

-- Z copy of P3 `getObject_eqSc` (file `P3/ScSpecA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Sched
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3
open Fl4SpecA64
theorem getObject_eqScD {o : KernelObject} (hk : σ.kheap p = some o) :
    getObject (Z := Z) p σ = ({(o, σ)}, False) := by
  simp [getObject, Fl4Spec.NonDet.getsThe, readObject, hk, Fl4Spec.NonDet.assertOpt]; rfl
end Fl4ProofsA64.P3.Sched
end

-- Z copy of P3 `getSimpleKo_replyA` (file `P3/ScReplyA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Sched
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3
open Fl4SpecA64
theorem getSimpleKo_replyAD {σ : State Z} {p : ObjRef} {x : Reply} (hk : σ.kheap p = some (.reply x)) :
    getSimpleKo (Z := Z) KernelObject.reply p σ = ({(x, σ)}, False) := by
  unfold getSimpleKo
  rw [nd_bind_oneSc (getObject_eqScD hk)]
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.assert (σ := State Z) (isSimpleType (.reply x)) σ =
    ({((), σ)}, False) by simp [Fl4Spec.NonDet.assert, isSimpleType, aType])]
  simp only [partialInv_replyA]; rfl
end Fl4ProofsA64.P3.Sched
end

-- Z copy of P3 `updKSc` (file `P3/ScRelA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Sched
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3
/-- The state with object `o` at `p` (x86 `updK`). -/
def updKScD (σ : Fl4SpecA64.State Z) (p : Fl4SpecA64.ObjRef) (o : Fl4SpecA64.KernelObject) :
    Fl4SpecA64.State Z :=
  { σ with kheap := Function.update σ.kheap p (some o) }
end Fl4ProofsA64.P3.Sched
end

-- Z copy of P3 `setObject_eqSc` (file `P3/ScSpecA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Sched
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3
open Fl4SpecA64
theorem setObject_eqScD {o o' : KernelObject} (hk : σ.kheap p = some o) (ht : aType o = aType o') :
    setObject (Z := Z) p o' σ = ({((), updKScD σ p o')}, False) := by
  unfold setObject
  show (getObject p >>= _) σ = _
  rw [nd_bind_oneSc (getObject_eqScD hk)]
  show (Fl4Spec.NonDet.assert _ >>= _) σ = _
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.assert (σ := State Z) (aType o = aType o') σ = ({((), σ)}, False) by
    simp [Fl4Spec.NonDet.assert, ht])]
  show (Fl4Spec.NonDet.get >>= _) σ = _
  rw [nd_bind_oneSc (show (Fl4Spec.NonDet.get : Fl4Spec.NonDet (State Z) (State Z)) σ = ({(σ, σ)}, False)
    from rfl)]
  rfl
end Fl4ProofsA64.P3.Sched
end

-- Z copy of P3 `setReplySc_eqA` (file `P3/ScReplyA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Sched
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3
open Fl4SpecA64
/-- l4v `set_reply_obj_ref reply_sc_update p v` of a reply object. -/
theorem setReplySc_eqAD {σ : State Z} {p : ObjRef} {x : Reply} (hk : σ.kheap p = some (.reply x))
    (v : Option ObjRef) :
    setReplyObjRef (Z := Z) replyScUpdate p v σ =
      ({((), updKScD σ p (.reply { x with replySc := v }))}, False) := by
  show updateSkObjRef KernelObject.reply replyScUpdate p v σ = _
  unfold updateSkObjRef
  rw [nd_bind_oneSc (getSimpleKo_replyAD hk)]
  unfold setSimpleKo
  rw [nd_bind_oneSc (getObject_eqScD hk)]
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.assert (σ := State Z) (isSimpleType (.reply x)) σ =
    ({((), σ)}, False) by simp [Fl4Spec.NonDet.assert, isSimpleType, aType])]
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.assert (σ := State Z)
    (partialInv KernelObject.reply (.reply x) ≠ none) σ = ({((), σ)}, False) by
      simp [Fl4Spec.NonDet.assert, partialInv_replyA])]
  exact setObject_eqScD hk rfl
end Fl4ProofsA64.P3.Sched
end

-- Z copy of P3 `updateSchedContext_eqA` (file `P3/EpFaultTmoA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
open Fl4SpecA64
theorem updateSchedContext_eqAD {σ : State Z} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) (f : SchedContext → SchedContext) :
    updateSchedContext (Z := Z) p f σ = ({((), updK σ p (.schedContext (f y) n))}, False) := by
  unfold updateSchedContext
  rw [nd_bind_one (getObject_eq hk)]
  exact setObject_eq hk rfl
end Fl4ProofsA64.P3.Endp
end

-- Z copy of P3 `replyRemoveTcb_noneA` (file `P3/CancelIpcReplyProgA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
theorem replyRemoveTcb_noneAD {σ : State Z} {t r : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hs : x.tcbState = .blockedOnReply r) (hf : scWithReply r σ = none) :
    replyRemoveTcb (Z := Z) t r σ = replyUnlinkTcb (Z := Z) t r σ := by
  unfold replyRemoveTcb
  rw [nd_bind_oneSc (getThreadState_eq hk), nd_bind_oneSc (assert_trueSc hs σ), nd_gets_bindSc, hf]
  all_goals exact nd_bind_oneSc (show Fl4Spec.NonDet.pure () σ = ({((), σ)}, False) from rfl) _
end Fl4ProofsA64.P3.Endp
end

-- Z copy of P3 `replySc_getRA` (file `P3/CancelIpcReplyProgA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
theorem replySc_getRAD {σ : State Z} {r : ObjRef} {xr : Reply} (hk : σ.kheap r = some (.reply xr)) :
    getReplyObjRef (Z := Z) Reply.replySc r σ = ({(xr.replySc, σ)}, False) := by
  unfold getReplyObjRef getSkObjRef
  exact nd_bind_oneSc (getReply_eq hk) _
end Fl4ProofsA64.P3.Endp
end

-- Z copy of P3 `getSchedContext_eqA` (file `P3/EpFaultTmoA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
open Fl4SpecA64
theorem getSchedContext_eqAD {σ : State Z} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) : getSchedContext (Z := Z) p σ = ({(y, σ)}, False) := by
  unfold getSchedContext
  rw [nd_bind_one (getObject_eq hk)]
  rfl
end Fl4ProofsA64.P3.Endp
end

-- Z copy of P3 `scReplies_getA` (file `P3/ScPopA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Sched
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3
open Fl4SpecA64
theorem getSchedContext_eqAD {σ : State Z} {p : ObjRef} {x : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext x n)) :
    getSchedContext (Z := Z) p σ = ({(x, σ)}, False) := by
  unfold getSchedContext
  rw [nd_bind_oneSc (getObject_eqScD hk)]; rfl

theorem scReplies_getAD {σ : State Z} {N : ObjRef} {xs : SchedContext} {ns : Nat}
    (hks : σ.kheap N = some (.schedContext xs ns)) :
    Fl4Spec.NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Z) N) σ = ({(xs.scReplies, σ)}, False) := by
  unfold Fl4Spec.NonDet.liftM
  exact nd_bind_oneSc (getSchedContext_eqAD hks) _
end Fl4ProofsA64.P3.Sched
end

-- Z copy of P3 `replyRemoveTcb_someA` (file `P3/CancelIpcReplyProgA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
theorem replyRemoveTcb_someAD {σ σm : State Z} {t r p : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hs : x.tcbState = .blockedOnReply r) (hf : scWithReply r σ = some p)
    {y : SchedContext} {n : Nat} (hy : σ.kheap p = some (.schedContext y n))
    {xr : Reply} (hkr : σ.kheap r = some (.reply xr))
    (hrs : if Fl4SpecA64.the y.scReplies.head? = r then xr.replySc = some p else xr.replySc = none)
    (hu : (updateSchedContext (Z := Z) p (scRepliesUpdate (List.takeWhile fun d => decide (d ≠ r))) >>=
      fun _ => setReplyObjRef (Z := Z) replyScUpdate r none) σ = ({((), σm)}, False)) :
    replyRemoveTcb (Z := Z) t r σ = replyUnlinkTcb (Z := Z) t r σm := by
  unfold replyRemoveTcb
  rw [nd_bind_oneSc (getThreadState_eq hk), nd_bind_oneSc (assert_trueSc hs σ), nd_gets_bindSc, hf]
  simp only [nd_bind_assocSc, nd_bind_oneSc (scReplies_getAD hy), nd_bind_oneSc (replySc_getRAD hkr)]
  rw [nd_bind_oneSc (assert_trueSc (σ := State Z) hrs σ), ← nd_bind_assocSc]
  exact nd_bind_oneSc hu _
end Fl4ProofsA64.P3.Endp
end

-- Z copy of P3 `replyUnlinkTcb_eq` (file `P3/EpCancelIpcA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
open Fl4SpecA64
/-- `reply_unlink_tcb t r` of a receiver whose reply points back to it. -/
theorem replyUnlinkTcb_eqD {σ : State Z} {t r : ObjRef} {xr : Reply} {x : Tcb}
    (hkr : σ.kheap r = some (.reply xr)) (hback : xr.replyTcb = some t) (hkt : σ.kheap t = some (.tcb x))
    {ep : ObjRef} {d : ReceiverPayload} (hst : x.tcbState = .blockedOnReceive ep (some r) d) :
    replyUnlinkTcb (Z := Z) t r σ = ({((), stsAct (updK (updK σ r (.reply { xr with replyTcb := none })) t
      (.tcb { x with tcbState := .inactive })) t)}, False) := by
  have hrt : r ≠ t := by intro h; rw [h, hkt] at hkr; cases hkr
  have hkt' : (updK σ r (.reply { xr with replyTcb := none })).kheap t = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne hrt.symm, hkt]
  unfold replyUnlinkTcb
  rw [nd_bind_one (getReply_eq hkr), nd_bind_one (assert_true hback σ), nd_bind_one (getThreadState_eq hkt),
    nd_bind_one (assert_true (Or.inr ⟨ep, d, hst⟩) σ), nd_bind_one (setReplyTcb_eq none hkr)]
  exact setThreadState_eq .inactive hkt'
end Fl4ProofsA64.P3.Endp
end

-- Z copy of P3 `receiveSignalBlocked_eq` (file `P3/NtfnBlockA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Notif
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4SpecA64 Fl4Spec
/-- The spec's blocking receive on a notification that is not active, up to `maybe_return_sc` (stated for any object
names). -/
theorem receiveSignalBlocked_eqD {σ : Fl4SpecA64.State Z} {t n : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Notification}
    {xt : Fl4SpecA64.Tcb} (hk : σ.kheap n = some (.notification x)) (hkt : σ.kheap t = some (.tcb xt)) (hnt : n ≠ t)
    (g : Fl4SpecA64.ObjRef → Fl4SpecA64.Priority)
    (hq : ∀ y ∈ Fl4SpecA64.ntfnQueueOf x, ∃ z, (stsAct (updK σ t (.tcb { xt with tcbState := .blockedOnNotification n }))
      t).kheap y = some (.tcb z) ∧ z.tcbPriority = g y) :
    Fl4SpecA64.receiveSignalBlocked (Z := Z) t n true σ = Fl4SpecA64.maybeReturnSc n t
      (updK (stsAct (updK σ t (.tcb { xt with tcbState := .blockedOnNotification n })) t) n
        (.notification { x with ntfnObj := .waitingNtfn (specIns (Fl4SpecA64.ntfnQueueOf x) g xt.tcbPriority t) })) := by
  have hk2 : (stsAct (updK σ t (.tcb { xt with tcbState := .blockedOnNotification n })) t).kheap n =
      some (.notification x) := by
    rw [stsAct_kheap, updK_kheap, Function.update_of_ne hnt, hk]
  have hkt2 : (stsAct (updK σ t (.tcb { xt with tcbState := .blockedOnNotification n })) t).kheap t =
      some (.tcb { xt with tcbState := .blockedOnNotification n }) := by
    rw [stsAct_kheap, updK_kheap, Function.update_self]
  unfold Fl4SpecA64.receiveSignalBlocked
  simp only [↓reduceIte]
  rw [nd_bind_one (setThreadState_eq _ hkt), nd_bind_one (tcbNtfnAppend_eq hk2 hkt2 g hq)]
end Fl4ProofsA64.P3.Notif
end

-- Z copy of P3 `cancelIpc_blocked` (file `P3/EpCancelIpcA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
open Fl4SpecA64
/-- `cancel_ipc` of a thread blocked on a send or a receive: the fault clear, then `blocked_cancel_ipc`. -/
theorem cancelIpc_blockedD {σ σ' : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (ro : Option ObjRef)
    (hcase : (∃ e d, x.tcbState = .blockedOnSend e d ∧ ro = none) ∨ (∃ e d, x.tcbState = .blockedOnReceive e ro d))
    (h : blockedCancelIpc (Z := Z) x.tcbState t ro (updK σ t (.tcb { x with tcbFault := none })) =
      ({((), σ')}, False)) :
    cancelIpc (Z := Z) t σ = ({((), σ')}, False) := by
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk)]
  rcases hcase with ⟨e, d, hs, rfl⟩ | ⟨e, d, hs⟩ <;> rw [hs] at h ⊢ <;> exact h
end Fl4ProofsA64.P3.Endp
end

-- Z copy of P3 `cancelIpc_replyEqA` (file `P3/CancelIpcReplyProgA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
theorem cancelIpc_replyEqAD {σ : State Z} {t r : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hs : x.tcbState = .blockedOnReply r) :
    cancelIpc (Z := Z) t σ = replyRemoveTcb (Z := Z) t r (updK σ t (.tcb { x with tcbFault := none })) := by
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk), hs]
end Fl4ProofsA64.P3.Endp
end

-- Z copy of P3 `schedulable_partsA` (file `P3/ScSwitchA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Sched
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3
open Fl4SpecA64
open Fl4Spec in
/-- A schedulable thread is runnable and not released. -/
theorem schedulable_partsAD {σ : State Z} {t : ObjRef} (h : schedulable t σ = true) :
    (∀ x, σ.kheap t = some (.tcb x) → runnable x.tcbState = true) ∧ t ∉ σ.releaseQueue := by
  unfold schedulable at h
  simp only [decide_eq_true_eq] at h
  have h' := h
  refine ⟨fun x hx => ?_, h'.2.2⟩
  have := h'.1
  simpa [optPred, optMapSome, optMap, tcbsOfKh, tcbOf, hx] using this
end Fl4ProofsA64.P3.Sched
end

-- Z copy of P3 `bci_reply` (file `P3/EpCancelIpcA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
open Fl4SpecA64
/-- `blocked_cancel_ipc` with a reply object. -/
theorem bci_replyD {σ1 σ2 σ4 : State Z} {t e r : ObjRef} {ts : ThreadState} {x4 : Tcb}
    (hb : epBlocked ts = some e) (hdq : tcbEpDequeue (Z := Z) t e σ1 = ({((), σ2)}, False))
    (hun : replyUnlinkTcb (Z := Z) t r σ2 = ({((), σ4)}, False)) (hk4 : σ4.kheap t = some (.tcb x4)) :
    blockedCancelIpc (Z := Z) ts t (some r) σ1 =
      ({((), stsAct (updK σ4 t (.tcb { x4 with tcbState := .inactive })) t)}, False) := by
  unfold blockedCancelIpc getBlockingObject
  rw [nd_bind_one (show Fl4Spec.NonDet.assertOpt (σ := State Z) (epBlocked ts) σ1 = ({(e, σ1)}, False) by rw [hb]; rfl),
    nd_bind_one hdq]
  try dsimp only
  rw [nd_bind_one hun]
  exact setThreadState_eq _ hk4
end Fl4ProofsA64.P3.Endp
end

-- Z copy of P3 `prioOf` (file `P3/NtfnBlockA.lean`), to be merged.
/-- The priority of the TCB at `y` in the spec's heap (0 if none). -/
def Fl4ProofsA64.P4.prioOfD {Z : Type} (σ : Fl4SpecA64.State Z) (y : Fl4SpecA64.ObjRef) : Fl4SpecA64.Priority :=
  match σ.kheap y with
  | some (.tcb z) => z.tcbPriority
  | _ => 0

end
