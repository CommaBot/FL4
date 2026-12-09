/-
P4 (DESIGN.md §9), confidentiality **C4, `State Z` copies of the P3 `State Unit` closed-form lemmas the C3 chain uses** (the cancelIpc chain: `ConfWake`, `ConfWaitBlock`, `ConfReplyRemove`, `ConfCancel`, `ConfCancelReply`, `ConfCancelIpc`).
Mechanical copies (suffix `D`; same proofs, none of the accessors touches the extension): P3 stays unchanged to keep the unmerged PR stack conflict-free; once #160-#164 are merged they are folded into one P3 generalisation (`{Z} [StateExt Z]`) and
deleted. No premise; no `sorry`.
-/
import Fl4ProofsA64.P3.EpXferA
import Fl4ProofsA64.P3.EpFaultReplyA
import Fl4ProofsA64.P3.EpBufA
import Fl4ProofsA64.P3.Stage3SchedSelectA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.EpCopyMrsA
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

-- Generic copy of P3 `updK_selfA` (file `P3/EpCopyMrsA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
open Fl4SpecA64
theorem updK_selfAD {σ : State Z} {p : ObjRef} {o : KernelObject} (hk : σ.kheap p = some o) : updK σ p o = σ := by
  unfold updK
  rw [show Function.update σ.kheap p (some o) = σ.kheap from by rw [← hk, Function.update_eq_self]]
end Fl4ProofsA64.P3.Endp
end

-- Generic copy of P3 `setObject_selfA` (file `P3/FrontEndExtraA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Classical
open Fl4SpecA64
theorem setObject_selfAD {σ : State Z} {t : ObjRef} {o : KernelObject} (hk : σ.kheap t = some o) :
    setObject (Z := Z) t o σ = ({((), σ)}, False) := by
  have ho : getObject (Z := Z) t σ = ({(o, σ)}, False) := by
    show Fl4Spec.NonDet.assertOpt (σ.kheap t) σ = _
    rw [hk]; rfl
  unfold setObject
  rw [nd_bind_singleA ho, nd_bind_singleA (assert_trueA (P := aType o = aType o) rfl σ),
    nd_bind_singleA (show Fl4Spec.NonDet.get σ = ({(σ, σ)}, False) from rfl)]
  show ({((), { σ with kheap := Function.update σ.kheap t (some o) })}, False) = _
  rw [← hk, Function.update_eq_self]
end Fl4ProofsA64.P3
end

-- Generic copy of P3 `getTcb_oneA` (file `P3/FrontEndExtraA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Classical
open Fl4SpecA64
theorem getTcb_oneAD {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    Fl4Spec.NonDet.getsThe (getTcb (Z := Z) t) σ = ({(x, σ)}, False) := by
  simp [Fl4Spec.NonDet.getsThe, getTcb, readObject, hk, Fl4Spec.NonDet.assertOpt]; rfl
end Fl4ProofsA64.P3
end


-- Generic copy of P3 `asUser_getRegister_eqA` (file `P3/FrontEndExtraA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Classical
open Fl4SpecA64
theorem asUser_getRegister_eqAD {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (r : Register) : asUser (Z := Z) t (getRegister r) σ = ({(x.tcbArch.tcbContext.userRegs r, σ)}, False) := by
  unfold asUser
  rw [nd_bind_singleA (getTcb_oneAD hk), nd_pure_bindA]
  rw [nd_bind_singleA (show Fl4Spec.NonDet.selectF (σ := State Z) (getRegister r (archTcbContextGet x.tcbArch)) σ =
      ({((x.tcbArch.tcbContext.userRegs r, archTcbContextGet x.tcbArch), σ)}, False) by
    simp only [Fl4Spec.NonDet.selectF, getRegister, Fl4Spec.NonDet.gets]
    ext ⟨a, b⟩ <;> simp [archTcbContextGet])]
  dsimp only
  rw [nd_pure_bindA]
  have hx : ({ x with tcbArch := archTcbContextSet (archTcbContextGet x.tcbArch) x.tcbArch } : Tcb) = x := rfl
  rw [hx, nd_bind_singleA (setObject_selfAD hk)]
  rfl
end Fl4ProofsA64.P3
end

-- Generic copy of P3 `copy_regs_eqA` (file `P3/EpCopyMrsA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
open Fl4SpecA64
/-- Copying the registers `rs` from the sender to the receiver (x86 `copy_regs_eq`). -/
theorem copy_regs_eqAD {σ : State Z} {snd rcv : ObjRef} {xs xr : Tcb} (hne : snd ≠ rcv)
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) :
    ∀ rs : List Register,
      Fl4Spec.NonDet.mapM (fun r => do
          let v ← asUser (Z := Z) snd <| getRegister r
          asUser rcv <| setRegister r v) rs σ =
        ({(rs.map fun _ => (), updK σ rcv (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs rs)))}, False)
  | [] => by
    show (pure [] : Fl4Spec.NonDet (State Z) (List Unit)) σ = ({([], updK σ rcv (.tcb xr))}, False)
    rw [nd_pure_apply', updK_selfAD hkr]
  | r :: rs => by
    unfold Fl4Spec.NonDet.mapM
    rw [nd_bind_one' (show (do
          let v ← asUser (Z := Z) snd <| getRegister r
          asUser rcv <| setRegister r v) σ = ({((), updK σ rcv (.tcb (setReg xr r (xs.tcbArch.tcbContext.userRegs r))))},
          False) by
        rw [nd_bind_one (asUser_getRegister_eqAD hks r), asUser_setRegister_eq _ _ hkr])]
    have hks' : (updK σ rcv (.tcb (setReg xr r (xs.tcbArch.tcbContext.userRegs r)))).kheap snd = some (.tcb xs) := by
      simp [hne, hks]
    have hkr' : (updK σ rcv (.tcb (setReg xr r (xs.tcbArch.tcbContext.userRegs r)))).kheap rcv =
        some (.tcb (setReg xr r (xs.tcbArch.tcbContext.userRegs r))) := by simp
    rw [nd_bind_one' (copy_regs_eqAD hne hks' hkr' rs)]
    show ({_}, False) = _
    simp only [updK, Function.update_idem]
    rfl
end Fl4ProofsA64.P3.Endp
end

-- Generic copy of P3 `copyMrs_noRecvBufA` (file `P3/EpCopyMrsA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
open Fl4SpecA64
/-- `copy_mrs` without a receive buffer (x86 `copyMrs_noRecvBuf`). -/
theorem copyMrs_noRecvBufAD {σ : State Z} {snd rcv : ObjRef} {xs xr : Tcb} (hne : snd ≠ rcv)
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) (sbuf : Option ObjRef)
    (n : LengthType) :
    copyMrs (Z := Z) snd sbuf rcv none n σ =
      ({(min n (natToLen ((msg_registers.take (unat n)).length + ([] : List Word).length)),
        updK σ rcv (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take (unat n)))))}, False) := by
  unfold copyMrs
  rw [nd_pure_bind', nd_bind_one (copy_regs_eqAD hne hks hkr _)]
  cases sbuf <;> (dsimp only; rw [nd_pure_bind']; rfl)
end Fl4ProofsA64.P3.Endp
end

-- Generic copy of P3 `getExtraCptrs_nilA` (file `P3/EpXferA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
open Fl4SpecA64
theorem getExtraCptrs_nilAD {σ : State Z} {sbuf : Option ObjRef} {mi : MessageInfo}
    (h : sbuf = none ∨ unat mi.miExtraCaps = 0) : getExtraCptrs (Z := Z) sbuf mi σ = ({([], σ)}, False) := by
  rcases h with rfl | h
  · rfl
  · cases sbuf with
    | none => rfl
    | some b =>
      unfold getExtraCptrs
      dsimp only
      rw [h, Nat.add_zero, Nat.sub_self]
      unfold Fl4Spec.NonDet.liftM
      exact nd_bind_one' (show Fl4Spec.NonDet.mapM (loadWordOffs (Z := Z) b) [] σ = ({([], σ)}, False) from rfl) _
end Fl4ProofsA64.P3.Endp
end

-- Generic copy of P3 `runE_liftE_bindA` (file `P3/EpXferA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
open Fl4SpecA64
theorem runE_liftE_bindAD {ε α β : Type} {m : Fl4Spec.NonDet (State Z) α}
    {f : α → Fl4Spec.NonDetE (State Z) ε β} {s : State Z} {a : α}
    (h : m s = ({(a, s)}, False)) : ExceptT.run (Fl4Spec.NonDetE.liftE m >>= f) s = ExceptT.run (f a) s := by
  show Fl4Spec.NonDet.bind (Fl4Spec.NonDet.bind m (fun a => Fl4Spec.NonDet.pure (Except.ok a)))
    (ExceptT.bindCont f) s = _
  rw [nd_bind_one' (show Fl4Spec.NonDet.bind m (fun a => Fl4Spec.NonDet.pure (Except.ok a)) s =
    ({(Except.ok a, s)}, False) by rw [nd_bind_one' h]; rfl)]
  rfl
end Fl4ProofsA64.P3.Endp
end

-- Generic copy of P3 `catch_lookupExtraCaps_nilA` (file `P3/EpXferA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
open Fl4SpecA64
theorem catch_lookupExtraCaps_nilAD {σ : State Z} {snd : ObjRef} {sbuf : Option ObjRef} {mi : MessageInfo}
    (h : sbuf = none ∨ unat mi.miExtraCaps = 0) :
    Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Z) snd sbuf mi) (fun _ => pure []) σ = ({([], σ)}, False) := by
  have hg := getExtraCptrs_nilAD (σ := σ) h
  unfold Fl4Spec.NonDetE.catch lookupExtraCaps
  rw [nd_bind_one' (show ExceptT.run (Fl4Spec.NonDetE.liftE (getExtraCptrs sbuf mi) >>= fun cptrs =>
      Fl4Spec.NonDetE.mapME (fun cptr => capFaultOnFailure (ofBl cptr) false (lookupCapAndSlot snd cptr)) cptrs) σ =
      ({(Except.ok [], σ)}, False) by rw [runE_liftE_bindAD hg]; rfl)]
  rfl
end Fl4ProofsA64.P3.Endp
end

-- Generic copy of P3 `transferCaps_nilA` (file `P3/EpXferA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
open Fl4SpecA64
/-- `transfer_caps` without caps: the message info with no caps, the state kept (x86 `transferCaps_noRecvBuf` /
`transferCaps_recvBuf`). -/
theorem transferCaps_nilAD {σ : State Z} (mi : MessageInfo) (ep : Option ObjRef) (rcv : ObjRef)
    (rbo : Option ObjRef)
    (hsl : ∀ rb, rbo = some rb → ∃ sl, getReceiveSlots (Z := Z) rcv (some rb) σ = ({(sl, σ)}, False)) :
    transferCaps (Z := Z) mi [] ep rcv rbo σ = ({(⟨mi.miLength, 0, 0, mi.miLabel⟩, σ)}, False) := by
  cases rbo with
  | none =>
    unfold transferCaps
    rw [nd_bind_one (show getReceiveSlots (Z := Z) rcv none σ = ({([], σ)}, False) from rfl), nd_pure_bind']
    rfl
  | some rb =>
    obtain ⟨sl, hs⟩ := hsl rb rfl
    unfold transferCaps
    rw [nd_bind_one hs, nd_pure_bind']
    rfl
end Fl4ProofsA64.P3.Endp
end

-- Generic copy of P3 `getMessageInfo_eqA` (file `P3/FrontEndExtraA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Classical
open Fl4SpecA64
theorem getMessageInfo_eqAD {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    getMessageInfo (Z := Z) t σ =
      ({(dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register), σ)}, False) := by
  unfold getMessageInfo
  rw [nd_bind_singleA (asUser_getRegister_eqAD hk _)]; rfl
end Fl4ProofsA64.P3
end

-- Generic copy of P3 `getCap_tcb_eqA` (file `P3/EpBufA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open Fl4SpecA64
open Fl4SpecA64 Fl4ProofsA64.P3.Notif
open Fl4SpecA64 Fl4ProofsA64.P3.Notif Classical
/-- `get_cap` of a TCB slot, one outcome. -/
theorem getCap_tcb_eqAD {σ : State Z} {t : ObjRef} {x : Tcb} {idx : List Bool} {c : Cap}
    (hk : σ.kheap t = some (.tcb x)) (hc : tcbCnodeMap x idx = some c) :
    getCap (Z := Z) (t, idx) σ = ({(c, σ)}, False) := by
  unfold getCap
  dsimp only
  rw [nd_bind_one (getObject_eq hk)]
  dsimp only
  erw [nd_pure_bind']
  show Fl4Spec.NonDet.assertOpt (tcbCnodeMap x idx) σ = _
  rw [hc]; rfl
end Fl4ProofsA64.P3.Endp
end

-- Generic copy of P3 `lookupIpcBuffer_eqA` (file `P3/EpBufA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open Fl4SpecA64
open Fl4SpecA64 Fl4ProofsA64.P3.Notif
open Fl4SpecA64 Fl4ProofsA64.P3.Notif Classical
/-- **l4v `lookup_ipc_buffer` has one outcome**, `ipcBufOfA`. -/
theorem lookupIpcBuffer_eqAD {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (b : Bool) :
    lookupIpcBuffer (Z := Z) b t σ = ({(ipcBufOfA b x, σ)}, False) := by
  unfold lookupIpcBuffer
  rw [nd_bind_one (threadGet_eq _ hk), nd_pure_bind', nd_bind_one (getCap_tcb_eqAD hk (tcbCnodeMap_twoA x))]
  unfold ipcBufOfA
  cases hc : x.tcbIpcframe <;> try rfl
  rename_i a
  cases a <;> try rfl
  rename_i p R vms d md
  cases d <;> try rfl
  dsimp only
  split_ifs <;> rfl
end Fl4ProofsA64.P3.Endp
end

-- Generic copy of P3 `doIpcTransfer_xferA` (file `P3/EpXferA.lean`), to be merged.
section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
open Fl4SpecA64
/-- **`do_ipc_transfer`** of a sender without fault and no extra caps (x86 `doIpcTransfer_regs` /
`doIpcTransfer_recvBuf`): one outcome, from `copy_mrs`'s and the receive-slot lookup's. -/
theorem doIpcTransfer_xferAD {σ : State Z} {snd rcv : ObjRef} {xs xr : Tcb}
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) (hf : xs.tcbFault = none)
    (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    {mrs : LengthType} {σc : State Z} {xc : Tcb}
    (hcopy : copyMrs (Z := Z) snd (ipcBufOfA false xs) rcv (ipcBufOfA true xr)
      (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength σ = ({(mrs, σc)}, False))
    (hkc : σc.kheap rcv = some (.tcb xc))
    (hsl : ∀ rb, ipcBufOfA true xr = some rb →
      ∃ sl, getReceiveSlots (Z := Z) rcv (some rb) σc = ({(sl, σc)}, False)) :
    doIpcTransfer (Z := Z) snd ep badge grant rcv σ =
      ({((), updK σc rcv (.tcb (setReg (setReg xc msg_info_register (messageInfoToData
        ⟨mrs, 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩))
        badge_register badge)))}, False) := by
  unfold doIpcTransfer
  rw [nd_bind_one (lookupIpcBuffer_eqAD hkr true), nd_bind_one (threadGet_eq _ hks), hf]
  dsimp only
  rw [nd_bind_one (lookupIpcBuffer_eqAD hks false)]
  unfold doNormalTransfer
  rw [nd_bind_one (getMessageInfo_eqAD hks)]
  have hlk : grant = true → Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Z) snd (ipcBufOfA false xs)
      (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register))) (fun _ => pure []) σ =
      ({([], σ)}, False) := by
    intro hg
    refine catch_lookupExtraCaps_nilAD ?_
    rcases hcaps with h | h | h
    · rw [hg] at h; cases h
    · exact Or.inl h
    · exact Or.inr h
  cases grant <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first | rw [nd_bind_one (hlk rfl)] | rw [nd_pure_bind']
  all_goals
    rw [nd_bind_one hcopy, nd_bind_one (transferCaps_nilAD _ _ _ _ hsl)]
    unfold setMessageInfo
    rw [nd_bind_one (asUser_setRegister_eq _ _ hkc)]
    rw [asUser_setRegister_eq (x := setReg xc msg_info_register (messageInfoToData
        ⟨mrs, 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩)) _ _
        (by simp only [updK_kheap, Function.update_self])]
    simp only [updK, Function.update_idem]
end Fl4ProofsA64.P3.Endp
end

section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Fl4Spec

/-- Copy of P3 `dmo_loadWord_eqA` and `loadCapTransfer_eqA` at any `Z` (to be folded into P3). -/
theorem dmo_loadWord_eqAD (σ : State Z) (a : Word) (h : a.toNat % 8 = 0) :
    doMachineOp (Z := Z) (loadWord a) σ = ({(loadWordAtA σ.machineState.underlyingMemory a, σ)}, False) := by
  unfold doMachineOp
  rw [nd_gets_bindA, loadWord_eqA _ _ h, nd_bind_singleA (selectF_oneA _ σ)]
  dsimp only
  rw [nd_modify_bindA]
  rfl

/-- The spec's cap-transfer words: words 125–127 of the receive buffer (x86 `loadCapTransfer_eq`). -/
theorem loadCapTransfer_eqAD {σ : State Z} {rb : Word} (hal : ∀ k, k < 128 → (bufAddr rb k).toNat % 8 = 0) :
    loadCapTransfer (Z := Z) rb σ =
      ({(⟨dataToCptr (loadWordAt σ.machineState.underlyingMemory (bufAddr rb 125)),
          dataToCptr (loadWordAt σ.machineState.underlyingMemory (bufAddr rb 126)),
          loadWordAt σ.machineState.underlyingMemory (bufAddr rb 127)⟩, σ)}, False) := by
  unfold loadCapTransfer captransferFromWords
  rw [nd_pure_bind']
  have e0 : rb + BitVec.ofNat 64 (msgMaxLength + msgMaxExtraCaps + 2) * BitVec.ofNat 64 wordSize =
      bufAddr rb 125 := by
    unfold bufAddr; congr 1
  have e1 : bufAddr rb 125 + BitVec.ofNat 64 wordSize = bufAddr rb 126 := by
    unfold bufAddr; rw [BitVec.add_assoc]; congr 1
  have e2 : bufAddr rb 125 + 2 * BitVec.ofNat 64 wordSize = bufAddr rb 127 := by
    unfold bufAddr; rw [BitVec.add_assoc]; congr 1
  rw [e0, e1, e2, nd_bind_one (dmo_loadWord_eqAD σ _ (hal 125 (by omega))),
    nd_bind_one (dmo_loadWord_eqAD σ _ (hal 126 (by omega))), nd_bind_one (dmo_loadWord_eqAD σ _ (hal 127 (by omega)))]
  rfl

end Fl4ProofsA64.P3.Endp
end

section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec
open Classical

/- Copies at any `Z` of P3 `setUm`, `storeWordOffs_eq`, `inUserFrame_updK`, `loadWordOffs_eqA`, `mapM_copyA`, `copyMrs_bufsA`, `copyMrs_noSendBufA` (to be folded into P3). -/

/-- The state with user memory `um`. -/
def setUmD (σ : State Z) (um : Word → Word8) : State Z :=
  { σ with machineState := { σ.machineState with underlyingMemory := um } }

theorem storeWordOffs_eqD (σ : State Z) (p : ObjRef) (x : Nat) (v : Word) (h : (bufAddr p x).toNat % 8 = 0)
    (hu : inUserFrame (bufAddr p x) σ) :
    storeWordOffs (Z := Z) p x v σ = ({((), setUmD σ (storeMem σ.machineState.underlyingMemory (bufAddr p x) v))},
      False) := by
  unfold storeWordOffs doMachineOp
  unfold bufAddr at h hu ⊢
  rw [nd_bind_one (show (Fl4Spec.NonDet.get : Fl4Spec.NonDet (State Z) (State Z)) σ = ({(σ, σ)}, False) from rfl),
    nd_bind_one (assert_trueA hu σ), nd_gets_bind, storeWord_eq _ _ _ h, nd_bind_one (selectF_oneA _ σ)]
  dsimp only
  rw [nd_bind_one (show Fl4Spec.NonDet.modify (fun state : State Z => _) σ = _ from rfl)]
  rfl

/-- A user frame stays one when a kernel object is replaced by one of the same kind (here: anything that is not a
data page). -/
theorem inUserFrame_updKD {σ : State Z} {p : ObjRef} {o o' : KernelObject} (hk : σ.kheap p = some o)
    (ho : ∀ sz, o ≠ .archObj (.dataPage false sz)) (a : Word) (h : inUserFrame a σ) : inUserFrame a (updK σ p o') := by
  obtain ⟨sz, hsz⟩ := h
  refine ⟨sz, ?_⟩
  have hne : (a &&& ~~~(mask (pageBitsForSize sz))) ≠ p := by
    intro e; rw [e, hk] at hsz; cases hsz; exact ho sz rfl
  simp [updK, hne, hsz]

theorem loadWordOffs_eqAD (σ : State Z) (p : ObjRef) (x : Nat) (h : (bufAddrA p x).toNat % 8 = 0) :
    loadWordOffs (Z := Z) p x σ = ({(loadWordAtA σ.machineState.underlyingMemory (bufAddrA p x), σ)}, False) := by
  unfold loadWordOffs doMachineOp
  unfold bufAddrA at h ⊢
  rw [nd_gets_bindA, loadWord_eqA _ _ h, nd_bind_singleA (selectF_oneA _ σ)]
  dsimp only
  rw [nd_modify_bindA]
  rfl

/-- The buffer loop of `copy_mrs` (x86 `mapM_copy`). -/
theorem mapM_copyAD (sb rb : Word) : ∀ (xs : List Nat) (σ : State Z),
    (∀ x ∈ xs, (bufAddr sb x).toNat % 8 = 0 ∧ (bufAddr rb x).toNat % 8 = 0 ∧ inUserFrame (bufAddr rb x) σ) →
    Fl4Spec.NonDet.mapM (fun x => do
        let v ← loadWordOffs (Z := Z) sb x
        storeWordOffs rb x v) xs σ =
      ({(xs.map fun _ => (), setUmD σ (copyBufMemA σ.machineState.underlyingMemory sb rb xs))}, False)
  | [], σ, _ => by
    show (pure [] : Fl4Spec.NonDet (State Z) (List Unit)) σ = _
    rw [nd_pure_apply']; rfl
  | x :: xs, σ, h => by
    obtain ⟨h1, h2, h3⟩ := h x (by simp)
    unfold Fl4Spec.NonDet.mapM
    rw [nd_bind_one' (show (do
        let v ← loadWordOffs (Z := Z) sb x
        storeWordOffs rb x v) σ = ({((), setUmD σ (storeMem σ.machineState.underlyingMemory (bufAddr rb x)
          (loadWordAt σ.machineState.underlyingMemory (bufAddr sb x))))}, False) by
      rw [nd_bind_one (loadWordOffs_eqAD σ sb x h1)]
      exact storeWordOffs_eqD σ rb x _ h2 h3)]
    rw [nd_bind_one' (mapM_copyAD sb rb xs _ fun y hy => by
      obtain ⟨g1, g2, g3⟩ := h y (by simp [hy])
      exact ⟨g1, g2, g3⟩)]
    rfl

/-- **`copy_mrs` with both IPC buffers** (x86 `copyMrs_bufs`). -/
theorem copyMrs_bufsAD {σ : State Z} {snd rcv : ObjRef} {xs xr : Tcb} (hne : snd ≠ rcv)
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) (sb rb : ObjRef) (n : LengthType)
    (h : ∀ x ∈ bufIdxA n, (bufAddr sb x).toNat % 8 = 0 ∧ (bufAddr rb x).toNat % 8 = 0 ∧
      inUserFrame (bufAddr rb x) σ) :
    copyMrs (Z := Z) snd (some sb) rcv (some rb) n σ =
      ({(min n (natToLen ((msg_registers.take (unat n)).length + ((bufIdxA n).map fun _ => ()).length)),
        setUmD (updK σ rcv (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take (unat n)))))
          (copyBufMemA σ.machineState.underlyingMemory sb rb (bufIdxA n)))}, False) := by
  unfold copyMrs
  rw [nd_pure_bind', nd_bind_one (copy_regs_eqAD hne hks hkr _)]
  dsimp only
  rw [show List.range' (msg_registers.length + 1) (unat n + 1 - (msg_registers.length + 1)) = bufIdxA n from rfl]
  rw [nd_bind_one (mapM_copyAD sb rb (bufIdxA n) (updK σ rcv (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs
      (msg_registers.take (unat n))))) (fun x hx => by
    obtain ⟨g1, g2, g3⟩ := h x hx
    exact ⟨g1, g2, inUserFrame_updKD hkr (fun _ h => by cases h) _ g3⟩))]
  rfl

/-- `copy_mrs` without a send buffer (x86 `copyMrs_noSendBuf`). -/
theorem copyMrs_noSendBufAD {σ : State Z} {snd rcv : ObjRef} {xs xr : Tcb} (hne : snd ≠ rcv)
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) (rbuf : Option ObjRef)
    (n : LengthType) :
    copyMrs (Z := Z) snd none rcv rbuf n σ =
      ({(min n (natToLen ((msg_registers.take (unat n)).length + ([] : List Word).length)),
        updK σ rcv (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take (unat n)))))}, False) := by
  unfold copyMrs
  rw [nd_pure_bind', nd_bind_one (copy_regs_eqAD hne hks hkr _)]
  cases rbuf <;> (dsimp only; rw [nd_pure_bind']; rfl)

end Fl4ProofsA64.P3.Endp
end

section
@[simp] theorem Fl4ProofsA64.P3.Endp.setUmD_unit : Fl4ProofsA64.P3.Endp.setUmD (Z := Unit) = Fl4ProofsA64.P3.Endp.setUm := rfl
end

section
variable {Z : Type} [Fl4SpecA64.StateExt Z]
namespace Fl4ProofsA64.P3.Endp
open Aeneas Aeneas.Std Result
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec
open Classical

/- Copies at any `Z` of P3 `asUser_writeA`, `threadGet_eqA`, `mapM_loadA`, `getMrs_eqA` (to be folded into P3). -/

/-- `as_user` of a deterministic computation on the user context. -/
theorem asUser_writeAD {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {f : UserMonad Unit} {u : UserContext} (hf : f (archTcbContextGet x.tcbArch) = ({((), u)}, False)) :
    asUser (Z := Z) t f σ = ({((), updK σ t (.tcb { x with tcbArch := archTcbContextSet u x.tcbArch }))}, False) := by
  unfold asUser
  show (Fl4Spec.NonDet.getsThe _ >>= _) σ = _
  rw [nd_bind_one (getTcb_eq hk)]
  show ((pure _ : Fl4Spec.NonDet (State Z) UserContext) >>= _) σ = _
  rw [nd_pure_bind']
  show (Fl4Spec.NonDet.selectF _ >>= _) σ = _
  rw [nd_bind_one (show Fl4Spec.NonDet.selectF (σ := State Z) (f (archTcbContextGet x.tcbArch)) σ =
      ({(((), u), σ)}, False) by
    rw [hf]; simp only [Fl4Spec.NonDet.selectF]
    ext ⟨a', c⟩ <;> simp)]
  show ((pure _ : Fl4Spec.NonDet (State Z) Tcb) >>= _) σ = _
  rw [nd_pure_bind']
  exact (nd_bind_one (setObject_eq (o' := KernelObject.tcb { x with tcbArch := archTcbContextSet u x.tcbArch })
    hk rfl) _).trans rfl

theorem threadGet_eqAD {γ : Type} {σ : State Z} {t : ObjRef} {x : Tcb} (f : Tcb → γ)
    (hk : σ.kheap t = some (.tcb x)) : threadGet (Z := Z) f t σ = ({(f x, σ)}, False) := by
  unfold threadGet
  rw [nd_bind_singleA (getTcb_oneAD hk)]; rfl

theorem mapM_loadAD (sb : Word) : ∀ (xs : List Nat) (σ : State Z), (∀ x ∈ xs, (bufAddrA sb x).toNat % 8 = 0) →
    Fl4Spec.NonDet.mapM (loadWordOffs (Z := Z) sb) xs σ =
      ({(xs.map fun k => loadWordAtA σ.machineState.underlyingMemory (bufAddrA sb k), σ)}, False)
  | [], σ, _ => rfl
  | x :: xs, σ, h => by
    unfold Fl4Spec.NonDet.mapM
    rw [nd_bind_singleA' (loadWordOffs_eqAD σ sb x (h x (by simp))),
      nd_bind_singleA' (mapM_loadAD sb xs σ fun y hy => h y (by simp [hy]))]
    rfl

theorem getMrs_eqAD {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (sbo : Option ObjRef) (hal : ∀ sb, sbo = some sb → ∀ k, k < 128 → (bufAddrA sb k).toNat % 8 = 0)
    (mi : MessageInfo) :
    getMrs (Z := Z) t sbo mi σ =
      ({(specMrsA x.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory (unat mi.miLength), σ)},
        False) := by
  unfold getMrs
  rw [nd_bind_singleA (threadGet_eqAD _ hk), nd_pure_bindA]
  cases sbo with
  | none => dsimp only; rw [nd_pure_bindA]; rfl
  | some sb =>
    dsimp only
    rw [nd_bind_singleA (mapM_loadAD sb _ σ fun k hk' => hal sb rfl k (by
      simp [msg_registers, msgRegisters, Register.x2ToX5, msgMaxLength] at hk'; omega))]
    rfl

end Fl4ProofsA64.P3.Endp
end

end
