/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, the reply arm keeps the CDT, and `fastFinalise` keeps the CDT** (the A64
`ConfInvHC.fastFinalise_keepCdt`). `cancelIpc` and `replyRemove` with its stack unlink and donation. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfFinKeepX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

theorem xfk_setReply (f : (Option ObjRef → Option ObjRef) → Reply → Reply) (r : ObjRef) (v : Option ObjRef) :
    XfkC (setReplyObjRef f r v : SMonad DetExt Unit) := xfk_skRef _ _ _ _

theorem xfk_testResched (t : ObjRef) : XfkC (testReschedule t : SMonad DetExt Unit) := by
  unfold testReschedule
  exact XfkC.bind (XfkC.gets _) fun _ => XfkC.bind (XfkC.gets _) fun _ => XfkC.bind (XfkC.pure _) fun _ => XfkC.when xfk_resched

theorem xfk_donate (sc t : ObjRef) : XfkC (schedContextDonate sc t : SMonad DetExt Unit) := by
  unfold schedContextDonate getScObjRef
  refine XfkC.bind (XfkC.bind (xfk_getSc _) fun _ => XfkC.pure _) fun _ => XfkC.bind (XfkC.when ?_) fun _ =>
    XfkC.bind (xfk_updSc _ _) fun _ => xfk_threadSet _ _
  exact XfkC.bind (XfkC.assertOpt _) fun _ => XfkC.bind (xfk_queue _ _) fun _ => XfkC.bind (xfk_release _) fun _ =>
    XfkC.bind (xfk_threadSet _ _) fun _ => xfk_testResched _

/-- `xfk` with the calls of the reply side (the `do` blocks have join points, so the goals are split first). -/
macro "xfkR" : tactic => `(tactic| repeat' (first
  | exact XfkC.pure _ | exact XfkC.gets _ | exact XfkC.assert _ | exact xfk_getSc _ | exact xfk_getKo _ _
  | exact xfk_threadGet _ _ | exact xfk_updSc _ _ | exact xfk_setReply _ _ _ | exact xfk_donate _ _
  | exact xfk_unlinkTcb _ _ | refine XfkC.bind ?_ (fun _ => ?_) | refine XfkC.when ?_ | split))

theorem xfk_unlinkSc (sc r : ObjRef) : XfkC (replyUnlinkSc sc r : SMonad DetExt Unit) := by
  unfold replyUnlinkSc getReply NonDet.liftM
  dsimp only
  xfkR

theorem xfk_replyRemove (c r : ObjRef) : XfkC (replyRemove c r : SMonad DetExt Unit) := by
  unfold replyRemove getReply NonDet.liftM getTcbObjRef
  dsimp only
  repeat' (first | exact xfk_unlinkSc _ _ | xfkR)

theorem xfk_replyRemoveTcb (t r : ObjRef) : XfkC (replyRemoveTcb t r : SMonad DetExt Unit) := by
  unfold replyRemoveTcb getThreadState NonDet.liftM getReplyObjRef getSkObjRef
  dsimp only
  xfkR

theorem xfk_cancelIpc (t : ObjRef) : XfkC (cancelIpc t : SMonad DetExt Unit) := by
  unfold cancelIpc getThreadState
  refine XfkC.bind (xfk_threadGet _ _) fun st => XfkC.bind (xfk_threadSet _ _) fun _ => ?_
  have blocked : ∀ o, XfkC (blockedCancelIpc st t o : SMonad DetExt Unit) := fun o => by
    unfold blockedCancelIpc getBlockingObject
    refine XfkC.bind (XfkC.assertOpt _) fun _ => XfkC.bind (xfk_queueOps _ _).1 fun _ => ?_
    have jp : XfkC (setThreadState t .inactive : SMonad DetExt Unit) := xfk_sts _ _
    cases o with
    | none => exact jp
    | some r => exact XfkC.bind (xfk_unlinkTcb t r) fun _ => jp
  split
  · exact blocked _
  · exact blocked _
  · unfold cancelSignal
    exact XfkC.bind (xfk_queueOps _ _).2 fun _ => xfk_sts _ _
  · exact xfk_replyRemoveTcb _ _
  · exact XfkC.pure _

/-- **`fastFinalise` keeps the CDT**, for every cap and flag. -/
theorem fastFinalise_keepCdt (cap : Cap) (f : Bool) : XfkC (fastFinalise cap f : SMonad DetExt Unit) := by
  cases cap with
  | nullCap => exact XfkC.pure _
  | replyCap r _ =>
    refine XfkC.when ?_
    unfold getReplyTcb getReply NonDet.liftM getThreadState
    refine XfkC.bind (XfkC.bind (xfk_getKo _ _) fun _ => XfkC.pure _) fun o => ?_
    cases o with
    | none => exact XfkC.pure _
    | some p =>
      refine XfkC.bind (xfk_threadGet _ _) fun st => ?_
      split
      · exact xfk_replyRemove _ _
      · exact xfk_cancelIpc _
  | endpointCap r _ _ => exact XfkC.when (xfk_cancelAllIpc _)
  | notificationCap r _ _ =>
    exact XfkC.when (XfkC.bind (xfk_unbinds _).1 fun _ => XfkC.bind (xfk_unbinds _).2 fun _ => xfk_cancelAllSignals _)
  | _ => exact XfkC.fail

end

end Fl4Proofs.P4
