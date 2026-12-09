/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, `fastFinalise` keeps the CDT** (the A64 `ConfInvHC.fastFinalise_keepCdt`), needed for
`CdtLab` after the final-cap arm of `capDeleteOne`.

`XfkC m`: no outcome of `m` changes the CDT. Closed under the monad operations used by the reply, endpoint and notification arms; the
refill check is taken from its one-run form (`xru_run`). No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfRefillUnblockX
import Fl4Proofs.P4.ConfSchedOpsX
import Fl4Proofs.P4.AcFinObj
import Fl4Spec.CSpace

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- No outcome of `m` changes the CDT. -/
def XfkC {α : Type} (m : SMonad DetExt α) : Prop := ∀ σ, ∀ y ∈ (m σ).1, y.2.cdt = σ.cdt

theorem XfkC.ro {α : Type} {m : SMonad DetExt α} (h : ∀ σ, ∀ y ∈ (m σ).1, y.2 = σ) : XfkC m :=
  fun σ y hy => by rw [h σ y hy]

theorem XfkC.bind {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : XfkC m) (hf : ∀ a, XfkC (f a)) :
    XfkC (m >>= f : SMonad DetExt β) := fun σ y hy => by
  obtain ⟨z, hz, hy'⟩ := bind_mem hy
  exact (hf z.1 z.2 y hy').trans (hm σ z hz)

theorem XfkC.pure {α : Type} (a : α) : XfkC (Pure.pure a : SMonad DetExt α) := XfkC.ro fun _ _ hy => by rw [pure_mem hy]

theorem XfkC.gets {α : Type} (f : State DetExt → α) : XfkC (NonDet.gets f : SMonad DetExt α) :=
  XfkC.ro fun _ _ hy => by rw [show _ = _ from hy]

theorem XfkC.modify (f : State DetExt → State DetExt) (h : ∀ s, (f s).cdt = s.cdt) :
    XfkC (NonDet.modify f : SMonad DetExt Unit) := fun σ y hy => by
  rw [show y = ((), f σ) from hy]; exact h σ

theorem XfkC.fail {α : Type} : XfkC (NonDet.fail : SMonad DetExt α) := fun _ y hy => absurd hy (Set.notMem_empty y)

theorem XfkC.assert (P : Prop) : XfkC (NonDet.assert P : SMonad DetExt Unit) := XfkC.ro fun _ _ hy => by rw [hy.2]

theorem XfkC.assertOpt {α : Type} (o : Option α) : XfkC (NonDet.assertOpt o : SMonad DetExt α) :=
  XfkC.ro fun _ _ hy => (assertOpt_memZ hy).2

theorem XfkC.getsThe {α : Type} (f : State DetExt → Option α) : XfkC (NonDet.getsThe f : SMonad DetExt α) :=
  XfkC.ro fun σ y hy => (assertOpt_memZ (show y ∈ ((NonDet.assertOpt (f σ) : SMonad DetExt α) σ).1 from hy)).2

theorem XfkC.getObject (p : ObjRef) : XfkC (getObject p : SMonad DetExt KernelObject) :=
  XfkC.ro fun _ _ hy => by
    obtain ⟨_, -, e⟩ := getObject_memC hy
    rw [e]

theorem XfkC.setObject (p : ObjRef) (o : KernelObject) : XfkC (setObject p o : SMonad DetExt Unit) := fun σ y hy => by
  obtain ⟨_, -, e⟩ := setObject_memC hy
  rw [e]

theorem XfkC.when {c : Prop} [Decidable c] {m : SMonad DetExt Unit} (h : XfkC m) : XfkC (NonDet.when c m) := by
  unfold NonDet.when; split
  · exact h
  · exact XfkC.pure _

theorem XfkC.mapMx {α β : Type} {f : α → SMonad DetExt β} (h : ∀ a, XfkC (f a)) : ∀ xs, XfkC (NonDet.mapMx f xs)
  | [] => XfkC.pure _
  | a :: rest => XfkC.bind (h a) fun _ => XfkC.mapMx h rest

/-- Apply the closure rules until only calls of named functions are left. -/
macro "xfk" : tactic => `(tactic| repeat' (first
  | exact XfkC.pure _ | exact XfkC.gets _ | exact XfkC.getsThe _ | exact XfkC.assert _ | exact XfkC.assertOpt _
  | exact XfkC.fail | exact XfkC.getObject _ | exact XfkC.setObject _ _ | exact XfkC.modify _ (fun _ => rfl)
  | refine XfkC.bind ?_ (fun _ => ?_) | refine XfkC.when ?_ | split))

theorem xfk_threadSet (f : Tcb → Tcb) (p : ObjRef) : XfkC (threadSet f p : SMonad DetExt Unit) := by
  unfold threadSet; xfk

theorem xfk_threadGet {α : Type} (f : Tcb → α) (p : ObjRef) : XfkC (threadGet f p : SMonad DetExt α) := by
  unfold threadGet; xfk

theorem xfk_getKo {α : Type} [Nonempty α] (f : α → KernelObject) (p : ObjRef) : XfkC (getSimpleKo f p : SMonad DetExt α) := by
  unfold getSimpleKo; xfk

theorem xfk_setKo {α : Type} [Nonempty α] (f : α → KernelObject) (p : ObjRef) (v : α) :
    XfkC (setSimpleKo f p v : SMonad DetExt Unit) := by
  unfold setSimpleKo; xfk

theorem xfk_skRef {α : Type} [Nonempty α] (C : α → KernelObject) (f : (Option ObjRef → Option ObjRef) → α → α) (p : ObjRef)
    (v : Option ObjRef) : XfkC (updateSkObjRef C f p v : SMonad DetExt Unit) := by
  unfold updateSkObjRef; exact XfkC.bind (xfk_getKo _ _) fun _ => xfk_setKo _ _ _

theorem xfk_updSc (p : ObjRef) (f : SchedContext → SchedContext) : XfkC (updateSchedContext p f : SMonad DetExt Unit) := by
  unfold updateSchedContext setSchedContext; xfk

theorem xfk_getSc (p : ObjRef) : XfkC (getSchedContext p : SMonad DetExt SchedContext) := by
  unfold getSchedContext; xfk

theorem xfk_schedAct (a : SchedulerAction) : XfkC (setSchedulerAction a : SMonad DetExt Unit) :=
  XfkC.modify _ fun _ => rfl

theorem xfk_sts (p : ObjRef) (ts : ThreadState) : XfkC (setThreadState p ts : SMonad DetExt Unit) := by
  unfold setThreadState setThreadStateAct
  refine XfkC.bind (xfk_threadSet _ _) fun _ => ?_
  xfk

theorem xfk_queue (act : ObjRef → List ObjRef → List ObjRef) (p : ObjRef) : XfkC (tcbSchedAction act p : SMonad DetExt Unit) := by
  unfold tcbSchedAction getTcbQueue setTcbQueue
  refine XfkC.bind (xfk_threadGet _ _) fun _ => XfkC.bind (xfk_threadGet _ _) fun _ => ?_
  xfk

theorem xfk_release (p : ObjRef) : XfkC (tcbReleaseRemove p : SMonad DetExt Unit) := fun σ y hy => by
  rw [tcbReleaseRemove_eqZ] at hy
  rw [Set.mem_singleton_iff.mp hy]; rfl

theorem xfk_resched : XfkC (rescheduleRequired : SMonad DetExt Unit) := fun σ y hy => by
  rcases resched_out hy with e | ⟨p, z, -, -, -, e⟩ <;> rw [e] <;> rfl

theorem xfk_psw (p : ObjRef) : XfkC (possibleSwitchTo p : SMonad DetExt Unit) := by
  unfold possibleSwitchTo getTcbObjRef
  refine XfkC.bind (xfk_threadGet _ _) fun _ => XfkC.bind (XfkC.gets _) fun _ => XfkC.when ?_
  refine XfkC.bind (XfkC.gets _) fun _ => XfkC.bind (xfk_threadGet _ _) fun _ => XfkC.bind (XfkC.gets _) fun _ => ?_
  split
  · exact xfk_queue _ _
  split
  · exact XfkC.bind xfk_resched fun _ => xfk_queue _ _
  · exact xfk_schedAct _

theorem xfk_refill (o : Option ObjRef) (a b : Option Bool) :
    XfkC (ifCondRefillUnblockCheck o a b : SMonad DetExt Unit) := by
  unfold ifCondRefillUnblockCheck
  cases o with
  | none => exact XfkC.pure _
  | some q =>
    refine XfkC.bind (xfk_getSc _) fun _ => XfkC.bind (XfkC.gets _) fun _ => XfkC.bind (XfkC.pure _) fun _ =>
      XfkC.when (XfkC.when fun σ y hy => ?_)
    obtain ⟨sc, n, hk⟩ := xru_sc_of_mem hy
    obtain ⟨R, -, run⟩ := xru_run q σ.curTime
    obtain ⟨sc', f, -, e⟩ := run σ sc n hk rfl y hy
    rw [e]; rfl

theorem xfk_queueOps (p q : ObjRef) : XfkC (tcbEpDequeue p q : SMonad DetExt Unit) ∧
    XfkC (tcbNtfnDequeue p q : SMonad DetExt Unit) := by
  constructor
  · unfold tcbEpDequeue getEndpoint setEndpoint
    refine XfkC.bind (xfk_getKo _ _) fun _ => ?_
    xfk
    all_goals exact xfk_setKo _ _ _
  · unfold tcbNtfnDequeue getNotification setNotification
    refine XfkC.bind (xfk_getKo _ _) fun _ => ?_
    xfk
    all_goals exact xfk_setKo _ _ _

theorem xfk_unlinkTcb (t r : ObjRef) : XfkC (replyUnlinkTcb t r : SMonad DetExt Unit) := by
  unfold replyUnlinkTcb getReply setReplyObjRef getThreadState
  exact XfkC.bind (xfk_getKo _ _) fun _ => XfkC.bind (XfkC.assert _) fun _ => XfkC.bind (xfk_threadGet _ _) fun _ =>
    XfkC.bind (XfkC.assert _) fun _ => XfkC.bind (xfk_skRef _ _ _ _) fun _ => xfk_sts _ _

theorem xfk_restart (t : ObjRef) : XfkC (restartThreadIfNoFault t : SMonad DetExt Unit) := by
  unfold restartThreadIfNoFault getTcbObjRef
  refine XfkC.bind (xfk_threadGet _ _) fun _ => ?_
  split
  · exact XfkC.bind (xfk_sts _ _) fun _ => XfkC.bind (xfk_threadGet _ _) fun _ => XfkC.bind (xfk_refill _ _ _) fun _ => xfk_psw _
  · exact xfk_sts _ _

theorem xfk_cancelAllIpc (e : ObjRef) : XfkC (cancelAllIpc e : SMonad DetExt Unit) := by
  unfold cancelAllIpc getEndpoint
  refine XfkC.bind (xfk_getKo _ _) fun _ => ?_
  split
  · exact XfkC.pure _
  refine XfkC.bind (XfkC.pure _) fun _ => XfkC.bind (XfkC.mapMx (fun t => ?_) _) fun _ => xfk_resched
  unfold removeAndRestartEpQueuedThread getThreadState
  refine XfkC.bind (xfk_queueOps _ _).1 fun _ => XfkC.bind (xfk_threadGet _ _) fun _ => XfkC.bind (XfkC.pure _) fun o => ?_
  refine XfkC.bind ?_ fun _ => xfk_restart _
  cases o
  · exact XfkC.pure _
  · exact xfk_unlinkTcb _ _

theorem xfk_cancelAllSignals (n : ObjRef) : XfkC (cancelAllSignals n : SMonad DetExt Unit) := by
  unfold cancelAllSignals getNotification
  refine XfkC.bind (xfk_getKo _ _) fun _ => ?_
  split
  · refine XfkC.bind (XfkC.mapMx (fun t => ?_) _) fun _ => xfk_resched
    unfold removeAndRestartNtfnQueuedThread getTcbObjRef
    exact XfkC.bind (xfk_queueOps _ _).2 fun _ => XfkC.bind (xfk_sts _ _) fun _ => XfkC.bind (xfk_threadGet _ _) fun _ =>
      XfkC.bind (xfk_refill _ _ _) fun _ => xfk_psw _
  · exact XfkC.pure _

theorem xfk_unbinds (n : ObjRef) : XfkC (schedContextMaybeUnbindNtfn n : SMonad DetExt Unit) ∧
    XfkC (unbindMaybeNotification n : SMonad DetExt Unit) := by
  constructor
  · unfold schedContextMaybeUnbindNtfn getNtfnObjRef getSkObjRef
    refine XfkC.bind (XfkC.bind (xfk_getKo _ _) fun _ => XfkC.pure _) fun o => ?_
    cases o
    · exact XfkC.pure _
    · exact XfkC.bind (xfk_skRef _ _ _ _) fun _ => xfk_updSc _ _
  · unfold unbindMaybeNotification getNtfnObjRef getSkObjRef
    refine XfkC.bind (XfkC.bind (xfk_getKo _ _) fun _ => XfkC.pure _) fun o => ?_
    cases o
    · exact XfkC.pure _
    · exact XfkC.bind (xfk_skRef _ _ _ _) fun _ => xfk_threadSet _ _

end

end Fl4Proofs.P4
