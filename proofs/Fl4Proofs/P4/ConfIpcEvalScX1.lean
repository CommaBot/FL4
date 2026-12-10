/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1b, I1b (part 1): closed forms of the reply / scheduling-context side** (l4v `IpcCancel_A`;
port of the A64 evaluation layer). One-run forms `op σ = ({((), step σ)}, False)` under the named preconditions, on `State DetExt`.
No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcBlockX1
import Fl4Proofs.P3.ScSpec

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z]

theorem xsc_assert {S : Type} {P : Prop} (h : P) (σ : S) : (NonDet.assert P : NonDet S Unit) σ = ({((), σ)}, False) := by
  unfold NonDet.assert
  ext x <;> simp [h]

theorem xsc_getScG {σ : State Z} {p : ObjRef} {x : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext x n)) :
    getSchedContext (Z := Z) p σ = ({(x, σ)}, False) := by
  unfold getSchedContext
  rw [nd_bind_one (getObject_eq hk)]; rfl

theorem xsc_getScObjRef {σ : State Z} {p : ObjRef} {x : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext x n))
    (f : SchedContext → Option ObjRef) : getScObjRef (Z := Z) f p σ = ({(f x, σ)}, False) := by
  unfold getScObjRef; rw [nd_bind_one (xsc_getScG hk)]; rfl

theorem xsc_updScG {σ : State Z} {p : ObjRef} {x : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext x n))
    (f : SchedContext → SchedContext) :
    updateSchedContext (Z := Z) p f σ = ({((), updK σ p (.schedContext (f x) n))}, False) := by
  unfold updateSchedContext
  rw [nd_bind_one (getObject_eq hk)]
  exact setObject_eq hk rfl

theorem xsc_getReplyObjRef {σ : State Z} {r : ObjRef} {y : Reply} (hk : σ.kheap r = some (.reply y))
    (f : Reply → Option ObjRef) : getReplyObjRef (Z := Z) f r σ = ({(f y, σ)}, False) := by
  unfold getReplyObjRef getSkObjRef
  rw [nd_bind_one (show getSimpleKo (Z := Z) KernelObject.reply r σ = ({(y, σ)}, False) from getReply_eq hk)]; rfl

theorem xsc_setReplyObjRef {σ : State Z} {r : ObjRef} {y : Reply} (hk : σ.kheap r = some (.reply y))
    (f : (Option ObjRef → Option ObjRef) → Reply → Reply) (new : Option ObjRef) :
    setReplyObjRef (Z := Z) f r new σ = ({((), updK σ r (.reply (f (fun _ => new) y)))}, False) := by
  show updateSkObjRef KernelObject.reply f r new σ = _
  unfold updateSkObjRef
  rw [nd_bind_one (show getSimpleKo (Z := Z) KernelObject.reply r σ = ({(y, σ)}, False) from getReply_eq hk)]
  exact setReply_eq _ hk

theorem xsc_replyUnlinkTcb {σ : State DetExt} {t r : ObjRef} {y : Reply} {x : Tcb} (hr : σ.kheap r = some (.reply y))
    (hy : y.replyTcb = some t) (hx : σ.kheap t = some (.tcb x))
    (hts : x.tcbState = .blockedOnReply r ∨ ∃ ep d, x.tcbState = .blockedOnReceive ep (some r) d) :
    replyUnlinkTcb (Z := DetExt) t r σ =
      ({((), xbl_blockStep (updK σ r (.reply { y with replyTcb := none })) t x .inactive)}, False) := by
  have tr : t ≠ r := fun c => by rw [c, hr] at hx; simp at hx
  unfold replyUnlinkTcb
  rw [nd_bind_one (getReply_eq hr), nd_bind_one (xsc_assert hy σ), nd_bind_one (getThreadState_eq hx),
    nd_bind_one (xsc_assert hts σ), nd_bind_one (xsc_setReplyObjRef hr _ _)]
  exact xbl_setThreadState_block_eq (by simp [Function.update_of_ne tr, hx]) rfl

/-- `rescheduleRequired` when no schedulable `switchThread` candidate is pending: only the action changes. -/
theorem xsc_resched {σ : State Z} (h : ∀ p, σ.schedulerAction = .switchThread p → ¬ schedulable p σ = true) :
    rescheduleRequired (Z := Z) σ = ({((), schedUpd σ .chooseNewThread)}, False) := by
  unfold rescheduleRequired
  rw [nd_gets_bind]
  cases hact : σ.schedulerAction with
  | resumeCurThread => rfl
  | chooseNewThread => rfl
  | switchThread p =>
    dsimp only
    rw [nd_gets_bind, nd_when_false_bind (h p hact)]
    rfl

theorem xsc_testReschedule_no {σ : State Z} {f : ObjRef} (hcur : f ≠ σ.curThread)
    (hsw : ∀ p, σ.schedulerAction = .switchThread p → f ≠ p) :
    testReschedule (Z := Z) f σ = ({((), σ)}, False) := by
  unfold testReschedule
  rw [nd_gets_bind, nd_gets_bind, nd_pure_bind']
  rw [nd_when_false ?_]
  · rfl
  · rintro (h | h)
    · exact hcur h
    · cases hact : σ.schedulerAction with
      | switchThread p => simp only [hact] at h; exact hsw p hact h
      | resumeCurThread => simp only [hact] at h
      | chooseNewThread => simp only [hact] at h

theorem xsc_testReschedule_yes {σ : State Z} {f : ObjRef}
    (hc : f = σ.curThread ∨ ∃ p, σ.schedulerAction = .switchThread p ∧ f = p)
    (h : ∀ p, σ.schedulerAction = .switchThread p → ¬ schedulable p σ = true) :
    testReschedule (Z := Z) f σ = ({((), schedUpd σ .chooseNewThread)}, False) := by
  unfold testReschedule
  rw [nd_gets_bind, nd_gets_bind, nd_pure_bind']
  unfold NonDet.when
  rw [if_pos ?_]
  · exact xsc_resched h
  · rcases hc with h1 | ⟨p, hp, h1⟩
    · exact Or.inl h1
    · right; simp only [hp]; exact h1

/-- The state after `tcbSchedAction tcbSchedDequeue f; tcbReleaseRemove f; setTcbObjRef tcbSchedContextUpdate f none`, `xf` the TCB of `f`. -/
def xsc_unbindFrom (σ : State Z) (f : ObjRef) (xf : Tcb) : State Z :=
  updK (relDeq (rqMap σ xf.tcbDomain xf.tcbPriority (tcbSchedDequeue f)) f
    (if (rqMap σ xf.tcbDomain xf.tcbPriority (tcbSchedDequeue f)).releaseQueue ≠ [] ∧
      the (rqMap σ xf.tcbDomain xf.tcbPriority (tcbSchedDequeue f)).releaseQueue.head? = f then true
     else (rqMap σ xf.tcbDomain xf.tcbPriority (tcbSchedDequeue f)).reprogramTimer))
    f (.tcb (tcbSchedContextUpdate (fun _ => none) xf))

theorem xsc_unbindFrom_kheap (σ : State Z) (f : ObjRef) (xf : Tcb) :
    (xsc_unbindFrom σ f xf).kheap = Function.update σ.kheap f (some (.tcb (tcbSchedContextUpdate (fun _ => none) xf))) := rfl

theorem xsc_donateTail {σ4 : State Z} {sc t : ObjRef} {x : SchedContext} {n : Nat} {xt : Tcb}
    (hs4 : σ4.kheap sc = some (.schedContext x n)) (hxt : σ4.kheap t = some (.tcb xt)) :
    (do setScObjRef scTcbUpdate sc (some t)
        setTcbObjRef tcbSchedContextUpdate t (some sc) : SMonad Z Unit) σ4 =
      ({((), updK (updK σ4 sc (.schedContext (scTcbUpdate (fun _ => some t) x) n)) t
        (.tcb (tcbSchedContextUpdate (fun _ => some sc) xt)))}, False) := by
  have ts : t ≠ sc := fun c => by rw [c, hs4] at hxt; simp at hxt
  rw [nd_bind_one (xsc_updScG hs4 _)]
  exact threadSet_eq _ (by rw [updK_kheap, Function.update_of_ne ts]; exact hxt)

/-- **`schedContextDonate` of an SC without a thread.** -/
theorem xsc_donate_none {σ : State Z} {sc t : ObjRef} {x : SchedContext} {n : Nat} {xt : Tcb}
    (hs : σ.kheap sc = some (.schedContext x n)) (hf : x.scTcb = none) (hxt : σ.kheap t = some (.tcb xt)) :
    schedContextDonate (Z := Z) sc t σ =
      ({((), updK (updK σ sc (.schedContext (scTcbUpdate (fun _ => some t) x) n)) t
        (.tcb (tcbSchedContextUpdate (fun _ => some sc) xt)))}, False) := by
  unfold schedContextDonate
  rw [nd_bind_one (xsc_getScObjRef hs _), nd_when_false_bind (by simp [hf])]
  exact xsc_donateTail hs hxt

/-- **`schedContextDonate` of an SC with a thread `f`**: `f` leaves the queues and loses the SC, `testReschedule f` runs, then the
SC and the receiver `t` are linked (`xt'` is `t`'s TCB after the unbinding). -/
theorem xsc_donate_some {σ σ4 : State Z} {sc t f : ObjRef} {x : SchedContext} {n : Nat} {xf xt' : Tcb}
    (hs : σ.kheap sc = some (.schedContext x n)) (hf : x.scTcb = some f) (hxf : σ.kheap f = some (.tcb xf))
    (hT : testReschedule (Z := Z) f (xsc_unbindFrom σ f xf) = ({((), σ4)}, False))
    (hk4 : σ4.kheap = (xsc_unbindFrom σ f xf).kheap) (hxt : (xsc_unbindFrom σ f xf).kheap t = some (.tcb xt')) :
    schedContextDonate (Z := Z) sc t σ =
      ({((), updK (updK σ4 sc (.schedContext (scTcbUpdate (fun _ => some t) x) n)) t
        (.tcb (tcbSchedContextUpdate (fun _ => some sc) xt')))}, False) := by
  have sf : sc ≠ f := fun c => by rw [c, hxf] at hs; simp at hs
  have hs4 : σ4.kheap sc = some (.schedContext x n) := by
    rw [hk4, xsc_unbindFrom_kheap, Function.update_of_ne sf]; exact hs
  have hxt4 : σ4.kheap t = some (.tcb xt') := by rw [hk4]; exact hxt
  unfold schedContextDonate
  rw [nd_bind_one (xsc_getScObjRef hs _)]
  unfold NonDet.when
  rw [if_pos (by simp [hf])]
  rw [nd_bind_one (a := ()) (s' := σ4) ?_]
  · exact xsc_donateTail hs4 hxt4
  · simp only [hf, NonDet.assertOpt]
    erw [nd_pure_bind']
    rw [nd_bind_one (tcbSchedAction_eqZ _ hxf), nd_bind_one (tcbReleaseRemove_eqZ _ _),
      nd_bind_one (threadSet_eq (x := xf) _ (by exact hxf))]
    exact hT

end

end Fl4Proofs.P4
