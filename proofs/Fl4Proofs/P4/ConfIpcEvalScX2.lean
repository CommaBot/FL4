/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1b, I1b (part 2): reply stack unlinking and removal** (l4v `IpcCancel_A`):
one-run forms of `replyUnlinkSc` (three shapes), `replyRemoveTcb` and `replyRemove`. The scheduling-context donation inside
`replyRemove` enters as a premise on its outcome (`xsc_donate_none` / `xsc_donate_some`). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcEvalScX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z]

theorem xsc_liftM {S α β : Type} {m : NonDet S α} {s s' : S} {a : α} (h : m s = ({(a, s')}, False)) (f : α → β) :
    NonDet.liftM f m s = ({(f a, s')}, False) := by
  unfold NonDet.liftM; rw [nd_bind_one' h]; rfl

theorem xsc_getReplies {σ : State Z} {sc : ObjRef} {x : SchedContext} {n : Nat} (hs : σ.kheap sc = some (.schedContext x n)) :
    NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Z) sc) σ = ({(x.scReplies, σ)}, False) :=
  xsc_liftM (xsc_getScG hs) _

/-- `replyUnlinkSc` on the head reply, with nothing behind it. -/
theorem xsc_unlinkSc_nil {σ : State Z} {sc r : ObjRef} {x : SchedContext} {n : Nat} {y : Reply}
    (hs : σ.kheap sc = some (.schedContext x n)) (hy : σ.kheap r = some (.reply y))
    (hh : the x.scReplies.head? = r) (hsc : y.replySc = some sc) (ht : x.scReplies.tail = []) :
    replyUnlinkSc (Z := Z) sc r σ =
      ({((), updK (updK σ sc (.schedContext (scRepliesUpdate List.tail x) n)) r (.reply (replyScUpdate (fun _ => none) y)))}, False) := by
  have rs : r ≠ sc := fun c => by rw [c, hs] at hy; simp at hy
  unfold replyUnlinkSc
  rw [nd_bind_one (xsc_getReplies hs), nd_bind_one (getReply_eq hy), if_pos hh, nd_bind_one (xsc_assert hsc σ),
    nd_bind_one (xsc_updScG hs _), ht]
  exact xsc_setReplyObjRef (by rw [updK_kheap, Function.update_of_ne rs]; exact hy) _ _

/-- `replyUnlinkSc` on the head reply, with the next reply `r'` taking over the link to the SC. -/
theorem xsc_unlinkSc_cons {σ : State Z} {sc r r' : ObjRef} {rs : List ObjRef} {x : SchedContext} {n : Nat} {y y' : Reply}
    (hs : σ.kheap sc = some (.schedContext x n)) (hy : σ.kheap r = some (.reply y)) (hy' : σ.kheap r' = some (.reply y'))
    (hh : the x.scReplies.head? = r) (hsc : y.replySc = some sc) (ht : x.scReplies.tail = r' :: rs) (hne : r' ≠ r) :
    replyUnlinkSc (Z := Z) sc r σ =
      ({((), updK (updK (updK σ sc (.schedContext (scRepliesUpdate List.tail x) n)) r' (.reply (replyScUpdate (fun _ => some sc) y')))
        r (.reply (replyScUpdate (fun _ => none) y)))}, False) := by
  have s1 : r ≠ sc := fun c => by rw [c, hs] at hy; simp at hy
  have s2 : r' ≠ sc := fun c => by rw [c, hs] at hy'; simp at hy'
  unfold replyUnlinkSc
  rw [nd_bind_one (xsc_getReplies hs), nd_bind_one (getReply_eq hy), if_pos hh, nd_bind_one (xsc_assert hsc σ),
    nd_bind_one (xsc_updScG hs _), ht]
  show (setReplyObjRef replyScUpdate r' (some sc) >>= fun _ => _) _ = _
  rw [nd_bind_one (xsc_setReplyObjRef (by rw [updK_kheap, Function.update_of_ne s2]; exact hy') _ _)]
  exact xsc_setReplyObjRef (by rw [updK_kheap, Function.update_of_ne hne.symm, updK_kheap, Function.update_of_ne s1]; exact hy) _ _

/-- `replyUnlinkSc` on a reply that is not the head: the stack is cut before it. -/
theorem xsc_unlinkSc_inner {σ : State Z} {sc r : ObjRef} {x : SchedContext} {n : Nat} {y : Reply}
    (hs : σ.kheap sc = some (.schedContext x n)) (hy : σ.kheap r = some (.reply y))
    (hh : ¬ the x.scReplies.head? = r) (hsc : y.replySc = none) :
    replyUnlinkSc (Z := Z) sc r σ =
      ({((), updK σ sc (.schedContext (scRepliesUpdate (List.takeWhile fun r' => decide (r' ≠ r)) x) n))}, False) := by
  unfold replyUnlinkSc
  rw [nd_bind_one (xsc_getReplies hs), nd_bind_one (getReply_eq hy), if_neg hh, nd_bind_one (xsc_assert hsc σ)]
  exact xsc_updScG hs _

theorem xsc_getTcbObjRef {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (f : Tcb → Option ObjRef) :
    getTcbObjRef (Z := Z) f t σ = ({(f x, σ)}, False) := threadGet_eq _ hk

/-- `replyRemoveTcb` on a reply that no scheduling context holds. -/
theorem xsc_replyRemoveTcb_none {σ : State DetExt} {t r : ObjRef} {y : Reply} {x : Tcb} (hr : σ.kheap r = some (.reply y))
    (hy : y.replyTcb = some t) (hx : σ.kheap t = some (.tcb x)) (hts : x.tcbState = .blockedOnReply r)
    (hS : scWithReply r σ = none) :
    replyRemoveTcb (Z := DetExt) t r σ =
      ({((), xbl_blockStep (updK σ r (.reply { y with replyTcb := none })) t x .inactive)}, False) := by
  unfold replyRemoveTcb
  rw [nd_bind_one (getThreadState_eq hx), nd_bind_one (xsc_assert hts σ), nd_gets_bind, hS]
  exact xsc_replyUnlinkTcb hr hy hx (Or.inl hts)

/-- `replyRemoveTcb` on a reply held by the SC `sc`: the stack is cut at the reply, its link to `sc` dropped, then the caller unlinked. -/
theorem xsc_replyRemoveTcb_some {σ : State DetExt} {t r sc : ObjRef} {y : Reply} {x : Tcb} {sx : SchedContext} {n : Nat}
    (hS : scWithReply r σ = some sc) (hs : σ.kheap sc = some (.schedContext sx n)) (hr : σ.kheap r = some (.reply y))
    (hy : y.replyTcb = some t) (hx : σ.kheap t = some (.tcb x)) (hts : x.tcbState = .blockedOnReply r)
    (hass : (if the sx.scReplies.head? = r then y.replySc = some sc else y.replySc = none)) :
    replyRemoveTcb (Z := DetExt) t r σ =
      ({((), xbl_blockStep (updK (updK (updK σ sc (.schedContext (scRepliesUpdate (List.takeWhile fun r' => decide (r' ≠ r)) sx) n))
        r (.reply (replyScUpdate (fun _ => none) y))) r (.reply { replyScUpdate (fun _ => none) y with replyTcb := none })) t x .inactive)},
        False) := by
  have rs : r ≠ sc := fun c => by rw [c, hs] at hr; simp at hr
  have tr : t ≠ r := fun c => by rw [c, hr] at hx; simp at hx
  have ts : t ≠ sc := fun c => by rw [c, hs] at hx; simp at hx
  unfold replyRemoveTcb
  rw [nd_bind_one (getThreadState_eq hx), nd_bind_one (xsc_assert hts σ), nd_gets_bind, hS]
  dsimp only
  rw [nd_bind_one (xsc_getReplies hs), nd_bind_one (xsc_getReplyObjRef hr _), nd_bind_one (xsc_assert hass σ),
    nd_bind_one (xsc_updScG hs _), nd_bind_one (xsc_setReplyObjRef (by rw [updK_kheap, Function.update_of_ne rs]; exact hr) _ _)]
  exact xsc_replyUnlinkTcb (y := replyScUpdate (fun _ => none) y) (by simp) hy
    (by rw [updK_kheap, Function.update_of_ne tr, updK_kheap, Function.update_of_ne ts]; exact hx) (Or.inl hts)

/-- `replyRemove` on a reply that no scheduling context holds. -/
theorem xsc_replyRemove_none {σ : State DetExt} {c r : ObjRef} {y : Reply} {x : Tcb} (hr : σ.kheap r = some (.reply y))
    (hy : y.replyTcb = some c) (hx : σ.kheap c = some (.tcb x))
    (hts : x.tcbState = .blockedOnReply r ∨ ∃ ep d, x.tcbState = .blockedOnReceive ep (some r) d) (hS : scWithReply r σ = none) :
    replyRemove (Z := DetExt) c r σ =
      ({((), xbl_blockStep (updK σ r (.reply { y with replyTcb := none })) c x .inactive)}, False) := by
  unfold replyRemove
  rw [nd_bind_one (getReply_eq hr), nd_bind_one (xsc_assert hy σ), nd_gets_bind, hS]
  exact xsc_replyUnlinkTcb hr hy hx hts

/-- `replyRemove` on a reply held by `sc`: `replyUnlinkSc`, then the donation (premise `hMid` on the `when`), then `replyUnlinkTcb`. -/
theorem xsc_replyRemove_some {σ σ1 σ2 σ3 : State DetExt} {c r sc : ObjRef} {x : SchedContext} {n : Nat} {y : Reply} {xc : Tcb}
    (hS : scWithReply r σ = some sc) (hs : σ.kheap sc = some (.schedContext x n)) (hy : σ.kheap r = some (.reply y))
    (hyt : y.replyTcb = some c) (hcs : σ.kheap c = some (.tcb xc))
    (hU : replyUnlinkSc (Z := DetExt) sc r σ = ({((), σ1)}, False))
    (hMid : (NonDet.when (the x.scReplies.head? = r ∧ xc.tcbSchedContext = none) (schedContextDonate sc c) :
      SMonad DetExt Unit) σ1 = ({((), σ2)}, False))
    (hRU : replyUnlinkTcb (Z := DetExt) c r σ2 = ({((), σ3)}, False)) :
    replyRemove (Z := DetExt) c r σ = ({((), σ3)}, False) := by
  unfold replyRemove
  rw [nd_bind_one (getReply_eq hy), nd_bind_one (xsc_assert hyt σ), nd_gets_bind, hS]
  dsimp only
  rw [nd_bind_one (xsc_getReplies hs), nd_bind_one (xsc_getTcbObjRef hcs _), nd_bind_one hU, nd_bind_one hMid]
  exact hRU

end

end Fl4Proofs.P4
