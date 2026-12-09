/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the SC-returning Reply witness, part 1: the worlds and `replyRemove`**. The
low caller `xwrs_d` (with the fault `f`, possibly none) is blocked on the Reply object `xwrs_r`, which heads the reply stack of
the context `xwrs_sc`; that context has no holder and one refill that is always ready and sufficient. The two worlds differ in
the hidden thread's priority. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfFinReplyX
import Fl4Proofs.P4.ConfWitSigX
import Fl4Proofs.P4.ConfWitEquivX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

def xwrs_d : ObjRef := 0xA90000#64
def xwrs_r : ObjRef := 0xA91000#64
def xwrs_sc : ObjRef := 0xA92000#64
def xwrs_tcb (f : Option Fault) : Tcb := { defaultTcb xwp_loD with tcbState := .blockedOnReply xwrs_r, tcbFault := f }
def xwrs_rep : Reply := { replyTcb := some xwrs_d, replySc := some xwrs_sc }
def xwrs_scv : SchedContext :=
  { defaultSchedContext with scReplies := [xwrs_r], scRefills := [{ rTime := 0, rAmount := BitVec.allOnes 64 }] }
def xwrs_extra (f : Option Fault) : List (ObjRef × KernelObject) :=
  [(xwrs_d, .tcb (xwrs_tcb f)), (xwrs_r, .reply xwrs_rep), (xwrs_sc, .schedContext xwrs_scv 0)]
def xwrs_S (f : Option Fault) (q : Priority) : State DetExt := xww_state (xww_objs q ++ xwrs_extra f)

theorem xwrs_loD : wAagSX.objAbs xwrs_d = ExL.lo := xwp_lo (by decide)
theorem xwrs_loR : wAagSX.objAbs xwrs_r = ExL.lo := xwp_lo (by decide)
theorem xwrs_loS : wAagSX.objAbs xwrs_sc = ExL.lo := xwp_lo (by decide)

theorem xwrs_ok (f : Option Fault) (q : Priority) {p : ObjRef} {ko : KernelObject} (h : (xwrs_S f q).kheap p = some ko) : xws_Ok p ko := by
  have m := xww_mem (show (xww_objs q ++ xwrs_extra f).lookup p = some ko from h)
  rcases List.mem_append.mp m with m | m
  · exact xws_cleanOk (xww_objsOk q _ m)
  rcases List.mem_cons.mp m with e | m
  · cases e
    refine xws_cleanOk ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp [xww_ObjL, xwrs_tcb, defaultTcb, tcbStToAuth, xwp_domLo, xwrs_loD, xwrs_loR]
  rcases List.mem_cons.mp m with e | m
  · cases e
    refine xws_cleanOk ⟨?_, trivial⟩
    simp [xww_ObjL, xwrs_rep, xwrs_loD, xwrs_loR]
  rcases List.mem_cons.mp m with e | m
  · cases e
    refine xws_cleanOk ⟨?_, trivial⟩
    simp [xww_ObjL, xwrs_scv, defaultSchedContext, xwrs_loR, xwrs_loS]
  exact nomatch m

theorem xwrs_pas (f : Option Fault) (q : Priority) : PasRefined wAagSX (xwrs_S f q) := xws_refined (fun _ _ h => xwrs_ok f q h) rfl rfl rfl

theorem xwrs_joint (f : Option Fault) : xwe_Joint (xwrs_S f 0) (xwrs_S f 1) :=
  xwe_joint (fun p hp => xwe_lookup 0 1 (xwrs_extra f) p hp) (xwrs_pas f 0) (xwrs_pas f 1) (fun e => by
    let g : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
    have ne : (0 : Priority) ≠ 1 := by decide
    exact ne (congrArg (fun s : State DetExt => g (s.kheap xwp_t2)) e))

theorem xwrs_kd (f : Option Fault) (q : Priority) : (xwrs_S f q).kheap xwrs_d = some (.tcb (xwrs_tcb f)) := rfl
theorem xwrs_kr (f : Option Fault) (q : Priority) : (xwrs_S f q).kheap xwrs_r = some (.reply xwrs_rep) := rfl
theorem xwrs_ks (f : Option Fault) (q : Priority) : (xwrs_S f q).kheap xwrs_sc = some (.schedContext xwrs_scv 0) := rfl
theorem xwrs_kp (f : Option Fault) (q : Priority) : (xwrs_S f q).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := rfl

theorem xwrs_withReply (f : Option Fault) (q : Priority) : scWithReply (Z := DetExt) xwrs_r (xwrs_S f q) = some xwrs_sc := by
  have honly : ∀ p y n, (xwrs_S f q).kheap p = some (.schedContext y n) → xwrs_r ∈ y.scReplies → p = xwrs_sc := by
    intro p y n hk hm
    have m := xww_mem (show (xww_objs q ++ xwrs_extra f).lookup p = some (.schedContext y n) from hk)
    simp only [xww_objs, xwrs_extra, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, reduceCtorEq, and_false, false_or, KernelObject.schedContext.injEq] at m
    rcases m with ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨e, -⟩
    · rw [e] at hm
      simp [xww_sc, defaultSchedContext] at hm
    · rw [e] at hm
      simp [xww_sc, defaultSchedContext] at hm
    · exact e
  have ne : scWithReply (Z := DetExt) xwrs_r (xwrs_S f q) ≠ none := by
    unfold scWithReply partialInv
    have u : ∃! p, decide (∃ y n, (xwrs_S f q).kheap p = some (.schedContext y n) ∧ xwrs_r ∈ y.scReplies) = true := by
      refine ⟨xwrs_sc, decide_eq_true ⟨_, _, xwrs_ks f q, List.mem_singleton_self _⟩, fun p h => ?_⟩
      obtain ⟨y, n, hk, hm⟩ := of_decide_eq_true h
      exact honly p y n hk hm
    rw [if_pos u]
    exact Option.some_ne_none _
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp ne
  obtain ⟨y, n, hk, hm⟩ := cx_scWithReply_mem hp
  rw [hp, honly p y n hk hm]

/-! ### The intermediate states of `replyRemove` -/

def xwrs_1 (f : Option Fault) (q : Priority) : State DetExt :=
  updK (updK (xwrs_S f q) xwrs_sc (.schedContext (scRepliesUpdate List.tail xwrs_scv) 0)) xwrs_r
    (.reply (replyScUpdate (fun _ => none) xwrs_rep))
def xwrs_2 (f : Option Fault) (q : Priority) : State DetExt :=
  updK (updK (xwrs_1 f q) xwrs_sc (.schedContext (scTcbUpdate (fun _ => some xwrs_d) (scRepliesUpdate List.tail xwrs_scv)) 0))
    xwrs_d (.tcb (tcbSchedContextUpdate (fun _ => some xwrs_sc) (xwrs_tcb f)))
def xwrs_3 (f : Option Fault) (q : Priority) : State DetExt :=
  xbl_blockStep (updK (xwrs_2 f q) xwrs_r (.reply { replyScUpdate (fun _ => none) xwrs_rep with replyTcb := none })) xwrs_d
    (tcbSchedContextUpdate (fun _ => some xwrs_sc) (xwrs_tcb f)) .inactive

def xwrs_x (f : Option Fault) : Tcb := { tcbSchedContextUpdate (fun _ => some xwrs_sc) (xwrs_tcb f) with tcbState := .inactive }

theorem xwrs_remove (f : Option Fault) (q : Priority) : replyRemove (Z := DetExt) xwrs_d xwrs_r (xwrs_S f q) = ({((), xwrs_3 f q)}, False) := by
  have dr : xwrs_d ≠ xwrs_r := by decide
  have ds : xwrs_d ≠ xwrs_sc := by decide
  have rs : xwrs_r ≠ xwrs_sc := by decide
  refine xsc_replyRemove_some (σ1 := xwrs_1 f q) (σ2 := xwrs_2 f q) (xwrs_withReply f q) (xwrs_ks f q) (xwrs_kr f q) rfl (xwrs_kd f q)
    (xsc_unlinkSc_nil (xwrs_ks f q) (xwrs_kr f q) rfl rfl rfl) ?_ ?_
  · unfold NonDet.when
    rw [if_pos ⟨rfl, rfl⟩]
    refine xsc_donate_none (x := scRepliesUpdate List.tail xwrs_scv) (n := 0) ?_ rfl ?_
    · unfold xwrs_1
      rw [updK_kheap, Function.update_of_ne rs.symm, updK_kheap, Function.update_self]
    · unfold xwrs_1
      rw [updK_kheap, Function.update_of_ne dr, updK_kheap, Function.update_of_ne ds]
      exact xwrs_kd f q
  · refine xsc_replyUnlinkTcb (y := replyScUpdate (fun _ => none) xwrs_rep) ?_ rfl ?_ (Or.inl rfl)
    · unfold xwrs_2 xwrs_1
      rw [updK_kheap, Function.update_of_ne dr.symm, updK_kheap, Function.update_of_ne rs, updK_kheap, Function.update_self]
    · unfold xwrs_2
      rw [updK_kheap, Function.update_self]

theorem xwrs_k3d (f : Option Fault) (q : Priority) : (xwrs_3 f q).kheap xwrs_d = some (.tcb (xwrs_x f)) := by
  unfold xwrs_3
  rw [xbl_blockStep_kheap, Function.update_self]
  rfl

theorem xwrs_k3 (f : Option Fault) (q : Priority) {p : ObjRef} (h1 : p ≠ xwrs_d) (h2 : p ≠ xwrs_r) (h3 : p ≠ xwrs_sc) :
    (xwrs_3 f q).kheap p = (xwrs_S f q).kheap p := by
  unfold xwrs_3 xwrs_2 xwrs_1
  rw [xbl_blockStep_kheap, Function.update_of_ne h1, updK_kheap, Function.update_of_ne h2, updK_kheap, Function.update_of_ne h1,
    updK_kheap, Function.update_of_ne h3, updK_kheap, Function.update_of_ne h2, updK_kheap, Function.update_of_ne h3]

theorem xwrs_k3s (f : Option Fault) (q : Priority) : (xwrs_3 f q).kheap xwrs_sc =
    some (.schedContext (scTcbUpdate (fun _ => some xwrs_d) (scRepliesUpdate List.tail xwrs_scv)) 0) := by
  have sd : xwrs_sc ≠ xwrs_d := by decide
  have sr : xwrs_sc ≠ xwrs_r := by decide
  unfold xwrs_3 xwrs_2
  rw [xbl_blockStep_kheap, Function.update_of_ne sd, updK_kheap, Function.update_of_ne sr, updK_kheap,
    Function.update_of_ne sd, updK_kheap, Function.update_self]

theorem xwrs_cur (f : Option Fault) (q : Priority) : (xwrs_3 f q).curThread = xwp_t1 ∧ (xwrs_3 f q).schedulerAction = .resumeCurThread ∧
    (xwrs_3 f q).releaseQueue = [] := by
  unfold xwrs_3 xbl_blockStep
  split_ifs with h
  · exact absurd h.1 (show xwrs_d ≠ xwp_t1 by decide)
  · exact ⟨rfl, rfl, rfl⟩

end

end Fl4Proofs.P4
