/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the SC-returning Reply witness, part 2: the tail**. For a final caller TCB
on the exit of `replyRemove`: every object is well labelled, `XrscTail` holds, and the tail runs and makes a switch to the
caller pending. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfReplyScX1
import Fl4Proofs.P4.ConfWitReplyScX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-- The state at the tail: the caller's final TCB `z` on top of `replyRemove`'s exit. -/
def xwrs_T (f : Option Fault) (q : Priority) (z : Tcb) : State DetExt := updK (xwrs_3 f q) xwrs_d (.tcb z)

/-- A final TCB of the caller: its context, low domain, runnable, no caps. -/
structure XwrsZ (z : Tcb) : Prop where
  sc : z.tcbSchedContext = some xwrs_sc
  dom : z.tcbDomain = xwp_loD
  run : runnable z.tcbState = true
  st : tcbStToAuth z.tcbState = ∅
  recv : ∀ ep r pl, z.tcbState ≠ .blockedOnReceive ep r pl
  ntfn : z.tcbBoundNotification = none
  clean : xww_Clean (.tcb z)

theorem xwrs_Tok (f : Option Fault) (q : Priority) {z : Tcb} (h : XwrsZ z) {p : ObjRef} {ko : KernelObject}
    (hk : (xwrs_T f q z).kheap p = some ko) : xws_Ok p ko := by
  unfold xwrs_T at hk
  rw [updK_kheap] at hk
  by_cases h1 : p = xwrs_d
  · rw [h1, Function.update_self] at hk
    rw [← Option.some.inj hk, h1]
    refine xws_cleanOk ⟨?_, h.clean⟩
    simp only [xww_ObjL]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h.dom, xwp_domLo, xwrs_loD]
      rfl
    · intro x hx
      rw [h.st] at hx
      exact absurd hx (Set.notMem_empty _)
    · intro n hn
      rw [h.ntfn] at hn
      cases hn
    · intro s hs
      rw [← Option.some.inj (h.sc.symm.trans hs), xwrs_loS, xwrs_loD]
    · intro ep r pl he
      exact absurd he (h.recv ep _ pl)
  rw [Function.update_of_ne h1] at hk
  by_cases h2 : p = xwrs_r
  · have e : (xwrs_3 f q).kheap xwrs_r = some (.reply { replyScUpdate (fun _ => none) xwrs_rep with replyTcb := none }) := by
      unfold xwrs_3
      rw [xbl_blockStep_kheap, Function.update_of_ne (show xwrs_r ≠ xwrs_d by decide), updK_kheap, Function.update_self]
    rw [h2, e] at hk
    rw [← Option.some.inj hk]
    exact xws_cleanOk ⟨fun t ht => (by cases ht), trivial⟩
  by_cases h3 : p = xwrs_sc
  · rw [h3, xwrs_k3s] at hk
    rw [← Option.some.inj hk, h3]
    refine xws_cleanOk ⟨?_, trivial⟩
    simp [xww_ObjL, scTcbUpdate, scRepliesUpdate, xwrs_scv, defaultSchedContext, xwrs_loD, xwrs_loS]
  rw [xwrs_k3 f q h1 h2 h3] at hk
  exact xwrs_ok f q hk

theorem xwrs_Tfacts (f : Option Fault) (q : Priority) (z : Tcb) : (xwrs_T f q z).kheap xwrs_d = some (.tcb z) ∧
    (xwrs_T f q z).schedulerAction = .resumeCurThread ∧ (xwrs_T f q z).releaseQueue = [] ∧
    (xwrs_T f q z).curDomain = xwp_loD := by
  refine ⟨by rw [xwrs_T, updK_kheap, Function.update_self], (xwrs_cur f q).2.1, (xwrs_cur f q).2.2, ?_⟩
  unfold xwrs_T xwrs_3 xbl_blockStep
  split_ifs <;> rfl

theorem xwrs_Tsc (f : Option Fault) (q : Priority) (z : Tcb) : (xwrs_T f q z).kheap xwrs_sc =
    some (.schedContext (scTcbUpdate (fun _ => some xwrs_d) (scRepliesUpdate List.tail xwrs_scv)) 0) := by
  rw [xwrs_T, updK_kheap, Function.update_of_ne (show xwrs_sc ≠ xwrs_d by decide), xwrs_k3s]

theorem xwrs_tail (f : Option Fault) (q : Priority) {z : Tcb} (h : XwrsZ z) (hh : z.tcbTimeoutHandler = .nullCap) :
    XrscTail wAagSX ExL.lo xwrs_d (xwrs_T f q z) := by
  have crd : wAagSX.canRead xwrs_d := xwp_read (by decide)
  obtain ⟨kd, act, rq, -⟩ := xwrs_Tfacts f q z
  have same : ∀ y v s, (xwrs_T f q z).kheap y = some (.tcb v) → v.tcbSchedContext = some s →
      wAagSX.objAbs s = wAagSX.objAbs y := fun y v s hk hs => by
    have this := (xwrs_Tok f q h hk).1
    simp only [xww_ObjL] at this
    exact this.2.2.2.1 s hs
  refine { scRead := fun x s hk hs => ?_, swok := fun p h' => (by rw [act] at h'; cases h'),
           swsc := fun p _ _ h' _ _ => (by rw [act] at h'; cases h'), bound := fun x s cv n hk hs hks => ?_,
           rel := ⟨?_, fun y s hy => ?_⟩ }
  · change SubjectReads wAagSX.policy wAagSX.subject (wAagSX.objAbs s)
    rw [same _ _ _ hk hs]
    exact crd
  · have ex : z = x := KernelObject.tcb.inj (Option.some.inj (kd.symm.trans hk))
    rw [← ex] at hs ⊢
    rw [← Option.some.inj (h.sc.symm.trans hs), xwrs_Tsc] at hks
    obtain ⟨ec, -⟩ := KernelObject.schedContext.inj (Option.some.inj hks)
    refine ⟨fun tp ht => ?_, fun _ => by rw [hh]; rfl⟩
    rw [← ec] at ht
    rw [← Option.some.inj ht]
    exact crd
  · unfold RelSorted
    rw [rq]
    exact List.Pairwise.nil
  · have ex : ∃ x, (xwrs_T f q z).kheap y = some (.tcb x) ∧ x.tcbSchedContext = some s := by
      have g : threadRead Tcb.tcbSchedContext y (xwrs_T f q z) = (getTcb y (xwrs_T f q z)).map Tcb.tcbSchedContext := by
        unfold threadRead Lookup.oliftM
        cases h' : getTcb y (xwrs_T f q z) <;> simp [Bind.bind, ReaderT.bind, Option.bind, h', Lookup.oreturn]
      rw [g] at hy
      unfold getTcb readObject at hy
      cases e : (xwrs_T f q z).kheap y with
      | none => simp [e] at hy
      | some o =>
        cases o <;> simp [e] at hy
        exact ⟨_, rfl, hy⟩
    obtain ⟨x, kx, hs⟩ := ex
    have e := same _ _ _ kx hs
    constructor <;> intro r
    · unfold PAS.canRead at r ⊢
      rw [e]
      exact r
    · unfold PAS.canAffect at r ⊢
      rw [e]
      exact r

/-- The tail run: the refill is ready and sufficient, so a switch to the caller becomes pending. -/
theorem xwrs_tailRun (f : Option Fault) (q : Priority) {z : Tcb} (h : XwrsZ z) (fault : Option Fault) :
    xrscTail xwrs_d fault (xwrs_T f q z) =
      ({((), { xwrs_T f q z with schedulerAction := .switchThread xwrs_d })}, False) := by
  obtain ⟨kd, act, rq, cd⟩ := xwrs_Tfacts f q z
  have ready : ∀ t : Time, refillReady t (refillHd (scTcbUpdate (fun _ => some xwrs_d) (scRepliesUpdate List.tail xwrs_scv))) = true ∧
      refillSufficient 0 (refillHd (scTcbUpdate (fun _ => some xwrs_d) (scRepliesUpdate List.tail xwrs_scv))) = true := fun t => by
    have e : refillHd (scTcbUpdate (fun _ => some xwrs_d) (scRepliesUpdate List.tail xwrs_scv)) =
        { rTime := 0, rAmount := BitVec.allOnes 64 } := rfl
    rw [e]
    constructor
    · refine decide_eq_true ?_
      show (0 : Time) + 0 ≤ t
      rw [BitVec.le_def]
      have z : ((0 : Time) + 0).toNat = 0 := by decide
      omega
    · refine decide_eq_true ?_
      have c : refillCapacity 0 { rTime := 0, rAmount := BitVec.allOnes 64 } = BitVec.allOnes 64 := by
        unfold refillCapacity
        simp
      rw [c]
      rw [BitVec.le_def]
      have a : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
      have b := MIN_BUDGET.isLt
      omega
  have psw : possibleSwitchTo (Z := DetExt) xwrs_d (xwrs_T f q z) =
      ({((), { xwrs_T f q z with schedulerAction := .switchThread xwrs_d })}, False) := by
    have ir : inReleaseQueue xwrs_d (xwrs_T f q z) = false := by simp [inReleaseQueue, rq]
    unfold possibleSwitchTo
    rw [nd_bind_one (xsc_getTcbObjRef kd _), h.sc, nd_gets_bind, ir]
    unfold NonDet.when
    rw [if_pos ⟨Option.some_ne_none _, Bool.false_ne_true⟩, nd_gets_bind, nd_bind_one (threadGet_eq _ kd), nd_gets_bind,
      if_neg (fun k => k (h.dom.trans cd.symm)), if_neg (fun k => k act)]
    simp [setSchedulerAction, NonDet.modify, NonDet.bind, NonDet.get, NonDet.put]
  unfold xrscTail
  rw [nd_bind_one (xsc_getTcbObjRef kd _), h.sc, nd_bind_one (getThreadState_eq kd)]
  unfold NonDet.when
  rw [if_pos ⟨Option.some_ne_none _, h.run⟩]
  rw [nd_bind_one (show NonDet.assertOpt (some xwrs_sc) (xwrs_T f q z) = ({(xwrs_sc, xwrs_T f q z)}, False) from rfl),
    nd_bind_one (xsc_getScG (xwrs_Tsc f q z)), nd_gets_bind, if_pos (ready _)]
  exact psw

end

end Fl4Proofs.P4
