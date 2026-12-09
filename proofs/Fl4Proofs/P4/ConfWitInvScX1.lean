/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: witnesses of the `invokeSchedContext` slices** (`ConfInvScX1`, `UnbindX`, `BindX1/2`):
`consumed`, notification bind and unbind, `schedContextUnbindTcb`, the `unbind` arm (bound current thread, notification and reply) and
`schedContextBindTcb`. Premises met, both runs have a result, the results are `PasRefined`, related and different. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfInvScUnbindX
import Fl4Proofs.P4.ConfInvScBindX2
import Fl4Proofs.P4.ConfWitInvScWorldX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-- **`consumed`.** -/
theorem xwi_consumed : XwiOut (invokeSchedContext (.invokeSchedContextConsumed xwp_s1))
    (xwi_st xwi_bound false) (xwi_st xwi_bound true) := by
  have J := xwisc_joint xwi_boundLow
  have L : XwiLow ((xwp_s1, .schedContext (scConsumedUpdate (fun _ => (consVX xwi_sc).2) xwi_sc) 0) :: xwi_bound) :=
    xwi_low_cons xwi_boundLow (xwi_okSc (fun t h => (Option.some.inj h).symm) (fun r h => by simpa [scConsumedUpdate, xwi_sc] using h) rfl)
      (by decide)
  have P : ∀ b, ScNtfnPreX wAagSX (.invokeSchedContextConsumed xwp_s1) (xwi_st xwi_bound b) := fun b =>
    ⟨xwi_cr.2.1, _, _, xwisc_bs b⟩
  exact xwi_fin L (returnConsumed_eqX (xwisc_bs false)) (returnConsumed_eqX (xwisc_bs true))
    (fun x hx y hy => (invokeSchedContext_ntfn_rrX wAagSX ExL.lo J.1 J.2 _ (P false) (P true) hx hy).2)
    (xwi_cons _ _ _ _) (xwi_cons _ _ _ _) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

/-- **Notification bind.** -/
theorem xwi_bindN : XwiOut (invokeSchedContext (.invokeSchedContextBind xwp_s1 (.notificationCap xwp_n1 0 ∅)))
    (xwi_st xwi_free false) (xwi_st xwi_free true) := by
  have J := xwisc_joint xwi_freeLow
  obtain ⟨a, b, c, -⟩ := xwi_labels
  have on : xww_ObjL wAagSX xwp_n1 (.notification (ntfnScUpdate (fun _ => some xwp_s1) (xww_ntfn xwp_t1))) ∧
      xww_Clean (.notification (ntfnScUpdate (fun _ => some xwp_s1) (xww_ntfn xwp_t1))) :=
    ⟨fun s h => by rw [show s = xwp_s1 from (Option.some.inj h).symm, b, c], trivial⟩
  have L : XwiLow ((xwp_s1, .schedContext (scNtfnUpdate (fun _ => some xwp_n1) xwi_sc0) 0) ::
      (xwp_n1, .notification (ntfnScUpdate (fun _ => some xwp_s1) (xww_ntfn xwp_t1))) :: xwi_free) :=
    xwi_low_cons (xwi_low_cons xwi_freeLow on (by decide))
      (xwi_okSc (fun t h => (by cases h)) (fun r h => (by cases h)) rfl) (by decide)
  have run : ∀ q, (invokeSchedContext (.invokeSchedContextBind xwp_s1 (.notificationCap xwp_n1 0 ∅)) : SMonad DetExt (List Data))
      (xwi_st xwi_free q) = ({([], nbStepX (xwi_st xwi_free q) xwp_s1 xwp_n1 xwi_sc0 0 (xww_ntfn xwp_t1) (some xwp_s1) (some xwp_n1))}, False) :=
    fun q => by
      show (schedContextBindNtfn xwp_s1 xwp_n1 >>= fun _ => (pure [] : SMonad DetExt (List Data))) _ = _
      rw [nd_bind_one (show (schedContextBindNtfn xwp_s1 xwp_n1 : SMonad DetExt Unit) _ = _ from
        nbWrites_eqX (xwi_fn q) (xwi_fs q) (some xwp_s1) (some xwp_n1))]
      rfl
  have P : ∀ q, ScNtfnPreX wAagSX (.invokeSchedContextBind xwp_s1 (.notificationCap xwp_n1 0 ∅)) (xwi_st xwi_free q) := fun q =>
    ⟨xwi_cr.2.2.1, xwi_cr.2.1, ⟨_, _, xwi_fs q⟩, _, xwi_fn q⟩
  have k : ∀ q, (nbStepX (xwi_st xwi_free q) xwp_s1 xwp_n1 xwi_sc0 0 (xww_ntfn xwp_t1) (some xwp_s1) (some xwp_n1)).kheap =
      fun p => (((xwp_s1, .schedContext (scNtfnUpdate (fun _ => some xwp_n1) xwi_sc0) 0) ::
        (xwp_n1, .notification (ntfnScUpdate (fun _ => some xwp_s1) (xww_ntfn xwp_t1))) :: xwi_free) ++ xaw_objs 0 q).lookup p :=
    fun q => by
      show Function.update (Function.update (xwi_st xwi_free q).kheap _ _) _ _ = _
      rw [xwi_cons]; exact xwi_upd _ _ _
  exact xwi_fin L (run false) (run true) (fun x hx y hy => (invokeSchedContext_ntfn_rrX wAagSX ExL.lo J.1 J.2 _ (P false) (P true) hx hy).2)
    (k false) (k true) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

theorem xwi_unbPre (b : Bool) : UnbNtfnPreX wAagSX xwp_s1 (xwi_st xwi_bound b) :=
  ⟨_, _, xwisc_bs b, fun n h => by
    rw [show n = xwp_n1 from (Option.some.inj h).symm]; exact ⟨xwi_cr.2.2.1, _, xwi_bn b⟩⟩

/-- **Notification unbind.** -/
theorem xwi_unbindN : XwiOut (invokeSchedContext (.invokeSchedContextUnbindObject xwp_s1 (.notificationCap xwp_n1 0 ∅)))
    (xwi_st xwi_bound false) (xwi_st xwi_bound true) := by
  have J := xwisc_joint xwi_boundLow
  have L : XwiLow ((xwp_s1, .schedContext (scNtfnUpdate (fun _ => none) xwi_sc) 0) ::
      (xwp_n1, .notification (ntfnScUpdate (fun _ => none) xwi_nt)) :: xwi_bound) :=
    xwi_low_cons (xwi_low_cons xwi_boundLow (o := .notification (ntfnScUpdate (fun _ => none) xwi_nt))
      ⟨fun s h => (by cases h), trivial⟩ (by decide))
      (xwi_okSc (fun t h => (Option.some.inj h).symm) (fun r h => by simpa [scNtfnUpdate, xwi_sc] using h) rfl) (by decide)
  have run : ∀ q, (invokeSchedContext (.invokeSchedContextUnbindObject xwp_s1 (.notificationCap xwp_n1 0 ∅)) : SMonad DetExt (List Data))
      (xwi_st xwi_bound q) = ({([], nbStepX (xwi_st xwi_bound q) xwp_s1 xwp_n1 xwi_sc 0 xwi_nt none none)}, False) := fun q => by
    show (schedContextUnbindNtfn xwp_s1 >>= fun _ => (pure [] : SMonad DetExt (List Data))) _ = _
    rw [nd_bind_one (unbindNtfn_someX (xwisc_bs q) (xwi_bn q) rfl)]
    rfl
  have P : ∀ q, ScNtfnPreX wAagSX (.invokeSchedContextUnbindObject xwp_s1 (.notificationCap xwp_n1 0 ∅)) (xwi_st xwi_bound q) :=
    fun q => ⟨xwi_cr.2.1, xwi_unbPre q⟩
  have k : ∀ q, (nbStepX (xwi_st xwi_bound q) xwp_s1 xwp_n1 xwi_sc 0 xwi_nt none none).kheap =
      fun p => (((xwp_s1, .schedContext (scNtfnUpdate (fun _ => none) xwi_sc) 0) ::
        (xwp_n1, .notification (ntfnScUpdate (fun _ => none) xwi_nt)) :: xwi_bound) ++ xaw_objs 0 q).lookup p := fun q => by
    show Function.update (Function.update (xwi_st xwi_bound q).kheap _ _) _ _ = _
    rw [xwi_cons]; exact xwi_upd _ _ _
  exact xwi_fin L (run false) (run true) (fun x hx y hy => (invokeSchedContext_ntfn_rrX wAagSX ExL.lo J.1 J.2 _ (P false) (P true) hx hy).2)
    (k false) (k true) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

/-! ### Thread unbind and the `unbind` arm -/

theorem xwi_scu (b : Bool) : ScuPreX wAagSX xwp_s1 (xwi_st xwi_bound b) := by
  have n : ∀ p, (xwi_st xwi_bound b).schedulerAction ≠ .switchThread p := fun p h => by
    cases (show SchedulerAction.resumeCurThread = .switchThread p from h)
  exact ⟨⟨_, _, xwp_t1, _, xwisc_bs b, rfl, xwi_bt b, xwi_cr.1⟩, fun p h => absurd h (n p), fun p _ _ h _ _ => absurd h (n p)⟩

/-- The state after the thread unbind. -/
def xwi_u (b : Bool) : State DetExt :=
  scuStepX (schedUpd (xwi_st xwi_bound b) .chooseNewThread) xwp_s1 xwp_t1 xwi_sc 0 (xww_tcb xwp_loD xwp_n1 xwp_s1 0)

theorem xwi_unbRun (b : Bool) : (schedContextUnbindTcb xwp_s1 : SMonad DetExt Unit) (xwi_st xwi_bound b) = ({((), xwi_u b)}, False) := by
  have rr : (rescheduleRequired : SMonad DetExt Unit) (xwi_st xwi_bound b) =
      ({((), schedUpd (xwi_st xwi_bound b) .chooseNewThread)}, False) := by
    unfold rescheduleRequired
    rw [nd_gets_bind]
    rfl
  unfold schedContextUnbindTcb
  rw [nd_bind_one (xsc_getSc (xwisc_bs b)),
    nd_bind_one (show (NonDet.assertOpt xwi_sc.scTcb : SMonad DetExt ObjRef) (xwi_st xwi_bound b) = ({(xwp_t1, xwi_st xwi_bound b)}, False) from rfl),
    nd_gets_bind]
  have w : (NonDet.when (xwp_t1 = (xwi_st xwi_bound b).curThread) rescheduleRequired : SMonad DetExt Unit) (xwi_st xwi_bound b) =
      ({((), schedUpd (xwi_st xwi_bound b) .chooseNewThread)}, False) := by
    unfold NonDet.when
    rw [if_pos (show xwp_t1 = (xwi_st xwi_bound b).curThread from rfl)]
    exact rr
  rw [nd_bind_one w]
  exact scuTail_eqX (by decide) (xwisc_bs b) (xwi_bt b)

def xwi_uObjs : List (ObjRef × KernelObject) :=
  (xwp_s1, .schedContext (scTcbUpdate (fun _ => none) xwi_sc) 0) ::
    (xwp_t1, .tcb (tcbSchedContextUpdate (fun _ => none) (xww_tcb xwp_loD xwp_n1 xwp_s1 0))) :: xwi_bound

theorem xwi_uLow : XwiLow xwi_uObjs :=
  xwi_low_cons (xwi_low_cons xwi_boundLow (xwi_okT none (fun _ h => by cases h)) (by decide))
    (xwi_okSc (fun t h => (by cases h)) (fun r h => by simpa [scTcbUpdate, xwi_sc] using h) rfl) (by decide)

theorem xwi_uk (b : Bool) : (xwi_u b).kheap = fun p => (xwi_uObjs ++ xaw_objs 0 b).lookup p := by
  show Function.update (Function.update (xwi_st xwi_bound b).kheap _ _) _ _ = _
  rw [xwi_cons]; exact xwi_upd _ _ _

/-- **`schedContextUnbindTcb`** of the current thread. -/
theorem xwi_unbindT : XwiOut (schedContextUnbindTcb xwp_s1 : SMonad DetExt Unit) (xwi_st xwi_bound false) (xwi_st xwi_bound true) := by
  have J := xwisc_joint xwi_boundLow
  exact xwi_fin xwi_uLow (xwi_unbRun false) (xwi_unbRun true)
    (fun x hx y hy => schedContextUnbindTcb_rrX wAagSX ExL.lo J.1 J.2 xwi_cr.2.1 (xwi_scu false) (xwi_scu true) hx hy)
    (xwi_uk false) (xwi_uk true) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

/-- **The `unbind` arm.** -/
theorem xwi_unbindAll : XwiOut (invokeSchedContext (.invokeSchedContextUnbind xwp_s1))
    (xwi_st xwi_bound false) (xwi_st xwi_bound true) := by
  have J := xwisc_joint xwi_boundLow
  have P : ∀ b, UnbPreX wAagSX xwp_s1 (xwi_st xwi_bound b) := fun b => by
    refine ⟨⟨_, _, xwisc_bs b, fun n h => ?_, fun r h => ?_⟩, fun _ _ _ _ _ => xwi_scu b⟩
    · rw [show n = xwp_n1 from (Option.some.inj h).symm]; exact ⟨xwi_cr.2.2.1, _, xwi_bn b⟩
    · rw [show r = xwi_r1 from (Option.some.inj h).symm]; exact ⟨xwi_cr.2.2.2, _, xwi_br b⟩
  let c1 := scTcbUpdate (fun _ => none) xwi_sc
  let c2 := scNtfnUpdate (fun _ => none) c1
  let u2 : Bool → State DetExt := fun b => nbStepX (xwi_u b) xwp_s1 xwp_n1 c1 0 xwi_nt none none
  let u3 : Bool → State DetExt := fun b => urStepX (u2 b) xwp_s1 xwi_r1 c2 0 xwi_rp
  have run : ∀ b, (invokeSchedContext (.invokeSchedContextUnbind xwp_s1) : SMonad DetExt (List Data)) (xwi_st xwi_bound b)
      = ({([], u3 b)}, False) := fun b => by
    have all : (schedContextUnbindAllTcbs xwp_s1 : SMonad DetExt Unit) (xwi_st xwi_bound b) = ({((), xwi_u b)}, False) := by
      unfold schedContextUnbindAllTcbs
      rw [nd_bind_one (xsc_getSc (xwisc_bs b)), nd_gets_bind]
      unfold NonDet.when
      rw [if_pos (show xwi_sc.scTcb ≠ none ∧ xwp_s1 ≠ (xwi_st xwi_bound b).idleSc from
        ⟨(by intro h; cases h), (by show xwp_s1 ≠ idleScPtr; decide)⟩)]
      exact xwi_unbRun b
    have s1 : (xwi_u b).kheap xwp_s1 = some (.schedContext c1 0) := by rw [xwi_uk]; rfl
    have n1 : (xwi_u b).kheap xwp_n1 = some (.notification xwi_nt) := by rw [xwi_uk]; rfl
    have s2 : (u2 b).kheap xwp_s1 = some (.schedContext c2 0) := by simp [u2, nbStepX, c2]
    have r2 : (u2 b).kheap xwi_r1 = some (.reply xwi_rp) := by
      show (nbStepX (xwi_u b) xwp_s1 xwp_n1 c1 0 xwi_nt none none).kheap xwi_r1 = _
      unfold nbStepX
      rw [updK_kheap, Function.update_of_ne (show xwi_r1 ≠ xwp_s1 by decide), updK_kheap,
        Function.update_of_ne (show xwi_r1 ≠ xwp_n1 by decide), xwi_uk]
      rfl
    show (schedContextUnbindAllTcbs xwp_s1 >>= fun _ => schedContextUnbindNtfn xwp_s1 >>= fun _ =>
      schedContextUnbindReply xwp_s1 >>= fun _ => (pure [] : SMonad DetExt (List Data))) _ = _
    rw [nd_bind_one all, nd_bind_one (unbindNtfn_someX s1 n1 rfl),
      nd_bind_one (unbindReply_eqX (rs := []) s2 r2 rfl)]
    rfl
  have L : XwiLow ((xwp_s1, .schedContext (scRepliesUpdate (fun _ => []) c2) 0) :: (xwi_r1, .reply { xwi_rp with replySc := none }) ::
      (xwp_s1, .schedContext c2 0) :: (xwp_n1, .notification (ntfnScUpdate (fun _ => none) xwi_nt)) :: xwi_uObjs) := by
    have o2 : xww_ObjL wAagSX xwp_s1 (.schedContext c2 0) ∧ xww_Clean (.schedContext c2 0) :=
      xwi_okSc (fun t h => (by cases h)) (fun r h => by simpa [c2, c1, scNtfnUpdate, scTcbUpdate, xwi_sc] using h) rfl
    exact xwi_low_cons (xwi_low_cons (xwi_low_cons (xwi_low_cons xwi_uLow (o := .notification (ntfnScUpdate (fun _ => none) xwi_nt))
        ⟨fun s h => (by cases h), trivial⟩ (by decide)) o2 (by decide))
        (o := .reply { xwi_rp with replySc := none }) ⟨fun t h => (by cases h), trivial⟩ (by decide))
      (xwi_okSc (fun t h => (by cases h)) (fun r h => (by cases h)) rfl) (by decide)
  have k : ∀ b, (u3 b).kheap = fun p => (((xwp_s1, .schedContext (scRepliesUpdate (fun _ => []) c2) 0) ::
      (xwi_r1, .reply { xwi_rp with replySc := none }) :: (xwp_s1, .schedContext c2 0) ::
      (xwp_n1, .notification (ntfnScUpdate (fun _ => none) xwi_nt)) :: xwi_uObjs) ++ xaw_objs 0 b).lookup p := fun b => by
    show Function.update (Function.update (Function.update (Function.update (xwi_u b).kheap _ _) _ _) _ _) _ _ = _
    rw [xwi_uk]
    rw [xwi_upd, xwi_upd, xwi_upd, xwi_upd]
    rfl
  exact xwi_fin L (run false) (run true)
    (fun x hx y hy => (invokeSchedContextUnbind_rrX wAagSX ExL.lo J.1 J.2 xwi_cr.2.1 (P false) (P true) hx hy).2)
    (k false) (k true) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

/-- **`schedContextBindTcb`.** -/
theorem xwi_bindT : XwiOut (schedContextBindTcb xwp_s1 xwp_t1 : SMonad DetExt Unit)
    (xwi_st xwi_free false) (xwi_st xwi_free true) := by
  have J := xwisc_joint xwi_freeLow
  have suff : refillSufficient 0 (refillHd xwi_sc0) = true := by
    refine decide_eq_true ?_
    have h : ∀ k : BitVec 64, k ≤ (if (-1 : BitVec 64) < 0 then 0 else -1 - 0) := fun k => by
      rw [if_neg (by bv_omega)]; bv_omega
    exact h MIN_BUDGET
  have n : ∀ b p, (xwi_st xwi_free b).schedulerAction ≠ .switchThread p := fun b p h => by
    cases (show SchedulerAction.resumeCurThread = .switchThread p from h)
  have P : ∀ b, ScbPreX xwp_s1 xwp_t1 (xwi_st xwi_free b) := fun b =>
    ⟨xwi_t0, xwi_sc0, 0, xwi_ft b, xwi_fs b, rfl, rfl, (by intro h; cases h), (by show decide ((0 : BitVec 64) + 0 ≤ 0) = true; decide),
      suff, n b⟩
  have run : ∀ b, (schedContextBindTcb xwp_s1 xwp_t1 : SMonad DetExt Unit) (xwi_st xwi_free b) =
      ({((), scbStepX (xwi_st xwi_free b) xwp_s1 xwp_t1 xwi_sc0 0 xwi_t0)}, False) := fun b => by
    obtain ⟨x, c, m, hk, hs, h1, h2, h3, h4, h5, h6⟩ := P b
    have ex : x = xwi_t0 := KernelObject.tcb.inj (Option.some.inj (hk.symm.trans (xwi_ft b)))
    have es := hs.symm.trans (xwi_fs b)
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at es
    obtain ⟨ec, em⟩ := es
    subst ex ec em
    exact schedContextBindTcb_eqX hk hs h1 h2 h3 h4 h5 h6
  have L : XwiLow ((xwp_s1, .schedContext (scTcbUpdate (fun _ => some xwp_t1) xwi_sc0) 0) ::
      (xwp_t1, .tcb (tcbSchedContextUpdate (fun _ => some xwp_s1) xwi_t0)) :: xwi_free) :=
    xwi_low_cons (xwi_low_cons xwi_freeLow (xwi_okT (some xwp_s1) (fun _ h => (Option.some.inj h).symm)) (by decide))
      (xwi_okSc (fun t h => (Option.some.inj h).symm) (fun r h => (by cases h)) rfl) (by decide)
  have same : ∀ b, (scbStepX (xwi_st xwi_free b) xwp_s1 xwp_t1 xwi_sc0 0 xwi_t0).kheap =
      (scbMidX (xwi_st xwi_free b) xwp_s1 xwp_t1 xwi_sc0 0 xwi_t0).kheap ∧
      (scbStepX (xwi_st xwi_free b) xwp_s1 xwp_t1 xwi_sc0 0 xwi_t0).cdt = (fun _ => none) ∧
      (scbStepX (xwi_st xwi_free b) xwp_s1 xwp_t1 xwi_sc0 0 xwi_t0).interruptIrqNode = (fun _ => xww_irqN) ∧
      (scbStepX (xwi_st xwi_free b) xwp_s1 xwp_t1 xwi_sc0 0 xwi_t0).archState = initArchState := fun b => by
    unfold scbStepX
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have k : ∀ b, (scbStepX (xwi_st xwi_free b) xwp_s1 xwp_t1 xwi_sc0 0 xwi_t0).kheap =
      fun p => (((xwp_s1, .schedContext (scTcbUpdate (fun _ => some xwp_t1) xwi_sc0) 0) ::
        (xwp_t1, .tcb (tcbSchedContextUpdate (fun _ => some xwp_s1) xwi_t0)) :: xwi_free) ++ xaw_objs 0 b).lookup p := fun b => by
    rw [(same b).1]
    show Function.update (Function.update (xwi_st xwi_free b).kheap _ _) _ _ = _
    rw [xwi_cons]; exact xwi_upd _ _ _
  exact xwi_fin L (run false) (run true)
    (fun x hx y hy => schedContextBindTcb_rrX wAagSX ExL.lo J.1 J.2 xwi_cr.1 xwi_cr.2.1 (P false) (P true) hx hy)
    (k false) (k true) (same false).2 (same true).2

/-- **All of them**, with the policy and the entry states. -/
theorem xwi_witness : PolicyWfNI wAagSX ∧
    (∀ b, PasRefined wAagSX (xwi_st xwi_bound b) ∧ PasRefined wAagSX (xwi_st xwi_free b)) ∧
    xwi_st xwi_bound false ≠ xwi_st xwi_bound true ∧ xwi_st xwi_free false ≠ xwi_st xwi_free true := by
  have ne : ∀ pre, XwiLow pre → xwi_st pre false ≠ xwi_st pre true := fun pre h e => by
    have k : ∀ b, (xwi_st pre b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := fun b => (xwi_lookup b pre h.2).1
    have := congrArg (fun s => s.kheap xwp_t2) e
    simp only [k] at this
    simp [xaw_t2, xww_tcb] at this
  exact ⟨xwp_wfNI, fun b => ⟨xwi_ref xwi_boundLow b rfl rfl rfl rfl, xwi_ref xwi_freeLow b rfl rfl rfl rfl⟩,
    ne _ xwi_boundLow, ne _ xwi_freeLow⟩

end

end Fl4Proofs.P4
