/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 TCB, the witness for `suspend` and `resume`**, on the world of `ConfWitTcbX` (current thread
`xwp_t1`, a second running thread `xwtcb_t3` with no context; the two worlds differ at the hidden thread). Each arm: runs on both sides,
results equal, exits related, refined and different, with the premises discharged.
`xwtcbb_suspend_witness` suspends `xwtcb_t3`; `xwtcbb_resume_witness` resumes it from there (`cancelIpc`, `restart` state).
Not covered: `restart` of a thread that has a context (`XtrsScOk` is not exercised), `copyRegisters`, the register arms with suspend /
resume. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitTcbX
import Fl4Proofs.P4.ConfInvTcbSuspResX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-- Two runs of an arm from `s`, `t` that end in `x`, `y`: related, refined and different. -/
def xwtcbb_Runs (m : PMonad DetExt (List Data)) (s t x y : State DetExt) : Prop :=
  (Except.ok [], x) ∈ (m s).1 ∧ (Except.ok [], y) ∈ (m t).1 ∧ ReadsEquivX wAagSX x y ∧ AffectsEquivX wAagSX ExL.lo x y ∧
    PasRefined wAagSX x ∧ PasRefined wAagSX y ∧ x ≠ y

theorem xwtcbb_runs {m : PMonad DetExt (List Data)} {s t x y : State DetExt} (h : ERun wAagSX ExL.lo m s t)
    (hx : (Except.ok [], x) ∈ (m s).1) (hy : (Except.ok [], y) ∈ (m t).1) (px : PasRefined wAagSX x) (py : PasRefined wAagSX y)
    (ne : x ≠ y) : xwtcbb_Runs m s t x y := by
  have r := h _ hx _ hy
  exact ⟨hx, hy, r.2.1, r.2.2, px, py, ne⟩

/-- The world with the TCB of `xwtcb_t3` replaced. -/
def xwtcbb_E (q : Priority) (z : Tcb) : State DetExt := updHeap (xwtcb_S q) xwtcb_t3 (.tcb z)

theorem xwtcbb_refined (q : Priority) {z : Tcb} (hd : z.tcbDomain = xwp_loD) (hs : tcbStToAuth z.tcbState = ∅)
    (hn : z.tcbBoundNotification = none) (hc : z.tcbSchedContext = none)
    (hcap : ∀ i c, capOf (.tcb z) i = some c → c = .nullCap) (hr : ∀ ep r pl, z.tcbState ≠ .blockedOnReceive ep (some r) pl) :
    PasRefined wAagSX (xwtcbb_E q z) := by
  obtain ⟨-, -, -, a4, -⟩ := xwtcb_lo
  have ok : xws_Ok xwtcb_t3 (.tcb z) := by
    refine ⟨by simp [xww_ObjL, hd, hs, hn, hc, hr, xwp_domLo, a4], fun i c e => ?_⟩
    rw [hcap i c e]
    exact xws_null _
  exact xws_refined (xwtcb_upd (fun _ _ h => xwtcb_ok h) ok) rfl rfl rfl

theorem xwtcbb_caps {z : Tcb} (h : ∀ i, tcbCnodeMap z i = tcbCnodeMap xwtcb_tcb3 i) (i : _) (c : Cap)
    (e : capOf (.tcb z) i = some c) : c = .nullCap := by
  have e' : capOf (.tcb xwtcb_tcb3) i = some c := by
    simp only [capOf] at e ⊢
    rw [← h]; exact e
  simp only [capOf, tcbCnodeMap, Function.update_apply, xwtcb_tcb3, defaultTcb] at e'
  split_ifs at e' <;> simp_all

theorem xwtcbb_k3 (q : Priority) : (xwtcb_S q).kheap xwtcb_t3 = some (.tcb xwtcb_tcb3) := rfl

theorem xwtcbb_rsch {q : Priority} {z : Tcb} : RschPre wAagSX (xwtcbb_E q z) :=
  ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem xwtcbb_ne (z : Tcb) : xwtcbb_E 0 z ≠ xwtcbb_E 1 z := xwtcb_ne rfl rfl

/-! ### Suspend -/

/-- `xwtcb_t3` suspended. -/
def xwtcbb_z : Tcb := { xsp_a (cx_x1 xwtcb_tcb3) with tcbState := .inactive }

theorem xwtcbb_zRefined (q : Priority) : PasRefined wAagSX (xwtcbb_E q xwtcbb_z) :=
  xwtcbb_refined q rfl rfl rfl rfl (xwtcbb_caps fun _ => rfl) (fun _ _ _ h => by cases h)

/-- The exit of `suspend`, up to the heap. -/
def xwtcbb_X (q : Priority) : State DetExt :=
  xbl_blockStep (xsp_mid (updK (xwtcb_S q) xwtcb_t3 (.tcb (cx_x1 xwtcb_tcb3))) xwtcb_t3 (cx_x1 xwtcb_tcb3)) xwtcb_t3
    (xsp_a (cx_x1 xwtcb_tcb3)) .inactive

theorem xwtcbb_Xheap (q : Priority) : (xwtcbb_X q).kheap = (xwtcbb_E q xwtcbb_z).kheap := by
  unfold xwtcbb_X
  rw [xbl_blockStep_kheap, xsp_mid_kheap]
  show Function.update (Function.update (Function.update _ _ _) _ _) _ _ = Function.update _ _ _
  rw [Function.update_idem, Function.update_idem]
  rfl

theorem xwtcbb_pre (q : Priority) : CxPre wAagSX xwtcb_t3 (xwtcb_S q) ∧ SuspPreX xwtcb_t3 (xwtcb_S q) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, xwtcbb_k3 q, rfl⟩))), _, xwtcbb_k3 q, Or.inl rfl⟩

theorem xwtcbb_suspRun (q : Priority) : (Except.ok [], xwtcbb_X q) ∈
    ((invokeTcb (.suspend xwtcb_t3) : PMonad DetExt (List Data)) (xwtcb_S q)).1 := by
  have c : cancelIpc (Z := DetExt) xwtcb_t3 (xwtcb_S q) = ({((), updK (xwtcb_S q) xwtcb_t3 (.tcb (cx_x1 xwtcb_tcb3)))}, False) :=
    cx_cancel_other (xwtcbb_k3 q) rfl
  have r : (suspend xwtcb_t3 : SMonad DetExt Unit) (xwtcb_S q) = ({((), xwtcbb_X q)}, False) := by
    rw [xsp_suspend_eq, nd_bind_one c]
    exact xsp_rest_none (x := cx_x1 xwtcb_tcb3) (by rw [updK_kheap, Function.update_self]) rfl
  unfold invokeTcb
  refine ⟨([], xwtcbb_X q), ?_, rfl⟩
  refine bind_ex ((), xwtcbb_X q) (by rw [r]; rfl) rfl

theorem xwtcbb_suspRefined (q : Priority) : PasRefined wAagSX (xwtcbb_X q) := by
  refine PasRefined.of_same (xwtcbb_zRefined q) (xwtcbb_Xheap q) ?_ ?_ ?_ <;>
    (unfold xwtcbb_X xbl_blockStep; split_ifs <;> rfl)

theorem xwtcbb_suspNe : xwtcbb_X 0 ≠ xwtcbb_X 1 := by
  refine xwtcb_ne ?_ ?_ <;> (rw [xwtcbb_Xheap]; rfl)

/-- **The `suspend` witness.** -/
theorem xwtcbb_suspend_witness : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwtcb_S 0) ∧ PasRefined wAagSX (xwtcb_S 1) ∧
    xwtcb_S 0 ≠ xwtcb_S 1 ∧
    xwtcbb_Runs (invokeTcb (.suspend xwtcb_t3)) (xwtcb_S 0) (xwtcb_S 1) (xwtcbb_X 0) (xwtcbb_X 1) := by
  have j := xwtcb_joint
  have h := invokeTcb_suspend_rr (l := ExL.lo) j.2.2.1 j.2.2.2.1 (xwp_read (p := xwtcb_t3) (by decide)) (xwtcbb_pre 0).1
    (xwtcbb_pre 1).1 (xwtcbb_pre 0).2 (xwtcbb_pre 1).2
  exact ⟨xwp_wfNI, j.1, j.2.1, j.2.2.2.2.2.2,
    xwtcbb_runs h (xwtcbb_suspRun 0) (xwtcbb_suspRun 1) (xwtcbb_suspRefined 0) (xwtcbb_suspRefined 1) xwtcbb_suspNe⟩

/-! ### Resume from there -/

def xwtcbb_Y (q : Priority) : State DetExt :=
  xtrs_st (updK (xwtcbb_X q) xwtcb_t3 (.tcb (cx_x1 xwtcbb_z))) xwtcb_t3 (cx_x1 xwtcbb_z)

theorem xwtcbb_Xk (q : Priority) : (xwtcbb_X q).kheap xwtcb_t3 = some (.tcb xwtcbb_z) := by
  rw [xwtcbb_Xheap]; simp [xwtcbb_E, updHeap]

theorem xwtcbb_Yheap (q : Priority) : (xwtcbb_Y q).kheap = (xwtcbb_E q { cx_x1 xwtcbb_z with tcbState := .restart }).kheap := by
  unfold xwtcbb_Y xtrs_st
  rw [stsAct_kheap]
  show Function.update (Function.update (xwtcbb_X q).kheap _ _) _ _ = Function.update _ _ _
  rw [Function.update_idem, xwtcbb_Xheap]
  exact Function.update_idem ..

theorem xwtcbb_resRun (q : Priority) : (Except.ok [], xwtcbb_Y q) ∈
    ((invokeTcb (.resume xwtcb_t3) : PMonad DetExt (List Data)) (xwtcbb_X q)).1 := by
  have k := xwtcbb_Xk q
  have k' : (updK (xwtcbb_X q) xwtcb_t3 (.tcb (cx_x1 xwtcbb_z))).kheap xwtcb_t3 = some (.tcb (cx_x1 xwtcbb_z)) := by
    rw [updK_kheap, Function.update_self]
  have ns : schedulable xwtcb_t3 (xwtcbb_Y q) = false := by
    have e : (xwtcbb_Y q).kheap xwtcb_t3 = some (.tcb { cx_x1 xwtcbb_z with tcbState := .restart }) := by
      rw [xwtcbb_Yheap]; simp [xwtcbb_E, updHeap]
    have c : xwtcbb_z.tcbSchedContext = none := rfl
    simp [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4Spec.tcbOf, Fl4Spec.scOf, e, c]
  have r : (restart xwtcb_t3 : SMonad DetExt Unit) (xwtcbb_X q) = ({((), xwtcbb_Y q)}, False) := by
    unfold restart
    rw [nd_bind_one (getThreadState_eq k), nd_bind_one (show getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext xwtcb_t3 (xwtcbb_X q) =
      ({(none, xwtcbb_X q)}, False) from threadGet_eq _ k)]
    unfold NonDet.when
    rw [if_pos (show ¬runnable xwtcbb_z.tcbState ∧ ¬idle xwtcbb_z.tcbState by constructor <;> decide),
      nd_bind_one (cx_cancel_other k rfl), xtrs_tail_run (scOpt := none) k' (fun _ h => by cases h)]
    show (testPossibleSwitchTo xwtcb_t3 : SMonad DetExt Unit) (xwtcbb_Y q) = _
    unfold testPossibleSwitchTo
    rw [nd_gets_bind, ns]
    rfl
  unfold invokeTcb
  refine ⟨([], xwtcbb_Y q), ?_, rfl⟩
  exact bind_ex ((), xwtcbb_Y q) (by rw [r]; rfl) rfl

theorem xwtcbb_resPre (q : Priority) : RestPreX wAagSX xwtcb_t3 (xwtcbb_X q) := by
  refine ⟨_, xwtcbb_Xk q, fun _ => ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, xwtcbb_Xk q, rfl⟩))), ?_, fun _ h => by cases h⟩⟩
  have a : (xwtcbb_X q).schedulerAction = .resumeCurThread := by
    unfold xwtcbb_X xbl_blockStep
    rw [if_neg (fun h => absurd h.1 (show xwtcb_t3 ≠ xwp_t1 by decide))]
    rfl
  exact ⟨fun _ h => (by rw [a] at h; cases h), fun _ _ _ h => (by rw [a] at h; cases h)⟩

theorem xwtcbb_resRefined (q : Priority) : PasRefined wAagSX (xwtcbb_Y q) := by
  have p : PasRefined wAagSX (xwtcbb_E q { cx_x1 xwtcbb_z with tcbState := .restart }) :=
    xwtcbb_refined q rfl rfl rfl rfl (xwtcbb_caps fun _ => rfl) (fun _ _ _ h => by cases h)
  refine PasRefined.of_same p (xwtcbb_Yheap q) ?_ ?_ ?_ <;>
    (unfold xwtcbb_Y xtrs_st stsAct xwtcbb_X xbl_blockStep; split_ifs <;> rfl)

/-- **The `resume` witness**, from the two exits of the `suspend` witness. -/
theorem xwtcbb_resume_witness :
    xwtcbb_Runs (invokeTcb (.resume xwtcb_t3)) (xwtcbb_X 0) (xwtcbb_X 1) (xwtcbb_Y 0) (xwtcbb_Y 1) := by
  obtain ⟨-, -, -, -, -, -, I, A, -, -, -⟩ := xwtcbb_suspend_witness
  have h := invokeTcb_resume_rr I A (xwp_read (p := xwtcb_t3) (by decide)) (xwtcbb_resPre 0) (xwtcbb_resPre 1)
  refine xwtcbb_runs h (xwtcbb_resRun 0) (xwtcbb_resRun 1) (xwtcbb_resRefined 0) (xwtcbb_resRefined 1) (xwtcb_ne ?_ ?_) <;>
    (rw [xwtcbb_Yheap]; rfl)

end

end Fl4Proofs.P4
