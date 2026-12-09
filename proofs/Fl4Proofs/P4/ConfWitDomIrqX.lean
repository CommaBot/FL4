/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the witness for `invokeDomain`**, on the world of `ConfWitTcbX` (current thread `xwp_t1`,
a second running thread `xwtcb_t3` with no context; the two worlds differ at the hidden thread). Each arm: runs on both sides, results equal,
exits related, refined and different, with the premises discharged.
`xwdi_set_witness` moves `xwtcb_t3` from domain 0 to domain 2 (also the subject's), so the FPU-release branch is taken;
`xwdi_conf_witness` rewrites a schedule entry; `xwdi_start_witness` sets the schedule start and reschedules.
Not covered: a domain set that moves a queued or current thread, and an FPU release by an owner (`initArchState` has no owner).
[P] `X86HwP` (as `invokeDomain_rr`). No [J]/[W].
-/
import Fl4Proofs.P4.ConfWitTcbX
import Fl4Proofs.P4.ConfInvDomSetX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-- Two runs of `invokeDomain i` from the two worlds that end in `x`, `y`: related, refined and different. -/
def xwdi_Runs (i : DomainInvocation) (x y : State DetExt) : Prop :=
  ((), x) ∈ ((invokeDomain i : SMonad DetExt Unit) (xwtcb_S 0)).1 ∧ ((), y) ∈ ((invokeDomain i : SMonad DetExt Unit) (xwtcb_S 1)).1 ∧
    ReadsEquivX wAagSX x y ∧ AffectsEquivX wAagSX ExL.lo x y ∧ PasRefined wAagSX x ∧ PasRefined wAagSX y ∧ x ≠ y

theorem xwdi_runs [X86HwP] {i : DomainInvocation} {x y : State DetExt} (h : XdomOk wAagSX (xwtcb_S 0) i)
    (hx : ((), x) ∈ ((invokeDomain i : SMonad DetExt Unit) (xwtcb_S 0)).1)
    (hy : ((), y) ∈ ((invokeDomain i : SMonad DetExt Unit) (xwtcb_S 1)).1)
    (px : PasRefined wAagSX x) (py : PasRefined wAagSX y) (ne : x ≠ y) : xwdi_Runs i x y := by
  have j := xwtcb_joint
  have r := invokeDomain_rr (l := ExL.lo) j.2.2.1 j.2.2.2.1 i h _ hx _ hy
  exact ⟨hx, hy, r.2.1, r.2.2, px, py, ne⟩

theorem xwdi_rsch : RschPre wAagSX (xwtcb_S 0) := ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem xwdi_k3 (q : Priority) : (xwtcb_S q).kheap xwtcb_t3 = some (.tcb xwtcb_tcb3) := rfl

/-! ### Domain set -/

def xwdi_d : Domain := 2

theorem xwdi_dom : wAagSX.domainAbs xwdi_d = {ExL.lo} := by
  have h : xwdi_d ≠ xwp_hiD := fun e => by
    have := congrArg BitVec.toNat e
    simp [xwdi_d, xwp_hiD, domainLen, domainBits] at this
  simp [wAagSX, h]

def xwdi_E (q : Priority) : State DetExt := xdom_w (xwtcb_S q) xwtcb_t3 xwtcb_tcb3 xwdi_d

theorem xwdi_Eheap (q : Priority) :
    (xwdi_E q).kheap = (updHeap (xwtcb_S q) xwtcb_t3 (.tcb { xwtcb_tcb3 with tcbDomain := xwdi_d })).kheap := rfl

theorem xwdi_setRun (q : Priority) :
    ((), xwdi_E q) ∈ ((invokeDomain (.invokeDomainSet xwtcb_t3 xwdi_d) : SMonad DetExt Unit) (xwtcb_S q)).1 := by
  have ne : xwtcb_t3 ≠ xwp_t1 := by decide
  have prep : archPrepareSetDomain (Z := DetExt) xwtcb_t3 xwdi_d (xwtcb_S q) = ({((), xwtcb_S q)}, False) := by
    unfold archPrepareSetDomain
    rw [nd_gets_bind]
    unfold NonDet.when
    rw [if_pos (show (xwtcb_S q).curDomain ≠ xwdi_d by
      intro e
      have := congrArg BitVec.toNat e
      simp [xwtcb_S, xww_state, xwp_loD, xwdi_d, domainLen, domainBits] at this)]
    unfold fpuRelease
    rw [nd_gets_bind]
    unfold NonDet.when
    rw [if_neg (show (xwtcb_S q).archState.x64CurrentFpuOwner ≠ some xwtcb_t3 by intro e; cases e)]
    rfl
  have ns : schedulable xwtcb_t3 (xwdi_E q) = false := by
    have e : (xwdi_E q).kheap xwtcb_t3 = some (.tcb { xwtcb_tcb3 with tcbDomain := xwdi_d }) := by
      rw [xwdi_Eheap]; simp [updHeap]
    have c : xwtcb_tcb3.tcbSchedContext = none := rfl
    simp [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4Spec.tcbOf, Fl4Spec.scOf, e, c]
  have r : (invokeDomain (.invokeDomainSet xwtcb_t3 xwdi_d) : SMonad DetExt Unit) (xwtcb_S q) = ({((), xwdi_E q)}, False) := by
    show (invokeSetDomain xwtcb_t3 xwdi_d : SMonad DetExt Unit) (xwtcb_S q) = _
    unfold invokeSetDomain
    rw [nd_bind_one prep]
    unfold setDomain
    rw [nd_gets_bind, nd_bind_one (tcbSchedAction_eqZ _ (xwdi_k3 q))]
    rw [nd_bind_one (show threadSetDomain (Z := DetExt) xwtcb_t3 xwdi_d
      (rqMap (xwtcb_S q) xwtcb_tcb3.tcbDomain xwtcb_tcb3.tcbPriority (tcbSchedDequeue xwtcb_t3)) = ({((), xwdi_E q)}, False) from
      threadSet_eq (fun tcb => { tcb with tcbDomain := xwdi_d }) (xwdi_k3 q))]
    rw [nd_gets_bind, ns]
    have c : ¬ xwtcb_t3 = (xwtcb_S q).curThread := ne
    unfold NonDet.when
    rw [if_neg (show ¬ (false = true) by decide),
      nd_bind_one (show (NonDet.pure () : SMonad DetExt Unit) (xwdi_E q) = ({((), xwdi_E q)}, False) from rfl), if_neg c]
    rfl
  rw [r]; rfl

theorem xwdi_setRefined (q : Priority) : PasRefined wAagSX (xwdi_E q) := by
  obtain ⟨-, -, -, a4, -⟩ := xwtcb_lo
  have ok : xws_Ok xwtcb_t3 (.tcb { xwtcb_tcb3 with tcbDomain := xwdi_d }) := by
    refine ⟨by simp [xww_ObjL, xwtcb_tcb3, defaultTcb, tcbStToAuth, xwdi_dom, a4], fun i c e => ?_⟩
    have : c = .nullCap := by
      simp only [capOf, tcbCnodeMap, Function.update_apply, xwtcb_tcb3, defaultTcb] at e
      split_ifs at e <;> simp_all
    subst this
    exact xws_null _
  have p : PasRefined wAagSX (updHeap (xwtcb_S q) xwtcb_t3 (.tcb { xwtcb_tcb3 with tcbDomain := xwdi_d })) :=
    xws_refined (xwtcb_upd (fun _ _ h => xwtcb_ok h) ok) rfl rfl rfl
  exact PasRefined.of_same p (xwdi_Eheap q) rfl rfl rfl

/-- **The domain-set witness.** -/
theorem xwdi_set_witness [X86HwP] : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwtcb_S 0) ∧ PasRefined wAagSX (xwtcb_S 1) ∧
    xwtcb_S 0 ≠ xwtcb_S 1 ∧ xwdi_Runs (.invokeDomainSet xwtcb_t3 xwdi_d) (xwdi_E 0) (xwdi_E 1) := by
  have j := xwtcb_joint
  have ok : XdomOk wAagSX (xwtcb_S 0) (.invokeDomainSet xwtcb_t3 xwdi_d) :=
    ⟨xwp_read (p := xwtcb_t3) (by decide), xwdi_rsch, _, xwdi_k3 0, fun _ h => by cases h⟩
  exact ⟨xwp_wfNI, j.1, j.2.1, j.2.2.2.2.2.2,
    xwdi_runs ok (xwdi_setRun 0) (xwdi_setRun 1) (xwdi_setRefined 0) (xwdi_setRefined 1) (xwtcb_ne rfl rfl)⟩

/-! ### The schedule arms -/

def xwdi_C (q : Priority) : State DetExt := { xwtcb_S q with domainList := (xwtcb_S q).domainList.set 0 (xwdi_d, 5) }

/-- **The schedule-configure witness.** -/
theorem xwdi_conf_witness [X86HwP] : xwdi_Runs (.invokeDomainScheduleConfigure 0 xwdi_d 5) (xwdi_C 0) (xwdi_C 1) := by
  have p : ∀ q, PasRefined wAagSX (xwdi_C q) := fun q => PasRefined.of_same (xwtcb_refined q) rfl rfl rfl rfl
  exact xwdi_runs trivial rfl rfl (p 0) (p 1) (xwtcb_ne rfl rfl)

def xwdi_S (q : Priority) : State DetExt :=
  { xwtcb_S q with domainStartIndex := 0, domainTime := 0, domainIndex := (xwtcb_S q).domainList.length - 2,
                   schedulerAction := .chooseNewThread }

theorem xwdi_startRun (q : Priority) :
    ((), xwdi_S q) ∈ ((invokeDomain (.invokeDomainScheduleSetStart 0) : SMonad DetExt Unit) (xwtcb_S q)).1 := by
  show _ ∈ ((domainSetStart 0 : SMonad DetExt Unit) (xwtcb_S q)).1
  unfold domainSetStart
  refine bind_ex ((), _) rfl (bind_ex ((), _) rfl (bind_ex (_, _) rfl (bind_ex ((), _) rfl ?_)))
  unfold rescheduleRequired
  refine bind_ex (SchedulerAction.resumeCurThread, _) rfl ?_
  dsimp only
  first | exact rfl | exact bind_ex (_, _) rfl rfl

/-- **The set-start witness.** -/
theorem xwdi_start_witness [X86HwP] : xwdi_Runs (.invokeDomainScheduleSetStart 0) (xwdi_S 0) (xwdi_S 1) := by
  have p : ∀ q, PasRefined wAagSX (xwdi_S q) := fun q => PasRefined.of_same (xwtcb_refined q) rfl rfl rfl rfl
  exact xwdi_runs xwdi_rsch (xwdi_startRun 0) (xwdi_startRun 1) (p 0) (p 1) (xwtcb_ne rfl rfl)

end

end Fl4Proofs.P4
