/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the `switchThread` witness, part 2: the run**. On the worlds of
`ConfWitSwitchX` every premise of `xss_schedule_rr` holds, and every run of `schedule` switches to `xws3_p`. The runs are the
hypotheses `x ∈ …`, `y ∈ …`: the `opaque` FPU operations have no totality law ([P], as in `ConfWitArchSwX`).
`xss_callKernel_rr` has no witness of its own. [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfSchedSwitchThreadX2
import Fl4Proofs.P4.ConfWitSwitchX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- The arm from `xws3_S q` switches to `xws3_p`. -/
theorem xws3_arm [X86HwP] (q : Priority) {b : Bool} {w : Unit × State DetExt}
    (hw : w ∈ ((scheduleSwitchThreadBranch xws3_p xwp_t1 b : SMonad DetExt Unit) (xws3_S q)).1) :
    w.2.curThread = xws3_p ∧ (∃ x, w.2.kheap xws3_p = some (.tcb x) ∧ x.tcbSchedContext = some xws3_sc) ∧
      w.2.curSc = xwp_s1 := by
  obtain ⟨e, he, h⟩ := xss_cases (xws3_k1 q) (xws3_kP q) hw
  have fe := xss_enq_frame (xws3_k1 q) he
  have it : xwp_t1 ≠ e.2.idleThread := by
    rw [fe.2.2]
    show xwp_t1 ≠ idleThreadPtr
    decide
  have pr : xssPrio xwp_t1 e.2.idleThread (xww_tcb xwp_loD xwp_n1 xwp_s1 0) = 0 := by
    unfold xssPrio
    rw [if_pos it]
    rfl
  have nr : ¬ xssRej xwp_t1 (xww_tcb xwp_loD xwp_n1 xwp_s1 0) xws3_tcb e.2 := fun r => by
    have h1 := of_decide_eq_true r.1 it
    rw [pr] at h1
    exact absurd h1 (by decide)
  have nq : ¬ (b = true ∧ xssPrio xwp_t1 e.2.idleThread (xww_tcb xwp_loD xwp_n1 xwp_s1 0) = xws3_tcb.tcbPriority) := fun r => by
    rw [pr] at r
    exact absurd r.2 (by decide)
  have sc : e.2.curSc = xwp_s1 := by
    rcases when_memS he with ⟨-, k⟩ | ⟨-, k⟩
    · rw [tcbSchedAction_eqZ _ (xws3_k1 q)] at k
      rw [Set.mem_singleton_iff.mp k]
      rfl
    · rw [k]
      rfl
  rcases h with ⟨r, -⟩ | ⟨-, r, -⟩ | ⟨-, -, h⟩
  · exact absurd r nr
  · exact absurd r nq
  unfold xssSwitch at h
  obtain ⟨a, ha, h1⟩ := bind_mem h
  have kp : e.2.kheap xws3_p = some (.tcb xws3_tcb) := by rw [fe.1]; exact xws3_kP q
  obtain ⟨-, z, hz, ea⟩ := guardedSwitchTo_evalX kp ha
  have ew : w = ((), { a.2 with schedulerAction := .resumeCurThread }) := h1
  obtain ⟨x', kx, scx⟩ := arch_sc kp hz
  have fz := (arch_factsX kp hz).2
  rw [ew, ea]
  exact ⟨rfl, ⟨x', kx, scx⟩, fz.2.1.trans sc⟩

/-- **The `switchThread` witness of `schedule`.** -/
theorem xws3_witness [X86HwP] : PolicyWfNI wAagSX ∧ wAagSX.DomainsDistinct ∧ PasRefined wAagSX (xws3_S 0) ∧
    PasRefined wAagSX (xws3_S 1) ∧ xws3_S 0 ≠ xws3_S 1 ∧ AwRelX wAagSX ExL.lo (xws3_S 0) (xws3_S 1) ∧
    ∀ x y : Unit × State DetExt, x ∈ ((schedule : SMonad DetExt Unit) (xws3_S 0)).1 →
      y ∈ ((schedule : SMonad DetExt Unit) (xws3_S 1)).1 →
      (SchedEqX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧ x.2.schedulerAction = .resumeCurThread ∧
        y.2.schedulerAction = .resumeCurThread ∧ CtOutX wAagSX ExL.lo x.2.curThread y.2.curThread) ∧
      ∃ z z' : State DetExt, x ∈ ((scAndTimer : SMonad DetExt Unit) z).1 ∧ y ∈ ((scAndTimer : SMonad DetExt Unit) z').1 ∧
        z.curThread = xws3_p ∧ z'.curThread = xws3_p := by
  have R : AwRelX wAagSX ExL.lo (xws3_S 0) (xws3_S 1) :=
    ⟨xws3_joint.1.sched, xws3_joint.2.1, rfl, Or.inl rfl, xws3_inv 0, xws3_inv 1⟩
  have aw : ∀ q, ((awaken : SMonad DetExt Unit) (xws3_S q)).1 = {((), xws3_S q)} := fun q => xwsc_awaken rfl
  have cr : wAagSX.canRead xwp_t1 := xwp_read (by decide)
  have crp : wAagSX.canRead xws3_p := xwp_read (by decide)
  have crs : wAagSX.canRead xws3_sc := xwp_read (by decide)
  have after : ∀ u ∈ ((awaken : SMonad DetExt Unit) (xws3_S 0)).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) (xws3_S 1)).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      u' = ((), xws3_S 0) ∧ v' = ((), xws3_S 1) := fun u hu v hv u' hu' v' hv' => by
    rw [aw] at hu hv
    rw [show u = ((), xws3_S 0) from hu, xws3_chk] at hu'
    rw [show v = ((), xws3_S 1) from hv, xws3_chk] at hv'
    exact ⟨hu', hv'⟩
  have hChk : ∀ u ∈ ((awaken : SMonad DetExt Unit) (xws3_S 0)).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) (xws3_S 1)).1,
      ChkPreX wAagSX ExL.lo u.2 v.2 := fun u hu v hv => by
    rw [aw] at hu hv
    rw [show u = ((), xws3_S 0) from hu, show v = ((), xws3_S 1) from hv]
    refine ⟨(xws3_pas 0).domMap, (xws3_pas 1).domMap, fun p h => ?_, fun p x sc h hk hsc => ?_⟩
    · rw [xws3_act h]
      exact Or.inl crp
    · rw [xws3_act h] at hk
      have e : x = xws3_tcb := KernelObject.tcb.inj (Option.some.inj (hk.symm.trans (xws3_kP 0)))
      rw [e] at hsc
      rw [← Option.some.inj hsc]
      exact crs
  have dom : wAagSX.canReadDomain xwp_loD := ⟨ExL.lo, by rw [xwp_domLo]; rfl, SubjectReads.lrefl⟩
  have hArm : ∀ u ∈ ((awaken : SMonad DetExt Unit) (xws3_S 0)).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) (xws3_S 1)).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ArmSwPreX wAagSX ExL.lo u'.2 v'.2 := fun u hu v hv u' hu' v' hv' => by
    obtain ⟨e1, e2⟩ := after u hu v hv u' hu' v' hv'
    rw [e1, e2]
    refine { act := rfl, ct := Or.inl ⟨rfl, Or.inl cr⟩, qs := xws3_chQ 0, qt := xws3_chQ 1, idle := rfl,
             cur := ⟨_, _, xws3_k1 0, xws3_k1 1, Or.inl ⟨cr, xws3_sched, rfl⟩⟩, sw := fun p h => ?_ }
    rw [xws3_act h]
    exact ⟨dom, crp, ⟨_, xws3_kP 0, xws3_kP 1⟩, Or.inl ⟨cr, xws3_sched, rfl⟩⟩
  have arm : ∀ (q : Priority) (z : Unit × State DetExt),
      z ∈ (armK (fun _ => pure ()) xwp_t1 (schedulable xwp_t1 (xws3_S q)) (.switchThread xws3_p) (xws3_S q)).1 →
      z.2.curThread = xws3_p ∧ (∃ x, z.2.kheap xws3_p = some (.tcb x) ∧ x.tcbSchedContext = some xws3_sc) ∧
        z.2.curSc = xwp_s1 := fun q z hz => by
    have h : z ∈ ((scheduleSwitchThreadBranch xws3_p xwp_t1 (schedulable xwp_t1 (xws3_S q)) >>= fun _ : Unit => pure () :
        SMonad DetExt Unit) (xws3_S q)).1 := hz
    obtain ⟨w, hw, h1⟩ := bind_mem h
    have ez : z = ((), w.2) := h1
    rw [ez]
    exact xws3_arm q hw
  have pre : ∀ z z' : State DetExt,
      (z.curThread = xws3_p ∧ (∃ x, z.kheap xws3_p = some (.tcb x) ∧ x.tcbSchedContext = some xws3_sc) ∧ z.curSc = xwp_s1) →
      (z'.curThread = xws3_p ∧ (∃ x, z'.kheap xws3_p = some (.tcb x) ∧ x.tcbSchedContext = some xws3_sc) ∧ z'.curSc = xwp_s1) →
      (z.reprogramTimer = true ∨ xws3_sc ≠ z.curSc) ∧ (z'.reprogramTimer = true ∨ xws3_sc ≠ z'.curSc) ∧
      ScPreX wAagSX ExL.lo z z' := fun z z' ⟨c, ⟨x, k, s⟩, sc⟩ ⟨c', ⟨x', k', s'⟩, sc'⟩ => by
    have n : xws3_sc ≠ xwp_s1 := by decide
    have a : z.reprogramTimer = true ∨ xws3_sc ≠ z.curSc := Or.inr (by rw [sc]; exact n)
    have b : z'.reprogramTimer = true ∨ xws3_sc ≠ z'.curSc := Or.inr (by rw [sc']; exact n)
    refine ⟨a, b, x, x', xws3_sc, xws3_sc, by rw [c]; exact k, by rw [c']; exact k', s, s', Or.inl ?_, Or.inl ?_, iff_of_true a b⟩
    · exact ⟨c.trans c'.symm, by rw [c]; exact crp, crs⟩
    · exact ⟨by rw [sc]; exact xwp_read (by decide), sc.trans sc'.symm⟩
  have hSc : ∀ u ∈ ((awaken : SMonad DetExt Unit) (xws3_S 0)).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) (xws3_S 1)).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1,
      ScPreX wAagSX ExL.lo z.2 z'.2 := fun u hu v hv u' hu' v' hv' z hz z' hz' => by
    obtain ⟨e1, e2⟩ := after u hu v hv u' hu' v' hv'
    rw [e1] at hz
    rw [e2] at hz'
    exact (pre _ _ (arm 0 z hz) (arm 1 z' hz')).2.2
  refine ⟨xwp_wfNI, xwp_distinct, xws3_pas 0, xws3_pas 1, xws3_joint.2.2, R, fun x y hx hy => ?_⟩
  refine ⟨xss_schedule_rr wAagSX ExL.lo R xwp_distinct xwp_cls hChk hArm hSc hx hy, ?_⟩
  obtain ⟨a, ha, c, hc, h⟩ := schedule_split hx
  obtain ⟨a', ha', c', hc', h'⟩ := schedule_split hy
  obtain ⟨e1, e2⟩ := after a ha a' ha' c hc c' hc'
  rw [e1] at h
  rw [e2] at h'
  have m : x ∈ ((scheduleSwitchThreadBranch xws3_p xwp_t1 (schedulable xwp_t1 (xws3_S 0)) >>= fun _ : Unit => scAndTimer :
      SMonad DetExt Unit) (xws3_S 0)).1 := h
  have m' : y ∈ ((scheduleSwitchThreadBranch xws3_p xwp_t1 (schedulable xwp_t1 (xws3_S 1)) >>= fun _ : Unit => scAndTimer :
      SMonad DetExt Unit) (xws3_S 1)).1 := h'
  obtain ⟨f, hf, h2⟩ := bind_mem m
  obtain ⟨g, hg, h2'⟩ := bind_mem m'
  exact ⟨f.2, g.2, h2, h2', (xws3_arm 0 hf).1, (xws3_arm 1 hg).1⟩

end

end Fl4Proofs.P4
