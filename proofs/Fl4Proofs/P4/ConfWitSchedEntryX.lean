/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the witness of `scheduleX_rr2` with a thread switch**, on the worlds of `ConfWitSwitchX`
(the current thread has a pending switch to a second low thread; the two worlds differ at the hidden thread's priority).
`xwsev_pre`: `sev_PreX` holds. `xwsev_witness`: `scheduleX_rr2` applies with every premise discharged (`hSc` included), and every run of
`schedule` switches to `xws3_p`. The runs are hypotheses, as in `ConfWitSwitchRunX` (the `opaque` FPU operations have no totality law).
**Vacuous here**: `dz` (the domain time is 1) and `irs` / `irt` (the idle thread has no object in these worlds). The silent-domain side of
`xsev_arm` is not exercised. [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfSchedEntryArmX
import Fl4Proofs.P4.ConfWitSwitchRunX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

theorem xwsev_pre : sev_PreX wAagSX ExL.lo (xws3_S 0) (xws3_S 1) :=
  { qs := xws3_chQ 0, qt := xws3_chQ 1, idle := rfl, cds := ⟨_, xws3_k1 0, Or.inr rfl⟩, cdt := ⟨_, xws3_k1 1, Or.inr rfl⟩,
    dz := fun h => by simp [xws3_S] at h, irs := fun _ h => (by cases h), irt := fun _ h => (by cases h) }

/-- The facts `scAndTimer` needs after the switch, in the two runs. -/
theorem xwsev_sc [X86HwP] {z z' : Unit × State DetExt}
    (hz : z ∈ (armK (fun _ => pure ()) xwp_t1 (schedulable xwp_t1 (xws3_S 0)) (.switchThread xws3_p) (xws3_S 0)).1)
    (hz' : z' ∈ (armK (fun _ => pure ()) xwp_t1 (schedulable xwp_t1 (xws3_S 1)) (.switchThread xws3_p) (xws3_S 1)).1) :
    ScPreX wAagSX ExL.lo z.2 z'.2 := by
  have arm : ∀ (q : Priority) (w : Unit × State DetExt),
      w ∈ (armK (fun _ => pure ()) xwp_t1 (schedulable xwp_t1 (xws3_S q)) (.switchThread xws3_p) (xws3_S q)).1 →
      w.2.curThread = xws3_p ∧ (∃ x, w.2.kheap xws3_p = some (.tcb x) ∧ x.tcbSchedContext = some xws3_sc) ∧
        w.2.curSc = xwp_s1 := fun q w hw => by
    have h : w ∈ ((scheduleSwitchThreadBranch xws3_p xwp_t1 (schedulable xwp_t1 (xws3_S q)) >>= fun _ : Unit => pure () :
        SMonad DetExt Unit) (xws3_S q)).1 := hw
    obtain ⟨v, hv, h1⟩ := bind_mem h
    have ew : w = ((), v.2) := h1
    rw [ew]
    exact xws3_arm q hv
  obtain ⟨c, ⟨x, k, s⟩, sc⟩ := arm 0 z hz
  obtain ⟨c', ⟨x', k', s'⟩, sc'⟩ := arm 1 z' hz'
  have crp : wAagSX.canRead xws3_p := xwp_read (by decide)
  have crs : wAagSX.canRead xws3_sc := xwp_read (by decide)
  have n : xws3_sc ≠ xwp_s1 := by decide
  have a : z.2.reprogramTimer = true ∨ xws3_sc ≠ z.2.curSc := Or.inr (by rw [sc]; exact n)
  have b : z'.2.reprogramTimer = true ∨ xws3_sc ≠ z'.2.curSc := Or.inr (by rw [sc']; exact n)
  refine ⟨x, x', xws3_sc, xws3_sc, by rw [c]; exact k, by rw [c']; exact k', s, s', Or.inl ?_, Or.inl ?_, iff_of_true a b⟩
  · exact ⟨c.trans c'.symm, by rw [c]; exact crp, crs⟩
  · exact ⟨by rw [sc]; exact xwp_read (by decide), sc.trans sc'.symm⟩

/-- **The `switchThread` witness of `scheduleX_rr2`.** -/
theorem xwsev_witness [X86HwP] : PolicyWfNI wAagSX ∧ wAagSX.DomainsDistinct ∧ PasRefined wAagSX (xws3_S 0) ∧
    PasRefined wAagSX (xws3_S 1) ∧ xws3_S 0 ≠ xws3_S 1 ∧ AwRelX wAagSX ExL.lo (xws3_S 0) (xws3_S 1) ∧
    sev_PreX wAagSX ExL.lo (xws3_S 0) (xws3_S 1) ∧
    ∀ x y : Unit × State DetExt, x ∈ ((schedule : SMonad DetExt Unit) (xws3_S 0)).1 →
      y ∈ ((schedule : SMonad DetExt Unit) (xws3_S 1)).1 → xsev_Out wAagSX ExL.lo x.2 y.2 := by
  have R : AwRelX wAagSX ExL.lo (xws3_S 0) (xws3_S 1) :=
    ⟨xws3_joint.1.sched, xws3_joint.2.1, rfl, Or.inl rfl, xws3_inv 0, xws3_inv 1⟩
  have aw : ∀ q, ((awaken : SMonad DetExt Unit) (xws3_S q)).1 = {((), xws3_S q)} := fun q => xwsc_awaken rfl
  refine ⟨xwp_wfNI, xwp_distinct, xws3_pas 0, xws3_pas 1, xws3_joint.2.2, R, xwsev_pre, fun x y hx hy => ?_⟩
  refine scheduleX_rr2 wAagSX ExL.lo R xwp_distinct xwp_cls xwsev_pre (fun u hu v hv u' hu' v' hv' z hz z' hz' => ?_) hx hy
  rw [aw] at hu hv
  rw [show u = ((), xws3_S 0) from hu, xws3_chk] at hu'
  rw [show v = ((), xws3_S 1) from hv, xws3_chk] at hv'
  rw [show u' = ((), xws3_S 0) from hu'] at hz
  rw [show v' = ((), xws3_S 1) from hv'] at hz'
  exact xwsev_sc hz hz'

end

end Fl4Proofs.P4
