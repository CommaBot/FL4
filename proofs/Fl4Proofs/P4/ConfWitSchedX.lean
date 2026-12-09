/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1: the scheduler witness**.
On the witness pairs `σX 0` / `σX 1` and `σXi 0` / `σXi 1` (`ConfWitEquivX`): `AwInvX` of each state, `AwRelX`, `SchedRelX`
(the entry of `awaken`, `checkDomainTime`, `activateThread`), and the three actually run: each has exactly the one result
"unchanged", so the exit states differ (`s' ≠ t'`) and the exit relations come from the proved theorems.
No [J]/[P]/[W]; all hypotheses of the theorems used are discharged here.
-/
import Fl4Proofs.P4.ConfWitEquivX
import Fl4Proofs.P4.ConfSchedActX
import Fl4Proofs.P4.ConfSchedAwakenX3
import Fl4Proofs.P4.ConfSchedChkX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- Every witness state satisfies the single-state loop invariant (empty release queue, local objects). -/
theorem xwsc_inv {objs : List (ObjRef × KernelObject)} (h : ∀ x ∈ objs, xww_ObjL wAagSX x.1 x.2) :
    AwInvX wAagSX ExL.lo (xww_state (Z := DetExt) objs) := by
  have rq : (xww_state (Z := DetExt) objs).releaseQueue = [] := rfl
  have sa : (xww_state (Z := DetExt) objs).schedulerAction = .resumeCurThread := rfl
  refine ⟨?_, ?_, fun p x hk => ?_, ?_, ?_, fun t x sc hk hsc hr => ?_⟩
  · intro t ht; rw [rq] at ht; cases ht
  · rw [rq]; exact List.Pairwise.nil
  · exact (h _ (xww_mem hk)).1
  · intro p hp; rw [sa] at hp; cases hp
  · intro t ht; rw [rq] at ht; cases ht
  · have := (h _ (xww_mem hk))
    simp only [xww_ObjL] at this
    have e := this.2.2.2.1 sc hsc
    change SubjectReads wAagSX.policy wAagSX.subject (wAagSX.objAbs t) at hr
    change SubjectReads wAagSX.policy wAagSX.subject (wAagSX.objAbs sc)
    rw [e]; exact hr

/-- The objects of the witness tables are local. -/
theorem xwsc_objs (q : Priority) : ∀ x ∈ xww_objs q, xww_ObjL wAagSX x.1 x.2 := fun x hx => (xww_objsOk q x hx).1
theorem xwsc_objsI (q : Priority) : ∀ x ∈ xww_objs q ++ xww_idleObjs, xww_ObjL wAagSX x.1 x.2 := fun x hx =>
  match List.mem_append.1 hx with
  | .inl h => (xww_objsOk q x h).1
  | .inr h => (xww_idleOk x h).1

theorem xwsc_awRel {a b : List (ObjRef × KernelObject)} (hj : xwe_Joint (xww_state (Z := DetExt) a) (xww_state b))
    (ha : ∀ x ∈ a, xww_ObjL wAagSX x.1 x.2) (hb : ∀ x ∈ b, xww_ObjL wAagSX x.1 x.2) :
    AwRelX wAagSX ExL.lo (xww_state (Z := DetExt) a) (xww_state b) :=
  ⟨hj.2.2.2.2.2.1, hj.2.2.2.1, rfl, Or.inl rfl, xwsc_inv ha, xwsc_inv hb⟩

/-- **`awaken` on an empty release queue** has the one result "unchanged". -/
theorem xwsc_awaken {σ : State DetExt} (hq : σ.releaseQueue = []) : ((awaken : SMonad DetExt Unit) σ).1 = {((), σ)} := by
  ext x
  unfold awaken
  constructor
  · intro hx
    change NonDet.WhileResults _ _ () σ x at hx
    cases hx with
    | done h => rfl
    | step hc _ _ => exact absurd hc (cond_nil hq)
  · intro hx
    have : x = ((), σ) := hx
    subst this
    exact NonDet.WhileResults.done (cond_nil hq)

/-- **`checkDomainTime` with time left** has the one result "unchanged". -/
theorem xwsc_chk {σ : State DetExt} (hd : σ.domainTime ≠ 0) : ((checkDomainTime : SMonad DetExt Unit) σ).1 = {((), σ)} := by
  have e : isCurDomainExpired σ = false := by
    simp only [isCurDomainExpired, decide_eq_false_iff_not]
    exact fun h => hd h.2
  ext x
  unfold checkDomainTime
  simp [bind, NonDet.bind, NonDet.gets, NonDet.when, NonDet.pure, e]

/-- **`activateThread` of a running thread** returns only "unchanged". -/
theorem xwsc_act {σ : State DetExt} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hy : x.tcbYieldTo = none)
    (hs : x.tcbState = .running) {r : Unit × State DetExt} (hr : r ∈ ((activateThread : SMonad DetExt Unit) σ).1) : r.2 = σ := by
  rw [activate_evalX hk hy hr, if_neg (by rw [hs]; intro h; cases h)]

theorem xwsc_threadGet_ex {α : Type} {f : Tcb → α} {p : ObjRef} {σ : State DetExt} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) :
    (f x, σ) ∈ ((threadGet f p : SMonad DetExt α) σ).1 := by
  unfold threadGet
  refine ⟨(x, σ), ?_, rfl⟩
  show (x, σ) ∈ ((NonDet.getsThe (getTcb p)) σ).1
  simp [NonDet.getsThe, NonDet.assertOpt, getTcb_someX hk]
  rfl

/-- **`activateThread` of a running thread really runs**: "unchanged" is a result. -/
theorem xwsc_act_ex {σ : State DetExt} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hy : x.tcbYieldTo = none)
    (hs : x.tcbState = .running) : ((), σ) ∈ ((activateThread : SMonad DetExt Unit) σ).1 := by
  unfold activateThread
  refine ⟨(σ.curThread, σ), rfl, ?_⟩
  refine ⟨(x.tcbYieldTo, σ), xwsc_threadGet_ex hk, ?_⟩
  refine ⟨((), σ), ?_, ?_⟩
  · simp [hy, NonDet.when, NonDet.pure]
  · refine ⟨(x.tcbState, σ), xwsc_threadGet_ex hk, ?_⟩
    simp only [hs]
    rfl

/-- **The scheduler witness.** On a pair of witness states (`lo` current, hidden thread differing): `AwRelX`, and the three
phases of `schedule`'s entry actually run, each with the one result "unchanged", with the theorem's exit relation and `s' ≠ t'`. -/
structure XwscOut (s t : State DetExt) : Prop where
  rel : AwRelX wAagSX ExL.lo s t
  ne : s ≠ t
  awaken : (∃ x, x ∈ ((awaken : SMonad DetExt Unit) s).1) ∧ (∃ y, y ∈ ((awaken : SMonad DetExt Unit) t).1) ∧
    ∀ x y, x ∈ ((awaken : SMonad DetExt Unit) s).1 → y ∈ ((awaken : SMonad DetExt Unit) t).1 →
      AwRelX wAagSX ExL.lo x.2 y.2 ∧ x.2 ≠ y.2
  chk : (∃ x, x ∈ ((checkDomainTime : SMonad DetExt Unit) s).1) ∧ (∃ y, y ∈ ((checkDomainTime : SMonad DetExt Unit) t).1) ∧
    ∀ x y, x ∈ ((checkDomainTime : SMonad DetExt Unit) s).1 → y ∈ ((checkDomainTime : SMonad DetExt Unit) t).1 →
      SchedRelX wAagSX ExL.lo x.2 y.2 ∧ x.2 ≠ y.2
  act : (∃ x, x ∈ ((activateThread : SMonad DetExt Unit) s).1) ∧ (∃ y, y ∈ ((activateThread : SMonad DetExt Unit) t).1) ∧
    ∀ x y, x ∈ ((activateThread : SMonad DetExt Unit) s).1 → y ∈ ((activateThread : SMonad DetExt Unit) t).1 →
      SchedEqX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧ x.2 ≠ y.2

theorem xwsc_nsw (objs : List (ObjRef × KernelObject)) (p : ObjRef) :
    ¬ (xww_state (Z := DetExt) objs).schedulerAction = .switchThread p := fun h => by
  cases (show SchedulerAction.resumeCurThread = .switchThread p from h)

theorem xwsc_out {a b : List (ObjRef × KernelObject)} (hj : xwe_Joint (xww_state (Z := DetExt) a) (xww_state b))
    (ha : ∀ x ∈ a, xww_ObjL wAagSX x.1 x.2) (hb : ∀ x ∈ b, xww_ObjL wAagSX x.1 x.2)
    (hka : a.lookup xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)))
    (hkb : b.lookup xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0))) :
    XwscOut (xww_state a) (xww_state b) := by
  have R := xwsc_awRel hj ha hb
  have NE := hj.2.2.2.2.2.2
  have kA : (xww_state (Z := DetExt) a).kheap (xww_state (Z := DetExt) a).curThread = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := hka
  have kB : (xww_state (Z := DetExt) b).kheap (xww_state (Z := DetExt) b).curThread = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := hkb
  have rA : (xww_state (Z := DetExt) a).releaseQueue = [] := rfl
  have rB : (xww_state (Z := DetExt) b).releaseQueue = [] := rfl
  have dA : (xww_state (Z := DetExt) a).domainTime ≠ 0 := by
    change (15 : BitVec 64) ≠ 0
    decide
  have dB : (xww_state (Z := DetExt) b).domainTime ≠ 0 := by
    change (15 : BitVec 64) ≠ 0
    decide
  have hy : (xww_tcb xwp_loD xwp_n1 xwp_s1 0).tcbYieldTo = none := rfl
  have hr : (xww_tcb xwp_loD xwp_n1 xwp_s1 0).tcbState = .running := rfl
  refine ⟨R, NE, ⟨⟨((), _), by rw [xwsc_awaken rA]; rfl⟩, ⟨((), _), by rw [xwsc_awaken rB]; rfl⟩, ?_⟩,
    ⟨⟨((), _), by rw [xwsc_chk dA]; rfl⟩, ⟨((), _), by rw [xwsc_chk dB]; rfl⟩, ?_⟩,
    ⟨⟨_, xwsc_act_ex kA hy hr⟩, ⟨_, xwsc_act_ex kB hy hr⟩, ?_⟩⟩
  · intro x y hx hy'
    have rr := awaken_rrX wAagSX ExL.lo R xwp_distinct hx hy'
    rw [xwsc_awaken rA] at hx
    rw [xwsc_awaken rB] at hy'
    have ex : x = ((), xww_state a) := hx
    have ey : y = ((), xww_state b) := hy'
    subst ex; subst ey
    exact ⟨rr, NE⟩
  · intro x y hx hy'
    have rr := checkDomainTime_rrX wAagSX ExL.lo R.toSchedRel R.hs.dom R.ht.dom xwp_distinct (fun p h => absurd h (xwsc_nsw a p))
      (fun p _ _ h _ _ => absurd h (xwsc_nsw a p)) hx hy'
    rw [xwsc_chk dA] at hx
    rw [xwsc_chk dB] at hy'
    have ex : x = ((), xww_state a) := hx
    have ey : y = ((), xww_state b) := hy'
    subst ex; subst ey
    exact ⟨rr, NE⟩
  · intro x y hx hy'
    have cr : wAagSX.canRead xwp_t1 := xwp_read (by decide)
    have rr := activateThread_rrX wAagSX ExL.lo R.eq R.aff kA kB hy hy
      (Or.inl ⟨rfl, rfl, cr, fun sc h => by
        have e : sc = xwp_s1 := (Option.some.inj h).symm
        subst e; exact xwp_read (by decide)⟩) hx hy'
    have ex := xwsc_act kA hy hr hx
    have ey := xwsc_act kB hy hr hy'
    rw [ex, ey] at rr
    rw [ex, ey]
    exact ⟨rr.1, rr.2.1, NE⟩

/-- The witness: `PolicyWfNI`, distinct domains, and the two pairs. -/
theorem xwsc_witness : PolicyWfNI wAagSX ∧ wAagSX.DomainsDistinct ∧
    (PasRefined wAagSX (σX (Z := DetExt) 0) ∧ PasRefined wAagSX (σX (Z := DetExt) 1) ∧ XwscOut (σX 0) (σX 1)) ∧
    (PasRefined wAagSX (σXi (Z := DetExt) 0) ∧ PasRefined wAagSX (σXi (Z := DetExt) 1) ∧ XwscOut (σXi 0) (σXi 1)) := by
  have q : (0 : Priority) ≠ 1 := by decide
  obtain ⟨_, _, j0, j1⟩ := xwe_witness
  refine ⟨xwp_wfNI, xwp_distinct, ⟨xww_refined 0, xww_refined 1, ?_⟩, ⟨xww_refinedI 0, xww_refinedI 1, ?_⟩⟩
  · exact xwsc_out j0 (xwsc_objs 0) (xwsc_objs 1) rfl rfl
  · exact xwsc_out j1 (xwsc_objsI 0) (xwsc_objsI 1) rfl rfl

end

end Fl4Proofs.P4
