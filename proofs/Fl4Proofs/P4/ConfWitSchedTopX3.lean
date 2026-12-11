/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2g: the domain-switch witness, part 3 (`schedule_eq_rrX` instantiated)**. On the worlds
`xsd_st false` / `xsd_st true` every premise of `schedule_eq_rrX` holds: `schedule` expires the low domain, enters the high domain and switches
to the hidden thread `xwp_t2`, and the FPU owner before the timer step is `some xwp_t2` in one run and `none` in the other.
Named premises: [P] `X86HwP`; [S] `1 < numDomains` (the configuration has more than one domain, otherwise no domain expires). The runs are the
hypotheses `x ∈ …`, `y ∈ …`: the `opaque` FPU operations have no totality law, so non-emptiness is [P] (as in `ConfWitArchSwX`).
-/
import Fl4Proofs.P4.ConfWitSchedTopX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- The state after `checkDomainTime`. -/
def xsd_cs (b : Bool) : State DetExt := { xsd_st b with reprogramTimer := true, schedulerAction := .chooseNewThread }

theorem xsd_chk (hnd : 1 < numDomains) (b : Bool) :
    ((checkDomainTime : SMonad DetExt Unit) (xsd_st b)).1 = {((), xsd_cs b)} := by
  have e : isCurDomainExpired (xsd_st b) = true := by
    simp only [isCurDomainExpired, decide_eq_true_iff]
    exact ⟨hnd, rfl⟩
  have a : (xsd_st b).schedulerAction = .resumeCurThread := rfl
  ext x
  unfold checkDomainTime rescheduleRequired setSchedulerAction
  simp [bind, pure, NonDet.bind, NonDet.gets, NonDet.when, NonDet.pure, NonDet.modify, e, a, xsd_cs]

theorem xsd_sched : schedulable xwp_t1 (xsd_cs false) = schedulable xwp_t1 (xsd_cs true) := by
  refine schedulable_agreeX (aag := wAagSX) (s := xsd_st false) (t := xsd_st true) xsd_joint.1 (xwp_read (by decide)) (fun x sc hk hsc => ?_)
  have e : x = xww_tcb xwp_loD xwp_n1 xwp_s1 0 := KernelObject.tcb.inj (Option.some.inj (hk.symm.trans (xsd_k1 false)))
  rw [e] at hsc
  have e' : sc = xwp_s1 := (Option.some.inj hsc).symm
  rw [e']; exact xwp_read (by decide)

theorem xsd_chQ (b : Bool) : ChQX wAagSX ExL.lo (xsd_cs b) := by
  have i : SilentX wAagSX ExL.lo idleThreadPtr := xwp_silent (by simp [xwp_hiObjs])
  exact ⟨xsd_dom b, xsd_qdom b, xsd_fpu b, i⟩

theorem xsd_enq {b bs : Bool} {e : Unit × State DetExt}
    (he : e ∈ ((NonDet.when (bs = true) (tcbSchedAction tcbSchedEnqueue xwp_t1) : SMonad DetExt Unit) (xsd_cs b)).1) :
    e.2 = xsd_cs b ∨ e.2 = rqMap (xsd_cs b) xwp_loD 0 (tcbSchedEnqueue xwp_t1) := by
  rcases when_memS he with ⟨-, h⟩ | ⟨-, h⟩
  · have k : (xsd_cs b).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := xsd_k1 b
    rw [tcbSchedAction_eqZ tcbSchedEnqueue k] at h
    have : e = ((), rqMap (xsd_cs b) xwp_loD 0 (tcbSchedEnqueue xwp_t1)) := h
    exact Or.inr (by rw [this])
  · exact Or.inl (by rw [h])

/-- The `chooseNewThread` arm from `xsd_cs b`: the hidden thread is picked, and its FPU flag decides the owner. -/
theorem xsd_arm [X86HwP] {b bs : Bool} {e f : Unit × State DetExt}
    (he : e ∈ ((NonDet.when (bs = true) (tcbSchedAction tcbSchedEnqueue xwp_t1) : SMonad DetExt Unit) (xsd_cs b)).1)
    (hf : f ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) e.2).1) :
    (f.2.curThread = xwp_t2 ∧ (∃ xs, f.2.kheap xwp_t2 = some (.tcb xs) ∧ xs.tcbSchedContext = some xwp_s2) ∧
      f.2.curDomain = xwp_hiD ∧ f.2.archState.x64CurrentFpuOwner = (if b then none else some xwp_t2)) ∧
    e.2.curSc = xwp_s1 ∧ e.2.domainTime = 0 := by
  have F : e.2.domainTime = 0 ∧ DomKeyX e.2 = (xsd_dl, 0, 0) ∧ e.2.archState.x64CurrentFpuOwner = none ∧
      e.2.kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) ∧ (∀ p, e.2.readyQueues xwp_hiD p = if p = 0 then [xwp_t2] else []) ∧
      e.2.curSc = xwp_s1 := by
    have q : ∀ p, (xsd_cs b).readyQueues xwp_hiD p = if p = 0 then [xwp_t2] else [] := fun p => by
      show xsd_rq xwp_hiD p = _
      simp [xsd_rq]
    have k : (xsd_cs b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := xsd_k2 b
    rcases xsd_enq he with h | h
    · rw [h]; exact ⟨rfl, rfl, rfl, k, q, rfl⟩
    · rw [h]
      refine ⟨rfl, rfl, rfl, k, fun p => ?_, rfl⟩
      unfold rqMap
      rw [rqUpd_eq]
      dsimp only
      rw [if_neg (fun c => xsd_hi_ne c.1)]
      exact q p
  obtain ⟨hz, hdk, ho, hk, hq, hsc⟩ := F
  obtain ⟨c1, c2, c3, c4⟩ := scn_wit hz hdk ho hk (x := xaw_t2 0 b) rfl hq hf
  refine ⟨⟨c1, c2, c3, ?_⟩, hsc, hz⟩
  rw [c4]
  cases b <;> simp [xaw_t2]

/-- **The domain-switch witness of `schedule`.** -/
theorem xsd_witness [X86HwP] (hnd : 1 < numDomains) :
    PolicyWfNI wAagSX ∧ wAagSX.DomainsDistinct ∧ PasRefined wAagSX (xsd_st false) ∧ PasRefined wAagSX (xsd_st true) ∧
    xsd_st false ≠ xsd_st true ∧ AwRelX wAagSX ExL.lo (xsd_st false) (xsd_st true) ∧
    ∀ x y : Unit × State DetExt, x ∈ ((schedule : SMonad DetExt Unit) (xsd_st false)).1 →
      y ∈ ((schedule : SMonad DetExt Unit) (xsd_st true)).1 →
      (SchedEqX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧ x.2.schedulerAction = .resumeCurThread ∧
        y.2.schedulerAction = .resumeCurThread ∧ CtOutX wAagSX ExL.lo x.2.curThread y.2.curThread) ∧
      x.2.curThread = xwp_t2 ∧ y.2.curThread = xwp_t2 ∧
      ∃ z z' : State DetExt, x ∈ ((scAndTimer : SMonad DetExt Unit) z).1 ∧ y ∈ ((scAndTimer : SMonad DetExt Unit) z').1 ∧
        z.curDomain = xwp_hiD ∧ z'.curDomain = xwp_hiD ∧
        z.archState.x64CurrentFpuOwner = some xwp_t2 ∧ z'.archState.x64CurrentFpuOwner = none := by
  have R := xsd_awRel
  have aw : ∀ b, ((awaken : SMonad DetExt Unit) (xsd_st b)).1 = {((), xsd_st b)} := fun b => xwsc_awaken rfl
  have nsw : ∀ b p, (xsd_st b).schedulerAction ≠ .switchThread p := fun b p h => by
    cases (show SchedulerAction.resumeCurThread = .switchThread p from h)
  have chk := xsd_chk hnd
  have RC : SchedRelX wAagSX ExL.lo (xsd_cs false) (xsd_cs true) :=
    checkDomainTime_rrX wAagSX ExL.lo R.toSchedRel (xsd_dom false) (xsd_dom true) xwp_distinct
      (fun p h => absurd h (nsw false p)) (fun p _ _ h _ _ => absurd h (nsw false p))
      (x := ((), xsd_cs false)) (y := ((), xsd_cs true)) (by rw [chk]; rfl) (by rw [chk]; rfl)
  have cr : wAagSX.canRead xwp_t1 := xwp_read (by decide)
  have k1 : ∀ b, (xsd_cs b).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := xsd_k1
  have cur : (wAagSX.canRead xwp_t1 ∧ schedulable xwp_t1 (xsd_cs false) = schedulable xwp_t1 (xsd_cs true) ∧
      xww_tcb xwp_loD xwp_n1 xwp_s1 0 = xww_tcb xwp_loD xwp_n1 xwp_s1 0) ∨ SilentX wAagSX ExL.lo xwp_t1 :=
    Or.inl ⟨cr, xsd_sched, rfl⟩
  have hChk : ∀ u ∈ ((awaken : SMonad DetExt Unit) (xsd_st false)).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) (xsd_st true)).1,
      ChkPreX wAagSX ExL.lo u.2 v.2 := fun u hu v hv => by
    rw [aw] at hu hv
    rw [show u = ((), xsd_st false) from hu, show v = ((), xsd_st true) from hv]
    exact ⟨xsd_dom false, xsd_dom true, fun p h => absurd h (nsw false p), fun p _ _ h _ _ => absurd h (nsw false p)⟩
  have after : ∀ u ∈ ((awaken : SMonad DetExt Unit) (xsd_st false)).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) (xsd_st true)).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      u' = ((), xsd_cs false) ∧ v' = ((), xsd_cs true) := fun u hu v hv u' hu' v' hv' => by
    rw [aw] at hu hv
    rw [show u = ((), xsd_st false) from hu, chk] at hu'
    rw [show v = ((), xsd_st true) from hv, chk] at hv'
    exact ⟨hu', hv'⟩
  have hArm : ∀ u ∈ ((awaken : SMonad DetExt Unit) (xsd_st false)).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) (xsd_st true)).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ArmPreX wAagSX ExL.lo u'.2 v'.2 := fun u hu v hv u' hu' v' hv' => by
    obtain ⟨e1, e2⟩ := after u hu v hv u' hu' v' hv'
    rw [e1, e2]
    exact { act := rfl, nsw := fun p h => (by cases (show SchedulerAction.chooseNewThread = .switchThread p from h)),
            ct := Or.inl ⟨rfl, Or.inl cr⟩, qs := xsd_chQ false, qt := xsd_chQ true, idle := rfl,
            cur := ⟨_, _, k1 false, k1 true, cur⟩ }
  /- The two arms together: what `scAndTimer` starts from. -/
  have arms : ∀ {bs bt : Bool} {e e' f g : Unit × State DetExt}, bs = schedulable xwp_t1 (xsd_cs false) →
      bt = schedulable xwp_t1 (xsd_cs true) →
      e ∈ ((NonDet.when (bs = true) (tcbSchedAction tcbSchedEnqueue xwp_t1) : SMonad DetExt Unit) (xsd_cs false)).1 →
      e' ∈ ((NonDet.when (bt = true) (tcbSchedAction tcbSchedEnqueue xwp_t1) : SMonad DetExt Unit) (xsd_cs true)).1 →
      f ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) e.2).1 → g ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) e'.2).1 →
      ScPreX wAagSX ExL.lo f.2 g.2 := by
    intro bs bt e e' f g hbs hbt he he' hf hg
    obtain ⟨⟨c1, ⟨xs, k, p⟩, -, -⟩, sc1, dt1⟩ := xsd_arm he hf
    obtain ⟨⟨d1, ⟨xt, k', p'⟩, -, -⟩, sc2, dt2⟩ := xsd_arm he' hg
    obtain ⟨a, af, q1, q2, i1, i2⟩ := enq_rrX wAagSX ExL.lo tcbSchedEnqueue (fun _ _ _ hz => enq_sub hz) RC.eq RC.aff
      (xsd_chQ false) (xsd_chQ true) xwp_distinct (k1 false) (k1 true) (bs := bs) (bt := bt)
      (Or.inl ⟨cr, by rw [hbs, hbt]; exact xsd_sched, rfl⟩) he he'
    obtain ⟨-, -, -, -, -, s1, s2, -, -, r1, r2⟩ := scn_rrX wAagSX ExL.lo a af q1.toChInX q2.toChInX xwp_distinct xwp_cls
      (by rw [i1, i2]; rfl) hf hg
    have st : SilentX wAagSX ExL.lo xwp_t2 := xwp_silent (by simp [xwp_hiObjs])
    have ss : SilentX wAagSX ExL.lo xwp_s2 := xwp_silent (by simp [xwp_hiObjs])
    refine ⟨xs, xt, xwp_s2, xwp_s2, by rw [c1]; exact k, by rw [d1]; exact k', p, p', Or.inr ?_, Or.inl ?_, ?_⟩
    · rw [c1, d1]; exact ⟨st, st, ss, ss⟩
    · rw [s1, s2, sc1, sc2]; exact ⟨xwp_read (by decide), rfl⟩
    · rw [if_pos dt1] at r1
      rw [if_pos dt2] at r2
      exact iff_of_true (Or.inl r1) (Or.inl r2)
  have hSc : ∀ u ∈ ((awaken : SMonad DetExt Unit) (xsd_st false)).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) (xsd_st true)).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1,
      ScPreX wAagSX ExL.lo z.2 z'.2 := fun u hu v hv u' hu' v' hv' z hz z' hz' => by
    obtain ⟨e1, e2⟩ := after u hu v hv u' hu' v' hv'
    rw [e1] at hz
    rw [e2] at hz'
    have h : z ∈ ((NonDet.when (schedulable xwp_t1 (xsd_cs false) = true) (tcbSchedAction tcbSchedEnqueue xwp_t1) >>=
        fun _ => (scheduleChooseNewThread >>= fun _ : Unit => pure ()) : SMonad DetExt Unit) (xsd_cs false)).1 := hz
    have h' : z' ∈ ((NonDet.when (schedulable xwp_t1 (xsd_cs true) = true) (tcbSchedAction tcbSchedEnqueue xwp_t1) >>=
        fun _ => (scheduleChooseNewThread >>= fun _ : Unit => pure ()) : SMonad DetExt Unit) (xsd_cs true)).1 := hz'
    obtain ⟨e, he, h1⟩ := bind_mem h
    obtain ⟨f, hf, h2⟩ := bind_mem h1
    obtain ⟨e', he', h1'⟩ := bind_mem h'
    obtain ⟨g, hg, h2'⟩ := bind_mem h1'
    have ez : z = ((), f.2) := h2
    have ez' : z' = ((), g.2) := h2'
    rw [ez, ez']
    exact arms rfl rfl he he' hf hg
  refine ⟨xwp_wfNI, xwp_distinct, xsd_refined false, xsd_refined true, xsd_ne, R, fun x y hx hy => ?_⟩
  refine ⟨schedule_eq_rrX wAagSX ExL.lo R xwp_distinct xwp_cls hChk hArm hSc hx hy, ?_⟩
  obtain ⟨a, ha, c, hc, h⟩ := schedule_split hx
  obtain ⟨a', ha', c', hc', h'⟩ := schedule_split hy
  obtain ⟨e1, e2⟩ := after a ha a' ha' c hc c' hc'
  rw [e1] at h
  rw [e2] at h'
  have m : x ∈ ((NonDet.when (schedulable xwp_t1 (xsd_cs false) = true) (tcbSchedAction tcbSchedEnqueue xwp_t1) >>=
      fun _ => (scheduleChooseNewThread >>= fun _ : Unit => scAndTimer) : SMonad DetExt Unit) (xsd_cs false)).1 := h
  have m' : y ∈ ((NonDet.when (schedulable xwp_t1 (xsd_cs true) = true) (tcbSchedAction tcbSchedEnqueue xwp_t1) >>=
      fun _ => (scheduleChooseNewThread >>= fun _ : Unit => scAndTimer) : SMonad DetExt Unit) (xsd_cs true)).1 := h'
  obtain ⟨e, he, h1⟩ := bind_mem m
  obtain ⟨f, hf, h2⟩ := bind_mem h1
  obtain ⟨e', he', h1'⟩ := bind_mem m'
  obtain ⟨g, hg, h2'⟩ := bind_mem h1'
  obtain ⟨⟨c1, -, d1, o1⟩, -, -⟩ := xsd_arm he hf
  obtain ⟨⟨c2, -, d2, o2⟩, -, -⟩ := xsd_arm he' hg
  obtain ⟨xs, xt, scp, scp', p1, p2, p3, p4, p5, p6, p7⟩ := arms rfl rfl he he' hf hg
  obtain ⟨f1, f2, -⟩ := choose_arm_rrX wAagSX ExL.lo RC.eq RC.aff (xsd_chQ false) (xsd_chQ true) xwp_distinct xwp_cls rfl
    (k1 false) (k1 true) cur he he' hf hg
  obtain ⟨-, -, t1, t2, -, -⟩ := scAndTimer_rr wAagSX ExL.lo f1 f2 p1 p2 p3 p4 p5 p6 p7 h2 h2'
  exact ⟨t1.trans c1, t2.trans c2, f.2, g.2, h2, h2', d1, d2, o1, o2⟩

end

end Fl4Proofs.P4
