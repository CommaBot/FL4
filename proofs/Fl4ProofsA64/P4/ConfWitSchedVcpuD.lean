/-
P4 (DESIGN.md §9), confidentiality **C10-V5 witnesses, slice D0 (`ConfWitSchedVcpuD`)**: the premises and hooks of `scheduleV_rr`, jointly,
on the world of slice A with the active linked VCPU `6` (`schedule_rr`'s `ArmPreF` is false there). The path is `resumeCurThread` with nothing
to wake or reprogram: `schedule` has the entry state itself as an outcome and switches no VCPU. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitSchedVcpuC2
import Fl4ProofsA64.P4.ConfSchedSwV2

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

/-- The entry state: thread `1` current in `loD`, its VCPU `6` current and active. -/
abbrev c10s_D (q : Priority) : State DetExt := c10s_W loD 1 (some (6, true)) q

theorem c10s_D7 (q : Priority) : (c10s_D q).kheap 7 = some (.schedContext scT 0) := by
  simp [c10s_W, c10s_S, wvcS, sT, tmF, u0, updK_kheap, Function.update_apply]

theorem c10s_Dawake (q : Priority) {x : Unit × State DetExt} (hx : x ∈ ((awaken : SMonad DetExt Unit) (c10s_D q)).1) : x = ((), c10s_D q) :=
  (whileLoop_stop (cond_nil rfl)).1 hx

theorem c10s_Dlive (q : Priority) : isCurDomainExpired (c10s_D q) = false :=
  decide_eq_false fun h => absurd (show maxTime = 0 from h.2) (by decide)

theorem c10s_Dinv (q : Priority) : AwInv wAagS ExL.lo (c10s_D q) where
  rqOk _ h := absurd h (List.not_mem_nil)
  sorted := List.Pairwise.nil
  dom := (c10s_ref _ _ _ _).domMap
  swDom _ h := (nomatch h)
  cls _ h := absurd h (List.not_mem_nil)
  scRead t x sc hk hs _ := by
    rcases c10s_obj hk with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    · cases hs; exact canRead_lo (Or.inr rfl)
    · cases hs

theorem c10s_Dsch (q : Priority) : schedulable 1 (c10s_D q) = true := by
  have h1 : (c10s_D q).kheap 1#64 = some (.tcb tLk) := (c10s_k _ _ _ _).1
  have h7 : (c10s_D q).kheap 7#64 = some (.schedContext scT 0) := c10s_D7 q
  have hr : (1#64 : ObjRef) ∉ (c10s_D q).releaseQueue := List.not_mem_nil
  unfold schedulable
  simp [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4SpecA64.tcbOf, Fl4SpecA64.scOf, h1, h7, hr, tLk, tLo, tcbF, runnable, scActive, scT, activeSc]

theorem c10s_Dq (q : Priority) : ChQV wAagS ExL.lo (c10s_D q) where
  dom := (c10s_ref _ _ _ _).domMap
  qdom _ _ _ h := absurd h (List.not_mem_nil)
  v := c10s_schedV (c10s_invLo q)
  fpu := c10s_fpuDom _ _ _ _
  idle := silentI

theorem c10s_Darm (q q' : Priority) : ArmPreFV wAagS ExL.lo (c10s_D q) (c10s_D q') where
  ct := Or.inl ⟨rfl, Or.inl (canRead_lo (Or.inl rfl))⟩
  qs := c10s_Dq q
  qt := c10s_Dq q'
  idle := rfl
  vr := c10s_vrel _ _ _ _ _
  cur := ⟨tLk, tLk, (c10s_k _ _ _ _).1, (c10s_k _ _ _ _).1,
    Or.inl ⟨canRead_lo (Or.inl rfl), (c10s_Dsch q).trans (c10s_Dsch q').symm, rfl⟩⟩
  bb := (c10s_Dsch q).trans (c10s_Dsch q').symm
  cds := ⟨tLk, (c10s_k _ _ _ _).1, Or.inr rfl⟩
  cdt := ⟨tLk, (c10s_k _ _ _ _).1, Or.inr rfl⟩
  sw _ h := (nomatch h)
  swt _ h := (nomatch h)
  nz h := absurd rfl (h.elim id fun ⟨_, h⟩ => (nomatch h))
  diff h := absurd rfl h

/-- `scAndTimer` with the thread's own context current and nothing to reprogram leaves the entry state. -/
theorem c10s_DscT (q : Priority) : ((), c10s_D q) ∈ ((scAndTimer : SMonad DetExt Unit) (c10s_D q)).1 := by
  have hk : (c10s_D q).kheap 1 = some (.tcb tLk) := (c10s_k _ _ _ _).1
  have sw : ((), c10s_D q) ∈ ((switchSchedContext : SMonad DetExt Unit) (c10s_D q)).1 := by
    unfold switchSchedContext
    refine bm ⟨(7, c10s_D q), Set.mem_singleton _, bm ⟨(1, c10s_D q), Set.mem_singleton _, ?_⟩⟩
    refine bm ⟨(some 7, c10s_D q), show _ ∈ ((getTcbObjRef Tcb.tcbSchedContext 1 : SMonad DetExt _) (c10s_D q)).1 by
      rw [getTcbObjRef_eq hk]; exact Set.mem_singleton _, ?_⟩
    refine bm ⟨(7, c10s_D q), Set.mem_singleton _, bm ⟨(scT, c10s_D q), gSc_mem (c10s_D7 q), ?_⟩⟩
    refine bm ⟨((), c10s_D q), ?_, bm ⟨(false, c10s_D q), Set.mem_singleton _, bm ⟨((), c10s_D q), ?_, ?_⟩⟩⟩
    · unfold NonDet.when
      rw [if_neg (show ¬ ((7 : ObjRef) ≠ 7) from not_not.mpr rfl)]
      exact Set.mem_singleton _
    · exact Set.mem_singleton _
    · exact Set.mem_singleton _
  unfold scAndTimer
  exact bm ⟨((), c10s_D q), sw, bm ⟨(false, c10s_D q), Set.mem_singleton _, Set.mem_singleton _⟩⟩

theorem c10s_Dsched (q : Priority) : ((), c10s_D q) ∈ ((schedule : SMonad DetExt Unit) (c10s_D q)).1 := by
  unfold schedule
  refine bm ⟨((), c10s_D q), (whileLoop_stop (cond_nil rfl)).2 rfl, bm ⟨((), c10s_D q), chk_mem' (c10s_Dlive q), ?_⟩⟩
  refine bm ⟨(1, c10s_D q), Set.mem_singleton _, bm ⟨(schedulable 1 (c10s_D q), c10s_D q), Set.mem_singleton _, ?_⟩⟩
  exact bm ⟨(.resumeCurThread, c10s_D q), Set.mem_singleton _, c10s_DscT q⟩

/-- **`scheduleV_rr` is not vacuous**: all its premises and hooks hold together on a pair with the active linked VCPU `6`, where `ArmPreF`
(the VCPU-free `schedule_rr`) is false; both runs have an outcome and the outcomes differ. -/
theorem c10s_schedule_witness {q q' : Priority} (hne : q ≠ q') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (c10s_D q) ∧ PasRefined wAagS (c10s_D q') ∧ c10s_D q ≠ c10s_D q' ∧
    (c10s_D q).archState.armCurrentVcpu = some (6, true) ∧ (c10s_D q').archState.armCurrentVcpu = some (6, true) ∧
    ¬ ArmPreF wAagS ExL.lo (c10s_D q) (c10s_D q') ∧
    ∃ x ∈ ((schedule : SMonad DetExt Unit) (c10s_D q)).1, ∃ y ∈ ((schedule : SMonad DetExt Unit) (c10s_D q')).1,
      SchedEq wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ CtOut wAagS ExL.lo x.2.curThread y.2.curThread ∧ x.2 ≠ y.2 := by
  have P := c10s_pair loD 1 (some (6, true)) hne
  have R : AwRel wAagS ExL.lo (c10s_D q) (c10s_D q') := ⟨P.1.sched, P.2.1, rfl, Or.inl rfl, c10s_Dinv q, c10s_Dinv q'⟩
  have r := scheduleV_rr wAagS ExL.lo R c10s_distinct hcls_w
    (fun u hu v hv => by
      obtain rfl := c10s_Dawake q hu
      obtain rfl := c10s_Dawake q' hv
      exact ⟨(c10s_ref _ _ _ _).domMap, (c10s_ref _ _ _ _).domMap, fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩)
    (fun u hu v hv u' hu' v' hv' => by
      obtain rfl := c10s_Dawake q hu
      obtain rfl := c10s_Dawake q' hv
      obtain rfl := chk_out (c10s_Dlive q) hu'
      obtain rfl := chk_out (c10s_Dlive q') hv'
      exact c10s_Darm q q')
    (fun u hu v hv u' hu' v' hv' z hz z' hz' => by
      obtain rfl := c10s_Dawake q hu
      obtain rfl := c10s_Dawake q' hv
      obtain rfl := chk_out (c10s_Dlive q) hu'
      obtain rfl := chk_out (c10s_Dlive q') hv'
      obtain rfl := Set.mem_singleton_iff.mp hz
      obtain rfl := Set.mem_singleton_iff.mp hz'
      exact ⟨tLk, tLk, 7, 7, (c10s_k _ _ _ _).1, (c10s_k _ _ _ _).1, rfl, rfl,
        Or.inl ⟨rfl, canRead_lo (Or.inl rfl), canRead_lo (Or.inr rfl)⟩, Or.inl ⟨canRead_lo (Or.inr rfl), rfl⟩, Iff.rfl⟩)
    (c10s_Dsched q) (c10s_Dsched q')
  refine ⟨wAagS_wfNI, c10s_ref _ _ _ _, c10s_ref _ _ _ _, P.2.2, rfl, rfl, fun h => ?_,
    _, c10s_Dsched q, _, c10s_Dsched q', r.1, r.2.1, r.2.2.2.2, P.2.2⟩
  exact absurd (show some ((6 : ObjRef), true) = none from h.qs.sw.1) (Option.some_ne_none _)

/-- **A real VCPU switch under `scnV_rr`**: with empty ready queues `scheduleChooseNewThread` picks the idle thread and disables VCPU `6`. -/
theorem c10s_scn_witness {q q' : Priority} (hne : q ≠ q') :
    ∃ x ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) (c10s_D q)).1,
    ∃ y ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) (c10s_D q')).1,
      x.2.archState.armCurrentVcpu = some (6, false) ∧ y.2.archState.armCurrentVcpu = some (6, false) ∧
      SchedEq wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ CtOut wAagS ExL.lo x.2.curThread y.2.curThread ∧ x.2 ≠ y.2 := by
  have run : ∀ p, ∃ x ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) (c10s_D p)).1,
      x.2.archState.armCurrentVcpu = some (6, false) ∧ ∃ t, x.2.kheap 3 = some (.tcb t) ∧ t.tcbPriority = p := fun p => by
    obtain ⟨y, hy, yc, y3⟩ := c10s_exIdle (w := 6) (by decide) (q := p) (s := c10s_D p)
      ⟨c10s_ref _ _ _ _, (c10s_k _ _ _ _).2.1, ⟨vLk, (c10s_k _ _ _ _).2.2.1, rfl⟩, rfl, rfl⟩
    refine ⟨((), { y.2 with curThread := idleThreadPtr, schedulerAction := .resumeCurThread }), ?_, yc, y3⟩
    unfold scheduleChooseNewThread
    refine bm ⟨((c10s_D p).domainTime, c10s_D p), Set.mem_singleton _, bm ⟨((), c10s_D p), ?_, ?_⟩⟩
    · unfold NonDet.when
      rw [if_neg (show (c10s_D p).domainTime ≠ 0 from (show maxTime ≠ 0 by decide))]
      exact Set.mem_singleton _
    refine bm ⟨((), { y.2 with curThread := idleThreadPtr }), ?_, Set.mem_singleton _⟩
    unfold chooseThread
    refine bm ⟨(loD, c10s_D p), Set.mem_singleton _, bm ⟨((c10s_D p).readyQueues loD, c10s_D p), Set.mem_singleton _, ?_⟩⟩
    dsimp only
    rw [if_pos (show ∀ prio, (c10s_D p).readyQueues loD prio = [] from fun _ => rfl)]
    unfold switchToIdleThread
    exact bm ⟨(idleThreadPtr, c10s_D p), Set.mem_singleton _, bm ⟨y, hy, Set.mem_singleton _⟩⟩
  obtain ⟨x, hx, xc, x3⟩ := run q
  obtain ⟨y, hy, yc, y3⟩ := run q'
  have P := c10s_pair loD 1 (some (6, true)) hne
  have r := scnV_rr wAagS ExL.lo P.1.sched P.2.1 (c10s_Dq q).toChInV (c10s_Dq q').toChInV (c10s_vrel _ _ _ _ _) c10s_distinct hcls_w rfl hx hy
  exact ⟨x, hx, y, hy, xc, yc, r.1, r.2.1, r.2.2.1, c10s_ne3 hne x3 y3⟩

end

end Fl4ProofsA64.P4
