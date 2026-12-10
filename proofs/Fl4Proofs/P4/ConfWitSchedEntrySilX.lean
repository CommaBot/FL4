/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the witness of `scheduleX_rr2` in a silent domain**, with a real idle thread (its TCB in
the heap, not runnable). The current domain is hidden and the two runs have **different scheduler actions**: one switches to the hidden
thread `xwp_t2`, the other chooses a new thread and takes the idle one. With domain time 1 both go through `xsev_arm_unary` (`xsev_sw`,
`xsev_scn`). `xwsev_exhausted_pre`: with domain time 0 the same worlds satisfy `sev_PreX` and `dz` has a true antecedent (one state cannot
have both: an exhausted domain takes the lock-step choice).
[S] `1 < numDomains` (only `xwsev_exhausted_pre`; the number of domains is `opaque`). The runs are hypotheses (the `opaque` FPU operations
have no totality law). [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfSchedEntryArmX
import Fl4Proofs.P4.ConfWitSwitchX
import Fl4Proofs.P4.ConfWitSchedTopX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

def xwsev_scH : SchedContext := { xww_sc xwp_t2 with scRefillMax := 1 }
def xwsev_extra : List (ObjRef × KernelObject) := (xwp_s2, .schedContext xwsev_scH 0) :: xww_idleObjs
def xwsev_objs (q : Priority) : List (ObjRef × KernelObject) := xwsev_extra ++ xww_objs q
def xwsev_B (q : Priority) : State DetExt := xww_state (xwsev_objs q)
def xwsev_S (q : Priority) (a : SchedulerAction) (d : Word64) : State DetExt :=
  { xwsev_B q with curThread := idleThreadPtr, curDomain := xwp_hiD, schedulerAction := a, domainTime := d }

theorem xwsev_ok (q : Priority) {p : ObjRef} {ko : KernelObject} (h : (xwsev_B q).kheap p = some ko) : xws_Ok p ko := by
  have m := xww_mem (show (xwsev_objs q).lookup p = some ko from h)
  rcases List.mem_append.mp m with m | m
  swap
  · exact xws_cleanOk (xww_objsOk q _ m)
  rcases List.mem_cons.mp m with e | m
  · cases e
    have b1 : wAagSX.objAbs xwp_t2 = ExL.hi := xwp_hi (by decide)
    have b2 : wAagSX.objAbs xwp_s2 = ExL.hi := xwp_hi (by decide)
    refine xws_cleanOk ⟨?_, trivial⟩
    simp [xww_ObjL, xwsev_scH, xww_sc, defaultSchedContext, b1, b2]
  exact xws_cleanOk (xww_idleOk _ m)

theorem xwsev_pasB (q : Priority) : PasRefined wAagSX (xwsev_B q) := xws_refined (fun _ _ h => xwsev_ok q h) rfl rfl rfl

theorem xwsev_pas (q : Priority) (a : SchedulerAction) (d : Word64) : PasRefined wAagSX (xwsev_S q a d) :=
  PasRefined.of_same (xwsev_pasB q) rfl rfl rfl rfl

theorem xwsev_kI (q : Priority) (a : SchedulerAction) (d : Word64) :
    (xwsev_S q a d).kheap idleThreadPtr = some (.tcb xww_idleTcb) := rfl
theorem xwsev_k2 (q : Priority) (a : SchedulerAction) (d : Word64) :
    (xwsev_S q a d).kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := rfl

theorem xwsev_rel (a a' : SchedulerAction) (d : Word64) :
    SchedEqX wAagSX (xwsev_S 0 a d) (xwsev_S 1 a' d) ∧ AffectsEquivX wAagSX ExL.lo (xwsev_S 0 a d) (xwsev_S 1 a' d) := by
  have ne : (0 : Priority) ≠ 1 := by decide
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have look : ∀ p, p ≠ xwp_t2 → (xwsev_objs 0).lookup p = (xwsev_objs 1).lookup p := fun p hp => by
    have e := xwe_lookup 0 1 [] p hp
    rw [List.append_nil, List.append_nil] at e
    simp only [xwsev_objs, List.lookup_append, e]
  have j : xwe_Joint (xwsev_B 0) (xwsev_B 1) :=
    xwe_joint look (xwsev_pasB 0) (xwsev_pasB 1) (fun e => ne (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e))
  obtain ⟨-, -, r, af, -⟩ := j
  exact ⟨fun _ _ => { r with states := fun d hd => { (r.states d hd) with }, curThread := rfl, curDomain := rfl,
                              schedulerAction := rfl, domainTime := rfl }, fun hc => { (af hc) with }⟩

theorem xwsev_chQ (q : Priority) (a : SchedulerAction) (d : Word64) : ChQX wAagSX ExL.lo (xwsev_S q a d) :=
  ⟨(xwsev_pas q a d).domMap, (fun _ _ _ h => nomatch h), (fun _ h => nomatch h), xwp_silent (p := idleThreadPtr) (by simp [xwp_hiObjs])⟩

theorem xwsev_inv (q : Priority) (a : SchedulerAction) (d : Word64) (ha : ∀ p, a = .switchThread p → p = xwp_t2) :
    AwInvX wAagSX ExL.lo (xwsev_S q a d) := by
  have rq : (xwsev_S q a d).releaseQueue = [] := rfl
  refine ⟨fun t ht => (by rw [rq] at ht; cases ht), by rw [rq]; exact List.Pairwise.nil, (xwsev_pas q a d).domMap,
    fun p hp => ?_, fun t ht => (by rw [rq] at ht; cases ht), fun t x sc hk hsc hr => ?_⟩
  · rw [ha p hp]
    exact ⟨_, xwsev_k2 q a d, rfl⟩
  · have this := (xwsev_ok q (show (xwsev_B q).kheap t = some (.tcb x) from hk)).1
    simp only [xww_ObjL] at this
    have e := this.2.2.2.1 sc hsc
    change SubjectReads wAagSX.policy wAagSX.subject (wAagSX.objAbs t) at hr
    change SubjectReads wAagSX.policy wAagSX.subject (wAagSX.objAbs sc)
    rw [e]
    exact hr

theorem xwsev_pre_of (a a' : SchedulerAction) (d : Word64) (hd : d = 0 → 1 < numDomains) :
    sev_PreX wAagSX ExL.lo (xwsev_S 0 a d) (xwsev_S 1 a' d) := by
  have ir : ∀ (q : Priority) (b : SchedulerAction) (x : Tcb), (xwsev_S q b d).kheap idleThreadPtr = some (.tcb x) →
      runnable x.tcbState = false := fun q b x h => by
    rw [xwsev_kI] at h
    rw [← KernelObject.tcb.inj (Option.some.inj h)]
    rfl
  exact { qs := xwsev_chQ 0 a d, qt := xwsev_chQ 1 a' d, idle := rfl, cds := ⟨_, xwsev_kI 0 a d, Or.inl rfl⟩,
          cdt := ⟨_, xwsev_kI 1 a' d, Or.inl rfl⟩, dz := hd, irs := ir 0 a, irt := ir 1 a' }

/-- **`sev_PreX` with an exhausted domain time**: `dz` is not vacuous here. -/
theorem xwsev_exhausted_pre (h : 1 < numDomains) (a : SchedulerAction) :
    (xwsev_S 0 a 0).domainTime = 0 ∧ sev_PreX wAagSX ExL.lo (xwsev_S 0 a 0) (xwsev_S 1 a 0) :=
  ⟨rfl, xwsev_pre_of a a 0 fun _ => h⟩

abbrev xwsev_s : State DetExt := xwsev_S 0 (.switchThread xwp_t2) 1
abbrev xwsev_t : State DetExt := xwsev_S 1 .chooseNewThread 1

theorem xwsev_armS [X86HwP] {z : Unit × State DetExt}
    (hz : z ∈ (armK (fun _ => pure ()) idleThreadPtr (schedulable idleThreadPtr xwsev_s) (.switchThread xwp_t2) xwsev_s).1) :
    z.2.curThread = xwp_t2 ∧ (∃ x, z.2.kheap xwp_t2 = some (.tcb x) ∧ x.tcbSchedContext = some xwp_s2) ∧ z.2.curSc = xwp_s1 := by
  have ns : schedulable idleThreadPtr xwsev_s = false := xsev_idle (xwsev_kI _ _ _) rfl
  rw [ns] at hz
  have h : z ∈ ((scheduleSwitchThreadBranch xwp_t2 idleThreadPtr false >>= fun _ : Unit => pure () : SMonad DetExt Unit) xwsev_s).1 := hz
  obtain ⟨w, hw, h1⟩ := bind_mem h
  have ez : z = ((), w.2) := h1
  rw [ez]
  obtain ⟨e, he, h⟩ := xss_cases (xwsev_kI 0 _ 1) (xwsev_k2 0 _ 1) hw
  have ee : e = ((), xwsev_s) := by
    unfold NonDet.when at he
    rw [if_neg (show ¬ (false = true) by decide)] at he
    exact pure_mem he
  rw [ee] at h
  have nr : ¬ xssRej idleThreadPtr xww_idleTcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 0) xwsev_s := fun r =>
    r.2 (decide_eq_true (Or.inl fun _ => rfl))
  rcases h with ⟨r, -⟩ | ⟨-, r, -⟩ | ⟨-, -, h⟩
  · exact absurd r nr
  · exact absurd r.1 (by decide)
  unfold xssSwitch at h
  obtain ⟨a, ha, h2⟩ := bind_mem h
  have kp : xwsev_s.kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 0)) := xwsev_k2 _ _ _
  obtain ⟨-, y, hy, ea⟩ := guardedSwitchTo_evalX kp ha
  have ew : w = ((), { a.2 with schedulerAction := .resumeCurThread }) := h2
  obtain ⟨x', kx, scx⟩ := arch_sc kp hy
  have fy := (arch_factsX kp hy).2
  rw [ew, ea]
  exact ⟨rfl, ⟨x', kx, scx⟩, fy.2.1⟩

theorem xwsev_armT {z : Unit × State DetExt}
    (hz : z ∈ (armK (fun _ => pure ()) idleThreadPtr (schedulable idleThreadPtr xwsev_t) .chooseNewThread xwsev_t).1) :
    z.2.curThread = idleThreadPtr ∧ z.2.kheap idleThreadPtr = some (.tcb xww_idleTcb) ∧ z.2.curSc = xwp_s1 := by
  have ns : schedulable idleThreadPtr xwsev_t = false := xsev_idle (xwsev_kI _ _ _) rfl
  rw [ns] at hz
  obtain ⟨e, he, h1⟩ := bind_mem hz
  obtain ⟨f, hf, h2⟩ := bind_mem h1
  have ez : z = f := h2
  have ee : e = ((), xwsev_t) := by
    unfold NonDet.when at he
    rw [if_neg (show ¬ (false = true) by decide)] at he
    exact pure_mem he
  rw [ee] at hf
  rw [ez]
  unfold scheduleChooseNewThread at hf
  obtain ⟨y1, hy1, g1⟩ := bind_mem hf
  have e1 : y1 = (xwsev_t.domainTime, xwsev_t) := hy1
  rw [e1] at g1
  obtain ⟨y2, hy2, g2⟩ := bind_mem g1
  have e2 : y2 = ((), xwsev_t) := by
    unfold NonDet.when at hy2
    rw [if_neg (show ¬ xwsev_t.domainTime = 0 by show (1 : Word64) ≠ 0; decide)] at hy2
    exact pure_mem hy2
  rw [e2] at g2
  obtain ⟨c, hc, g3⟩ := bind_mem g2
  have ex : f = ((), { c.2 with schedulerAction := .resumeCurThread }) := g3
  rcases chooseThread_casesX hc with ⟨-, h⟩ | ⟨hne, -⟩
  swap
  · exact absurd (fun _ => rfl) hne
  obtain ⟨cr, ec⟩ := idle_evalX h
  rw [ex, ec]
  exact ⟨rfl, xwsev_kI 1 .chooseNewThread 1, rfl⟩

/-- **The silent-domain witness of `scheduleX_rr2`.** -/
theorem xwsev_silent_witness [X86HwP] : PasRefined wAagSX xwsev_s ∧ PasRefined wAagSX xwsev_t ∧
    DomSilX wAagSX ExL.lo xwsev_s.curDomain ∧ xwsev_s.domainTime ≠ 0 ∧ xwsev_s.schedulerAction ≠ xwsev_t.schedulerAction ∧
    sev_PreX wAagSX ExL.lo xwsev_s xwsev_t ∧
    ∀ x y : Unit × State DetExt, x ∈ ((schedule : SMonad DetExt Unit) xwsev_s).1 →
      y ∈ ((schedule : SMonad DetExt Unit) xwsev_t).1 → xsev_Out wAagSX ExL.lo x.2 y.2 ∧
      ∃ z z' : State DetExt, x ∈ ((scAndTimer : SMonad DetExt Unit) z).1 ∧ y ∈ ((scAndTimer : SMonad DetExt Unit) z').1 ∧
        z.curThread = xwp_t2 ∧ z'.curThread = idleThreadPtr := by
  have d1 : (1 : Word64) ≠ 0 := by decide
  have R : AwRelX wAagSX ExL.lo xwsev_s xwsev_t :=
    ⟨(xwsev_rel _ _ 1).1, (xwsev_rel _ _ 1).2, rfl, Or.inr xwp_hiSilent,
      xwsev_inv 0 _ 1 (fun p h => by cases h; rfl), xwsev_inv 1 _ 1 (fun p h => by cases h)⟩
  have pre : sev_PreX wAagSX ExL.lo xwsev_s xwsev_t := xwsev_pre_of _ _ 1 fun h => absurd h d1
  have after : ∀ (σ : State DetExt), σ.releaseQueue = [] → σ.domainTime ≠ 0 → ∀ u ∈ ((awaken : SMonad DetExt Unit) σ).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, u' = ((), σ) := fun σ hq hd u hu u' hu' => by
    rw [xwsc_awaken hq] at hu
    rw [show u = ((), σ) from hu, xwsc_chk hd] at hu'
    exact hu'
  have sc : ∀ z z' : Unit × State DetExt,
      z ∈ (armK (fun _ => pure ()) idleThreadPtr (schedulable idleThreadPtr xwsev_s) (.switchThread xwp_t2) xwsev_s).1 →
      z' ∈ (armK (fun _ => pure ()) idleThreadPtr (schedulable idleThreadPtr xwsev_t) .chooseNewThread xwsev_t).1 →
      ScPreX wAagSX ExL.lo z.2 z'.2 := fun z z' hz hz' => by
    obtain ⟨c, ⟨x, k, s⟩, cs⟩ := xwsev_armS hz
    obtain ⟨c', k', cs'⟩ := xwsev_armT hz'
    have sil : ∀ p ∈ xwp_hiObjs, SilentX wAagSX ExL.lo p := fun _ h => xwp_silent h
    have a : z.2.reprogramTimer = true ∨ xwp_s2 ≠ z.2.curSc := Or.inr (by rw [cs]; decide)
    have b : z'.2.reprogramTimer = true ∨ idleScPtr ≠ z'.2.curSc := Or.inr (by rw [cs']; decide)
    refine ⟨x, xww_idleTcb, xwp_s2, idleScPtr, by rw [c]; exact k, by rw [c']; exact k', s, rfl, Or.inr ?_, Or.inl ?_,
      iff_of_true a b⟩
    · rw [c, c']; exact ⟨sil _ (by decide), sil _ (by decide), sil _ (by decide), sil _ (by decide)⟩
    · rw [cs, cs']; exact ⟨xwp_read (by decide), rfl⟩
  refine ⟨xwsev_pas _ _ _, xwsev_pas _ _ _, xwp_hiSilent, d1, fun h => (by cases h), pre, fun x y hx hy => ?_⟩
  refine ⟨scheduleX_rr2 wAagSX ExL.lo R xwp_distinct xwp_cls pre (fun u hu v hv u' hu' v' hv' z hz z' hz' => ?_) hx hy, ?_⟩
  · rw [after xwsev_s rfl d1 u hu u' hu'] at hz
    rw [after xwsev_t rfl d1 v hv v' hv'] at hz'
    exact sc z z' hz hz'
  obtain ⟨a, ha, c, hc, h⟩ := schedule_split hx
  obtain ⟨b, hb, d, hdd, h'⟩ := schedule_split hy
  rw [after xwsev_s rfl d1 a ha c hc] at h
  rw [after xwsev_t rfl d1 b hb d hdd] at h'
  obtain ⟨z, hz, hxz⟩ := xsev_armK_split h
  obtain ⟨z', hz', hyz⟩ := xsev_armK_split h'
  exact ⟨z.2, z'.2, hxz, hyz, (xwsev_armS hz).1, (xwsev_armT hz').1⟩

end

end Fl4Proofs.P4
