/-
P3 (aarch64, A64-P3 Stage 3, Lift 2a): **`SInvXA ∧ SIdleA ∧ SActA` across the spec's wake of a notification waiter**
(`LoopInvA.wakeA`): `set_thread_state running`, the badge register, then `specWakeTail` (`maybe_donate_sc`,
`possible_switch_to`, the sporadic check). New steps on the spec definitions (the style of `P3/ReplyRemoveInvA`):

* `LoopInvA.relGrow`, `tcbReleaseEnqueue_stepA`, `postpone_stepA`: the release queue grows by a TCB;
* **`schedContextResume_stepA`**: a resumed SC's thread is postponed (the preservation lemma the donation needs);
* `maybeDonateSc_stepA`: `donate_stepA` (an SC that is not `idle_sc_ptr`) then the resume.

No named premise. New module.
-/
import Fl4ProofsA64.P3.ReplyRemoveInvA
import Fl4ProofsA64.P3.Stage3SigSchedValidA
import Fl4ProofsA64.P3.NtfnWakeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

noncomputable section

/-- The release queue grows by TCBs (and the timer flag changes). -/
theorem LoopInvA.relGrow {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {q : List ObjRef} {b : Bool}
    (hq : ∀ y ∈ q, ∃ x, σ.kheap y = some (.tcb x)) :
    LoopInvA { σ with releaseQueue := q, reprogramTimer := b } m n :=
  ⟨{ h.sinv with rls := hq, irqN := SpecIrqA.of_eq h.sinv.irqN rfl rfl }, h.sidle.congr rfl rfl (BitVec.le_refl _),
    h.sact.congr rfl rfl rfl rfl⟩

/-- A schedulable thread is a TCB. -/
theorem schedulable_tcbA {σ : State Unit} {y : ObjRef} (hs : schedulable y σ = true) :
    ∃ x, σ.kheap y = some (.tcb x) := by
  unfold schedulable at hs
  simp only [decide_eq_true_eq] at hs
  have h1 := hs.1
  cases hk : σ.kheap y with
  | none => simp [optPred, optMapSome, optMap, tcbsOfKh, hk] at h1
  | some o =>
    cases o with
    | tcb x => exact ⟨x, rfl⟩
    | _ => simp [optPred, optMapSome, optMap, tcbsOfKh, tcbOf, hk] at h1

/-- **`tcb_release_enqueue`** of a TCB. -/
theorem tcbReleaseEnqueue_stepA {m : McState} {n : Nat} (t : ObjRef) {σ : State Unit} (h : LoopInvA σ m n)
    (ht : ∃ x, σ.kheap t = some (.tcb x)) {r : Unit × State Unit}
    (hr : r ∈ (tcbReleaseEnqueue (Z := Unit) t σ).1) : RStepA m n σ r.2 := by
  unfold tcbReleaseEnqueue at hr
  obtain ⟨qs, hqs, hr⟩ := eqPres_mem (PresR.gets _) hr
  have eqs : qs = σ.releaseQueue := congrArg Prod.fst (show (qs, σ) = (σ.releaseQueue, σ) from hqs)
  obtain ⟨u1, h1, hr⟩ := mem_bindA.1 hr
  unfold readyTimesAppend at h1
  obtain ⟨hσ1, hmem⟩ := orderedInsert_spec _ _ _ _ h1
  obtain ⟨u2, h2, hr⟩ := mem_bindA.1 hr
  have e2 : u2 = ((), { u1.2 with releaseQueue := u1.1 }) := h2
  have e3 : ∃ b, r.2 = { σ with releaseQueue := u1.1, reprogramTimer := b } := by
    unfold NonDet.when at hr
    split_ifs at hr
    · have : r = ((), { u2.2 with reprogramTimer := true }) := hr
      refine ⟨true, ?_⟩
      rw [this, e2]
      show ({ u1.2 with releaseQueue := u1.1, reprogramTimer := true } : State Unit) = _
      rw [hσ1]
    · have : r = u2 := hr
      refine ⟨σ.reprogramTimer, ?_⟩
      rw [this, e2]
      show ({ u1.2 with releaseQueue := u1.1 } : State Unit) = _
      rw [hσ1]
  obtain ⟨b, e3⟩ := e3
  have hq : ∀ y ∈ u1.1, ∃ x, σ.kheap y = some (.tcb x) := by
    intro y hy
    rcases hmem y hy with e | e
    · subst e; exact ht
    · rw [eqs] at e
      exact h.sinv.rls y e
  rw [e3]
  exact ⟨h.relGrow hq, id, rfl, rfl, fun _ x hx => ⟨x, hx, rfl⟩, fun _ x _ hx => ⟨x, hx, rfl⟩⟩

/-- **`postpone`** of an SC whose thread is a TCB. -/
theorem postpone_stepA {m : McState} {n : Nat} (p : ObjRef) {σ : State Unit} (h : LoopInvA σ m n)
    (hS : ∀ y k t', σ.kheap p = some (.schedContext y k) → y.scTcb = some t' → ∃ x, σ.kheap t' = some (.tcb x))
    {r : Unit × State Unit} (hr : r ∈ (postpone (Z := Unit) p σ).1) : RStepA m n σ r.2 := by
  unfold postpone at hr
  have hgp : PresR (@Eq (State Unit)) (getScObjRef (Z := Unit) SchedContext.scTcb p) := by
    unfold getScObjRef
    refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
    eqpres
  obtain ⟨tcbOpt, hg, hr⟩ := eqPres_mem hgp hr
  obtain ⟨tp, htp, hr⟩ := eqPres_mem (PresR.assertOpt tcbOpt) hr
  have etp : tcbOpt = some tp := by
    have : (tp, σ) ∈ (NonDet.assertOpt tcbOpt σ).1 := htp
    cases tcbOpt with
    | none => exact absurd this (Set.notMem_empty _)
    | some a => exact congrArg some (congrArg Prod.fst (show (tp, σ) = (a, σ) from this)).symm
  have hex : ∃ x, σ.kheap tp = some (.tcb x) := by
    unfold getScObjRef at hg
    obtain ⟨sc, hsc, hg'⟩ := eqPres_mem (getSchedContext_eqPres p) hg
    obtain ⟨-, k, hk⟩ := getSchedContext_mem hsc
    have e : tcbOpt = sc.scTcb := congrArg Prod.fst (show (tcbOpt, σ) = (sc.scTcb, σ) from hg')
    exact hS sc k tp hk (e.symm.trans etp)
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  have A := tcbSchedDeq_stepA tp h ha
  obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
  obtain ⟨x, hx⟩ := hex
  obtain ⟨y, hy, -⟩ := A.st tp x hx
  have B := tcbReleaseEnqueue_stepA tp A.inv ⟨y, hy⟩ hb
  have C : RStepA m n b.2 r.2 := by
    have er : r = ((), { b.2 with reprogramTimer := true }) := hr
    rw [er]
    exact ⟨B.inv.refK ⟨rfl, fun _ => .same _, id⟩, id, rfl, rfl, fun _ x hx => ⟨x, hx, rfl⟩, fun _ x _ hx => ⟨x, hx, rfl⟩⟩
  exact A.trans (B.trans C)

/-- **`sched_context_resume`**. -/
theorem schedContextResume_stepA {m : McState} {n : Nat} (p : ObjRef) {σ : State Unit} (h : LoopInvA σ m n)
    {r : Unit × State Unit} (hr : r ∈ (schedContextResume (Z := Unit) p σ).1) : RStepA m n σ r.2 := by
  unfold schedContextResume at hr
  obtain ⟨sc, hsc, hr⟩ := eqPres_mem (getSchedContext_eqPres p) hr
  obtain ⟨-, k, hk⟩ := getSchedContext_mem hsc
  obtain ⟨tp, htp, hr⟩ := eqPres_mem (PresR.assertOpt sc.scTcb) hr
  have etp : sc.scTcb = some tp := by
    have : (tp, σ) ∈ (NonDet.assertOpt sc.scTcb σ).1 := htp
    cases e : sc.scTcb with
    | none => rw [e] at this; exact absurd this (Set.notMem_empty _)
    | some a =>
      rw [e] at this
      exact congrArg some (congrArg Prod.fst (show (tp, σ) = (a, σ) from this)).symm
  obtain ⟨sched, hs, hr⟩ := eqPres_mem (PresR.gets _) hr
  have es : sched = schedulable tp σ := congrArg Prod.fst (show (sched, σ) = (schedulable tp σ, σ) from hs)
  have refl : r = ((), σ) → RStepA m n σ r.2 := fun e => by rw [e]; exact RStepA.refl h
  unfold NonDet.when at hr
  split_ifs at hr with hsch
  · obtain ⟨ts, -, hr⟩ := eqPres_mem (threadGet_eqPres _ tp) hr
    obtain ⟨ready, -, hr⟩ := eqPres_mem (getScRefillReady_eqPres p) hr
    obtain ⟨suff, -, hr⟩ := eqPres_mem (getScRefillSufficient_eqPres p 0) hr
    split_ifs at hr with hc
    · obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ tp) hr
      obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ tp) hr
      obtain ⟨q, -, hr⟩ := eqPres_mem (by unfold getTcbQueue; eqpres : PresR (@Eq (State Unit))
        (getTcbQueue (Z := Unit) d pr)) hr
      obtain ⟨-, -, hr⟩ := eqPres_mem (PresR.assert _) hr
      refine postpone_stepA p h (fun y k' t' hy ht' => ?_) hr
      rw [hk] at hy
      cases hy
      rw [etp] at ht'
      cases ht'
      exact schedulable_tcbA (by rw [← es]; exact hsch)
    · exact refl hr
  · exact refl hr

theorem getNtfnObjRef_eqA {σ : State Unit} {np : ObjRef} {y : Notification} (hk : σ.kheap np = some (.notification y))
    (f : Notification → Option ObjRef) : getNtfnObjRef (Z := Unit) f np σ = ({(f y, σ)}, False) := by
  unfold getNtfnObjRef getSkObjRef
  show (getNotification np >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hk)]
  rfl

/-- **`maybe_donate_sc`** of a thread that is not idle, from a notification whose SC is not `idle_sc_ptr`. -/
theorem maybeDonateSc_stepA {m : McState} {n : Nat} (t np : ObjRef) {σ : State Unit} (h : LoopInvA σ m n)
    (ht : t ≠ σ.idleThread) {y : Notification} (hkn : σ.kheap np = some (.notification y))
    (hsc : ∀ sc, y.ntfnSc = some sc → sc ≠ idleScPtr)
    {r : Unit × State Unit} (hr : r ∈ (maybeDonateSc (Z := Unit) t np σ).1) : RStepA m n σ r.2 := by
  unfold maybeDonateSc at hr
  obtain ⟨scOpt, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have refl : r = ((), σ) → RStepA m n σ r.2 := fun e => by rw [e]; exact RStepA.refl h
  unfold NonDet.when at hr
  split_ifs at hr with h0
  · rw [nd_bind_one' (getNtfnObjRef_eqA hkn _)] at hr
    rcases e : y.ntfnSc with _ | scPtr
    · rw [e] at hr
      exact refl hr
    · rw [e] at hr
      have hp := hsc scPtr e
      simp only [NonDet.maybeM] at hr
      have hgs : PresR (@Eq (State Unit)) (getScObjRef (Z := Unit) SchedContext.scTcb scPtr) := by
        unfold getScObjRef
        refine PresR.bind (getSchedContext_eqPres scPtr) (fun _ => ?_)
        eqpres
      obtain ⟨fo, hfo, hr⟩ := eqPres_mem hgs hr
      split_ifs at hr with h1
      · obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
        have D := donate_stepA h hp ht hu
        exact D.trans (schedContextResume_stepA scPtr D.inv hr)
      · exact refl hr
  · exact refl hr

set_option maxHeartbeats 2000000 in
/-- **The three invariants across the spec's wake of a notification waiter** (module docstring). -/
theorem LoopInvA.wakeA {σ1 : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ1 m n) {np d : ObjRef}
    {y : Notification} {xd : Tcb} (hkn : σ1.kheap np = some (.notification y))
    (hsc : ∀ sc, y.ntfnSc = some sc → sc ≠ idleScPtr) (hkd : σ1.kheap d = some (.tcb xd))
    (hst : ∃ o, xd.tcbState = .blockedOnNotification o) (badge : Word)
    {r : Unit × State Unit} (hr : r ∈ (specWake d np badge σ1).1) : LoopInvA r.2 m n := by
  obtain ⟨o, hs⟩ := hst
  rw [specWake_eq hkd] at hr
  have tcur : d ≠ σ1.curThread := fun e => by
    obtain ⟨z, hz, hz'⟩ := h.sact.f2
    rw [← e, hkd] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rw [hs] at hz'
    simp at hz'
  have tidle : d ≠ σ1.idleThread := fun e => by
    obtain ⟨z, hz, hz'⟩ := h.sinv.idleTcb
    rw [← e, hkd] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rw [hs] at hz'
    cases hz'
  have tidles : ∀ c < n, m.idleThreadOf c ≠ d := fun c hc e => by
    obtain ⟨z, hz, hz'⟩ := h.sidle.f3 c hc
    rw [e, hkd] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rw [hs] at hz'
    cases hz'
  have eact : stsAct (updK σ1 d (.tcb { xd with tcbState := .running })) d = stUpdA σ1 d xd .running := by
    unfold stsAct
    rw [if_neg (fun h => tcur h.1)]
    rfl
  rw [eact] at hr
  have h2 : LoopInvA (stUpdA σ1 d xd .running) m n :=
    { sinv := h.sinv.restartA hkd tidle rfl (fun e => by cases e)
      sidle := h.sidle.stUpdA hkd tidles
      sact :=
        { f1 := fun u e => h.sact.f1 u e
          f2 := by
            obtain ⟨z, hz, hz'⟩ := h.sact.f2
            exact ⟨z, (Function.update_of_ne tcur.symm _ _).trans hz, hz'⟩ } }
  have hx2 : (stUpdA σ1 d xd .running).kheap d = some (.tcb { xd with tcbState := .running }) :=
    Function.update_self _ _ _
  have R3 : RefK (stUpdA σ1 d xd .running)
      (updK (stUpdA σ1 d xd .running) d (.tcb (setReg { xd with tcbState := .running } badge_register badge))) := by
    refine ⟨rfl, fun q => ?_, fun g => g.updA d _ fun _ _ _ e => by cases e⟩
    show RefObjA ((stUpdA σ1 d xd .running).kheap q) (Function.update (stUpdA σ1 d xd .running).kheap d _ q)
    by_cases e : q = d
    · subst e
      rw [Function.update_self, hx2]
      exact .tcb _ _ ⟨rfl, rfl, rfl, rfl⟩
    · rw [Function.update_of_ne e]; exact .same _
  have h3 := h2.refK R3
  set σ3 := updK (stUpdA σ1 d xd .running) d (.tcb (setReg { xd with tcbState := .running } badge_register badge))
    with hσ3
  have nd : np ≠ d := fun e => by rw [e, hkd] at hkn; cases hkn
  have hk3 : σ3.kheap np = some (.notification y) := by
    show Function.update (stUpdA σ1 d xd .running).kheap d _ np = _
    rw [Function.update_of_ne nd]
    exact (Function.update_of_ne nd _ _).trans hkn
  have hkd3 : σ3.kheap d = some (.tcb (setReg { xd with tcbState := .running } badge_register badge)) :=
    Function.update_self _ _ _
  have cur3 : σ3.curThread = σ1.curThread := rfl
  have idle3 : σ3.idleThread = σ1.idleThread := rfl
  unfold specWakeTail at hr
  obtain ⟨u1, hu1, hr⟩ := mem_bindA.1 hr
  have D := maybeDonateSc_stepA d np h3 (by rw [idle3]; exact tidle) hk3 hsc hu1
  obtain ⟨sched, hsd, hr⟩ := eqPres_mem (PresR.gets _) hr
  obtain ⟨u2, hu2, hr⟩ := mem_bindA.1 hr
  have K2 : LoopInvA u2.2 m n := by
    unfold NonDet.when at hu2
    split_ifs at hu2 with hsch
    · obtain ⟨x3, hx3, e3⟩ := D.st d _ hkd3
      have ok : EnqOkA u1.2 m n d := by
        refine ⟨by rw [D.cur, cur3]; exact tcur, fun c hc e => ?_, x3, hx3, by rw [e3]; rfl⟩
        obtain ⟨z, hz, hz'⟩ := D.inv.sidle.f3 c hc
        rw [e, hx3] at hz
        have := KernelObject.tcb.inj (Option.some.inj hz)
        subst this
        rw [e3] at hz'
        cases hz'
      exact (LoopInvA.possibleSwitch D.inv ok (by rw [D.idle, idle3]; exact tidle) hu2).1
    · have : u2 = ((), u1.2) := hu2
      rw [this]; exact D.inv
  obtain ⟨scopt, -, hr⟩ := eqPres_mem (threadGet_eqPres _ d) hr
  exact K2.refK (ifCondRefillUnblockCheck_refK _ _ _ _ r hr)

end

end Fl4ProofsA64.P3
