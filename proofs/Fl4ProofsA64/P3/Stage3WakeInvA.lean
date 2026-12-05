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

/-- The release queue grows by runnable TCBs that either are queued already or are no owner of the current SC with time
consumed (record edit #8b-C2, item 11; the timer flag changes). -/
theorem LoopInvA.relGrow {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {q : List ObjRef} {b : Bool}
    (hq : ∀ y ∈ q, y ∈ σ.releaseQueue ∨ ∃ x, σ.kheap y = some (.tcb x) ∧ runnable x.tcbState = true ∧
      (x.tcbSchedContext = some σ.curSc → σ.consumedTime = 0)) :
    LoopInvA { σ with releaseQueue := q, reprogramTimer := b } m n :=
  ⟨{ h.sinv with
      rls := fun y hy => (hq y hy).elim (h.sinv.rls y) (fun h0 => by obtain ⟨x, hx, -⟩ := h0; exact ⟨x, hx⟩)
      rlsRun := fun y hy => (hq y hy).elim (h.sinv.rlsRun y) (fun h0 => by
        obtain ⟨x, hx, hr, -⟩ := h0
        exact ⟨x, hx, hr⟩)
      zc := fun t x hx e hr => (hq t hr).elim (fun h0 => h.sinv.zc t x hx e h0) (fun h0 => by
        obtain ⟨x', hx', -, hz⟩ := h0
        have := KernelObject.tcb.inj (Option.some.inj (hx.symm.trans hx'))
        subst this
        exact hz e)
      irqN := SpecIrqA.of_eq h.sinv.irqN rfl rfl }, h.sidle.congr rfl rfl (BitVec.le_refl _),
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
    (ht : ∃ x, σ.kheap t = some (.tcb x) ∧ runnable x.tcbState = true ∧
      (x.tcbSchedContext = some σ.curSc → σ.consumedTime = 0)) {r : Unit × State Unit}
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
  have hq : ∀ y ∈ u1.1, y ∈ σ.releaseQueue ∨ ∃ x, σ.kheap y = some (.tcb x) ∧ runnable x.tcbState = true ∧
      (x.tcbSchedContext = some σ.curSc → σ.consumedTime = 0) := by
    intro y hy
    rcases hmem y hy with e | e
    · subst e; exact Or.inr ht
    · rw [eqs] at e
      exact Or.inl e
  rw [e3]
  exact ⟨h.relGrow hq, id, rfl, rfl, fun _ x hx => ⟨x, hx, rfl⟩, fun _ x _ hx => ⟨x, hx, rfl, rfl, rfl⟩, rfl⟩

/-- **`postpone`** of an SC whose thread is a TCB. -/
theorem postpone_stepA {m : McState} {n : Nat} (p : ObjRef) {σ : State Unit} (h : LoopInvA σ m n)
    (hS : ∀ y k t', σ.kheap p = some (.schedContext y k) → y.scTcb = some t' → ∃ x, σ.kheap t' = some (.tcb x) ∧
      runnable x.tcbState = true ∧ (x.tcbSchedContext = some σ.curSc → σ.consumedTime = 0))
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
  have hex : ∃ x, σ.kheap tp = some (.tcb x) ∧ runnable x.tcbState = true ∧
      (x.tcbSchedContext = some σ.curSc → σ.consumedTime = 0) := by
    unfold getScObjRef at hg
    obtain ⟨sc, hsc, hg'⟩ := eqPres_mem (getSchedContext_eqPres p) hg
    obtain ⟨-, k, hk⟩ := getSchedContext_mem hsc
    have e : tcbOpt = sc.scTcb := congrArg Prod.fst (show (tcbOpt, σ) = (sc.scTcb, σ) from hg')
    exact hS sc k tp hk (e.symm.trans etp)
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  have A := tcbSchedDeq_stepA tp h ha
  obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
  obtain ⟨x, hx, hrun, hz⟩ := hex
  have rA := tcbSchedDeq_rlA tp ha
  have B := tcbReleaseEnqueue_stepA tp A.inv ⟨x, by rw [rA.2.2.2]; exact hx, hrun,
    by rw [rA.2.2.1, rA.2.1]; exact hz⟩ hb
  have C : RStepA m n b.2 r.2 := by
    have er : r = ((), { b.2 with reprogramTimer := true }) := hr
    rw [er]
    exact ⟨B.inv.refK ⟨rfl, fun _ => .same _, id⟩, id, rfl, rfl, fun _ x hx => ⟨x, hx, rfl⟩, fun _ x _ hx => ⟨x, hx, rfl, rfl, rfl⟩, rfl⟩
  exact A.trans (B.trans C)

/-- **`sched_context_resume`**, the current SC's sufficiency asked only when it is the resumed SC with time consumed
(Lift 3d ConfigureFlags: there `commit_time` has zeroed the consumed time). -/
theorem schedContextResume_stepZA {m : McState} {n : Nat} (p : ObjRef) {σ : State Unit} (h : LoopInvA σ m n)
    (hsuf : σ.consumedTime ≠ 0 → p = σ.curSc → ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) →
      scActive y = true → refillSufficient 0 (refillHd y) = true)
    (hsym : ∀ y k t', σ.kheap p = some (.schedContext y k) → y.scTcb = some t' →
      ∀ x, σ.kheap t' = some (.tcb x) → x.tcbSchedContext = some p)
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
    obtain ⟨ready, hrd, hr⟩ := eqPres_mem (getScRefillReady_eqPres p) hr
    obtain ⟨suff, hsf, hr⟩ := eqPres_mem (getScRefillSufficient_eqPres p 0) hr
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
      have hsch' : schedulable tp σ = true := by rw [← es]; exact hsch
      obtain ⟨x, hx⟩ := schedulable_tcbA hsch'
      refine ⟨x, hx, (Sched.schedulable_partsA hsch').1 x hx, fun hs => ?_⟩
      obtain ⟨-, hact, hnot⟩ := hc
      have hp : p = σ.curSc := by
        have := hsym sc k tp hk etp x hx
        rw [this] at hs
        exact Option.some.inj hs
      by_contra hne
      have hne0 : sc.scRefills ≠ [] := h.sinv.rpos p sc k hk hact
      have hrdy := h.sinv.curScReady hne sc k (by rw [← hp]; exact hk) hact
      have hsu := hsuf hne hp sc k (by rw [← hp]; exact hk) hact
      rw [getScRefillReady_eqA hk hne0] at hrd
      rw [getScRefillSufficient_eqA hk hne0] at hsf
      have e1 : ready = refillReady σ.curTime (refillHd sc) := congrArg Prod.fst (Set.mem_singleton_iff.1 hrd)
      have e2 : suff = refillSufficient 0 (refillHd sc) := congrArg Prod.fst (Set.mem_singleton_iff.1 hsf)
      exact hnot ⟨by rw [e1]; exact hrdy, by rw [e2]; exact hsu⟩
    · exact refl hr
  · exact refl hr

/-- **`sched_context_resume`**. -/
theorem schedContextResume_stepA {m : McState} {n : Nat} (p : ObjRef) {σ : State Unit} (h : LoopInvA σ m n)
    (hsuf : p = σ.curSc → ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → scActive y = true →
      refillSufficient 0 (refillHd y) = true)
    (hsym : ∀ y k t', σ.kheap p = some (.schedContext y k) → y.scTcb = some t' →
      ∀ x, σ.kheap t' = some (.tcb x) → x.tcbSchedContext = some p)
    {r : Unit × State Unit} (hr : r ∈ (schedContextResume (Z := Unit) p σ).1) : RStepA m n σ r.2 :=
  schedContextResume_stepZA p h (fun _ hp => hsuf hp) hsym hr

theorem getNtfnObjRef_eqA {σ : State Unit} {np : ObjRef} {y : Notification} (hk : σ.kheap np = some (.notification y))
    (f : Notification → Option ObjRef) : getNtfnObjRef (Z := Unit) f np σ = ({(f y, σ)}, False) := by
  unfold getNtfnObjRef getSkObjRef
  show (getNotification np >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hk)]
  rfl

/-- **`maybe_donate_sc`** of a thread that is not idle, from a notification whose SC is not `idle_sc_ptr`. -/
theorem maybeDonateSc_stepA {m : McState} {n : Nat} (t np : ObjRef) {σ : State Unit} (h : LoopInvA σ m n)
    (ht : t ≠ σ.idleThread) {y : Notification} (hkn : σ.kheap np = some (.notification y))
    (hsc : ∀ sc, y.ntfnSc = some sc → sc ≠ idleScPtr) (hnr : t ∉ σ.releaseQueue)
    (hsuf : y.ntfnSc = some σ.curSc → ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → scActive y = true →
      refillSufficient 0 (refillHd y) = true)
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
        have D := donate_stepA h hp ht hnr hu
        refine D.1.trans (schedContextResume_stepA scPtr D.1.inv (fun hpc y' k' hy' a => ?_) (fun y' k' t' hy' hs' x' hx' => ?_) hr)
        · obtain ⟨x0, k0, hx0⟩ := h.sinv.curSc
          obtain ⟨y0, hy0, -, er, em⟩ := D.1.sc σ.curSc x0 k0 hx0
          rw [D.1.csc, hy0] at hy'
          have e12 := Option.some.inj hy'
          injection e12 with e1 e2
          subst e1
          have a0 : scActive x0 = true := by unfold scActive at a ⊢; rw [← em]; exact a
          have := hsuf (by rw [e, hpc, D.1.csc]) x0 k0 hx0 a0
          unfold refillHd at this ⊢
          rw [er]; exact this
        · obtain ⟨xd, hxd, hxs⟩ := D.2.1
          have := D.2.2 y' k' hy'
          rw [this] at hs'
          have e := Option.some.inj hs'
          subst e
          rw [hxd] at hx'
          have := KernelObject.tcb.inj (Option.some.inj hx')
          subst this
          exact hxs
      · exact refl hr
  · exact refl hr

set_option maxHeartbeats 2000000 in
/-- **The three invariants across the spec's wake of a notification waiter** (module docstring). -/
theorem LoopInvA.wakeGenA {σ1 : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ1 m n) {np d : ObjRef}
    {y : Notification} {xd : Tcb} (hkn : σ1.kheap np = some (.notification y))
    (hsc : ∀ sc, y.ntfnSc = some sc → sc ≠ idleScPtr) (hkd : σ1.kheap d = some (.tcb xd))
    (hs : runnable xd.tcbState = false) (hfn : xd.tcbFault = none) (tcur : d ≠ σ1.curThread)
    (tidle : d ≠ σ1.idleThread) (tidles : ∀ c < n, m.idleThreadOf c ≠ d) (badge : Word)
    (hsuf : ∀ y k, σ1.kheap σ1.curSc = some (.schedContext y k) → scActive y = true →
      refillSufficient 0 (refillHd y) = true)
    {r : Unit × State Unit} (hr : r ∈ (specWake d np badge σ1).1) : LoopInvA r.2 m n := by
  rw [specWake_eq hkd] at hr
  have eact : stsAct (updK σ1 d (.tcb { xd with tcbState := .running })) d = stUpdA σ1 d xd .running := by
    unfold stsAct
    rw [if_neg (fun h => tcur h.1)]
    rfl
  rw [eact] at hr
  have h2 : LoopInvA (stUpdA σ1 d xd .running) m n :=
    { sinv := h.sinv.restartA hkd tidle rfl (fun e => by cases e)
          hfn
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
    refine ⟨rfl, fun q => ?_, fun g => g.updNs d _ fun _ _ e => by cases e⟩
    show RefObjA ((stUpdA σ1 d xd .running).kheap q) (Function.update (stUpdA σ1 d xd .running).kheap d _ q)
    by_cases e : q = d
    · subst e
      rw [Function.update_self, hx2]
      exact .tcb _ _ ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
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
  have hnr3 : d ∉ σ3.releaseQueue := fun hq => by
    obtain ⟨z, hz, hr0⟩ := h.sinv.rlsRun d hq
    rw [hkd] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rw [hs] at hr0
    cases hr0
  have hsuf3 : y.ntfnSc = some σ3.curSc → ∀ y k, σ3.kheap σ3.curSc = some (.schedContext y k) → scActive y = true →
      refillSufficient 0 (refillHd y) = true := fun hyn y' k' hy' a => by
    obtain ⟨x0, k0, hx0⟩ := h.sinv.curSc
    have ne : σ1.curSc ≠ d := fun e => by rw [e, hkd] at hx0; cases hx0
    have e3 : σ3.kheap σ1.curSc = σ1.kheap σ1.curSc := by
      show Function.update (stUpdA σ1 d xd .running).kheap d _ σ1.curSc = _
      rw [Function.update_of_ne ne]
      exact Function.update_of_ne ne _ _
    exact hsuf y' k' (by rw [← e3]; exact hy') a
  have D := maybeDonateSc_stepA d np h3 (by rw [idle3]; exact tidle) hk3 hsc hnr3 hsuf3 hu1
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


set_option maxHeartbeats 2000000 in
/-- **The three invariants across the spec's wake of a notification waiter** (module docstring). -/
theorem LoopInvA.wakeA {σ1 : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ1 m n) {np d : ObjRef}
    {y : Notification} {xd : Tcb} (hkn : σ1.kheap np = some (.notification y))
    (hsc : ∀ sc, y.ntfnSc = some sc → sc ≠ idleScPtr) (hkd : σ1.kheap d = some (.tcb xd))
    (hst : ∃ o, xd.tcbState = .blockedOnNotification o) (badge : Word)
    (hsuf : ∀ y k, σ1.kheap σ1.curSc = some (.schedContext y k) → scActive y = true →
      refillSufficient 0 (refillHd y) = true)
    {r : Unit × State Unit} (hr : r ∈ (specWake d np badge σ1).1) : LoopInvA r.2 m n := by
  obtain ⟨o, hs⟩ := hst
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
  exact h.wakeGenA hkn hsc hkd (by rw [hs]; rfl)
    (FaultStOkA.none h.sinv.faultSt hkd (by rw [hs]; rintro (⟨_, _, h⟩ | ⟨_, h⟩ | h) <;> cases h)) tcur tidle tidles
    badge hsuf hr


end

end Fl4ProofsA64.P3
