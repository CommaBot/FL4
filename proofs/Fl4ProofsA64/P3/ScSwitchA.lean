/-
P3 (aarch64, A64-P3-MCS gen 3): **`reschedule_required` and `possible_switch_to` refine l4v's** over `SchedSRA`
(x86 `P3/SchedSwitch`'s `rescheduleRequired_noswitch` / `_notsched` / `_sched`, `possibleSwitchTo_unfold`,
`reschedule_required_refines`, `possible_switch_to_refines`, ported to the multi-core relation).

* **`reschedule_required_refinesA`** (x86 `reschedule_required_refines`): FL4's `reschedule_required` has the spec's
  single outcome; `SchedSRA` holds after (with the lists of the switch target's enqueue).
* **`possible_switch_to_refinesA`** (x86 `possible_switch_to_refines`): for a target on the current core, FL4's
  `possible_switch_to t` has the spec's single outcome of `possible_switch_to t`.
* **`possible_switch_to_remoteA`** (new): for a target on another core FL4 enqueues it on that core (or does
  nothing) and `SchedSRA` holds with the current core's view unchanged.
* **`possible_switch_to_remote_not_specA`** (new, the remote case's spec mismatch): for a target on another core with
  an SC, not released, and the view's action `ResumeCurrentThread`, **no outcome of the spec's `possible_switch_to t`
  in the current core's view is related to FL4's state after** (the spec, single-core, switches to `t`; FL4 enqueues
  `t` on its own core). The remote case refines the spec only in the target core's view (`Ext/MultiCore`'s
  per-core semantics, not modelled yet): it is stated as the view-preserving `possible_switch_to_remoteA`.

Gen 4 (ruling 22:45Z items 2–3): `ActReadyA` is no longer a hypothesis but **`SchedSRA.actReady`** (from `SchedSRA.rd`,
`actOn`, `scPart` and the SC relation's non-empty refills), and gen 3's `hsw` is `SchedSRA.hsw` (the `actOn` field);
the lemmas that read `is_schedulable` take **`StEqA`** (FL4's state words; a projection of the IPC relations).
Remaining hypotheses: `hrun` (the target is runnable), `hon` / `hoff` (the core case). No named premise.
Gen 10 (ruling 01:39Z item 1): both refinements also give FL4's write set, `WritesIn s s' (SWrA Z s)` (the scheduler
words, `P3/ScSWrA`).
-/
import Fl4ProofsA64.P3.ScSWrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec -/

section Spec
open Fl4SpecA64

/-- l4v `valid_sched_action`'s refill part (x86 `ActReady`, the IPC line's `ActReady`): a schedulable switch target
has an SC whose head refill is sufficient and ready. -/
def ActReadyA (σ : State Unit) : Prop :=
  ∀ t, σ.schedulerAction = .switchThread t → schedulable t σ = true →
    ∃ x scp, σ.kheap t = some (.tcb x) ∧ x.tcbSchedContext = some scp ∧
      getScRefillSufficient (Z := Unit) scp 0 σ = ({(true, σ)}, False) ∧
      getScRefillReady (Z := Unit) scp σ = ({(true, σ)}, False)

open Fl4Spec in
/-- A schedulable thread is runnable and not released. -/
theorem schedulable_partsA {σ : State Unit} {t : ObjRef} (h : schedulable t σ = true) :
    (∀ x, σ.kheap t = some (.tcb x) → runnable x.tcbState = true) ∧ t ∉ σ.releaseQueue := by
  unfold schedulable at h
  simp only [decide_eq_true_eq] at h
  have h' := h
  refine ⟨fun x hx => ?_, h'.2.2⟩
  have := h'.1
  simpa [optPred, optMapSome, optMap, tcbsOfKh, tcbOf, hx] using this

theorem rescheduleRequired_noswitchA {σ : State Unit} (h : ∀ t, σ.schedulerAction ≠ .switchThread t) :
    rescheduleRequired (Z := Unit) σ = ({((), { σ with schedulerAction := .chooseNewThread })}, False) := by
  unfold rescheduleRequired
  rw [nd_gets_bindSc]
  cases e : σ.schedulerAction with
  | switchThread t => exact absurd e (h t)
  | _ => rfl

theorem rescheduleRequired_notschedA {σ : State Unit} {t : ObjRef} (h : σ.schedulerAction = .switchThread t)
    (hs : schedulable t σ = false) :
    rescheduleRequired (Z := Unit) σ = ({((), { σ with schedulerAction := .chooseNewThread })}, False) := by
  unfold rescheduleRequired
  rw [nd_gets_bindSc, h]
  dsimp only
  rw [nd_gets_bindSc, hs]
  simp only [Fl4Spec.NonDet.when, Bool.false_eq_true, ↓reduceIte]
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.pure (σ := State Unit) () σ = ({((), σ)}, False) from rfl)]
  rfl

theorem rescheduleRequired_schedA {σ σ1 : State Unit} {t : ObjRef} (h : σ.schedulerAction = .switchThread t)
    (hs : schedulable t σ = true) (hr : ActReadyA σ)
    (he : tcbSchedAction (Z := Unit) tcbSchedEnqueue t σ = ({((), σ1)}, False)) :
    rescheduleRequired (Z := Unit) σ = ({((), { σ1 with schedulerAction := .chooseNewThread })}, False) := by
  obtain ⟨x, scp, hk, hsc, h1, h2⟩ := hr t h hs
  have hm : (do
      let scOpt ← threadGet (Z := Unit) Tcb.tcbSchedContext t
      let scp ← Fl4Spec.NonDet.assertOpt scOpt
      let sufficient ← getScRefillSufficient scp 0
      let ready ← getScRefillReady scp
      Fl4Spec.NonDet.assert ((sufficient && ready) = true)
      tcbSchedAction tcbSchedEnqueue t) σ = ({((), σ1)}, False) := by
    rw [nd_bind_oneSc (threadGet_eqSc _ hk), hsc]
    rw [nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some scp) σ = ({(scp, σ)}, False) from rfl),
      nd_bind_oneSc h1, nd_bind_oneSc h2, nd_bind_oneSc (assert_trueSc (by rfl) σ)]
    exact he
  unfold rescheduleRequired
  rw [nd_gets_bindSc, h]
  dsimp only
  rw [nd_gets_bindSc, hs]
  simp only [Fl4Spec.NonDet.when, ↓reduceIte]
  rw [nd_bind_oneSc hm]
  rfl

theorem possibleSwitchTo_unfoldA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    possibleSwitchTo (Z := Unit) t σ =
      (if x.tcbSchedContext ≠ none ∧ ¬ inReleaseQueue t σ = true then
        (if x.tcbDomain ≠ σ.curDomain then tcbSchedAction tcbSchedEnqueue t
         else if σ.schedulerAction ≠ .resumeCurThread then (do
           rescheduleRequired
           tcbSchedAction tcbSchedEnqueue t)
         else setSchedulerAction (.switchThread t)) σ
      else ({((), σ)}, False)) := by
  unfold possibleSwitchTo getTcbObjRef
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), nd_gets_bindSc]
  unfold Fl4Spec.NonDet.when
  by_cases h : x.tcbSchedContext ≠ none ∧ ¬ inReleaseQueue t σ = true
  · simp only [eq_true h, ↓reduceIte]
    rw [nd_gets_bindSc, nd_bind_oneSc (threadGet_eqSc _ hk), nd_gets_bindSc]
  · simp only [eq_false h, ↓reduceIte]
    rfl

end Spec

/-! ## FL4 -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem actOfA_switchA {w : U64} {t : Fl4SpecA64.ObjRef} (h : actOfA w = .switchThread t) :
    w ≠ 0#u64 ∧ w ≠ 1#u64 ∧ t = specPtr w := by
  unfold actOfA at h
  split_ifs at h with h0 h1
  injection h with h
  exact ⟨h0, h1, h.symm⟩

open Fl4Spec Fl4SpecA64 in
/-- **`ActReadyA` from `SchedSRA`** (gen 4, ruling 22:45Z item 2; x86 `ActReady` was a hypothesis): the switch
target is a TCB of `Z.T` (`actOn`); `schedulable` gives it runnable (so `inClassR`), not released, with an active SC
(`scPart`), which `RdA` (`rd`) makes released; the SC's refills are non-empty (`ScStateRelA`, `ScRel1A.refills`). -/
theorem SchedSRA.actReady {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) :
    ActReadyA σ := by
  intro t hact hs
  have hact0 := hact
  rw [H.sch.act] at hact
  obtain ⟨-, -, rfl⟩ := actOfA_switchA hact
  obtain ⟨hwT, -⟩ := H.actOn _ hact0
  obtain ⟨x, hk, hsc⟩ := H.sch.tcb _ hwT
  obtain ⟨hrun, hnr⟩ := schedulable_partsA hs
  have hs' := hs
  unfold schedulable at hs'
  simp only [decide_eq_true_eq] at hs'
  obtain ⟨h0, hpos⟩ := (H.scPart hwT).1 hs'.2.1
  have hC := H.rest.scMem _ hwT h0
  obtain ⟨y, n, hky, hr⟩ := H.scr.sc _ hC
  have h3 : x.tcbSchedContext = some (scNameA m (L.mem s (scA (L.actionW s)))) := by
    rw [hsc]; unfold optScA; rw [if_neg h0]; rfl
  have hyA : 0 < y.scRefillMax := by
    simpa [optPred, optMap, tcbsOfKh, tcbOf, hk, h3, scsOfKh, hky, scOf, scActive, activeSc] using hs'.2.1
  have hya : scActive y = true := by simp [scActive, activeSc, hyA]
  have hm : (L.rmax s (L.mem s (scA (L.actionW s)))).val ≠ 0 := by rw [hr.max]; omega
  have hne : y.scRefills ≠ [] := by rw [(hr.act hm).refills]; exact refills_neA (hr.act hm).wf
  obtain ⟨e1, e2⟩ := H.rd _ x hk (Or.inl (hrun x hk)) x _ y n hk h3 hky hya hnr
  exact ⟨x, _, hk, h3, by rw [getScRefillSufficient_eqA hky hne, e2],
    by rw [getScRefillReady_eqA hky hne, e1]⟩

theorem sched.cur_domain.specA (s : S) :
    sched.cur_domain st s ⦃ v => v = L.mem s (wa (L.ksb s) 8#u64) ⦄ := by
  unfold sched.cur_domain
  rw [show layout.ks.CUR_DOMAIN = 8#u64 by unfold layout.ks.CUR_DOMAIN; rfl]
  exact obj.ks_get.spec s _

theorem resume_valSc : sched.ACTION_RESUME_CURRENT = 0#u64 := by unfold sched.ACTION_RESUME_CURRENT; rfl
theorem choose_valSc : sched.ACTION_CHOOSE_NEW = 1#u64 := by unfold sched.ACTION_CHOOSE_NEW; rfl

/-- Two `SchedSRA` states over the same `m` agree on a thread's affinity (`SchedRelA.aff`). -/
theorem SchedSRA.aff_eq {Z Z' : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (H' : SchedSRA st Z' m κ s' σ') {t : U64} (ht : t ∈ Z.T) (ht' : t ∈ Z'.T) :
    L.mem s' (affA t) = L.mem s (affA t) := by
  have h1 := H.sch.aff t ht
  have h2 := H'.sch.aff t ht'
  rw [h1] at h2
  injection h2 with h2
  exact UScalar.eq_of_val_eq h2.symm

/-- Two `SchedSRA` states over the same `m` are on the same core (`SchedRelA.core`). -/
theorem SchedSRA.cpu_eq {Z Z' : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (H' : SchedSRA st Z' m κ s' σ') : L.cpu s' = L.cpu s :=
  UScalar.eq_of_val_eq (H'.sch.core.symm.trans H.sch.core)

open Fl4SpecA64 in
/-- The singleton abstract reschedule result requests a new thread and keeps the logical clock. -/
theorem rescheduleResultA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) :
    ∃ τ, rescheduleRequired (Z := Unit) σ = ({((), τ)}, False) ∧
      SFixA σ τ ∧ τ.kheap = σ.kheap ∧ τ.releaseQueue = σ.releaseQueue ∧ τ.schedulerAction = .chooseNewThread ∧ τ.machineState = σ.machineState := by
  by_cases hs : ∃ u, σ.schedulerAction = .switchThread u
  · obtain ⟨u, hu⟩ := hs
    by_cases hs' : schedulable u σ = true
    · obtain ⟨z, _, hz, -, -, -⟩ := H.actReady u hu hs'
      have aa := hu
      rw [H.sch.act] at aa
      obtain ⟨-, -, rfl⟩ := actOfA_switchA aa
      obtain ⟨hw, -⟩ := H.actOn _ hu
      obtain ⟨v, he, hv, -, -⟩ := H.rest.prio _ hw
      rw [he] at hz; cases hz
      exact ⟨_, rescheduleRequired_schedA hu hs' H.actReady (tcbSchedAction_eqA he hv tcbSchedEnqueue),
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    · exact ⟨_, rescheduleRequired_notschedA hu (by simpa using hs'),
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, rescheduleRequired_noswitchA (fun u hu => hs ⟨u, hu⟩),
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **`reschedule_required` refines `reschedule_required`** (x86 `reschedule_required_refines`). -/
theorem reschedule_required_refinesA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) :
    sched.reschedule_required st s ⦃ s' => ∃ σ' Q', Fl4SpecA64.rescheduleRequired (Z := Unit) σ = ({((), σ')}, False) ∧
      σ'.kheap = σ.kheap ∧ σ'.releaseQueue = σ.releaseQueue ∧ WritesIn st s s' (SWrA (st := st) Z s) ∧
      SchedSRA st { Z with Q := Q' } m κ s' σ' ⦄ := by
  have fin : ∀ s1 (σ1 : Fl4SpecA64.State Unit) Q1, SchedSRA st { Z with Q := Q1 } m κ s1 σ1 →
      Fl4SpecA64.rescheduleRequired (Z := Unit) σ =
        ({((), { σ1 with schedulerAction := .chooseNewThread })}, False) →
      σ1.kheap = σ.kheap → σ1.releaseQueue = σ.releaseQueue → WritesIn st s s1 (SWrA (st := st) Z s) →
      sched.set_action st s1 sched.ACTION_CHOOSE_NEW ⦃ s' => ∃ σ' Q',
        Fl4SpecA64.rescheduleRequired (Z := Unit) σ = ({((), σ')}, False) ∧
        σ'.kheap = σ.kheap ∧ σ'.releaseQueue = σ.releaseQueue ∧ WritesIn st s s' (SWrA (st := st) Z s) ∧
        SchedSRA st { Z with Q := Q' } m κ s' σ' ⦄ := by
    intro s1 σ1 Q1 H1 hs hk hr hw1
    refine WP.spec_mono (sched.set_action.spec s1 _) ?_
    rintro s' rfl
    exact ⟨_, Q1, hs, hk, hr, WritesIn.swr_trans rfl hw1 (H1.toSchedSRN.act_wr _),
      H1.set_action _ (by rw [choose_valSc]; simp [actOfA]) fun u h => by cases h⟩
  unfold sched.reschedule_required
  refine WP.spec_bind (sched.action.spec s) ?_
  rintro i rfl
  by_cases e0 : L.actionW s = 0#u64
  · have hn : ∀ t, σ.schedulerAction ≠ .switchThread t := by
      intro t h; rw [H.sch.act, e0] at h; simp [actOfA] at h
    rw [if_neg (by rw [e0, resume_valSc]; simp), bind_ok]
    exact fin s σ Z.Q H (rescheduleRequired_noswitchA hn) rfl rfl (WritesIn.refl _ _)
  · rw [if_pos (bne_iff_ne.2 (by rwa [resume_valSc]))]
    by_cases e1 : L.actionW s = 1#u64
    · have hn : ∀ t, σ.schedulerAction ≠ .switchThread t := by
        intro t h; rw [H.sch.act, e1] at h; simp [actOfA] at h
      rw [if_neg (by rw [e1, choose_valSc]; simp), bind_ok]
      exact fin s σ Z.Q H (rescheduleRequired_noswitchA hn) rfl rfl (WritesIn.refl _ _)
    · rw [if_pos (bne_iff_ne.2 (by rwa [choose_valSc]))]
      obtain ⟨hwT, hon⟩ := H.hsw e0 e1
      have hact : σ.schedulerAction = .switchThread (specPtr (L.actionW s)) := by
        rw [H.sch.act]; simp [actOfA, e0, e1]
      rw [is_schedulable_eqA, bind_ok, schedulable_eqA H.toSchedSRN hwT (H.relOn hwT hon) hst]
      by_cases hs : Fl4SpecA64.schedulable (specPtr (L.actionW s)) σ = true
      · rw [if_pos hs]
        obtain ⟨hrun, hnr⟩ := schedulable_partsA hs
        refine WP.spec_bind (enqueue_refines_localA H _ hwT hon (fun _ => (H.relOn hwT hon).2 hnr) hrun) ?_
        rintro s1 ⟨σ1, hspec, hk1, hr1, -, hw1, H1⟩
        exact fin s1 σ1 _ H1 (rescheduleRequired_schedA hact hs H.actReady hspec) hk1 hr1
          (hw1.mono fun _ hb => H.toSchedSRN.enq_swr hwT hb)
      · rw [if_neg hs, bind_ok]
        exact fin s σ Z.Q H (rescheduleRequired_notschedA hact (by simpa using hs)) rfl rfl (WritesIn.refl _ _)

theorem tcb_ne01Sc {t : U64} (h : TcbAddr t) : t ≠ 0#u64 ∧ t ≠ 1#u64 := by
  have := h.ne0; have := h.align
  refine ⟨fun e => by subst e; simp_all, fun e => by subst e; simp_all⟩

/-- **`possible_switch_to` refines `possible_switch_to`** for a target on the current core (x86
`possible_switch_to_refines`). -/
theorem possible_switch_to_refines_releaseA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (t : U64) (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hrun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hst : StEqA Z.T (L.mem s) σ) :
    sched.possible_switch_to st s t ⦃ s' => ∃ σ' Q',
      Fl4SpecA64.possibleSwitchTo (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧ σ'.kheap = σ.kheap ∧ σ'.releaseQueue = σ.releaseQueue ∧
      WritesIn st s s' (SWrA (st := st) Z s) ∧ SchedSRA st { Z with Q := Q' } m κ s' σ' ⦄ := by
  obtain ⟨x, hk, hsc⟩ := H.sch.tcb t ht
  obtain ⟨x', hk', hd, hdw, -⟩ := H.rest.prio t ht
  rw [hk] at hk'
  injection hk' with hk'; injection hk' with hk'
  subst hk'
  have hspec := possibleSwitchTo_unfoldA (t := specPtr t) hk
  have hdom : ¬ x.tcbDomain ≠ σ.curDomain := by rw [hd, H.rest.curDom.1]; exact fun h => h rfl
  unfold sched.possible_switch_to
  refine WP.spec_bind (obj.Tcb.sc.spec s t) ?_
  rintro i rfl
  by_cases h0 : L.mem s (scA t) = 0#u64
  · rw [if_pos h0, WP.spec_ok]
    have e : x.tcbSchedContext = none := by rw [hsc, h0]; simp [optScA]
    refine ⟨σ, Z.Q, ?_, rfl, rfl, WritesIn.refl _ _, H⟩
    rw [hspec, if_neg (by rw [e]; simp)]
  · rw [if_neg h0]
    refine WP.spec_bind (sched.in_release_queue.spec s t) ?_
    rintro b rfl
    by_cases h1 : (L.mem s (inqA t) &&& sched.Q_RELEASE) ≠ 0#u64
    · rw [if_pos (decide_eq_true h1), WP.spec_ok]
      have hin : specPtr t ∈ σ.releaseQueue := by
        by_contra hn; exact h1 ((H.relOn ht hon).2 hn)
      refine ⟨σ, Z.Q, ?_, rfl, rfl, WritesIn.refl _ _, H⟩
      rw [hspec, if_neg (by simp [Fl4SpecA64.inReleaseQueue, hin])]
    · have h1' : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 := not_not.1 h1
      rw [if_neg (by simpa using h1)]
      have hnR : specPtr t ∉ σ.releaseQueue := (H.relOn ht hon).1 h1'
      have hcond : x.tcbSchedContext ≠ none ∧ ¬ Fl4SpecA64.inReleaseQueue (specPtr t) σ = true := by
        rw [hsc]; simp [optScA, h0, Fl4SpecA64.inReleaseQueue, hnR]
      refine WP.spec_bind (sched.cur_domain.specA s) ?_
      rintro i1 rfl
      refine WP.spec_bind (obj.Tcb.domain.spec s t) ?_
      rintro i2 rfl
      rw [H.rest.curDom.2, hdw]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine WP.spec_bind (obj.Tcb.affinity.spec s t) ?_
      rintro i3 rfl
      refine WP.spec_bind (LawfulStore.cur_cpu_spec s) ?_
      rintro i4 rfl
      rw [hon]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine WP.spec_bind (sched.action.spec s) ?_
      rintro i5 rfl
      by_cases h5 : L.actionW s = 0#u64
      · have hres : σ.schedulerAction = .resumeCurThread := by rw [H.sch.act, h5]; simp [actOfA]
        rw [if_neg (by rw [h5, resume_valSc]; simp)]
        refine WP.spec_mono (sched.set_action.spec s t) ?_
        rintro s' rfl
        obtain ⟨n0, n1⟩ := tcb_ne01Sc (H.core.tcbs t ht)
        refine ⟨{ σ with schedulerAction := .switchThread (specPtr t) }, Z.Q, ?_, rfl, rfl, H.toSchedSRN.act_wr _,
          H.set_action t (a := .switchThread (specPtr t)) (by simp [actOfA, n0, n1])
            fun u h => by injection h with h; rw [← specPtr_inj h]; exact ⟨ht, hon⟩⟩
        rw [hspec, if_pos hcond, if_neg hdom, if_neg (by rw [hres]; exact fun h => h rfl)]
        rfl
      · have hnres : σ.schedulerAction ≠ .resumeCurThread := by
          intro e; rw [H.sch.act] at e; apply h5
          unfold actOfA at e
          by_cases w0 : L.actionW s = 0#u64
          · exact w0
          · rw [if_neg w0] at e; split_ifs at e
        rw [if_pos (bne_iff_ne.2 (by rwa [resume_valSc]))]
        refine WP.spec_bind (reschedule_required_refinesA H hst) ?_
        rintro s1 ⟨σ1, Q1, hrr, hk1, hr1, hw1, H1⟩
        have hon1 : L.mem s1 (affA t) = L.cpu s1 := by rw [H.aff_eq H1 ht ht, H.cpu_eq H1]; exact hon
        have hrel1 : (L.mem s1 (inqA t) &&& sched.Q_RELEASE) = 0#u64 :=
          (H1.relOn ht hon1).2 (by rw [hr1]; exact hnR)
        refine WP.spec_mono (enqueue_refines_localA H1 t ht hon1 (fun _ => hrel1)
          (fun y hy => hrun y (by rw [← hk1]; exact hy))) ?_
        rintro s2 ⟨σ2, he, hk2, hr2, -, hw2, H2⟩
        refine ⟨σ2, _, ?_, hk2.trans hk1, hr2.trans hr1, WritesIn.swr_trans rfl hw1 (hw2.mono fun _ hb => H1.toSchedSRN.enq_swr ht hb), H2⟩
        rw [hspec, if_pos hcond, if_neg hdom, if_pos hnres, nd_bind_oneSc hrr, he]

theorem possible_switch_to_refinesA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (t : U64) (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hrun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hst : StEqA Z.T (L.mem s) σ) :
    sched.possible_switch_to st s t ⦃ s' => ∃ σ' Q',
      Fl4SpecA64.possibleSwitchTo (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧ σ'.kheap = σ.kheap ∧
      WritesIn st s s' (SWrA (st := st) Z s) ∧ SchedSRA st { Z with Q := Q' } m κ s' σ' ⦄ := by
  refine WP.spec_mono (possible_switch_to_refines_releaseA H t ht hon hrun hst) ?_
  rintro s' ⟨σ', Q', he, hk, _, w, H'⟩
  exact ⟨σ', Q', he, hk, w, H'⟩

/-- **`possible_switch_to` for a target on another core** (module docstring): FL4 enqueues it on its own core or
does nothing; `SchedSRA` holds with the current core's view unchanged. -/
theorem possible_switch_to_remoteA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (t : U64) (ht : t ∈ Z.T) (hoff : L.mem s (affA t) ≠ L.cpu s) :
    sched.possible_switch_to st s t ⦃ s' => ∃ Q', SchedSRA st { Z with Q := Q' } m κ s' σ ∧
      ((L.mem s (scA t) ≠ 0#u64 ∧ (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) →
        L.actionW s' = L.actionW s) ⦄ := by
  obtain ⟨-, -, -, hdw, -⟩ := H.rest.prio t ht
  unfold sched.possible_switch_to
  refine WP.spec_bind (obj.Tcb.sc.spec s t) ?_
  rintro i rfl
  by_cases h0 : L.mem s (scA t) = 0#u64
  · rw [if_pos h0, WP.spec_ok]
    exact ⟨Z.Q, H, fun h => absurd h0 h.1⟩
  · rw [if_neg h0]
    refine WP.spec_bind (sched.in_release_queue.spec s t) ?_
    rintro b rfl
    by_cases h1 : (L.mem s (inqA t) &&& sched.Q_RELEASE) ≠ 0#u64
    · rw [if_pos (decide_eq_true h1), WP.spec_ok]
      exact ⟨Z.Q, H, fun h => absurd h.2 h1⟩
    · have h1' : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 := not_not.1 h1
      rw [if_neg (by simpa using h1)]
      refine WP.spec_bind (sched.cur_domain.specA s) ?_
      rintro i1 rfl
      refine WP.spec_bind (obj.Tcb.domain.spec s t) ?_
      rintro i2 rfl
      rw [H.rest.curDom.2, hdw]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine WP.spec_bind (obj.Tcb.affinity.spec s t) ?_
      rintro i3 rfl
      refine WP.spec_bind (LawfulStore.cur_cpu_spec s) ?_
      rintro i4 rfl
      rw [if_pos (bne_iff_ne.2 hoff)]
      refine WP.spec_mono (enqueue_remoteA H t ht hoff (fun _ => h1')) ?_
      rintro s' ⟨hw, H'⟩
      refine ⟨_, H', fun _ => ?_⟩
      have hT := H.core.tcbs
      have hc := H.core.aff t ht
      have hp := H.core.prio t ht
      have hW : ∀ w ∈ t :: Z.Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ Z.T := by
        intro w hw'; rcases List.mem_cons.1 hw' with rfl | hw'
        · exact ht
        · exact H.core.memT hc hp hw'
      have := node_qfoot hT hW (H.core.nodes _ hc) (H.core.nodes _ H.sch.cpuCs) ht (hw.mono fun _ h => h.toQFoot) (H.core.nodes _ H.sch.cpuCs)
        (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
        (fun _ => show ¬ 136 ≤ layout.node.SCHED_ACTION.val by simp [layout.node.SCHED_ACTION])
        (fun _ => by simp [layout.node.SCHED_ACTION])
      unfold LawfulStore.actionW
      rw [hw.2.1]; exact this

/-- **The remote case does not refine the spec's `possible_switch_to` in the current core's view** (module
docstring): with the view's action `ResumeCurrentThread`, a target on another core with an SC and not released, no
spec outcome is `SchedSRA`-related to FL4's state after. -/
theorem possible_switch_to_remote_not_specA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (t : U64) (ht : t ∈ Z.T)
    (hoff : L.mem s (affA t) ≠ L.cpu s) (h0 : L.mem s (scA t) ≠ 0#u64)
    (h1 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) (h5 : L.actionW s = 0#u64)
    (hnR : specPtr t ∉ σ.releaseQueue) :
    sched.possible_switch_to st s t ⦃ s' => ∀ (Z' : XSetsA) σ', ((), σ') ∈ (Fl4SpecA64.possibleSwitchTo (Z := Unit)
      (specPtr t) σ).1 → ¬ SchedSRA st Z' m κ s' σ' ⦄ := by
  obtain ⟨x, hk, hsc⟩ := H.sch.tcb t ht
  obtain ⟨x', hk', hd, -, -⟩ := H.rest.prio t ht
  rw [hk] at hk'
  injection hk' with hk'; injection hk' with hk'
  subst hk'
  have hdom : ¬ x.tcbDomain ≠ σ.curDomain := by rw [hd, H.rest.curDom.1]; exact fun h => h rfl
  have hres : σ.schedulerAction = .resumeCurThread := by rw [H.sch.act, h5]; simp [actOfA]
  have hcond : x.tcbSchedContext ≠ none ∧ ¬ Fl4SpecA64.inReleaseQueue (specPtr t) σ = true := by
    rw [hsc]; simp [optScA, h0, Fl4SpecA64.inReleaseQueue, hnR]
  have hspec : Fl4SpecA64.possibleSwitchTo (Z := Unit) (specPtr t) σ =
      ({((), { σ with schedulerAction := .switchThread (specPtr t) })}, False) := by
    rw [possibleSwitchTo_unfoldA hk, if_pos hcond, if_neg hdom, if_neg (by rw [hres]; exact fun h => h rfl)]
    rfl
  refine WP.spec_mono (possible_switch_to_remoteA H t ht hoff) ?_
  rintro s' ⟨Q', H', hact⟩ Z' σ' hm H''
  rw [hspec] at hm
  have e : σ' = { σ with schedulerAction := .switchThread (specPtr t) } := by
    have := Set.mem_singleton_iff.1 hm; injection this
  have a1 := H''.sch.act
  have a2 := H'.sch.act
  rw [hact ⟨h0, h1⟩] at a1 a2
  rw [e] at a1
  rw [← a2, hres] at a1
  cases a1

end

end

end Fl4ProofsA64.P3.Sched
