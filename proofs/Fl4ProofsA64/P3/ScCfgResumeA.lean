import Fl4ProofsA64.P3.ScBindExecA
import Fl4ProofsA64.P3.ScBindStallA
import Fl4ProofsA64.P3.ScCfgPrepA
import Fl4SpecA64.Ext.SchedBudget

/-! Restore the bound owner's readiness and perform the local switch
request after configuring its scheduling context. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

def cfgResumeBoundA (p t : ObjRef) : SMonad Unit Unit := do
  fl4SchedContextResume p
  let sts ← getThreadState t
  let ct ← NonDet.gets fun s : State Unit => s.curThread
  if t = ct then rescheduleRequired
  else NonDet.when (runnable sts) (possibleSwitchTo t)

private theorem cfgTcbEqA (t u : U64) :
    obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t u = ok (decide (t = u)) := by
  unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq
  simp

private theorem cfgTcbNeA (t u : U64) :
    core.cmp.PartialEq.ne.trait_default obj.Tcb.Insts.CoreCmpPartialEqTcb t u = ok (decide (t ≠ u)) := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq]
  exact ⟨fun e => e ▸ rfl, UScalar.eq_of_val_eq⟩

private theorem cfgOutcomeA {σ τ : State Unit}
    (h : ({((), σ)}, False) = (({((), τ)}, False) : Set (Unit × State Unit) × Prop)) :
    σ = τ :=
  (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst h))).2

private theorem cfgReschedResultA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) :
    ∃ τ, rescheduleRequired (Z := Unit) σ = ({((), τ)}, False) ∧
      SFixA σ τ ∧ τ.kheap = σ.kheap ∧ τ.releaseQueue = σ.releaseQueue ∧ τ.schedulerAction = .chooseNewThread := by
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
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · exact ⟨_, rescheduleRequired_notschedA hu (by simpa using hs'),
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  · exact ⟨_, rescheduleRequired_noswitchA (fun u hu => hs ⟨u, hu⟩),
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem cfgSwitchFixA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ σ' : State Unit}
    (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T)
    (h : possibleSwitchTo (Z := Unit) (specPtr t) σ = ({((), σ')}, False))
    : SFixA σ σ' ∧ σ'.releaseQueue = σ.releaseQueue ∧
      (∀ u, σ'.schedulerAction = .switchThread u →
        σ.schedulerAction = .switchThread u ∨ (u = specPtr t ∧ specPtr t ∉ σ'.releaseQueue)) := by
  obtain ⟨x, hx, hd, -, -⟩ := H.rest.prio t ht
  have d : ¬ x.tcbDomain ≠ σ.curDomain := by rw [hd, H.rest.curDom.1]; exact fun h => h rfl
  rw [possibleSwitchTo_unfoldA hx] at h
  split at h
  next cond =>
    try rw [if_neg d] at h
    split at h
    next cond' =>
      -- Derive the exact abstract reschedule from the action.
      obtain ⟨τ, eq, fix, kh, rh, action⟩ := cfgReschedResultA H
      have hx' : τ.kheap (specPtr t) = some (.tcb x) := kh ▸ hx
      rw [nd_bind_oneSc eq, tcbSchedAction_eqA hx' hd tcbSchedEnqueue] at h
      cases cfgOutcomeA h
      refine ⟨⟨fix.curThread, fix.curSc, fix.idleThread, fix.curTime, fix.consumedTime, fix.reprogramTimer,
        fix.curDomain, fix.domainTime⟩, rh, fun u hu => ?_⟩
      rw [show (setRqA τ _ _).schedulerAction = τ.schedulerAction from rfl, action] at hu
      cases hu
    next =>
      change ({((), { σ with schedulerAction := .switchThread (specPtr t) })}, False) =
        ({((), σ')}, False) at h
      cases cfgOutcomeA h
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun u e => Or.inr ⟨(SchedulerAction.switchThread.inj e).symm, by
        simpa [inReleaseQueue] using cond.2⟩⟩
  next =>
    change ({((), σ)}, False) = ({((), σ')}, False) at h
    cases cfgOutcomeA h
    exact ⟨SFixA.refl σ, rfl, fun _ e => Or.inl e⟩

private theorem cfgResumeFixA {σ σ' : State Unit} {m : McState} (I : ScInvA m σ)
    {t p : ObjRef} {x : Tcb} {y : SchedContext} {n : Nat}
    (ht : σ.kheap t = some (.tcb x)) (hy : σ.kheap p = some (.schedContext y n))
    (hs : x.tcbSchedContext = some p) (ho : y.scTcb = some t)
    (ha : scActive y = true) (hi : NotIdleScA m p) (hn : ∀ d q, t ∉ σ.readyQueues d q)
    (hd : x.tcbDomain = 0)
    (h : schedContextResume (Z := Unit) p σ = ({((), σ')}, False)) :
    SFixA σ { σ' with reprogramTimer := σ.reprogramTimer } ∧
      σ'.schedulerAction = σ.schedulerAction ∧
      (∀ u ∈ σ'.releaseQueue, u ∈ σ.releaseQueue ∨ u = t) ∧
      (t ∈ σ'.releaseQueue → t ∉ σ.releaseQueue → refillReady σ.curTime (refillHd y) ≠ true) := by
  rw [resume_spec_eqA hy ho ht (I.ne hy) (fun h => ⟨(schedulable_partsA h).1 _ ht, ha⟩) (hn _ _)] at h
  by_cases e : schedulable t σ = true ∧ ¬(refillReady σ.curTime (refillHd y) = true ∧
    refillSufficient 0 (refillHd y) = true)
  · rw [if_pos e] at h
    have deq : tcbSchedAction (Z := Unit) tcbSchedDequeue t σ = ({((), σ)}, False) := by
      rw [tcbSchedAction_eqA ht hd, tcbSchedDequeue, List.filter_eq_self.2 (fun v hv => by
        simpa using fun eq : t = v => hn _ _ (eq ▸ hv)), setRqA_self]
    have hr : ∀ u ∈ σ.releaseQueue, readTcbReadyTime (Z := Unit) u σ = some (specRtA σ u) := by
      intro u hu
      obtain ⟨z, p', r, k, h1, h2, h3, h4⟩ := I.relSc u hu
      rw [readTcbReadyTime_eqA h1 h2 h3 (I.ne h3 h4), specRtA_of h1 h2 h3 (I.ne h3 h4)]
    have hti : readTcbReadyTime (Z := Unit) t σ = some (specRtA σ t) := by
      rw [readTcbReadyTime_eqA ht hs hy (I.ne hy ha), specRtA_of ht hs hy (I.ne hy ha)]
    obtain ⟨b, hq⟩ := tcbReleaseEnqueue_eqA t (specRtA σ) hti hr
    unfold postpone at h
    rw [nd_bind_oneSc (getScTcb_eqSc hy), ho,
      nd_bind_oneSc (show NonDet.assertOpt (some t) σ = ({(t, σ)}, False) from rfl),
      nd_bind_oneSc deq, nd_bind_oneSc hq] at h
    have hstate : ({((), setRelA σ (specInsTA σ.releaseQueue (specRtA σ) t) true)}, False) = ({((), σ')}, False) := h
    cases cfgOutcomeA hstate
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, fun _ _ he => e.2 ⟨he, I.suff hy ha hi⟩⟩
    intro u hu
    change u ∈ specInsTA σ.releaseQueue (specRtA σ) t at hu
    unfold specInsTA at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact Or.inl ((List.takeWhile_sublist _).subset hu)
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact Or.inr rfl
      · exact Or.inl ((List.dropWhile_sublist _).subset hu)
  · rw [if_neg e] at h
    cases cfgOutcomeA h
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun u hu => Or.inl hu, fun ht hn => (hn ht).elim⟩

set_option maxHeartbeats 1100000 in
theorem cfg_resume_boundA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {sc t cpu : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (a : A)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄) (hagree : fl4MinBudget = MIN_BUDGET)
    (hc : sc ∈ Z.C) (ht : t ∈ Z.T) (h0 : sc ≠ 0#u64)
    (hcpu : cpu = L.cpu s) (hon : L.mem s (affA t) = L.cpu s)
    (hco : L.mem s (scCoreA sc) = L.cpu s) (hni : NotIdleScA m (scNameA m sc))
    {x : Tcb} {y : SchedContext} {n : Nat}
    (hkt : σ.kheap (specPtr t) = some (.tcb x)) (hks : σ.kheap (scNameA m sc) = some (.schedContext y n))
    (hts : x.tcbSchedContext = some (scNameA m sc)) (hstc : y.scTcb = some (specPtr t))
    (hactive : scActive y = true)
    (hnq : ∀ d p, specPtr t ∉ σ.readyQueues d p) (hnr : specPtr t ∉ σ.releaseQueue)
    (hst : StEqA Z.T (L.mem s) σ)
    (hb : runnable x.tcbState = false → inClassRSc x.tcbState x.tcbFault →
      scActive y = true → refillReady σ.curTime (refillHd y) = true) :
    (do
      let (s5, a3) ← smp.migrate_tcb st ar s a t cpu
      let (s6, a4) ← schedcontext.resume st ar s5 a3 sc
      let i1 ← st.cur_cpu s6
      let (s7, a5) ←
        if cpu = i1 then do
          let run ← sched.is_runnable st s6 t
          let s8 ← if run then do
            let ct ← sched.cur_thread st s6
            let b ← core.cmp.PartialEq.ne.trait_default obj.Tcb.Insts.CoreCmpPartialEqTcb t ct
            if b then sched.possible_switch_to st s6 t else ok s6
          else ok s6
          ok (s8, a4)
        else do
          let b ← sched.is_schedulable st s6 t
          if b then
            let s8 ← sched.enqueue st s6 t
            smp.remote_reschedule st ar s8 a4 cpu
          else
            let s8 ← sched.set_reprogram_on st s6 cpu
            smp.remote_reschedule st ar s8 a4 cpu
      let t0 ← sched.cur_thread st s7
      let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t t0
      let s8 ← if b then sched.reschedule_required st s7 else ok s7
      ok (s8, a5)) ⦃ r => r.2 = a ∧ ∃ σ' Q' R',
      cfgResumeBoundA (scNameA m sc) (specPtr t) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q', R := R' } m κ r.1 σ' ∧
      σ'.kheap = σ.kheap ∧ SFixA σ { σ' with reprogramTimer := σ.reprogramTimer } ∧
      (∀ u ∈ σ'.releaseQueue, u ∈ σ.releaseQueue ∨ u = specPtr t) ∧
      (specPtr t ∈ σ'.releaseQueue → refillReady σ.curTime (refillHd y) ≠ true) ∧
      (∀ u, σ'.schedulerAction = .switchThread u →
        σ.schedulerAction = .switchThread u ∨ (u = specPtr t ∧ runnable x.tcbState = true ∧ specPtr t ∉ σ'.releaseQueue)) ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  have haff : obj.Tcb.affinity st t s = ok cpu :=
    (eq_of_spec_fd (obj.Tcb.affinity.spec s t)).trans (congrArg ok (hon.trans hcpu.symm))
  rw [sc_migrate_same_coreA haff]
  simp only [bind_ok, uncurry_apply_pair]
  have hsw : L.mem s (scA t) = sc := by
    obtain ⟨z, hz, h⟩ := H.sch.tcb t ht
    rw [hkt] at hz; cases hz
    have hn : L.mem s (scA t) ≠ 0#u64 := by
      intro e
      rw [e] at h
      simp [optScA, hts] at h
    have hm := H.rest.scMem t ht hn
    have he : scNameA m (L.mem s (scA t)) = scNameA m sc := by
      unfold optScA at h
      rw [if_neg hn, hts] at h
      exact (Option.some.inj h).symm
    exact H.scp.inj _ hm _ hc he
  refine WP.spec_bind (bind_resumeA H a hmb hc ht h0 hon hco hni hkt hks hsw hts hstc hnq hnr hst hb) ?_
  rintro ⟨s1, a1⟩ ⟨ea, σ1, R', hresume, hK1, H1, hst1, W1⟩
  change a1 = a at ea
  subst a1
  simp only [uncurry_apply_pair]
  have hd := (H.rest.prio t ht)
  obtain ⟨x0, he0, hd0, -, -⟩ := hd
  rw [hkt] at he0; cases he0
  obtain ⟨fix1, act1, rel1, late1⟩ := cfgResumeFixA H.inv hkt hks hts hstc
    (ha := by
      -- The selected and configured SC is active.
      exact hactive) hni hnq hd0 hresume
  have hkt1 : σ1.kheap (specPtr t) = some (.tcb x) := hK1 ▸ hkt
  have hon1 : L.mem s1 (affA t) = L.cpu s1 := by
    rw [W1.wr.2.1, ← hon]
    exact UScalar.eq_of_val_eq (Option.some.inj ((H1.sch.aff t ht).symm.trans (H.sch.aff t ht)))
  have hCpu1 : st.cur_cpu s1 = ok cpu := (L.cur_cpu_eq s1).trans (congrArg ok (W1.wr.2.1.trans hcpu.symm))
  rw [hCpu1, bind_ok, if_pos rfl]
  have hread : sched.cur_thread st s1 = ok (L.curW s1) := eq_of_spec_fd (sched.cur_thread.spec s1)
  have hRun : sched.is_runnable st s1 t = ok (runnable x.tcbState) := by
    rw [eq_of_spec_fd (sched.is_runnable.spec (L := L) s1 t)]
    have eq : decide (L.mem s1 (stA t) = sched.TS_RUNNING ∨ L.mem s1 (stA t) = sched.TS_RESTART ∨
        L.mem s1 (stA t) = sched.TS_RUNNING_VM) = decide (runnable x.tcbState = true) :=
      decide_eq_decide.mpr (runnable_iffA (hst1 t ht x hkt1))
    rw [eq]
    simp
  have he : cfgResumeBoundA (scNameA m sc) (specPtr t) σ =
      (if specPtr t = σ1.curThread then rescheduleRequired (Z := Unit) else
         NonDet.when (runnable x.tcbState) (possibleSwitchTo (specPtr t))) σ1 := by
    unfold cfgResumeBoundA
    rw [fl4SchedContextResume_eq_l4v hagree, nd_bind_oneSc hresume]
    unfold getThreadState
    rw [
      nd_bind_oneSc (threadGet_eqSc Tcb.tcbState hkt1), nd_gets_bindSc]
  -- The concrete branch reads the same current thread on the local view.
  have htail :
      ∀ (s2 : S), L.curW s2 = L.curW s1 →
        t ≠ L.curW s1 → (do
          let ct ← sched.cur_thread st s2
          let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t ct
          let s' ← if b then sched.reschedule_required st s2 else ok s2
          ok (s', a)) = ok (s2, a) := by
    intro s2 e ne
    have hr : sched.cur_thread st s2 = ok (L.curW s1) :=
      (eq_of_spec_fd (sched.cur_thread.spec s2)).trans (congrArg ok e)
    rw [hr, bind_ok, cfgTcbEqA, bind_ok, decide_eq_false ne]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  rw [hRun, bind_ok]
  by_cases htcur : t = L.curW s1
  · have htc : specPtr t = σ1.curThread := by rw [H1.sch.curThread, htcur]
    have eq : (if runnable x.tcbState then do
        let t1 ← sched.cur_thread st s1
        let b2 ← core.cmp.PartialEq.ne.trait_default obj.Tcb.Insts.CoreCmpPartialEqTcb t t1
        if b2 then sched.possible_switch_to st s1 t else ok s1
      else ok s1) = ok s1 := by
      cases h : runnable x.tcbState
      · rfl
      · simp only [↓reduceIte]
        rw [hread, bind_ok, cfgTcbNeA, bind_ok, decide_eq_false (fun h => h htcur)]
        rfl
    rw [eq]
    simp only [bind_ok, uncurry_apply_pair]
    rw [hread, bind_ok, cfgTcbEqA, bind_ok, decide_eq_true htcur]
    simp only [↓reduceIte]
    refine WP.spec_bind (reschedule_required_refinesA H1 hst1) ?_
    rintro s2 ⟨σ2, Q', h2, hk, rel2, w2, H2⟩
    rw [WP.spec_ok]
    obtain ⟨τ, hτ, fix2, -, -, act2⟩ := cfgReschedResultA H1
    have e2 : τ = σ2 := cfgOutcomeA (hτ.symm.trans h2)
    subst τ
    exact ⟨rfl, σ2, Q', R', he.trans (by rw [if_pos htc]; exact h2), H2, hk.trans hK1,
      ⟨fix2.curThread.trans fix1.curThread, fix2.curSc.trans fix1.curSc, fix2.idleThread.trans fix1.idleThread,
        fix2.curTime.trans fix1.curTime, fix2.consumedTime.trans fix1.consumedTime, rfl,
        fix2.curDomain.trans fix1.curDomain, fix2.domainTime.trans fix1.domainTime⟩,
      fun u hu => rel1 u (rel2 ▸ hu), fun h => late1 (rel2 ▸ h) hnr,
      (fun u hu => by rw [act2] at hu; cases hu), W1.trans (MFrA.of_sw hk w2) rfl rfl⟩
  · have htc : specPtr t ≠ σ1.curThread := by rw [H1.sch.curThread]; exact fun e => htcur (specPtr_inj e)
    cases h : runnable x.tcbState
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, htail _ rfl htcur, WP.spec_ok]
      exact ⟨True.intro, σ1, Z.Q, R', he.trans (by rw [if_neg htc, NonDet.when, if_neg (by simp [h])]; rfl), H1, hK1, fix1, rel1, fun h => late1 h hnr, fun _ e => Or.inl (act1 ▸ e), W1⟩
    · rw [if_pos rfl, hread, bind_ok, cfgTcbNeA, bind_ok, decide_eq_true htcur]
      simp only [↓reduceIte]
      repeat rw [cfgResultAssocA]
      refine WP.spec_bind (possible_switch_to_refinesA H1 t ht hon1 (fun z hz => by rw [hkt1] at hz; cases hz; exact h) hst1) ?_
      rintro s2 ⟨σ2, Q', h2, hk, w2, H2⟩
      obtain ⟨fix2, rel2, act2⟩ := cfgSwitchFixA H1 ht h2
      have hcur : L.curW s2 = L.curW s1 := by
        have e := fix2.curThread
        rw [H2.sch.curThread, H1.sch.curThread] at e
        exact specPtr_inj e
      simp only [bind_ok, uncurry_apply_pair, htail _ hcur htcur, WP.spec_ok]
      exact ⟨True.intro, σ2, Q', R', he.trans (by rw [if_neg htc, NonDet.when, if_pos h]; exact h2), H2,
        hk.trans hK1,
        ⟨fix2.curThread.trans fix1.curThread, fix2.curSc.trans fix1.curSc, fix2.idleThread.trans fix1.idleThread,
          fix2.curTime.trans fix1.curTime, fix2.consumedTime.trans fix1.consumedTime, rfl,
          fix2.curDomain.trans fix1.curDomain, fix2.domainTime.trans fix1.domainTime⟩,
        fun u hu => rel1 u (rel2 ▸ hu), fun h => late1 (rel2 ▸ h) hnr,
        fun u hu => (act2 u hu).imp (fun e => act1 ▸ e) (fun e => ⟨e.1, True.intro, e.2⟩),
        W1.trans (MFrA.of_sw hk w2) rfl rfl⟩

end

end Fl4ProofsA64.P3.Sched
