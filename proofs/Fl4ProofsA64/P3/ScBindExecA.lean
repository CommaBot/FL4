/-
P3 (AArch64): the resume and ready-queue steps of local thread Bind.
A runnable target uses the existing resume refinement. For a non-runnable
target the decoder's release check restores the released-IPC-queues invariant.
-/
import Fl4ProofsA64.P3.ScBindUnblockA
import Fl4ProofsA64.P3.ScTailA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64

noncomputable section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- Resume the newly bound local thread, including the decoder-checked blocked case. -/
theorem bind_resumeA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {sc t : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (a : A)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hc : sc ∈ Z.C) (ht : t ∈ Z.T) (h0 : sc ≠ 0#u64) (hon : L.mem s (affA t) = L.cpu s)
    (hcpu : L.mem s (scCoreA sc) = L.cpu s) (hni : NotIdleScA m (scNameA m sc))
    {x : Tcb} {y : SchedContext} {n : Nat}
    (hkt : σ.kheap (specPtr t) = some (.tcb x)) (hks : σ.kheap (scNameA m sc) = some (.schedContext y n))
    (hsw : L.mem s (scA t) = sc) (hts : x.tcbSchedContext = some (scNameA m sc)) (hstc : y.scTcb = some (specPtr t))
    (hnq : ∀ d p, specPtr t ∉ σ.readyQueues d p) (hnr : specPtr t ∉ σ.releaseQueue)
    (hst : StEqA Z.T (L.mem s) σ)
    (hb : runnable x.tcbState = false → inClassRSc x.tcbState x.tcbFault →
      scActive y = true → refillReady σ.curTime (refillHd y) = true) :
    schedcontext.resume st ar s a sc ⦃ r => r.2 = a ∧ ∃ σ' R',
      schedContextResume (Z := Unit) (scNameA m sc) σ = ({((), σ')}, False) ∧ σ'.kheap = σ.kheap ∧
      SchedSRA st { Z with R := R' } m κ r.1 σ' ∧ StEqA Z.T (L.mem r.1) σ' ∧
      MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  have ht0 := (tcb_ne01Sc (H.core.tcbs t ht)).1
  obtain ⟨y', n', hky, hy⟩ := H.scr.sc sc hc
  rw [hks] at hky; cases hky
  have htw : L.mem s (scTcbA sc) = t := by
    have he := hy.tcb
    rw [← scTcbA_eqSc, hstc] at he
    by_cases e : L.mem s (scTcbA sc) = 0#u64
    · rw [e, optRefS_zero] at he
      cases he
    · rw [optRefS_ne e] at he
      exact specPtr_inj (Option.some.inj he).symm
  have hr0 := (H.relOn ht hon).2 hnr
  by_cases hrun : runnable x.tcbState = true
  · refine WP.spec_mono (resume_refinesA H a hmb hc ht hon htw hsw h0 hcpu hni
      (H.qBit0 ht hon hnq) hr0 hnq (fun z hz => by rw [hkt] at hz; cases hz; exact hrun) hst) ?_
    rintro ⟨s', a'⟩ ⟨ea, σ', R', hr, hk, -, -, -, -, hw, wf, H'⟩
    have w : WritesIn st s s' (SWrA (st := st) Z s) := wf.mono fun _ h =>
      h.elim (fun hh => H.qfoot_swr (fun u hu => by
        rcases List.mem_cons.1 hu with rfl | hm
        · exact ht
        · exact H.core.memTR H.sch.cpuCs hm) H.sch.cpuCs ht hh) (fun e => by rw [e]; exact H.repr_swr)
    exact ⟨ea, σ', R', hr, hk, H', fun u hu z hz => by rw [hw u hu]; exact hst u hu z (by rw [← hk]; exact hz),
      MFrA.of_sw hk w⟩
  · have hr : runnable x.tcbState = false := (Bool.not_eq_true _) ▸ hrun
    have hsa : schedulable (specPtr t) σ ≠ true := fun h => hrun ((schedulable_partsA h).1 _ hkt)
    have hs0 : schedulable (specPtr t) σ = false := (Bool.not_eq_true _) ▸ hsa
    have e : sched.is_schedulable st s t = ok false := by
      rw [is_schedulable_eqA, schedulable_eqA H.toSchedSRN ht (H.relOn ht hon) hst, hs0]
    have hf : SchedSRA st Z m κ s σ :=
      ⟨H.toSchedSRN, fun u z hz hzC => by
        by_cases hu : u = specPtr t
        · subst u
          rw [hkt] at hz; cases hz
          intro z p sy sn hz hp hy' ha _
          rw [hkt] at hz; cases hz
          rw [hts] at hp; cases hp
          rw [hks] at hy'; cases hy'
          exact ⟨hb hr hzC ha, H.inv.suff hks ha hni⟩
        · exact H.rdEx u z hu hz hzC⟩
    unfold schedcontext.resume
    rw [eq_of_spec_fd (obj.Sc.is_null.spec sc), bind_ok, decide_eq_false h0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s sc), bind_ok, htw,
      eq_of_spec_fd (obj.Tcb.is_null.spec t), bind_ok, decide_eq_false ht0]
    simp only [Bool.false_eq_true, ↓reduceIte, e, bind_ok, WP.spec_ok]
    refine ⟨True.intro, σ, Z.R, ?_, rfl, hf, hst, MFrA.refl Z m s σ⟩
    rw [resume_spec_eqA hks hstc hkt (H.inv.ne hks) (fun h => (hsa h).elim) (hnq _ _),
      if_neg (fun h => hsa h.1)]

/-- The final enqueue and reschedule agree with the abstract conditional. -/
theorem bind_enqueueA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hst : StEqA Z.T (L.mem s) σ) :
    (do
      let b ← sched.is_schedulable st s t
      if b then
        let s' ← sched.enqueue st s t
        sched.reschedule_required st s'
      else ok s) ⦃ s' => ∃ σ' Q',
      (do
        let b ← Fl4Spec.NonDet.gets (schedulable (Z := Unit) (specPtr t))
        Fl4Spec.NonDet.when b (do
          tcbSchedAction tcbSchedEnqueue (specPtr t)
          rescheduleRequired)) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q' } m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ⦄ := by
  rw [is_schedulable_eqA, bind_ok, schedulable_eqA H.toSchedSRN ht (H.relOn ht hon) hst]
  by_cases hb : schedulable (specPtr t) σ = true
  · rw [if_pos hb]
    obtain ⟨hr, hnr⟩ := schedulable_partsA hb
    refine WP.spec_bind (enqueue_refines_localA H t ht hon (fun _ => (H.relOn ht hon).2 hnr) hr) ?_
    rintro s1 ⟨σ1, he, hk, -, -, w, H1⟩
    have hst1 : StEqA Z.T (L.mem s1) σ1 := by
      intro u hu z hz
      rw [hk] at hz
      rw [show L.mem s1 (stA u) = L.mem s (stA u) from ?_]
      · exact hst u hu z hz
      · rw [stA_eq]
        exact field_qfoot H.core.tcbs
          (fun q hq => (List.mem_cons.1 hq).elim (fun e => e.symm ▸ ht)
            (H.core.memT (H.core.aff t ht) (H.core.prio t ht)))
          (H.core.nodes _ (H.core.aff t ht)) (H.core.nodes _ H.sch.cpuCs) ht (w.mono fun _ h => h.toQFoot)
          hu (by simp) (by simp) (by simp) (by simp)
    refine WP.spec_mono (reschedule_required_refinesA H1 hst1) ?_
    rintro s2 ⟨σ2, Q', hres, hk2, -, w2, H2⟩
    refine ⟨σ2, Q', ?_, H2, (MFrA.of_sw hk (w.mono fun _ h => H.toSchedSRN.enq_swr ht h)).trans
      (MFrA.of_sw hk2 w2) rfl rfl⟩
    rw [nd_gets_bindSc, Fl4Spec.NonDet.when, if_pos hb, nd_bind_oneSc he, hres]
  · rw [if_neg hb, WP.spec_ok]
    refine ⟨σ, Z.Q, ?_, H, MFrA.refl Z m s σ⟩
    rw [nd_gets_bindSc, Fl4Spec.NonDet.when, if_neg hb]; rfl

end

end Fl4ProofsA64.P3.Sched
