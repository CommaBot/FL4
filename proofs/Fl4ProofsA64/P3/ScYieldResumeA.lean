/-
P3 (AArch64): resume in YieldTo. The scheduler's released-SC invariant
makes resume a stutter for a local bound target.
-/
import Fl4ProofsA64.P3.ScResumeA
import Fl4ProofsA64.P3.ScSwitchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64 Fl4Spec

noncomputable section

private theorem yieldResume_specA {σ : State Unit} {p t : ObjRef} {x : SchedContext} {n : Nat} {xt : Tcb}
    (hk : σ.kheap p = some (.schedContext x n)) (htc : x.scTcb = some t) (hkt : σ.kheap t = some (.tcb xt))
    (hne : scActive x = true → x.scRefills ≠ [])
    (hrel : schedulable t σ = true → scActive x = true ∧ releasedSc σ x) :
    schedContextResume (Z := Unit) p σ = ({((), σ)}, False) := by
  unfold schedContextResume
  rw [nd_bind_oneSc (getSchedContext_eqA hk), htc,
    nd_bind_oneSc (show NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False) from rfl), nd_gets_bindSc]
  cases e : schedulable t σ
  · rfl
  · obtain ⟨ha, hr, hs⟩ := hrel e
    simp only [NonDet.when, ↓reduceIte]
    rw [nd_bind_oneSc (threadGet_eqSc _ hkt), nd_bind_oneSc (getScRefillReady_eqA hk (hne ha)),
      nd_bind_oneSc (getScRefillSufficient_eqA hk (hne ha) 0)]
    have hs' : refillSufficient (0#64) (refillHd x) = true := hs
    simp [ha, hr, hs']
    rfl

/-- The A64 YieldTo target's resume agrees with the abstract resume, and
both keep the input state. A non-schedulable target takes the early exit. -/
theorem yield_resume_noopA {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) (a : A)
    {sc t : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (htw : L.mem s (scTcbA sc) = t)
    (hts : L.mem s (scA t) = sc)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄) :
    schedcontext.resume st ar s a sc ⦃ r => r = (s, a) ∧
      schedContextResume (Z := Unit) (scNameA m sc) σ = ({((), σ)}, False) ⦄ := by
  obtain ⟨x, n, hk, hx⟩ := H.scr.sc sc hc
  obtain ⟨xt, hkt, hxt⟩ := H.sch.tcb t ht
  have ht0 : t ≠ 0#u64 := fun e => (H.core.tcbs t ht).ne0 (by rw [e]; rfl)
  have htc : x.scTcb = some (specPtr t) := by rw [hx.tcb, ← scTcbA_eqSc, htw, optRefS_ne ht0]
  have hxt' : xt.tcbSchedContext = some (scNameA m sc) := by rw [hxt, hts]; simp [optScA, hsc0, scNameA_eq]
  have he := schedulable_eqA H.toSchedSRN ht (H.relOn ht hon) hst
  have rel : schedulable (specPtr t) σ = true → scActive x = true ∧ releasedSc σ x := by
    intro h
    obtain ⟨hrun, hnr⟩ := schedulable_partsA h
    have hp := (of_decide_eq_true (he.trans h)).2.2.1
    rw [hts, gt_iff_valSc, hx.max] at hp
    have ha : scActive x = true := by simpa [scActive, activeSc] using hp
    exact ⟨ha, H.rd _ xt hkt (Or.inl (hrun xt hkt)) xt _ x n hkt hxt' hk ha hnr⟩
  have hspec := yieldResume_specA hk htc hkt (H.inv.ne hk) rel
  unfold schedcontext.resume
  rw [eq_of_spec_fd (obj.Sc.is_null.spec sc), bind_ok, decide_eq_false hsc0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eq_of_spec_fd (obj.Sc.tcb.spec s sc), bind_ok, htw,
    eq_of_spec_fd (obj.Tcb.is_null.spec t), bind_ok, decide_eq_false ht0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [is_schedulable_eqA, bind_ok, he]
  cases e : schedulable (specPtr t) σ
  · exact (WP.spec_ok _).2 ⟨rfl, hspec⟩
  · simp only [↓reduceIte]
    obtain ⟨ha, hr, hs⟩ := rel e
    have hn := H.inv.ne hk ha
    refine WP.spec_bind (ready_refinesA H.scr H.sch.time hc hk ha) ?_
    intro b hb
    rw [getScRefillReady_eqA hk hn, hr] at hb
    have eb := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hb))).1
    rw [← eb]
    simp only [↓reduceIte]
    refine WP.spec_bind (sufficient_refinesA a H.scr hc hk ha 0#u64 hmb) ?_
    intro b' hb'
    rw [getScRefillSufficient_eqA hk hn] at hb'
    change ({(refillSufficient 0 (refillHd x), σ)}, False) = _ at hb'
    rw [hs] at hb'
    have eb' := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hb'))).1
    rw [← eb']
    exact (WP.spec_ok _).2 ⟨rfl, hspec⟩

end

end Fl4ProofsA64.P3.Sched
