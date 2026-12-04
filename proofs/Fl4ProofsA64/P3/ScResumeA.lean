/-
P3 (aarch64, A64-P3-MCS gen 6): **`sched_context_resume`** on the donation block's relation (ruling 23:44Z gen-6
item 1; x86 `P3/ScResume`'s `resume_spec_eq` / `resume_refines`, ported).

* `sufficient_of_minA` / **`ScInvA.suff`**: with `ScInvA` (`RefOKA` / `RRokA`: the head holds `MIN_BUDGET`) an active
  SC's head refill is always sufficient, so `resume` postpones exactly when the head is not ready.
  (gen 8) Only for a non-idle SC (`NotIdleScA`, ruling 00:50Z: `ScInvA.rr` excludes idle SCs); `resume_refinesA`
  takes `hni`, which `maybe_donate_localA` derives from `ScInvA.ntfnIdle` / `ntfnIdleOf`.
* **`resume_spec_eqA`** (x86 `resume_spec_eq`): l4v `sched_context_resume` of a bound SC.
* **`resume_refinesA`** (x86 `resume_refines`): FL4's `schedcontext::resume sc` of an SC bound both ways to a local
  runnable thread `t` in no queue refines `sched_context_resume`: single outcome, heap / action / clock / ready
  queues kept, and **`SchedSRA`** (with `rd`) after, from the donation block's `SchedSRB` (ruling 23:44Z item 1: the
  relation relaxing `rd` at `t`); when `t` ends in the release queue its SC's head is not ready (for the sporadic
  unblock that follows in `send_signal`).

No named premise. Hypotheses: as `postpone_refinesA`, + `hst` (`StEqA`), `hmb` (the platform's `MIN_BUDGET`, as
`sufficient_refinesA`).
-/
import Fl4ProofsA64.P3.ScPostA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

section Spec
open Fl4SpecA64 Fl4Spec

theorem sufficient_of_minA {y : SchedContext} (h : MIN_BUDGET ≤ (refillHd y).rAmount) :
    refillSufficient 0 (refillHd y) = true := by
  unfold refillSufficient refillCapacity
  have h0 : ¬ (refillHd y).rAmount < 0 := by rw [BitVec.lt_def]; simp
  simp only [h0, ↓reduceIte, decide_eq_true_eq]
  have e : (refillHd y).rAmount - 0 = (refillHd y).rAmount := by bv_omega
  rw [e]; exact h

/-- An active SC's head refill is sufficient (`RefOKA` / `RRokA` hold `MIN_BUDGET`). -/
theorem ScInvA.suff {m : McState} {σ : State Unit} (h : ScInvA m σ) {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) (ha : scActive y = true) (hni : NotIdleScA m p) :
    refillSufficient 0 (refillHd y) = true := by
  by_cases hp : y.scPeriod = 0
  · exact sufficient_of_minA ((h.rr p y n hk ha hp).2 hni).2.2
  · exact sufficient_of_minA (h.refills p y n hk ha hp).2.2.2

/-- l4v `sched_context_resume` of a bound SC (x86 `resume_spec_eq`). -/
theorem resume_spec_eqA {σ : State Unit} {p t : ObjRef} {x : SchedContext} {n : Nat} {xt : Tcb}
    (hk : σ.kheap p = some (.schedContext x n)) (htc : x.scTcb = some t) (hkt : σ.kheap t = some (.tcb xt))
    (hne : scActive x = true → x.scRefills ≠ [])
    (hrun : schedulable t σ = true → runnable xt.tcbState = true ∧ scActive x = true)
    (hnq : t ∉ σ.readyQueues xt.tcbDomain xt.tcbPriority) :
    schedContextResume (Z := Unit) p σ =
      if schedulable t σ = true ∧ ¬(refillReady σ.curTime (refillHd x) = true ∧
        refillSufficient 0 (refillHd x) = true) then postpone p σ else ({((), σ)}, False) := by
  unfold schedContextResume
  rw [nd_bind_oneSc (getSchedContext_eqA hk), htc,
    nd_bind_oneSc (show NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False) from rfl), nd_gets_bindSc]
  by_cases hs : schedulable t σ = true
  · obtain ⟨h1, h2⟩ := hrun hs
    simp only [NonDet.when, hs, ↓reduceIte, true_and]
    rw [nd_bind_oneSc (threadGet_eqSc _ hkt), nd_bind_oneSc (getScRefillReady_eqA hk (hne h2)),
      nd_bind_oneSc (getScRefillSufficient_eqA hk (hne h2) 0)]
    by_cases hc : refillReady σ.curTime (refillHd x) = true ∧ refillSufficient 0 (refillHd x) = true
    · rw [if_neg (fun h => h.2.2 hc), if_neg (fun h => h hc)]; rfl
    · rw [if_pos ⟨h1, h2, hc⟩, if_pos hc]
      unfold getTcbQueue
      rw [nd_bind_oneSc (threadGet_eqSc _ hkt), nd_bind_oneSc (threadGet_eqSc _ hkt), nd_bind_oneSc (nd_gets_bindSc _ _ σ),
        nd_bind_oneSc (assert_trueSc hnq σ)]
  · simp only [NonDet.when, hs, Bool.false_eq_true, ↓reduceIte, false_and]; rfl

end Spec

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **`resume` refines `sched_context_resume`** (x86 `resume_refines`; module docstring). -/
theorem resume_refinesA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    {sc t : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (a : A)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (htw : L.mem s (scTcbA sc) = t) (hts : L.mem s (scA t) = sc)
    (hsc0 : sc ≠ 0#u64) (hcpu : L.mem s (scCoreA sc) = L.cpu s) (hni : NotIdleScA m (scNameA m sc))
    (hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (hr0 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hnqs : ∀ d p, specPtr t ∉ σ.readyQueues d p)
    (hrunt : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hst : StEqA Z.T (L.mem s) σ) :
    schedcontext.resume st ar s a sc ⦃ r => r.2 = a ∧ ∃ σ' R',
      Fl4SpecA64.schedContextResume (Z := Unit) (scNameA m sc) σ = ({((), σ')}, False) ∧
      σ'.kheap = σ.kheap ∧ σ'.schedulerAction = σ.schedulerAction ∧ σ'.curTime = σ.curTime ∧
      σ'.readyQueues = σ.readyQueues ∧
      (specPtr t ∈ σ'.releaseQueue → ∀ y n, σ.kheap (scNameA m sc) = some (.schedContext y n) →
        Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd y) = false) ∧
      (∀ y ∈ Z.T, L.mem r.1 (stA y) = L.mem s (stA y)) ∧
      WritesIn st s r.1 (fun b => L.QFootN s (t :: Z.R (L.cpu s)) (L.cpu s) RelOffs t b ∨ b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ∧ SchedSRA st { Z with R := R' } m κ r.1 σ' ⦄ := by
  have hrq : specPtr t ∉ σ.releaseQueue := (H.relOn ht hon).1 hr0
  have ht0 : t ≠ 0#u64 := fun e => (H.core.tcbs t ht).ne0 (by rw [e]; rfl)
  obtain ⟨xt, hkt, hsct⟩ := H.sch.tcb t ht
  obtain ⟨xs, ns, hks, hxs⟩ := H.scr.sc sc hsc
  have hsct' : xt.tcbSchedContext = some (scNameA m sc) := by
    rw [hsct, hts]; unfold optScA; rw [if_neg hsc0]; rfl
  have htc : xs.scTcb = some (specPtr t) := by rw [hxs.tcb, ← scTcbA_eqSc, htw, optRefS_ne ht0]
  have hrunx := hrunt xt hkt
  have hfl : L.mem s (stA t) = sched.TS_RUNNING ∨ L.mem s (stA t) = sched.TS_RESTART ∨
      L.mem s (stA t) = sched.TS_RUNNING_VM := (runnable_iffA (hst t ht xt hkt)).2 hrunx
  have hsched := schedulable_eqA H.toSchedSRN ht (H.relOn ht hon) hst
  have hpos : L.rmax s (L.mem s (scA t)) > 0#u64 ↔ Fl4SpecA64.scActive xs = true := by
    rw [hts, gt_iff_valSc]
    simp only [Fl4SpecA64.scActive, Fl4SpecA64.activeSc, decide_eq_true_eq, ← hxs.max]
    simp
  have hsa : Fl4SpecA64.schedulable (specPtr t) σ = Fl4SpecA64.scActive xs := by
    rw [← hsched]
    by_cases ha : Fl4SpecA64.scActive xs = true
    · rw [ha]; exact decide_eq_true ⟨hfl, by rw [hts]; exact hsc0, hpos.2 ha, hr0⟩
    · rw [Bool.not_eq_true] at ha; rw [ha]
      exact decide_eq_false (fun ⟨_, _, h3, _⟩ => by rw [hpos.1 h3] at ha; cases ha)
  have hspec := resume_spec_eqA hks htc hkt (fun ha => H.inv.ne hks ha)
    (fun hs => ⟨hrunx, by rw [← hsa]; exact hs⟩) (hnqs _ _)
  have hrib : (∀ y n, σ.kheap (scNameA m sc) = some (.schedContext y n) → Fl4SpecA64.scActive y = true →
      releasedSc σ y) → RelIfBoundSc σ (specPtr t) := by
    intro h x scp y n h1 h2 h3 h4 _
    rw [hkt] at h1; cases h1
    rw [hsct'] at h2; cases h2
    exact h y n h3 h4
  unfold schedcontext.resume
  refine WP.spec_bind (obj.Sc.is_null.spec sc) ?_
  rintro b rfl
  rw [decide_eq_false hsc0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine WP.spec_bind (obj.Sc.tcb.spec s sc) ?_
  rintro i rfl
  rw [htw]
  refine WP.spec_bind (obj.Tcb.is_null.spec t) ?_
  rintro b rfl
  rw [decide_eq_false ht0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [is_schedulable_eqA, bind_ok, hsched, hsa]
  by_cases ha : Fl4SpecA64.scActive xs = true
  · rw [if_pos ha]
    have hne := H.inv.ne hks ha
    have hsf := H.inv.suff hks ha hni
    refine WP.spec_bind (ready_refinesA H.scr H.sch.time hsc hks ha) ?_
    intro b3 hb3
    rw [getScRefillReady_eqA hks hne] at hb3
    have eb3 : Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd xs) = b3 :=
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hb3))).1
    by_cases h3 : b3 = true
    · rw [if_pos h3]
      refine WP.spec_bind (sufficient_refinesA a H.scr hsc hks ha 0#u64 hmb) ?_
      intro b4 hb4
      rw [getScRefillSufficient_eqA hks hne] at hb4
      have eb4 : Fl4SpecA64.refillSufficient (0#u64 : U64).bv (Fl4SpecA64.refillHd xs) = b4 :=
        (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hb4))).1
      have h4 : b4 = true := by rw [← eb4]; exact hsf
      rw [if_pos h4, WP.spec_ok]
      refine ⟨rfl, σ, Z.R, ?_, rfl, rfl, rfl, rfl, fun h => absurd h hrq, fun _ _ => rfl, WritesIn.refl _ _,
        H.toA (hrib fun y n hy _ => ?_)⟩
      · rw [hspec, if_neg (fun h => h.2 ⟨eb3.trans h3, hsf⟩)]
      · rw [hks] at hy; cases hy; exact ⟨eb3.trans h3, hsf⟩
    · rw [if_neg h3]
      have hta : (L.rmax s sc).val ≠ 0 := by
        rw [hxs.max]; simp [Fl4SpecA64.scActive, Fl4SpecA64.activeSc] at ha; omega
      refine WP.spec_bind (postpone_refinesA H hsc ht hon htw hts hsc0 hcpu hq0 hr0 hta hnqs hrunt) ?_
      rintro s1 ⟨σ', R', hp, hk', ha', hct', hrqs', -, -, hst1, hw1, H'⟩
      rw [WP.spec_ok]
      refine ⟨rfl, σ', R', ?_, hk', ha', hct', hrqs', fun _ y n hy => ?_, hst1, hw1, H'⟩
      · rw [hspec, if_pos ⟨by rw [hsa]; exact ha, fun h => h3 (eb3.symm.trans h.1)⟩]; exact hp
      · rw [hks] at hy; cases hy; rw [eb3]; simpa using h3
  · rw [if_neg ha, WP.spec_ok]
    refine ⟨rfl, σ, Z.R, ?_, rfl, rfl, rfl, rfl, fun h => absurd h hrq, fun _ _ => rfl, WritesIn.refl _ _,
      H.toA (hrib fun y n hy hay => ?_)⟩
    · rw [hspec, if_neg (fun h => ha (by rw [← hsa]; exact h.1))]
    · rw [hks] at hy; cases hy; exact absurd hay ha
end

end

end Fl4ProofsA64.P3.Sched
