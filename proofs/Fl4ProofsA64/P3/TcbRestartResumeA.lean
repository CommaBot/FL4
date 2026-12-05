/-
P3 (AArch64): the SC resume tail of `sched.restart`, with the branch exposed.

`restartScResume_fl4A` / `restartScResume_fromTargetA` are `tcbScResume_fl4A` /
`tcbResumeSc_fromTargetA` (TcbInvokeResumeA, TcbInvokeScBacklinkA) with the same proofs, except
that the unchanged outcome is reported as `r.1 = s ∧ σ' = σ` together with the fact that a
schedulable bound thread then has a ready and FL4-sufficient head (the original returns only a
caller relation `R`, which cannot carry that), and that `R` is required only after a postpone.

No named premise.
-/
import Fl4ProofsA64.P3.TcbInvokeScBacklinkA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64 Sched

noncomputable section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

theorem restartScResume_fl4A {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {q t : U64} (hq : q ≠ 0#u64) (ht : t ≠ 0#u64)
    (hc : q ∈ Z.C) {sc : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m q) = some (.schedContext sc n))
    (hbt : sc.scTcb = some (specPtr t)) (htcb : obj.Sc.tcb st q s = ok t)
    (hsched : sched.is_schedulable st s t = ok (schedulable (specPtr t) σ))
    {x : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb x))
    (hact : schedulable (specPtr t) σ = true → scActive sc = true)
    (hnq : specPtr t ∉ σ.readyQueues x.tcbDomain x.tcbPriority)
    (hm : Fl4MinBudgetAgreeA ar a)
    (R : S → State Unit → Prop)
    (hp : sched.postpone st s q ⦃ s' => ∃ σ', postpone (scNameA m q) σ = ({((), σ')}, False) ∧ R s' σ' ⦄) :
    schedcontext.resume st ar s a q ⦃ r => r.2 = a ∧ ∃ σ',
      fl4SchedContextResume (scNameA m q) σ = ({((), σ')}, False) ∧ ((r.1 = s ∧ σ' = σ ∧ (schedulable (specPtr t) σ = true → refillReady σ.curTime (refillHd sc) = true ∧ fl4RefillSufficient 0 (refillHd sc) = true)) ∨ R r.1 σ') ⦄ := by
  have hspec := tcbResumeSc_boundA hk hbt hkt (H.inv.ne hk) hact hnq
  unfold schedcontext.resume
  simp only [eq_of_spec_fd (obj.Sc.is_null.spec _), hq, decide_false, Bool.false_eq_true, ite_false,
    bind_ok, htcb, eq_of_spec_fd (obj.Tcb.is_null.spec _), ht, hsched]
  by_cases hs : schedulable (specPtr t) σ = true
  swap
  · rw [if_neg hs, WP.spec_ok]
    exact ⟨rfl, σ, hspec.trans (if_neg (fun h => hs h.1)), Or.inl ⟨rfl, rfl, fun h => absurd h hs⟩⟩
  rw [if_pos hs]
  have ha := hact hs
  have hne := H.inv.ne hk ha
  have late (hb : (refillReady σ.curTime (refillHd sc) &&
      fl4RefillSufficient 0 (refillHd sc)) = false) :
      (do let s' ← sched.postpone st s q; ok (s', a)) ⦃ r => r.2 = a ∧ ∃ σ',
        fl4SchedContextResume (scNameA m q) σ = ({((), σ')}, False) ∧ ((r.1 = s ∧ σ' = σ ∧ (schedulable (specPtr t) σ = true → refillReady σ.curTime (refillHd sc) = true ∧ fl4RefillSufficient 0 (refillHd sc) = true)) ∨ R r.1 σ') ⦄ := by
    refine WP.spec_bind hp fun s' ⟨σ', hσ, hR'⟩ => ?_
    rw [WP.spec_ok]
    exact ⟨rfl, σ', hspec.trans ((if_pos ⟨hs, hb⟩).trans hσ), Or.inr hR'⟩
  refine WP.spec_bind (ready_refinesA H.scr H.sch.time hc hk ha) ?_
  intro b hb
  rw [getScRefillReady_eqA hk hne] at hb
  have he : refillReady σ.curTime (refillHd sc) = b :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hb))).1
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact late (by rw [he, Bool.false_and])
  · simp only [ite_true]
    refine WP.spec_bind (fl4_sufficient_refinesA a H.scr hc hk ha 0#u64 hm) ?_
    intro enough henough
    cases enough
    · simp only [Bool.false_eq_true, ite_false]
      exact late (by rw [he, Bool.true_and]; exact henough)
    · change fl4RefillSufficient (0 : Data) (refillHd sc) = true at henough
      simp only [ite_true, WP.spec_ok]
      exact ⟨trivial, σ, hspec.trans (if_neg (by rw [he, Bool.true_and, henough]; simp)), Or.inl ⟨trivial, rfl, fun _ => ⟨he, henough⟩⟩⟩

/-- At the restart or bind resume site, the live TCB link identifies a
    reciprocal SC. The decoded queue exclusion discharges the MCS assert. -/
theorem restartScResume_fromTargetA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) {t : U64}
    (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hQ : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (hm : Fl4MinBudgetAgreeA ar a)
    (R : S → State Unit → Prop)
    (hp :
      let q := L.mem s (scA t)
      q ≠ 0#u64 → sched.postpone st s q ⦃ s' => ∃ σ',
        postpone (scNameA m q) σ = ({((), σ')}, False) ∧ R s' σ' ⦄) :
    schedcontext.resume st ar s a (L.mem s (scA t)) ⦃ r => r.2 = a ∧ ∃ σ',
      (do
        let p ← getTcbObjRef Tcb.tcbSchedContext (specPtr t)
        NonDet.maybeM fl4SchedContextResume p) σ = ({((), σ')}, False) ∧ ((r.1 = s ∧ σ' = σ ∧ (L.mem s (scA t) ≠ 0#u64 → ∀ y n, σ.kheap (scNameA m (L.mem s (scA t))) = some (.schedContext y n) → schedulable (specPtr t) σ = true → refillReady σ.curTime (refillHd y) = true ∧ fl4RefillSufficient 0 (refillHd y) = true)) ∨ R r.1 σ') ⦄ := by
  obtain ⟨x, hkt, hx⟩ := H.sch.tcb t ht
  let q := L.mem s (scA t)
  have hx' : x.tcbSchedContext = optScA m q := hx
  have hRead : getTcbObjRef Tcb.tcbSchedContext (specPtr t) σ = ({(x.tcbSchedContext, σ)}, False) :=
    threadGet_eqSc _ hkt
  by_cases h0 : q = 0#u64
  · have hn : x.tcbSchedContext = none := by rw [hx', h0, optScA, if_pos rfl]
    change schedcontext.resume st ar s a q ⦃ _ ⦄
    rw [h0, tcbScResume_nullA, WP.spec_ok]
    refine ⟨rfl, σ, ?_, Or.inl ⟨rfl, rfl, fun h => absurd h0 h⟩⟩
    rw [nd_bind_oneSc hRead, hn]
    rfl
  have ht0 : t ≠ 0#u64 := (tcb_ne01Sc (H.core.tcbs t ht)).1
  have hc : q ∈ Z.C := H.rest.scMem t ht h0
  have hxp : x.tcbSchedContext = some (scNameA m q) := by
    rw [hx', optScA, if_neg h0, scNameA_eq]
  obtain ⟨y, ny, hky, hym⟩ := H.scr.sc q hc
  obtain ⟨z, nz, hkz, hz⟩ := H.inv.back _ _ _ hkt hxp
  rw [hky] at hkz
  cases hkz
  have hTcbWord : L.mem s (scTcbA q) = t := by
    have he := hym.tcb
    rw [← scTcbA_eqSc, hz] at he
    by_cases h : L.mem s (scTcbA q) = 0#u64
    · rw [h, optRefS_zero] at he
      cases he
    · rw [optRefS_ne h] at he
      exact specPtr_inj (Option.some.inj he).symm
  have hScRead : obj.Sc.tcb st q s = ok t :=
    (eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s q)).trans (congrArg ok hTcbWord)
  have hnq : specPtr t ∉ σ.readyQueues x.tcbDomain x.tcbPriority := by
    obtain ⟨w, hkw, hd, _, hPriority⟩ := H.rest.prio t ht
    rw [hkt] at hkw
    cases hkw
    have hRp : BitVec.ofNat 8 (L.mem s (prioA t)).val = x.tcbPriority := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, hPriority]
      exact Nat.mod_eq_of_lt x.tcbPriority.isLt
    rw [hd, ← hRp, H.rest.rq _ (H.core.prio t ht), mem_map_specPtrSc, ← hon]
    exact fun h => (H.core.queued t ht).2 h hQ
  have hSchedEq := schedulable_eqA H ht (H.relOn ht hon) hst
  have hSched : sched.is_schedulable st s t = ok (schedulable (specPtr t) σ) := by
    rw [is_schedulable_eqA, hSchedEq]
  have hAct : schedulable (specPtr t) σ = true → scActive y = true := by
    intro h
    have hp0 := (of_decide_eq_true (hSchedEq.trans h)).2.2.1
    change L.rmax s q > 0#u64 at hp0
    rw [gt_iff_valSc, hym.max] at hp0
    change 0 < y.scRefillMax at hp0
    simpa only [scActive, activeSc, decide_eq_true_eq] using hp0
  change schedcontext.resume st ar s a q ⦃ _ ⦄
  refine WP.spec_mono (restartScResume_fl4A H h0 ht0 hc hky hz hScRead hSched hkt hAct hnq hm R (hp h0)) ?_
  rintro r ⟨ha, σ', hr, hD⟩
  refine ⟨ha, σ', ?_, ?_⟩
  · rw [nd_bind_oneSc hRead, hxp]
    exact hr
  · rcases hD with ⟨e1, e2, hc'⟩ | hR'
    · exact Or.inl ⟨e1, e2, fun _ y n hy hs' => by rw [hky] at hy; cases hy; exact hc' hs'⟩
    · exact Or.inr hR'

end
end Fl4ProofsA64.P3
