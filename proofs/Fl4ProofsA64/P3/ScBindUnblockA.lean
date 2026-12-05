/-
P3 (AArch64): the sporadic unblock between Bind's link writes and resume.
The temporary Bind relation leaves release-readiness of the target open.
When the refill is already ready, it is sufficient and the full relation
can run the unblock. A future refill gives the identity branch.
-/
import Fl4ProofsA64.P3.ScBindLinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64

noncomputable section

/-- The abstract test before Bind's sporadic unblock. -/
theorem bind_unblock_guardA {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) :
    ifSporadicActiveCurScTestRefillUnblockCheck (Z := Unit) (some p) σ =
      if x.scSporadic = true ∧ scActive x = true ∧ p ≠ σ.curSc then refillUnblockCheck p σ
      else ({((), σ)}, False) := by
  unfold ifSporadicActiveCurScTestRefillUnblockCheck ifCondRefillUnblockCheck
  simp only [Fl4Spec.NonDet.maybeM]
  rw [nd_bind_oneSc (getSchedContext_eqA hk), nd_gets_bindSc, nd_pure_bindSc]
  by_cases h1 : x.scSporadic = true <;> by_cases h2 : scActive x = true <;> by_cases h3 : p = σ.curSc <;>
    simp [Fl4Spec.NonDet.when, Fl4Spec.NonDet.pure, h1, h2, h3]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem bind_unblock_futureA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C) {x : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (ha : scActive x = true)
    (hr : refillReady σ.curTime (refillHd x) = false) :
    sporadic.unblock_check st s sc = ok s ∧
      refillUnblockCheck (Z := Unit) (scNameA m sc) σ = ({((), σ)}, False) := by
  have hn := H.inv.ne hk ha
  have hspec := getScRefillReady_eqA (σ := σ) hk hn
  rw [hr] at hspec
  have hread : sporadic.ready st s sc = ok false := eq_of_spec_fd <|
    WP.spec_mono (ready_refinesA H.scr H.sch.time hc hk ha) fun b hb =>
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hb.symm.trans hspec)))).1
  constructor
  · unfold sporadic.unblock_check
    obtain ⟨b, eq, -⟩ := spec_ex_fd (is_round_robin_refinesA H.scr hc hk)
    rw [eq, bind_ok]
    cases b <;> simp [hread, bind_ok]
  · unfold refillUnblockCheck
    rw [nd_bind_oneSc (isRoundRobin_eqA hk), nd_bind_oneSc hspec]
    simp [Fl4Spec.NonDet.when, Fl4Spec.NonDet.pure]

/-- The concrete test and step from the body of `schedcontext.bind_tcb`. -/
def bindUnblockA (st : machine.Store S) (s : S) (sc : U64) : Result S := do
  let spor ← sporadic.sc_sporadic st s sc
  if spor then
    let active ← sporadic.sc_active st s sc
    if active then
      let cur ← sched.cur_sc st s
      let other ← core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc sc cur
      if other then sporadic.unblock_check st s sc else ok s
    else ok s
  else ok s

/-- Relate the sporadic unblock after Bind has installed the reciprocal pair. -/
theorem bind_unblockA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {t sc : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (hc : sc ∈ Z.C) (h0 : sc ≠ 0#u64)
    (hn : specPtr t ∉ σ.releaseQueue) (hni : NotIdleScA m (scNameA m sc))
    {x : SchedContext} {n : Nat} {xt : Tcb} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hb : x.scTcb = some (specPtr t))
    (hbt : xt.tcbSchedContext = some (scNameA m sc)) :
    bindUnblockA st s sc ⦃ s' => ∃ σ',
      ifSporadicActiveCurScTestRefillUnblockCheck (Z := Unit) (some (scNameA m sc)) σ = ({((), σ')}, False) ∧
      SchedSRB st Z m κ s' σ' (specPtr t) ∧ UnbFrA (st := st) Z m s s' σ σ' ∧
      (refillReady σ.curTime (refillHd x) = true → ∀ y k, σ'.kheap (scNameA m sc) = some (.schedContext y k) →
        refillReady σ'.curTime (refillHd y) = true) ⦄ := by
  obtain ⟨x', n', hk', hx⟩ := H.scr.sc sc hc
  rw [hk] at hk'
  cases hk'
  have hsf := bind_unblock_guardA hk
  have hcur : σ.curSc = scNameA m (L.cscW s) := by
    rw [← H.sch.csc, H.sch.core]
    exact H.sch.curScOfW _ H.sch.cpuCs
  have scName_ne : sc ≠ L.cscW s → scNameA m sc ≠ σ.curSc := by
    intro he eq
    rw [hcur] at eq
    exact he (scRenA_inj m (H.sch.scOff _ hc) (H.sch.scOff _ H.cscC) eq)
  have hspor : sporadic.sc_sporadic st s sc = ok x.scSporadic := by
    rw [sc_sporadic_eq, if_neg h0, hx.sporadic]
    congr 1
    have e : sporA sc = scWA sc 64#u64 := by unfold sporA scWA layout.sc.SPORADIC; rfl
    rw [e]
    by_cases h : L.mem s (scWA sc 64#u64) = 0#u64 <;> simp [h]
  have hactive : sporadic.sc_active st s sc = ok (scActive x) := by
    unfold sporadic.sc_active
    rw [eq_of_spec_fd (obj.Sc.refill_max.spec (L := L) s sc), bind_ok]
    congr 1
    unfold scActive activeSc
    apply decide_eq_decide.2
    rw [gt_iff_valSc, hx.max]
    rfl
  have finish : ∀ s' σ',
      refillUnblockCheck (Z := Unit) (scNameA m sc) σ = ({((), σ')}, False) →
      SchedSRB st Z m κ s' σ' (specPtr t) → UnbFrA (st := st) Z m s s' σ σ' →
      scActive x = true → ∀ hr : refillReady σ.curTime (refillHd x) = true,
        ∀ y k, σ'.kheap (scNameA m sc) = some (.schedContext y k) → refillReady σ'.curTime (refillHd y) = true := by
    intro s' σ' he H' F ha hr y k hy
    have hm : ((), σ') ∈ (refillUnblockCheck (Z := Unit) (scNameA m sc) σ).1 := by rw [he]; rfl
    rcases unblock_resultA hk (H.inv.ne hk ha) hm with rfl | ⟨z, e, -, hz, -⟩
    · rw [hk] at hy; cases hy; exact hr
    · rw [e, updKSc_kheap, Function.update_self] at hy
      cases hy
      rw [F.time]
      exact ready_nowA σ _ hz
  have skip : ∀ y k, σ.kheap (scNameA m sc) = some (.schedContext y k) →
      refillReady σ.curTime (refillHd x) = true → refillReady σ.curTime (refillHd y) = true := by
    intro y k he hr
    rw [hk] at he
    cases he
    exact hr
  unfold bindUnblockA
  rw [hspor, bind_ok]
  by_cases hs : x.scSporadic = true
  · rw [if_pos hs, hactive, bind_ok]
    by_cases ha : scActive x = true
    · rw [if_pos ha, eq_of_spec_fd (sched.cur_sc.spec (L := L) s), bind_ok, sc_ne_eqA, bind_ok]
      change (if decide (sc ≠ L.cscW s) = true then sporadic.unblock_check st s sc else ok s) ⦃ _ ⦄
      by_cases he : sc = L.cscW s
      · have he' : scNameA m sc = σ.curSc := by rw [hcur, he]
        rw [if_neg (fun h => (of_decide_eq_true h) he), WP.spec_ok]
        refine ⟨σ, ?_, H, UnbFrA.refl Z m s σ, fun hr y k hy => skip y k hy hr⟩
        rw [hsf, if_neg (fun h => h.2.2 he')]
      · rw [decide_eq_true he, if_pos rfl]
        have hg := hsf.trans (if_pos ⟨hs, ha, scName_ne he⟩)
        by_cases hr : refillReady σ.curTime (refillHd x) = true
        · have hrib : RelIfBoundSc σ (specPtr t) := by
            intro q p y k hq hp hy hyA _
            rw [hkt] at hq; cases hq
            rw [hbt] at hp; cases hp
            rw [hk] at hy; cases hy
            exact ⟨hr, H.inv.suff hk ha hni⟩
          have hnrel : ∀ u ∈ σ.releaseQueue, ∀ z, σ.kheap u = some (.tcb z) → z.tcbSchedContext ≠ some (scNameA m sc) := by
            intro u hu z hz hzsc
            obtain ⟨y, k, hy, hyt⟩ := H.inv.back u z _ hz hzsc
            rw [hk] at hy; cases hy
            exact hn ((Option.some.inj (hyt.symm.trans hb)) ▸ hu)
          refine WP.spec_mono ((H.toA hrib).unblock_checkA hc hk ha (fun _ _ => hnrel)) ?_
          rintro s' ⟨σ', hspec, H', F⟩
          exact ⟨σ', hg.trans hspec, H'.toB (specPtr t), F, finish s' σ' hspec (H'.toB _) F ha⟩
        · obtain ⟨eq, hspec⟩ := bind_unblock_futureA H.toSchedSRN hc hk ha ((Bool.not_eq_true _) ▸ hr)
          rw [eq, WP.spec_ok]
          exact ⟨σ, hg.trans hspec, H, UnbFrA.refl Z m s σ, fun e => (hr e).elim⟩
    · rw [if_neg ha, WP.spec_ok]
      refine ⟨σ, ?_, H, UnbFrA.refl Z m s σ, fun hr y k hy => skip y k hy hr⟩
      rw [hsf, if_neg (fun h => ha h.2.1)]
  · rw [if_neg hs, WP.spec_ok]
    refine ⟨σ, ?_, H, UnbFrA.refl Z m s σ, fun hr y k hy => skip y k hy hr⟩
    rw [hsf, if_neg (fun h => hs h.1)]

end

end

end Fl4ProofsA64.P3.Sched
