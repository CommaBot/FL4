import Fl4ProofsA64.P3.ScCfgRingA

/-! ConfigureFlags selects a round-robin reset, a periodic update, or a
periodic reset. The current SC's post-update head remains ready. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

def cfgRefillSelectA (p : ObjRef) (owner : Option ObjRef) (b per : Ticks) (num : Nat) :
    SMonad Unit Unit :=
  if per = b then refillNew p MIN_REFILLS b 0
  else do
    let active ← getScActive p
    if active ∧ owner ≠ none then
      let t ← NonDet.assertOpt owner
      let sts ← getThreadState t
      if runnable sts then refillUpdate p per b num else refillNew p num b per
    else refillNew p num b per

private theorem cfgReadyAtNowA (r : Refill) (now : Ticks) :
    refillReady now { r with rTime := now } = true := by
  change decide (now + (0 : Ticks) ≤ now) = true
  apply decide_eq_true
  bv_omega

private theorem cfgNewReadyA (x : SchedContext) (now b p : Ticks) (num : Nat) :
    refillReady now (refillHd (cfgNewScA x now num b p)) = true := by
  unfold cfgNewScA cfgNewRefillsA
  split <;> exact cfgReadyAtNowA ⟨now, b⟩ now

private theorem cfgUpdateReadyA (x : SchedContext) (now p b : Ticks) (num : Nat)
    (h : refillReady now (refillHd x) = true) :
    refillReady now (refillHd (cfgUpdatedScA x now p b num)) = true := by
  unfold cfgUpdatedScA cfgUpdatedRefillsA cfgUpdateHeadA
  rw [if_pos h]
  unfold cfgUpdateScA cfgUpdateListA
  split
  · split <;> exact cfgReadyAtNowA ⟨now, b⟩ now
  · exact cfgReadyAtNowA (refillHd x) now

set_option maxHeartbeats 1000000 in
theorem cfg_refill_select_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {u : ObjRef} (H : SchedSRB st Z m κ s σ u) (S0 : StEqA Z.T (L.mem s) σ)
    {sc : U64} (hc : sc ∈ Z.C) {x : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (hni : NotIdleScA m (scNameA m sc))
    (t cpu budget period num : U64) (howner : x.scTcb = optRefS t)
    (ht : t ≠ 0#u64 → t ∈ Z.T ∧ u = specPtr t ∧ L.mem s (scCoreA sc) = cpu)
    (hnr : u ∉ σ.releaseQueue)
    (hb : MIN_BUDGET ≤ budget.bv) (hbp : budget.val ≤ period.val)
    (h2 : 2 ≤ num.val) (hm : num.val ≤ absMax (n + minSchedContextBits)) :
    (if budget = period then sporadic.refill_new st s sc sporadic.MIN_REFILLS budget 0#u64
     else do
       let c ← obj.Sc.cpu st sc s
       if cpu = c then
         let active ← sporadic.sc_active st s sc
         if active then
           if decide (t = 0#u64) then sporadic.refill_new st s sc num budget period
           else do
             let run ← sched.is_runnable st s t
             if run then sporadic.refill_update st s sc period budget num
             else sporadic.refill_new st s sc num budget period
         else sporadic.refill_new st s sc num budget period
       else sporadic.refill_new st s sc num budget period) ⦃ s' => ∃ y,
      let σ' := updKSc σ (scNameA m sc) (.schedContext y n)
      cfgRefillSelectA (scNameA m sc) x.scTcb budget.bv period.bv num.val σ = ({((), σ')}, False) ∧
      SchedSRB st Z m κ s' σ' u ∧
      y.scTcb = x.scTcb ∧ y.scYieldFrom = x.scYieldFrom ∧ scActive y = true ∧
      ((refillReady σ.curTime (refillHd x) = true ∨
        (∀ xt, σ.kheap (specPtr t) = some (.tcb xt) → runnable xt.tcbState ≠ true)) →
        refillReady σ.curTime (refillHd y) = true) ∧
      WritesIn st s s' (ScObjA sc n) ⦄ := by
  let p := scNameA m sc
  have ho : x.scTcb = none ∨ x.scTcb = some u := by
    by_cases e : t = 0#u64
    · left; rw [howner, e, optRefS_zero]
    · right; rw [howner, optRefS_ne e, (ht e).2.1]
  let post (s' : S) := ∃ y,
    let σ' := updKSc σ p (.schedContext y n)
    cfgRefillSelectA p x.scTcb budget.bv period.bv num.val σ = ({((), σ')}, False) ∧
    SchedSRB st Z m κ s' σ' u ∧
    y.scTcb = x.scTcb ∧ y.scYieldFrom = x.scYieldFrom ∧ scActive y = true ∧
    ((refillReady σ.curTime (refillHd x) = true ∨
        (∀ xt, σ.kheap (specPtr t) = some (.tcb xt) → runnable xt.tcbState ≠ true)) →
        refillReady σ.curTime (refillHd y) = true) ∧
    WritesIn st s s' (ScObjA sc n)
  have fresh (c per : U64) (hn2 : 2 ≤ c.val) (hm : c.val ≤ absMax (n + minSchedContextBits))
      (h : cfgRefillSelectA p x.scTcb budget.bv period.bv num.val σ = refillNew (Z := Unit) p c.val budget.bv per.bv σ) :
      sporadic.refill_new st s sc c budget per ⦃ s' => post s' ⦄ := by
    refine WP.spec_mono (cfg_refill_new_refinesA H hc hk ho hnr c budget per hn2 hm hb) ?_
    rintro s' ⟨Hs, w⟩
    exact ⟨_, h.trans (cfgRefillNew_eqA hk c.val budget.bv per.bv), Hs, rfl, rfl,
      decide_eq_true (show 0 < c.val by omega), fun _ => cfgNewReadyA x σ.curTime budget.bv per.bv c.val, w⟩
  by_cases he : budget = period
  · rw [if_pos he]
    have hn : sporadic.MIN_REFILLS.val = 2 := by unfold sporadic.MIN_REFILLS; rfl
    refine fresh _ _ (by rw [hn]) (by rw [hn]; omega) ?_
    unfold cfgRefillSelectA
    rw [if_pos (by rw [he]), hn]
    rfl
  · rw [if_neg he]
    have hne : period.bv ≠ budget.bv := fun hp => he (eq_of_bv hp.symm)
    have hp : period.bv ≠ 0 := by
      intro hp
      rw [BitVec.le_def] at hb
      have hm0 : (0 : Ticks) < Fl4SpecA64.MIN_BUDGET := Fl4SpecA64.MIN_BUDGET_pos'
      rw [BitVec.lt_def] at hm0
      change 0 < Fl4SpecA64.MIN_BUDGET.toNat at hm0
      have ep : period.val = period.bv.toNat := rfl
      have eb : budget.val = budget.bv.toNat := rfl
      rw [ep, hp, eb] at hbp
      change budget.bv.toNat ≤ 0 at hbp
      omega
    have spec : cfgRefillSelectA p x.scTcb budget.bv period.bv num.val σ =
        (if scActive x ∧ x.scTcb ≠ none then
          do
            let t ← NonDet.assertOpt x.scTcb
            let sts ← getThreadState t
            if runnable sts then refillUpdate (Z := Unit) p period.bv budget.bv num.val else refillNew p num.val budget.bv period.bv
         else refillNew (Z := Unit) p num.val budget.bv period.bv) σ := by
      unfold cfgRefillSelectA
      rw [if_neg hne, nd_bind_oneSc (getScActive_eqA hk)]
    rw [eq_of_spec_fd (obj.Sc.cpu.spec s sc), bind_ok]
    by_cases h0 : t = 0#u64
    · have hx0 : x.scTcb = none := by rw [howner, h0, optRefS_zero]
      have sf : cfgRefillSelectA p x.scTcb budget.bv period.bv num.val σ =
          refillNew (Z := Unit) p num.val budget.bv period.bv σ := by
        rw [spec, if_neg (fun e => e.2 hx0)]
      by_cases e : cpu = L.mem s (scCoreA sc)
      · rw [if_pos e]
        refine WP.spec_bind (sc_active_refinesA H.scr hc hk) ?_
        intro b _
        have hnull : decide (t = 0#u64) = true := decide_eq_true h0
        cases b <;> simp only [hnull, Bool.false_eq_true, ↓reduceIte] <;> exact fresh _ _ h2 hm sf
      · rw [if_neg e]; exact fresh _ _ h2 hm sf
    · obtain ⟨htT, -, hcore⟩ := ht h0
      have hxT : x.scTcb = some (specPtr t) := by rw [howner, optRefS_ne h0]
      obtain ⟨xt, hkt, -⟩ := H.sch.tcb t htT
      rw [if_pos hcore.symm]
      refine WP.spec_bind (sc_active_refinesA H.scr hc hk) ?_
      intro b eb
      rw [getScActive_eqA hk] at eb
      have e : scActive x = b := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eb))).1
      by_cases ha : scActive x = true
      · rw [ha] at e
        rw [← e, decide_eq_false h0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have sf := spec
        rw [if_pos ⟨ha, by rw [hxT]; simp⟩, hxT, nd_bind_oneSc (show NonDet.assertOpt (some (specPtr t)) σ = _ from rfl)]
          at sf
        unfold getThreadState at sf
        rw [nd_bind_oneSc (threadGet_eqSc Tcb.tcbState hkt)] at sf
        have eRun := eq_of_spec_fd (sched.is_runnable.spec (L := L) s t)
        rw [eRun, (decide_eq_decide.2 (runnable_iffA (S0 t htT xt hkt))), bind_ok]
        by_cases hr : runnable xt.tcbState = true
        · rw [show decide (runnable xt.tcbState = true) = true from decide_eq_true hr, if_pos rfl]
          have oldMin : MIN_BUDGET ≤ (refillHd x).rAmount := by
            by_cases hp' : x.scPeriod = 0
            · exact ((H.inv.rr _ _ _ hk ha hp').2 hni).2.2
            · exact (H.inv.refills _ _ _ hk ha hp').2.2.2
          refine WP.spec_mono (cfg_refill_update_refinesA H hc hk ha ho hnr period budget num h2 hm hp hb oldMin) ?_
          rintro s' ⟨Hs, w⟩
          rw [if_pos hr] at sf
          refine ⟨_, by rw [hxT]; exact sf.trans (cfgRefillUpdate_eqA hk period.bv budget.bv num.val), Hs, rfl, rfl,
            decide_eq_true (show 0 < num.val by omega), ?_, w⟩
          rintro (h | h)
          · exact cfgUpdateReadyA x σ.curTime period.bv budget.bv num.val h
          · exact (h xt hkt hr).elim
        · rw [decide_eq_false hr]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [if_neg hr] at sf
          exact fresh _ _ h2 hm (by rw [hxT]; exact sf)
      · have hfalse : scActive x = false := Bool.eq_false_iff.mpr ha
        rw [← e, hfalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact fresh _ _ h2 hm (spec.trans (by rw [if_neg (fun h : scActive x = true ∧ x.scTcb ≠ none => ha h.1)]))

end

end Fl4ProofsA64.P3.Sched
