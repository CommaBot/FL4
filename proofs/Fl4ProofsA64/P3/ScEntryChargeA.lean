import Fl4ProofsA64.P3.ScCfgChargeA

/-! The refill update of entry-time budget exhaustion. Only the current
TCB can lose its readiness while its ring is being charged. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem rrResetSplitA (a l : sporadic.Refill) (i : List sporadic.Refill) :
    rrResetLA (a :: (i ++ [l])) =
      ⟨a.time, core.num.U64.wrapping_add a.amount l.amount⟩ :: (i ++ [⟨l.time, 0#u64⟩]) := by
  unfold rrResetLA
  simp only [List.headD_cons, List.tail_cons]
  have e : (a :: (i ++ [l])).getLastD zRA = l := by
    rw [← List.cons_append, List.getLastD_eq_getLast?, List.getLast?_concat]; rfl
  rw [e, ← List.cons_append, List.dropLast_concat]; rfl

private theorem rrResetOkA {x : SchedContext} {rs : List sporadic.Refill}
    (hx : x.scRefills = rs.map toRefillA) (h : RRokA x) :
    RRokA { x with scRefills := (rrResetLA rs).map toRefillA } := by
  obtain ⟨a, i, l, rfl⟩ := cfgRrSplitA hx h.1
  obtain ⟨_, hSum, hMin⟩ := h
  unfold refillHd at hMin
  rw [hx] at hSum hMin
  simp [toRefillA, List.sum_append, the] at hSum hMin
  have hFit : a.amount.val + l.amount.val < 2 ^ 64 := by omega
  have hw := wadd_val (x := a.amount) (y := l.amount) hFit
  refine ⟨?_, ?_, ?_⟩
  · simp [rrResetSplitA]
  · simp [rrResetSplitA, toRefillA, List.sum_append]; omega
  · unfold refillHd
    simp [rrResetSplitA, toRefillA, the]
    rw [BitVec.le_def] at hMin ⊢
    change _ ≤ (core.num.U64.wrapping_add a.amount l.amount).val
    rw [hw]
    exact Nat.le_trans hMin (Nat.le_add_right _ _)

/-- `entryChargeRingA` for any bound thread: the SC is unbound or bound to `u`, which is outside the release queue (the
relation excepts `u`'s readiness). -/
theorem entryChargeRingOwnA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {u : ObjRef} (H : SchedSRB st Z m κ s σ u) (a : A)
    {sc : U64} (hc : sc ∈ Z.C) (hcs : L.cscW s = sc) (hcur : σ.curSc = scNameA m sc)
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : scActive x = true) (hi : NotIdleScA m (scNameA m sc))
    (ht : x.scTcb = none ∨ x.scTcb = some u) (hnr : u ∉ σ.releaseQueue)
    (hag : fl4MinBudget = MIN_BUDGET)
    (hlimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmin : sporadic.min_budget ar a ⦃ v => v.bv = fl4MinBudget ⦄)
    (c : U64) :
    (do
      let rr ← sporadic.is_round_robin st s sc
      if rr then do
        let hi ← obj.Sc.refill_head st sc s
        let ti ← obj.Sc.refill_tail st sc s
        let h ← sporadic.get st s sc hi
        let t ← sporadic.get st s sc ti
        let i ← lift (core.num.U64.wrapping_add h.amount t.amount)
        let s4 ← sporadic.put st s sc hi { h with amount := i }
        sporadic.put st s4 sc ti { t with amount := 0#u64 }
      else sporadic.budget_check st ar s a c) ⦃ s' => ∃ y,
      let τ := updKSc σ (scNameA m sc) (.schedContext y n)
      (do
        let rr ← isRoundRobin (Z := Unit) (scNameA m sc)
        if rr then refillResetRr (scNameA m sc) else fl4RefillBudgetCheck c.bv) σ = ({((), τ)}, False) ∧
      SchedSRB st Z m κ s' τ u ∧
      y = { x with scRefills := y.scRefills } ∧ WritesIn st s s' (ScObjA sc n) ⦄ := by
  obtain ⟨x0, n0, hk0, hxw⟩ := H.scr.sc sc hc
  rw [hk] at hk0; cases hk0
  have hx := hxw.strong ha
  have hne := refills_neL hx.wf
  have hmin' : sporadic.min_budget ar a ⦃ v => v.bv = MIN_BUDGET ⦄ := by
    simpa only [hag] using hmin
  have rebuild (s' : S) (y : SchedContext)
      (hS : ScStateRelA st Z.C m s' (updKSc σ (scNameA m sc) (.schedContext y n)))
      (w : WritesIn st s s' (ScObjA sc n))
      (hy : y = { x with scRefills := y.scRefills })
      (hp : y.scPeriod ≠ 0 → RefOKA y) (hr : y.scPeriod = 0 → RRokA y)
      (hCore : L.mem s' (scCoreA sc) = L.mem s (scCoreA sc)) :
      SchedSRB st Z m κ s' (updKSc σ (scNameA m sc) (.schedContext y n)) u := by
    obtain ⟨y0, n0, e, R⟩ := hS.sc sc hc
    rw [updKSc_same] at e; cases e
    exact H.scReconfA hc hk w R (by rw [hy]) ht hnr hp hr hCore
  refine WP.spec_bind (is_round_robin_refinesA H.scr hc hk) ?_
  intro b hb
  have spec (y : SchedContext)
      (e : (if b = true then refillResetRr (Z := Unit) (scNameA m sc) else fl4RefillBudgetCheck c.bv) σ =
        ({((), updKSc σ (scNameA m sc) (.schedContext y n))}, False)) :
      (do
        let rr ← isRoundRobin (Z := Unit) (scNameA m sc)
        if rr then refillResetRr (scNameA m sc) else fl4RefillBudgetCheck c.bv) σ =
        ({((), updKSc σ (scNameA m sc) (.schedContext y n))}, False) := by
    rw [nd_bind_oneSc hb]
    exact e
  cases hB : b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hper : x.scPeriod ≠ 0 := by
      intro e
      rw [isRoundRobin_eqA hk, e, hB] at hb
      have contrad := congrArg Prod.fst hb
      simpa only [decide_true, Set.singleton_eq_singleton_iff, Prod.mk.injEq, Bool.true_eq_false, false_and] using contrad
    have hper' : L.rperiod s sc ≠ 0#u64 := by
      intro e; apply hper; rw [hx.period, e]; rfl
    obtain ⟨_, hp, hsum, hmh⟩ := H.inv.refills _ _ _ hk ha hper
    have hp' : PosA (L.refills s sc) := fun v hv =>
      hp (toRefillA v) (by rw [hx.refills]; exact List.mem_map_of_mem hv)
    have hsum' : lsumA (L.refills s sc) < 2 ^ 64 := by rwa [lsumA_eq_map, ← hx.refills]
    have minh : MIN_BUDGET.toNat ≤ lsumA (L.refills s sc) := by
      rw [BitVec.le_def, refillHd_mapA hx.refills hne] at hmh
      obtain ⟨v, vs, e⟩ := List.exists_cons_of_ne_nil hne
      rw [e, List.headD_cons] at hmh; rw [e, lsumA_cons]
      exact Nat.le_trans hmh (Nat.le_add_right _ _)
    refine WP.spec_mono (budget_check_refinesWithA fl4MaxReleaseTime MIN_BUDGET
      a H.scr H.scp hcs hcur hc hk ha hlimit hmin' hper' hp' hsum' minh c) ?_
    rintro s' ⟨σ', en, hS, _, w, hP, hR⟩
    obtain ⟨y, rfl, hy, hny, hpy, hsy, hmy⟩ := hP x n hk
    have hfinal : fl4RefillBudgetCheck (Z := Unit) c.bv σ =
        ({((), updKSc σ (scNameA m sc) (.schedContext y n))}, False) := by
      unfold fl4RefillBudgetCheck
      rw [hag]
      exact en
    have hCore : L.mem s' (scCoreA sc) = L.mem s (scCoreA sc) := by
      have e : scCoreA sc = scWA sc 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
      rw [e]
      exact hR.hdr (by simp) (by simp)
    refine ⟨y, spec y (by simpa only [hB, Bool.false_eq_true, ↓reduceIte] using hfinal),
      rebuild _ y hS w hy (fun _ => ⟨hny, hpy, hsy, hmy⟩) (fun e => ?_) hCore, hy, w⟩
    exact (hper ((congrArg SchedContext.scPeriod hy).symm.trans e)).elim
  · simp only [↓reduceIte]
    have hper : x.scPeriod = 0 := by
      rw [isRoundRobin_eqA hk, hB] at hb
      have e : decide (x.scPeriod = 0) = true := by
        simpa only [Prod.mk.injEq, Set.singleton_eq_singleton_iff, and_true] using hb
      exact of_decide_eq_true e
    refine WP.spec_mono (rr_reset_coreA H.scr H.scp hc hk ha) ?_
    rintro s' ⟨τ, e, hS, _, w, hCore⟩
    let y := { x with scRefills := (rrResetLA (L.refills s sc)).map toRefillA }
    have e' : refillResetRr (Z := Unit) (scNameA m sc) σ =
        ({((), updKSc σ (scNameA m sc) (.schedContext y n))}, False) :=
      refillResetRr_eqA hk hx.refills hne
    have hτ := e'.symm.trans e
    simp only [Prod.mk.injEq, Set.singleton_eq_singleton_iff, and_true, true_and] at hτ
    subst τ
    have hr := rrResetOkA hx.refills ((H.inv.rr _ _ _ hk ha hper).2 hi)
    have core : scCoreA sc = scWA sc 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
    rw [← core] at hCore
    refine ⟨y, spec y (by simpa only [hB, ↓reduceIte] using e'),
      rebuild _ y hS w rfl (fun hp => (hp hper).elim) (fun _ => hr) hCore, rfl, w⟩

/-- The concrete ring update takes the RR reset or the periodic FL4
charge and preserves the scheduler relation except for the current
TCB's readiness. Both conditional monads have a single outcome. -/
theorem entryChargeRingA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRB st Z m κ s σ σ.curThread) (a : A)
    {sc : U64} (hc : sc ∈ Z.C) (hcs : L.cscW s = sc) (hcur : σ.curSc = scNameA m sc)
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : scActive x = true) (hi : NotIdleScA m (scNameA m sc))
    (ht : x.scTcb = some σ.curThread) (hnr : σ.curThread ∉ σ.releaseQueue)
    (hag : fl4MinBudget = MIN_BUDGET)
    (hlimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmin : sporadic.min_budget ar a ⦃ v => v.bv = fl4MinBudget ⦄)
    (c : U64) :
    (do
      let rr ← sporadic.is_round_robin st s sc
      if rr then do
        let hi ← obj.Sc.refill_head st sc s
        let ti ← obj.Sc.refill_tail st sc s
        let h ← sporadic.get st s sc hi
        let t ← sporadic.get st s sc ti
        let i ← lift (core.num.U64.wrapping_add h.amount t.amount)
        let s4 ← sporadic.put st s sc hi { h with amount := i }
        sporadic.put st s4 sc ti { t with amount := 0#u64 }
      else sporadic.budget_check st ar s a c) ⦃ s' => ∃ y,
      let τ := updKSc σ (scNameA m sc) (.schedContext y n)
      (do
        let rr ← isRoundRobin (Z := Unit) (scNameA m sc)
        if rr then refillResetRr (scNameA m sc) else fl4RefillBudgetCheck c.bv) σ = ({((), τ)}, False) ∧
      SchedSRB st Z m κ s' τ σ.curThread ∧
      y = { x with scRefills := y.scRefills } ∧ WritesIn st s s' (ScObjA sc n) ⦄ :=
  entryChargeRingOwnA (u := σ.curThread) H a hc hcs hcur hk ha hi (Or.inr ht) hnr hag hlimit hmin c

/-- `entryConsumedA` for any bound thread: the SC is unbound or bound to `u`, which is outside the release queue (the
relation excepts `u`'s readiness). -/
theorem entryConsumedOwnA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {u : ObjRef} (H : SchedSRB st Z m κ s σ u) {sc : U64} (hc : sc ∈ Z.C)
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : scActive x = true) (hi : NotIdleScA m (scNameA m sc))
    (ht : x.scTcb = none ∨ x.scTcb = some u) (hnr : u ∉ σ.releaseQueue) (used : U64) :
    (do
      let i ← obj.Sc.consumed st sc s
      let total ← lift (core.num.U64.wrapping_add i used)
      obj.Sc.set_consumed st sc s total) ⦃ s' =>
      let τ := updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := x.scConsumed + used.bv } n)
      updateSchedContext (Z := Unit) (scNameA m sc) (fun y => { y with scConsumed := y.scConsumed + used.bv }) σ =
        ({((), τ)}, False) ∧
      SchedSRB st Z m κ s' τ u ∧ WritesIn st s s' (ScObjA sc n) ⦄ := by
  obtain ⟨x0, n0, hk0, R⟩ := H.scr.sc sc hc
  rw [hk] at hk0; cases hk0
  refine WP.spec_bind (obj.Sc.consumed.specSc s sc) ?_
  intro old he
  simp only [lift, bind_ok]
  let total := core.num.U64.wrapping_add old used
  have hTotal : total.bv = x.scConsumed + used.bv := by
    unfold total
    rw [core.num.U64.wrapping_add_bv_eq, he, ← R.consumed]
  refine WP.spec_mono (obj.Sc.set_consumed.specSc s sc total) ?_
  rintro s' rfl
  obtain ⟨rel, w⟩ := R.set_consumed total
  have hCore : L.mem (L.wr s (scWA sc 8#u64) total) (scCoreA sc) = L.mem s (scCoreA sc) := by
    have e : scCoreA sc = scWA sc 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
    rw [e]
    apply L.mem_wr_ne (R.hdr (by simp : (8#u64).val < 96) (by simp)).1 (R.hdr (by simp : (16#u64).val < 96) (by simp)).1
    have hf := R.bounds.2.2
    rw [scWA_val (sc := sc) (K := 8#u64) (by simp; omega),
      scWA_val (sc := sc) (K := 16#u64) (by simp; omega)]
    simp
  have hS := H.scReconfA hc hk w rel rfl ht hnr (fun h => show RefOKA x from H.inv.refills _ x n hk ha h)
    (fun h => show RRokA x from (H.inv.rr _ x n hk ha h).2 hi) hCore
  rw [hTotal] at hS
  exact ⟨updateSchedContext_eqA hk _, hS, w⟩

/-- Charge the SC's consumed word without changing the ring or ownership. -/
theorem entryConsumedA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRB st Z m κ s σ σ.curThread) {sc : U64} (hc : sc ∈ Z.C)
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : scActive x = true) (hi : NotIdleScA m (scNameA m sc))
    (ht : x.scTcb = some σ.curThread) (hnr : σ.curThread ∉ σ.releaseQueue) (used : U64) :
    (do
      let i ← obj.Sc.consumed st sc s
      let total ← lift (core.num.U64.wrapping_add i used)
      obj.Sc.set_consumed st sc s total) ⦃ s' =>
      let τ := updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := x.scConsumed + used.bv } n)
      updateSchedContext (Z := Unit) (scNameA m sc) (fun y => { y with scConsumed := y.scConsumed + used.bv }) σ =
        ({((), τ)}, False) ∧
      SchedSRB st Z m κ s' τ σ.curThread ∧ WritesIn st s s' (ScObjA sc n) ⦄ :=
  entryConsumedOwnA (u := σ.curThread) H hc hk ha hi (Or.inr ht) hnr used

/-- Split charging at the node reset so that the postponed current TCB
can be absent from the intermediate ready relation. -/
theorem entryChargeHead_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (I : CurInvA σ) (a : A) (hag : fl4MinBudget = MIN_BUDGET)
    (hlimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmin : sporadic.min_budget ar a ⦃ v => v.bv = fl4MinBudget ⦄)
    {sc : U64} (hc : sc ∈ Z.C) (hcs : L.cscW s = sc) (hcur : σ.curSc = scNameA m sc)
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) (c : U64) (b : Bool)
    (hb : b = decide (σ.curSc ≠ idleScPtr)) :
    (if b then do
      let rr ← sporadic.is_round_robin st s sc
      let s3 ← if rr then do
          let hi ← obj.Sc.refill_head st sc s
          let ti ← obj.Sc.refill_tail st sc s
          let h ← sporadic.get st s sc hi
          let t ← sporadic.get st s sc ti
          let i ← lift (core.num.U64.wrapping_add h.amount t.amount)
          let s4 ← sporadic.put st s sc hi { h with amount := i }
          sporadic.put st s4 sc ti { t with amount := 0#u64 }
        else sporadic.budget_check st ar s a c
      let i ← obj.Sc.consumed st sc s3
      let total ← lift (core.num.U64.wrapping_add i c)
      obj.Sc.set_consumed st sc s3 total
    else ok s) ⦃ s' => ∃ y,
      let τ := updKSc σ (scNameA m sc) (.schedContext y n)
      fl4ChargeHead σ.curSc c.bv σ = ({((), τ)}, False) ∧ SchedSRB st Z m κ s' τ σ.curThread ∧
      y.scTcb = x.scTcb ∧ scActive y = scActive x ∧ y.scYieldFrom = x.scYieldFrom ∧
      WritesIn st s s' (ScObjA sc n) ⦄ := by
  rw [hb]
  by_cases hi : σ.curSc ≠ idleScPtr
  · rw [decide_eq_true hi]
    simp only [↓reduceIte, cfgResultAssocA]
    have hActive := I.active hi x n (hcur.symm ▸ hk)
    have hNotIdle := hcur ▸ hni hi
    obtain ⟨t, hkt, ht, -⟩ := I.tcb
    obtain ⟨z, j, hz, hzt⟩ := H.inv.back _ _ _ hkt ht
    rw [hcur, hk] at hz; cases hz
    rw [← cfgResultAssocA]
    refine WP.spec_bind (entryChargeRingA (H.toB _) a hc hcs hcur hk hActive hNotIdle hzt I.notRel
      hag hlimit hmin c) ?_
    rintro s' ⟨y, he, hS, hy, w⟩
    let τ := updKSc σ (scNameA m sc) (.schedContext y n)
    have hMax : y.scRefillMax = x.scRefillMax := by
      have e := congrArg SchedContext.scRefillMax hy
      exact e
    have hY : scActive y = scActive x := by
      unfold scActive activeSc
      rw [hMax]
    have htY : y.scTcb = x.scTcb := by
      have e := congrArg SchedContext.scTcb hy
      exact e
    have hyf : y.scYieldFrom = x.scYieldFrom := by
      have e := congrArg SchedContext.scYieldFrom hy
      exact e
    refine WP.spec_mono (entryConsumedA hS hc (updKSc_same _ _ _) (hY.trans hActive) hNotIdle
      (htY.trans hzt) I.notRel c) ?_
    rintro s'' ⟨hU, hS', w'⟩
    rw [updKSc_updKSc] at hS'
    refine ⟨{ y with scConsumed := y.scConsumed + c.bv }, ?_, hS', htY, hY, hyf,
      (w.trans w').mono fun _ h => h.elim id id⟩
    unfold fl4ChargeHead
    rw [NonDet.when, if_pos hi, hcur]
    rw [nd_bind_oneSc (isRoundRobin_eqA hk)] at he ⊢
    split_ifs at he ⊢ <;> rw [nd_bind_oneSc he] <;> dsimp only <;> rw [hU, updKSc_updKSc]
  · rw [decide_eq_false hi]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨x, ?_, ?_, rfl, rfl, rfl, WritesIn.refl _ _⟩
    · unfold fl4ChargeHead
      rw [NonDet.when, if_neg hi, updKSc_selfA hk]
      rfl
    · rw [updKSc_selfA hk]
      exact H.toB _


/-- **`entryChargeHead_refinesA` with the SC's reply list and refill maximum kept** (the charge rewrites only the
refills and the consumed time). -/
theorem entryChargeHeadEqA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (I : CurInvA σ) (a : A) (hag : fl4MinBudget = MIN_BUDGET)
    (hlimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmin : sporadic.min_budget ar a ⦃ v => v.bv = fl4MinBudget ⦄)
    {sc : U64} (hc : sc ∈ Z.C) (hcs : L.cscW s = sc) (hcur : σ.curSc = scNameA m sc)
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) (c : U64) (b : Bool)
    (hb : b = decide (σ.curSc ≠ idleScPtr)) :
    (if b then do
      let rr ← sporadic.is_round_robin st s sc
      let s3 ← if rr then do
          let hi ← obj.Sc.refill_head st sc s
          let ti ← obj.Sc.refill_tail st sc s
          let h ← sporadic.get st s sc hi
          let t ← sporadic.get st s sc ti
          let i ← lift (core.num.U64.wrapping_add h.amount t.amount)
          let s4 ← sporadic.put st s sc hi { h with amount := i }
          sporadic.put st s4 sc ti { t with amount := 0#u64 }
        else sporadic.budget_check st ar s a c
      let i ← obj.Sc.consumed st sc s3
      let total ← lift (core.num.U64.wrapping_add i c)
      obj.Sc.set_consumed st sc s3 total
    else ok s) ⦃ s' => ∃ y,
      let τ := updKSc σ (scNameA m sc) (.schedContext y n)
      fl4ChargeHead σ.curSc c.bv σ = ({((), τ)}, False) ∧ SchedSRB st Z m κ s' τ σ.curThread ∧
      y.scTcb = x.scTcb ∧ scActive y = scActive x ∧ y.scYieldFrom = x.scYieldFrom ∧
      y.scReplies = x.scReplies ∧ y.scRefillMax = x.scRefillMax ∧
      WritesIn st s s' (ScObjA sc n) ⦄ := by
  rw [hb]
  by_cases hi : σ.curSc ≠ idleScPtr
  · rw [decide_eq_true hi]
    simp only [↓reduceIte, cfgResultAssocA]
    have hActive := I.active hi x n (hcur.symm ▸ hk)
    have hNotIdle := hcur ▸ hni hi
    obtain ⟨t, hkt, ht, -⟩ := I.tcb
    obtain ⟨z, j, hz, hzt⟩ := H.inv.back _ _ _ hkt ht
    rw [hcur, hk] at hz; cases hz
    rw [← cfgResultAssocA]
    refine WP.spec_bind (entryChargeRingA (H.toB _) a hc hcs hcur hk hActive hNotIdle hzt I.notRel
      hag hlimit hmin c) ?_
    rintro s' ⟨y, he, hS, hy, w⟩
    let τ := updKSc σ (scNameA m sc) (.schedContext y n)
    have hMax : y.scRefillMax = x.scRefillMax := by
      have e := congrArg SchedContext.scRefillMax hy
      exact e
    have hY : scActive y = scActive x := by
      unfold scActive activeSc
      rw [hMax]
    have htY : y.scTcb = x.scTcb := by
      have e := congrArg SchedContext.scTcb hy
      exact e
    have hyf : y.scYieldFrom = x.scYieldFrom := by
      have e := congrArg SchedContext.scYieldFrom hy
      exact e
    refine WP.spec_mono (entryConsumedA hS hc (updKSc_same _ _ _) (hY.trans hActive) hNotIdle
      (htY.trans hzt) I.notRel c) ?_
    rintro s'' ⟨hU, hS', w'⟩
    rw [updKSc_updKSc] at hS'
    have hRp : y.scReplies = x.scReplies := by
      have e := congrArg SchedContext.scReplies hy
      exact e
    refine ⟨{ y with scConsumed := y.scConsumed + c.bv }, ?_, hS', htY, hY, hyf, hRp, hMax,
      (w.trans w').mono fun _ h => h.elim id id⟩
    unfold fl4ChargeHead
    rw [NonDet.when, if_pos hi, hcur]
    rw [nd_bind_oneSc (isRoundRobin_eqA hk)] at he ⊢
    split_ifs at he ⊢ <;> rw [nd_bind_oneSc he] <;> dsimp only <;> rw [hU, updKSc_updKSc]
  · rw [decide_eq_false hi]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨x, ?_, ?_, rfl, rfl, rfl, rfl, rfl, WritesIn.refl _ _⟩
    · unfold fl4ChargeHead
      rw [NonDet.when, if_neg hi, updKSc_selfA hk]
      rfl
    · rw [updKSc_selfA hk]
      exact H.toB _

end

end Fl4ProofsA64.P3.Sched
