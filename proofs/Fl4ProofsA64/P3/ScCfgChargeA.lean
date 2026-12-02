import Fl4ProofsA64.P3.ScCfgEntryA
import Fl4ProofsA64.P3.ScCfgStateA

/-! The ring updates of the current SC before ConfigureFlags. -/
open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched
open Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-- `refill_budget_check_round_robin` on the list: `c` moves from the head
to the tail. -/
def rrChargeLA (rs : List sporadic.Refill) (c : U64) : List sporadic.Refill :=
  let l : List sporadic.Refill :=
    ⟨(rs.headD zRA).time, core.num.U64.wrapping_sub (rs.headD zRA).amount c⟩ :: rs.tail
  l.dropLast ++ [⟨(l.getLastD zRA).time, core.num.U64.wrapping_add (l.getLastD zRA).amount c⟩]

section Spec
open Fl4SpecA64 Fl4Spec

theorem rrCharge_eqA {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hcur : σ.curSc = p) (hk : σ.kheap p = some (.schedContext x n)) {rs : List sporadic.Refill}
    (hx : x.scRefills = rs.map toRefillA) (hne : rs ≠ []) (c : U64) :
    refillBudgetCheckRoundRobin (Z := Unit) c.bv σ =
      ({((), updKSc σ p (.schedContext { x with scRefills := (rrChargeLA rs c).map toRefillA } n))}, False) := by
  unfold refillBudgetCheckRoundRobin
  rw [nd_gets_bindSc, hcur, nd_bind_oneSc (updateRefillHd_eqA hk _)]
  have hk1 : ∀ z : SchedContext, (updKSc σ p (.schedContext z n)).kheap p = some (.schedContext z n) := fun z => updKSc_same _ _ _
  rw [updateRefillTl_eqA (hk1 _), updKSc_updKSc]
  congr 4
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [hx]
  cases l with
  | nil => simp [rrChargeLA, the, toRefillA, zRA, core.num.U64.wrapping_add_bv_eq, core.num.U64.wrapping_sub_bv_eq]
  | cons b l =>
    simp only [List.map_cons, List.head?_cons, the_someA, List.tail_cons]
    rw [← List.map_cons, the_getLast_cons_mapA _ (by simp)]
    have hl : ∀ q : sporadic.Refill, (q :: b :: l).getLastD zRA = (b :: l).getLastD zRA := fun q => by
      simp [List.getLastD_eq_getLast?, List.getLast?_cons_cons]
    simp [rrChargeLA, toRefillA, hl, core.num.U64.wrapping_add_bv_eq, core.num.U64.wrapping_sub_bv_eq,
      List.dropLast_cons_of_ne_nil]

theorem rrChargeLA_split (a l : sporadic.Refill) (i : List sporadic.Refill) (c : U64) :
    rrChargeLA (a :: (i ++ [l])) c =
      ⟨a.time, core.num.U64.wrapping_sub a.amount c⟩ :: (i ++ [⟨l.time, core.num.U64.wrapping_add l.amount c⟩]) := by
  unfold rrChargeLA
  simp only [List.headD_cons, List.tail_cons]
  have e : ∀ b : sporadic.Refill, (b :: (i ++ [l])).getLastD zRA = l := fun b => by
    rw [← List.cons_append, List.getLastD_eq_getLast?, List.getLast?_concat]; rfl
  rw [e, ← List.cons_append, List.dropLast_concat]; rfl

/-- A list of at least two refills is a head, a middle and a last. -/
theorem cfgRrSplitA {x : SchedContext} {rs : List sporadic.Refill} (hx : x.scRefills = rs.map toRefillA)
    (h : 2 ≤ x.scRefills.length) : ∃ a i l, rs = a :: (i ++ [l]) := by
  rw [hx, List.length_map] at h
  match rs, h with
  | a :: t, h =>
    rcases List.eq_nil_or_concat t with e | ⟨i, l, e⟩
    · subst e; simp at h
    · exact ⟨a, i, l, by rw [e, List.concat_eq_append]⟩

/-- The round-robin charge keeps `RRokA` when the head pays the charge and
keeps `MIN_BUDGET`. -/
theorem rrChargeLA_ok {x : SchedContext} {rs : List sporadic.Refill} (hx : x.scRefills = rs.map toRefillA)
    (h : RRokA x) (c : U64) (hc : c.val < (rs.headD zRA).amount.val)
    (hm : MIN_BUDGET.toNat ≤ (rs.headD zRA).amount.val - c.val) :
    RRokA { x with scRefills := (rrChargeLA rs c).map toRefillA } := by
  obtain ⟨a, i, l, rfl⟩ := cfgRrSplitA hx h.1
  obtain ⟨h1, h2, h3⟩ := h
  rw [hx] at h1 h2
  simp [toRefillA, List.sum_append] at h2 hc hm
  have hsub := wsub_val (x := a.amount) (y := c) (by omega)
  have hav : l.amount.val + c.val < 2 ^ 64 := by omega
  have hw := wadd_val (x := l.amount) (y := c) hav
  refine ⟨?_, ?_, ?_⟩
  · simp [rrChargeLA_split]
  · simp [rrChargeLA_split, toRefillA, List.sum_append]; omega
  · unfold refillHd
    simp [rrChargeLA_split, toRefillA, the]
    rw [BitVec.le_def]
    show _ ≤ (core.num.U64.wrapping_sub a.amount c).val
    rw [hsub]; exact hm

theorem cfg_min_budget_posA : (0 : Ticks) < MIN_BUDGET := MIN_BUDGET_pos'

/-- A sufficient refill pays the usage and keeps `MIN_BUDGET`. -/
theorem suff_natA {u : Ticks} {r : Refill} (h : refillSufficient u r = true) :
    u.toNat < r.rAmount.toNat ∧ MIN_BUDGET.toNat ≤ r.rAmount.toNat - u.toNat := by
  unfold refillSufficient refillCapacity at h
  simp only [decide_eq_true_eq] at h
  have hm : 0 < MIN_BUDGET.toNat := by have := cfg_min_budget_posA; rw [BitVec.lt_def] at this; simpa using this
  by_cases hlt : r.rAmount < u
  · rw [if_pos hlt] at h; rw [BitVec.le_def] at h; simp at h; omega
  · rw [if_neg hlt] at h
    have hle : u ≤ r.rAmount := by rw [BitVec.not_lt] at hlt; exact hlt
    rw [BitVec.le_def] at h hle
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hle)] at h
    omega

end Spec

/-- `schedule_used` keeps the head's time; it keeps its amount, or (for a
single refill) adds the new amount. -/
theorem schedUsedLA_head {m : Nat} (h2 : 2 ≤ m) (a : sporadic.Refill) (tl : List sporadic.Refill)
    (nw : sporadic.Refill) : ((schedUsedLA m (a :: tl) nw).headD zRA).time = a.time ∧
      (((schedUsedLA m (a :: tl) nw).headD zRA).amount = a.amount ∨
        ((schedUsedLA m (a :: tl) nw).headD zRA).amount = core.num.U64.wrapping_add a.amount nw.amount) := by
  unfold schedUsedLA
  cases tl with
  | nil =>
    simp only [List.getLastD_cons, List.getLastD_nil, List.dropLast_singleton, List.nil_append,
      List.length_singleton]
    by_cases h3 : nw.time ≤ core.num.U64.wrapping_add a.time a.amount
    · rw [if_pos h3]; exact ⟨rfl, Or.inr rfl⟩
    · rw [if_neg h3, if_neg (by omega)]; exact ⟨rfl, Or.inl rfl⟩
  | cons b l =>
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b l)]
    split_ifs <;> exact ⟨rfl, Or.inl rfl⟩

theorem schedUsedLA_ne {m : Nat} {rs : List sporadic.Refill} {nw : sporadic.Refill} : schedUsedLA m rs nw ≠ [] := by
  unfold schedUsedLA; dsimp only; split_ifs <;> simp

section Periodic
open Fl4SpecA64 Fl4Spec

/-- **The head after a sufficient `refill_budget_check`.** -/
theorem fl4RefillBudgetCheck_headA {σ σ' : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hcur : σ.curSc = p) (hk : σ.kheap p = some (.schedContext x n)) {rs : List sporadic.Refill}
    (hx : x.scRefills = rs.map toRefillA) (hne : rs ≠ []) {per : U64} (hper : x.scPeriod = per.bv)
    (hp0 : x.scPeriod ≠ 0) (hm2 : 2 ≤ x.scRefillMax) (u : U64)
    (hsuf : Fl4SpecA64.refillSufficient u.bv (Fl4SpecA64.refillHd x) = true)
    (hagree : Fl4SpecA64.fl4MinBudget = Fl4SpecA64.MIN_BUDGET)
    (h : Fl4SpecA64.fl4RefillBudgetCheck (Z := Unit) u.bv σ = ({((), σ')}, False)) :
    ∀ y m, σ'.kheap p = some (.schedContext y m) → Fl4SpecA64.MIN_BUDGET ≤ (Fl4SpecA64.refillHd y).rAmount ∧
      ((Fl4SpecA64.refillHd y).rTime = (Fl4SpecA64.refillHd x).rTime ∨
        (Fl4SpecA64.refillHd y).rTime = (Fl4SpecA64.refillHd x).rTime + u.bv) := by
  obtain ⟨hd, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hH : Fl4SpecA64.refillHd x = toRefillA hd := refillHd_mapA hx hne
  have hne' : x.scRefills ≠ [] := by rw [hx]; simp
  obtain ⟨hlt, hmin⟩ := suff_natA hsuf
  rw [hH] at hlt hmin
  simp only [toRefillA] at hlt hmin
  have hav : hd.amount.bv.toNat = hd.amount.val := rfl
  have huv : u.bv.toNat = u.val := rfl
  rw [hav, huv] at hlt hmin
  unfold Fl4SpecA64.fl4RefillBudgetCheck at h
  rw [hagree, refillBudgetCheckWith_eqA Fl4SpecA64.fl4MaxReleaseTime Fl4SpecA64.MIN_BUDGET hcur hk hp0] at h
  have hov : ¬ Fl4SpecA64.the (Fl4SpecA64.headRefillOverrunWith (Z := Unit) Fl4SpecA64.fl4MaxReleaseTime p u.bv σ) = true := by
    simp only [headRefillOverrunWith_eqA Fl4SpecA64.fl4MaxReleaseTime hk hne', hH, Fl4SpecA64.the, toRefillA, decide_eq_true_eq, not_and, BitVec.le_def]
    intro h1; rw [hav, huv] at h1; omega
  unfold Fl4SpecA64.handleOverrunWith at h
  rw [nd_bind_oneSc (wl_doneSc (C := fun usage s => Fl4SpecA64.the (Fl4SpecA64.headRefillOverrunWith Fl4SpecA64.fl4MaxReleaseTime p usage s) = true)
    (B := fun usage => Fl4SpecA64.chargeEntireHeadRefill p usage) hov)] at h
  unfold specTailWithA at h
  rw [nd_bind_oneSc (getRefillHead_eqA hk hne'), hH, Fl4Spec.NonDet.when] at h
  have hmin' : ¬ (toRefillA hd).rAmount < Fl4SpecA64.MIN_BUDGET := by
    simp only [toRefillA]; rw [BitVec.lt_def, hav]; omega
  split_ifs at h with hc
  · rw [nd_bind_oneSc (postBody_eqA hk (hd := hd) (tl := tl) hx hper (toRefillA hd) rfl u)] at h
    set l := schedUsedLA x.scRefillMax (⟨core.num.U64.wrapping_add hd.time u, core.num.U64.wrapping_sub hd.amount u⟩ :: tl)
      ⟨core.num.U64.wrapping_add hd.time per, u⟩ with hl
    have hk1 : (updKSc σ p (.schedContext { x with scRefills := l.map toRefillA } n)).kheap p =
        some (.schedContext { x with scRefills := l.map toRefillA } n) := by exact updKSc_same _ _ _
    have hlne : l ≠ [] := by rw [hl]; exact schedUsedLA_ne
    obtain ⟨ht, ha⟩ := schedUsedLA_head hm2 ⟨core.num.U64.wrapping_add hd.time u, core.num.U64.wrapping_sub hd.amount u⟩
      tl ⟨core.num.U64.wrapping_add hd.time per, u⟩
    rw [← hl] at ht ha
    have hlam : Fl4SpecA64.MIN_BUDGET.toNat ≤ (l.headD zRA).amount.val := by
      rcases ha with ha | ha <;> rw [ha]
      · rw [wsub_val (by omega)]; omega
      · have hb : hd.amount.val < 2 ^ 64 := by scalar_tac
        dsimp only
        rw [wadd_val (by rw [wsub_val (by omega)]; omega), wsub_val (by omega)]; omega
    have hinsuf : ¬ Fl4SpecA64.the (Fl4SpecA64.refillHeadInsufficientWith (Z := Unit) Fl4SpecA64.MIN_BUDGET p
        (updKSc σ p (.schedContext { x with scRefills := l.map toRefillA } n))) = true := by
      simp only [refillHeadInsufficientWith_eqA Fl4SpecA64.MIN_BUDGET hk1 (by simpa using hlne),
        refillHd_mapA (x := { x with scRefills := l.map toRefillA }) rfl hlne, Fl4SpecA64.the, toRefillA,
        decide_eq_true_eq, BitVec.lt_def]
      have e : (l.headD zRA).amount.bv.toNat = (l.headD zRA).amount.val := rfl
      rw [e]; omega
    unfold Fl4SpecA64.headInsufficientLoopWith at h
    rw [wl_doneSc (C := fun _ s => Fl4SpecA64.the (Fl4SpecA64.refillHeadInsufficientWith Fl4SpecA64.MIN_BUDGET p s) = true)
      (B := fun _ => Fl4SpecA64.mergeNonoverlappingHeadRefill p) hinsuf] at h
    rw [show σ' = _ from by simpa only [Prod.mk.injEq, Set.singleton_eq_singleton_iff, and_true, true_and] using h.symm]
    intro y m hy
    rw [hk1] at hy; cases hy
    rw [refillHd_mapA (x := { x with scRefills := l.map toRefillA }) rfl hlne]
    refine ⟨by rw [BitVec.le_def]; exact hlam, Or.inr ?_⟩
    rw [hH]; simp only [toRefillA]; rw [ht, core.num.U64.wrapping_add_bv_eq]
  · rw [nd_bind_oneSc (show Fl4Spec.NonDet.pure (σ := Fl4SpecA64.State Unit) () σ = ({((), σ)}, False) from rfl)] at h
    have hinsuf : ¬ Fl4SpecA64.the (Fl4SpecA64.refillHeadInsufficientWith (Z := Unit) Fl4SpecA64.MIN_BUDGET p σ) = true := by
      simp only [refillHeadInsufficientWith_eqA Fl4SpecA64.MIN_BUDGET hk hne', hH, Fl4SpecA64.the, decide_eq_true_eq]; exact hmin'
    unfold Fl4SpecA64.headInsufficientLoopWith at h
    rw [wl_doneSc (C := fun _ s => Fl4SpecA64.the (Fl4SpecA64.refillHeadInsufficientWith Fl4SpecA64.MIN_BUDGET p s) = true)
      (B := fun _ => Fl4SpecA64.mergeNonoverlappingHeadRefill p) hinsuf] at h
    rw [show σ' = _ from by simpa only [Prod.mk.injEq, Set.singleton_eq_singleton_iff, and_true, true_and] using h.symm]
    intro y m hy
    rw [hk] at hy; cases hy
    refine ⟨?_, Or.inl rfl⟩
    rw [hH]; simp only [toRefillA]; rw [BitVec.le_def, hav]; omega

end Periodic

section Concrete
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **FL4's round-robin charge** is `rrChargeLA` on the list. -/
theorem rr_charge_wordsA {s0 s : S} {sc : U64} {n : Nat} (h : RingAtA st s0 s sc n) (c : U64) :
    (do
      let hi ← obj.Sc.refill_head st sc s
      let ti ← obj.Sc.refill_tail st sc s
      let h ← sporadic.get st s sc hi
      let i ← lift (core.num.U64.wrapping_sub h.amount c)
      let s4 ← sporadic.put st s sc hi { h with amount := i }
      let t ← sporadic.get st s4 sc ti
      let i1 ← lift (core.num.U64.wrapping_add t.amount c)
      sporadic.put st s4 sc ti { t with amount := i1 }) ⦃ s' => RingAtA st s0 s' sc n ∧
        L.refills s' sc = rrChargeLA (L.refills s sc) c ⦄ := by
  step with obj.Sc.refill_head.spec as ⟨hi, hhi⟩
  step with obj.Sc.refill_tail.spec as ⟨ti, hti⟩
  step with sporadic.get.spec as ⟨hr, hhr⟩
  simp only [lift, bind_ok]
  step with sporadic.put.spec as ⟨s4, hs4⟩
  step with sporadic.get.spec as ⟨tr, htr⟩
  try simp only [lift, bind_ok]
  refine WP.spec_mono (sporadic.put.spec s4 sc ti _) ?_
  rintro s5 rfl
  subst hhi hti hhr hs4 htr
  have hW := h.wf
  obtain ⟨h8, hb, hfit⟩ := hW.bounds
  have hhl := hW.head_lt
  set r1 : sporadic.Refill := ⟨(L.refill s sc (L.rhead s sc)).time, core.num.U64.wrapping_sub
    (L.refill s sc (L.rhead s sc)).amount c⟩ with hr1
  have h1 : RingAtA st s0 (L.putS s sc (L.rhead s sc) r1) sc n := h.putS hhl r1
  have e1 : L.refills (L.putS s sc (L.rhead s sc) r1) sc = r1 :: (L.refills s sc).tail := by
    rw [refills_ofA (hW.size_putS hhl) (fun k hk => hW.rf_set_head (by have := hW.size_le; omega)),
      refills_set_headA hW]
  have et : L.rtail (L.putS s sc (L.rhead s sc) r1) sc = L.rtail s sc := rtail_putS h8 (by omega)
  rw [← et]
  refine ⟨h1.putS h1.wf.tail_lt _, ?_⟩
  rw [refills_set_tailA h1.wf, refills_tail_eqA h1.wf, e1]
  unfold rrChargeLA
  rw [← head_eqA hW]

/-- The conditional ring charge in `commit_time` for the bound current SC.
The post-state head remains ready even before ConfigureFlags resets the ring. -/
theorem cfgCommitRingA {A : Type} {ar : machine.Arch A}
    {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} {u : Fl4SpecA64.ObjRef} (H : SchedSRB st Z m κ s σ u)
    (a : A) {sc : U64} (hc : sc ∈ Z.C) (hcs : L.cscW s = sc)
    (hcur : σ.curSc = scNameA m sc) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : Fl4SpecA64.scActive x = true) (hi : NotIdleScA m (scNameA m sc))
    (ht : x.scTcb = none ∨ x.scTcb = some u) (hnr : u ∉ σ.releaseQueue) (hoff : OffOKA σ) (hore : OffReadyA σ)
    (hagree : Fl4SpecA64.fl4MinBudget = Fl4SpecA64.MIN_BUDGET)
    (hlimit : sporadic.max_release_time ar a ⦃ v => v.bv = Fl4SpecA64.fl4MaxReleaseTime ⦄)
    (hmin : sporadic.min_budget ar a ⦃ v => v.bv = Fl4SpecA64.fl4MinBudget ⦄)
    (c : U64) (hco : c.bv = σ.consumedTime) :
    (if c > 0#u64 then do
      let b ← sporadic.is_round_robin st s sc
      if b then do
        let hi ← obj.Sc.refill_head st sc s
        let ti ← obj.Sc.refill_tail st sc s
        let h ← sporadic.get st s sc hi
        let i ← lift (core.num.U64.wrapping_sub h.amount c)
        let s4 ← sporadic.put st s sc hi { h with amount := i }
        let t ← sporadic.get st s4 sc ti
        let i1 ← lift (core.num.U64.wrapping_add t.amount c)
        sporadic.put st s4 sc ti { t with amount := i1 }
      else sporadic.budget_check st ar s a c
    else ok s) ⦃ s' => ∃ y,
      let σ' := updKSc σ (scNameA m sc) (.schedContext y n)
      Fl4Spec.NonDet.when (0 < c.bv) (do
        let robin ← Fl4SpecA64.isRoundRobin (Z := Unit) (scNameA m sc)
        if robin then Fl4SpecA64.refillBudgetCheckRoundRobin c.bv else Fl4SpecA64.fl4RefillBudgetCheck c.bv) σ =
          ({((), σ')}, False) ∧
      SchedSRB st Z m κ s' σ' u ∧ y = { x with scRefills := y.scRefills } ∧
      Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd y) = true ∧ WritesIn st s s' (ScObjA sc n) ⦄ := by
  obtain ⟨x0, n0, hk0, hxw⟩ := H.scr.sc sc hc
  rw [hk] at hk0; cases hk0
  have hx := hxw.strong ha
  have hne := refills_neL hx.wf
  have hmin' : sporadic.min_budget ar a ⦃ v => v.bv = Fl4SpecA64.MIN_BUDGET ⦄ := by
    simpa only [hagree] using hmin
  have hkCur : σ.kheap σ.curSc = some (.schedContext x n) := by rw [hcur]; exact hk
  have hready0 : Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd x) = true := by
    have h := hore x n hkCur
    change decide ((Fl4SpecA64.refillHd x).rTime + (0 : Fl4SpecA64.Ticks) ≤ σ.curTime) = true
    have hz : (Fl4SpecA64.refillHd x).rTime + (0 : Fl4SpecA64.Ticks) = (Fl4SpecA64.refillHd x).rTime := by bv_omega
    rw [hz]
    apply decide_eq_true
    rw [BitVec.le_def]; omega
  have rebuild (s' : S) (y : Fl4SpecA64.SchedContext)
      (hSC : ScStateRelA st Z.C m s' (updKSc σ (scNameA m sc) (.schedContext y n)))
      (hw : WritesIn st s s' (ScObjA sc n)) (hR : RingAtA st s s' sc n)
      (hy : y = { x with scRefills := y.scRefills })
      (hp : y.scPeriod ≠ 0 → RefOKA y) (hr : y.scPeriod = 0 → RRokA y) :
      SchedSRB st Z m κ s' (updKSc σ (scNameA m sc) (.schedContext y n)) u := by
    obtain ⟨y0, n0, hk0, hrel⟩ := hSC.sc sc hc
    have hk1 := updKSc_same σ (scNameA m sc) (.schedContext y n)
    rw [hk1] at hk0; cases hk0
    refine H.scReconfA hc hk hw hrel (by rw [hy]) ht hnr hp hr ?_
    have e : scCoreA sc = scWA sc 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
    rw [e]; exact hR.hdr (by simp) (by simp)
  by_cases hc0 : c > 0#u64
  · rw [if_pos hc0]
    have hlt : 0 < c.bv := (u64_lt_bvA 0#u64 c).1 hc0
    obtain ⟨hcap, hroff, hread⟩ := hoff (hco ▸ hlt) x n hkCur (fun _ => ha)
    rw [← hco, hagree] at hcap
    have hsuff : Fl4SpecA64.refillSufficient c.bv (Fl4SpecA64.refillHd x) = true :=
      decide_eq_true hcap
    refine WP.spec_bind (is_round_robin_refinesA H.scr hc hk) ?_
    intro b hb
    have spec (y : Fl4SpecA64.SchedContext)
        (he : (if b = true then Fl4SpecA64.refillBudgetCheckRoundRobin (Z := Unit) c.bv
          else Fl4SpecA64.fl4RefillBudgetCheck c.bv) σ =
            ({((), updKSc σ (scNameA m sc) (.schedContext y n))}, False)) :
        Fl4Spec.NonDet.when (0 < c.bv) (do
          let robin ← Fl4SpecA64.isRoundRobin (Z := Unit) (scNameA m sc)
          if robin then Fl4SpecA64.refillBudgetCheckRoundRobin c.bv else Fl4SpecA64.fl4RefillBudgetCheck c.bv) σ =
            ({((), updKSc σ (scNameA m sc) (.schedContext y n))}, False) := by
      unfold Fl4Spec.NonDet.when
      rw [if_pos hlt, nd_bind_oneSc hb]; exact he
    cases hb0 : b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hper : x.scPeriod ≠ 0 := by
        intro e
        rw [isRoundRobin_eqA hk, e, hb0] at hb
        have h : ({(true, σ)} : Set (Bool × Fl4SpecA64.State Unit)) = {(false, σ)} := by
          simpa only [decide_true, Prod.mk.injEq, and_true] using hb
        simpa using h
      have hper' : L.rperiod s sc ≠ 0#u64 := by
        intro e; apply hper; rw [hx.period, e]; rfl
      obtain ⟨_, hp, hsum, hmh⟩ := H.inv.refills _ _ _ hk ha hper
      have hp' : PosA (L.refills s sc) := by
        intro v hv
        exact hp (toRefillA v) (by rw [hx.refills]; exact List.mem_map_of_mem hv)
      have hsum' : lsumA (L.refills s sc) < 2 ^ 64 := by rwa [lsumA_eq_map, ← hx.refills]
      have minh : Fl4SpecA64.MIN_BUDGET.toNat ≤ lsumA (L.refills s sc) := by
        rw [BitVec.le_def, refillHd_mapA hx.refills hne] at hmh
        obtain ⟨v, vs, e⟩ := List.exists_cons_of_ne_nil hne
        rw [e, List.headD_cons] at hmh; rw [e, lsumA_cons]
        exact Nat.le_trans hmh (Nat.le_add_right _ _)
      refine WP.spec_mono (budget_check_refinesWithA Fl4SpecA64.fl4MaxReleaseTime Fl4SpecA64.MIN_BUDGET
        a H.scr H.scp hcs hcur hc hk ha hlimit hmin' hper' hp' hsum' minh c) ?_
      rintro s' ⟨σ', en, hS, _, hw, hP, hR⟩
      obtain ⟨y, rfl, hy, hny, hpy, hsy, hmy⟩ := hP x n hk
      have hfinal : Fl4SpecA64.fl4RefillBudgetCheck (Z := Unit) c.bv σ =
          ({((), updKSc σ (scNameA m sc) (.schedContext y n))}, False) := by
        unfold Fl4SpecA64.fl4RefillBudgetCheck; rw [hagree]; exact en
      have hm2 : 2 ≤ x.scRefillMax := by rw [← hx.max]; simpa using hx.wf.min_le
      have time := (fl4RefillBudgetCheck_headA hcur hk hx.refills hne hx.period hper hm2 c hsuff hagree hfinal
        y n (updKSc_same _ _ _)).2
      replace hroff : Fl4SpecA64.refillReady' c.bv σ.curTime (Fl4SpecA64.refillHd x) = true := by rwa [hco]
      have hready : Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd y) = true := by
        change decide ((Fl4SpecA64.refillHd y).rTime + (0 : Fl4SpecA64.Ticks) ≤ σ.curTime) = true
        have hz : (Fl4SpecA64.refillHd y).rTime + (0 : Fl4SpecA64.Ticks) = (Fl4SpecA64.refillHd y).rTime := by bv_omega
        rw [hz]
        rcases time with e | e
        · have hz' : (Fl4SpecA64.refillHd x).rTime + (0 : Fl4SpecA64.Ticks) = (Fl4SpecA64.refillHd x).rTime := by bv_omega
          change decide ((Fl4SpecA64.refillHd x).rTime + (0 : Fl4SpecA64.Ticks) ≤ σ.curTime) = true at hready0
          rw [hz'] at hready0
          simpa only [e] using hready0
        · change decide ((Fl4SpecA64.refillHd x).rTime + c.bv ≤ σ.curTime) = true at hroff
          rw [e]; exact hroff
      refine ⟨y, spec y (by simpa only [hb0, Bool.false_eq_true, ↓reduceIte] using hfinal),
        rebuild _ y hS hw hR hy (fun _ => ⟨hny, hpy, hsy, hmy⟩) (fun e => ?_), hy, hready, hw⟩
      have hpy : y.scPeriod = x.scPeriod := by
        have e := congrArg Fl4SpecA64.SchedContext.scPeriod hy
        exact e
      exact (hper (hpy.symm.trans e)).elim
    · simp only [↓reduceIte]
      have hper : x.scPeriod = 0 := by
        rw [isRoundRobin_eqA hk, hb0] at hb
        have e : decide (x.scPeriod = 0) = true := by
          simpa only [Prod.mk.injEq, Set.singleton_eq_singleton_iff, and_true] using hb
        exact of_decide_eq_true e
      refine WP.spec_mono (rr_charge_wordsA (RingAtA.refl hx.wf) c) ?_
      rintro s' ⟨hR, hl⟩
      obtain ⟨hS, _, hw⟩ := H.scr.ringAtA H.scp hc hk hx hR
      let y := { x with scRefills := (rrChargeLA (L.refills s sc) c).map toRefillA }
      have hy : y = { x with scRefills := y.scRefills } := rfl
      rw [hl] at hS
      have hh : Fl4SpecA64.refillHd x = toRefillA ((L.refills s sc).headD zRA) := refillHd_mapA hx.refills hne
      obtain ⟨hc1, hc2⟩ := suff_natA hsuff
      rw [hh] at hc1 hc2
      have rr := (H.inv.rr _ _ _ hk ha hper).2 hi
      have hrr := rrChargeLA_ok hx.refills rr c hc1 hc2
      obtain ⟨first, mid, last, e⟩ := cfgRrSplitA hx.refills rr.1
      have hhead : (Fl4SpecA64.refillHd y).rTime = (Fl4SpecA64.refillHd x).rTime := by
        unfold y
        rw [hh, e, rrChargeLA_split]; rfl
      exact ⟨y, spec y (by simpa only [hb0, ↓reduceIte] using rrCharge_eqA hcur hk hx.refills hne c),
        rebuild _ y hS hw hR hy (fun e => (e hper).elim) (fun _ => hrr), hy,
        by
          change decide ((Fl4SpecA64.refillHd y).rTime + (0 : Fl4SpecA64.Ticks) ≤ σ.curTime) = true
          rw [hhead]
          exact hready0, hw⟩
  · rw [if_neg hc0, WP.spec_ok]
    have hz : ¬ 0 < c.bv := fun e => hc0 ((u64_lt_bvA 0#u64 c).2 e)
    rw [Fl4Spec.NonDet.when, if_neg hz]
    refine ⟨x, ?_, ?_, rfl, hready0, WritesIn.refl _ _⟩ <;> rw [updKSc_selfA hk]
    · rfl
    · exact H

theorem cfgResultAssocA {α β γ : Type} (r : Result α)
    (f : α → Result β) (g : β → Result γ) :
    Std.bind (Std.bind r f) g = Std.bind r (fun x => Std.bind (f x) g) := by
  cases r with
  | ret x => simp only [bind_ok]
  | vis i k => simp only [bind_vis]; congr 1; funext y; cases i; exact PEmpty.elim y
  | div => simp only [bind_div]

/-- The bound, nonidle current SC path of the time commit, including
the SC's consumed word and the local node's consumed-time reset. -/
theorem cfg_commit_timeA {A : Type} {ar : machine.Arch A}
    {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} {u : Fl4SpecA64.ObjRef} (H : SchedSRB st Z m κ s σ u)
    (a : A) {sc : U64} (hc : sc ∈ Z.C) (hcs : L.cscW s = sc)
    (hcur : σ.curSc = scNameA m sc) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : Fl4SpecA64.scActive x = true) (hi : NotIdleScA m (scNameA m sc))
    (ht : x.scTcb = none ∨ x.scTcb = some u) (hnr : u ∉ σ.releaseQueue)
    (hoff : OffOKA σ) (hore : OffReadyA σ)
    (hagree : Fl4SpecA64.fl4MinBudget = Fl4SpecA64.MIN_BUDGET)
    (hlimit : sporadic.max_release_time ar a ⦃ v => v.bv = Fl4SpecA64.fl4MaxReleaseTime ⦄)
    (hmin : sporadic.min_budget ar a ⦃ v => v.bv = Fl4SpecA64.fl4MinBudget ⦄) :
    sched.commit_time st ar s a ⦃ s' => ∃ y,
      let σ' := { updKSc σ (scNameA m sc) (.schedContext y n) with consumedTime := 0 }
      Fl4SpecA64.fl4CommitTime σ = ({((), σ')}, False) ∧
      SchedSRB st Z m κ s' σ' u ∧
      y = { x with scRefills := y.scRefills, scConsumed := x.scConsumed + σ.consumedTime } ∧
      Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd y) = true ∧
      WritesIn st s s' (fun b => ScObjA sc n b ∨ b = L.nodeA s layout.node.CONSUMED) ⦄ := by
  unfold sched.commit_time
  refine WP.spec_bind (sched.cur_sc.spec s) ?_
  intro v hv
  rw [hv.trans hcs]
  refine WP.spec_bind (sc_active_refinesA H.scr hc hk) ?_
  intro active e
  rw [getScActive_eqA hk, ha] at e
  have ev : active = true := by simpa [Prod.mk.injEq] using (congrArg Prod.fst e).symm
  subst active
  simp only [↓reduceIte]
  have hid : m.idleScOf m.curCore = specPtr (L.mem s (L.nodeA s layout.node.IDLE_SC)) := by
    rw [H.sch.core]
    exact H.sch.idleScOf _ H.sch.cpuCs
  rw [eq_of_spec_fd (sched.idle_sc.specA (st := st) s), bind_ok, sc_ne_eqA, bind_ok,
    idle_testA hid (H.sch.scOff _ hc), decide_eq_true hi.1]
  simp only [↓reduceIte]
  rw [eq_of_spec_fd (sched.consumed.specA (st := st) s), bind_ok, cfgResultAssocA]
  let c := L.mem s (L.nodeA s layout.node.CONSUMED)
  have hcons : c.bv = σ.consumedTime := H.rest.consumed.symm
  refine WP.spec_bind (cfgCommitRingA H a hc hcs hcur hk ha hi ht hnr hoff hore hagree hlimit hmin c hcons) ?_
  rintro s1 ⟨z, hz, H1, hfields, hready, hw1⟩
  let σ1 := updKSc σ (scNameA m sc) (.schedContext z n)
  have hk1 : σ1.kheap (scNameA m sc) = some (.schedContext z n) := updKSc_same _ _ _
  obtain ⟨z0, n0, hk0, R⟩ := H1.scr.sc sc hc
  change σ1.kheap _ = _ at hk0
  rw [hk1] at hk0; cases hk0
  rw [cfgResultAssocA]
  refine WP.spec_bind (obj.Sc.consumed.specSc s1 sc) ?_
  rintro old eOld
  simp only [lift, bind_ok]
  let total := core.num.U64.wrapping_add old c
  have eTotal : total.bv = z.scConsumed + σ.consumedTime := by
    unfold total
    rw [core.num.U64.wrapping_add_bv_eq, eOld, ← R.consumed, hcons]
  refine WP.spec_bind (obj.Sc.set_consumed.specSc s1 sc total) ?_
  rintro s2 rfl
  obtain ⟨R2, hw2⟩ := R.set_consumed total
  let y := { z with scConsumed := total.bv }
  have hcore : L.mem (L.wr s1 (scWA sc 8#u64) total) (scCoreA sc) = L.mem s1 (scCoreA sc) := by
    have e16 : scCoreA sc = scWA sc 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
    rw [e16]
    apply L.mem_wr_ne (R.hdr (by simp : (8#u64).val < 96) (by simp)).1 (R.hdr (by simp : (16#u64).val < 96) (by simp)).1
    intro eq
    have hh : (scWA sc 8#u64).val = (scWA sc 16#u64).val := eq
    have hf := R.bounds.2.2
    have ea := scWA_val (sc := sc) (K := 8#u64) (by simp; omega)
    have eb := scWA_val (sc := sc) (K := 16#u64) (by simp; omega)
    rw [ea, eb] at hh
    simp at hh
  have hza : Fl4SpecA64.scActive z = true := by
    unfold Fl4SpecA64.scActive Fl4SpecA64.activeSc at ha ⊢
    have e := congrArg Fl4SpecA64.SchedContext.scRefillMax hfields
    rwa [e]
  have hzT : z.scTcb = none ∨ z.scTcb = some u := by
    have e := congrArg Fl4SpecA64.SchedContext.scTcb hfields
    change z.scTcb = x.scTcb at e
    rw [e]
    exact ht
  have H2 := H1.scReconfA hc hk1 hw2 R2 rfl hzT hnr
    (fun h => show RefOKA y from
      (by
        have Href := H1.inv.refills _ z n hk1 hza (show z.scPeriod ≠ 0 from h)
        exact Href))
    (fun h => show RRokA y from
      (by
        have Hrr := (H1.inv.rr _ z n hk1 hza (show z.scPeriod = 0 from h)).2 hi
        exact Hrr)) hcore
  refine WP.spec_mono (sched.set_consumed.spec _ 0#u64) ?_
  rintro s3 rfl
  obtain ⟨H3, hw3⟩ := H2.clearConsumedA
  rw [updKSc_updKSc] at H3
  refine ⟨y, ?_, H3, ?_, hready, ((hw1.trans1 hw2).trans hw3).mono ?_⟩
  · unfold Fl4SpecA64.fl4CommitTime
    rw [nd_gets_bindSc, hcur, nd_bind_oneSc (getScActive_eqA hk)]
    rw [Fl4Spec.NonDet.when, if_pos ⟨ha, hi.1⟩, nd_bind_assocSc, nd_gets_bindSc]
    repeat rw [nd_bind_assocSc]
    rw [← hcons, nd_bind_oneSc hz, nd_bind_oneSc (updateSchedContext_eqA hk1 _)]
    rw [updKSc_updKSc, hcons, ← eTotal]
    rfl
  · have e := congrArg (fun w : Fl4SpecA64.SchedContext => { w with scConsumed := total.bv }) hfields
    have ec := congrArg Fl4SpecA64.SchedContext.scConsumed hfields
    rw [eTotal, show z.scConsumed = x.scConsumed from ec] at e
    unfold y
    rw [eTotal, show z.scConsumed = x.scConsumed from ec]
    exact e
  · intro b hb
    rcases hb with h | h
    · exact Or.inl h
    · refine Or.inr (h.trans ?_)
      unfold LawfulStore.nodeA
      rw [hw2.2.1, hw1.2.1, nodeAt_of_ksb hw2.1, nodeAt_of_ksb hw1.1]

end Concrete

end

end Fl4ProofsA64.P3.Sched
