/-
P3 (aarch64, A64-P3-MCS gen 2): **`sporadic::budget_check` refines l4v `refill_budget_check`** on `ScStateRelA`
(x86 `P3/ScBudget`'s `loop0_refines` / `loop1_refines` and `P3/ScBudgetTop`'s `budget_check_refines`, ported).

FL4's AArch64 `sporadic::budget_check` and its two loops are the x86 text (extraction diffed: SAME) and
`Fl4SpecA64.refillBudgetCheck` / `handleOverrun` / `headInsufficientLoop` the x86 port's, so the x86 proofs port
with `RingAtA` / `schedUsedLA` / `chargeLA` (`P3/ScRingA`) and the SC named `p` (= `scNameA m sc` at the use):
* `lsum` / `Pos` (x86 `lsum` / `Pos`): only the refill amounts matter for the simulation; they are positive (each
  round consumes usage, FL4's fuel `U64::MAX` never runs out) and their sum is fixed and below `2 ^ 64`.
* **`loop0_refinesWithA`** (x86 `loop0_refines`): `budget_check_loop0` is `handle_overrun`.
* **`loop1_refinesWithA`** (x86 `loop1_refines`): `budget_check_loop1` is `head_insufficient_loop`.
* **`budget_check_refinesA`** (x86 `budget_check_refines`): the whole `budget_check` of the current SC is
  `refill_budget_check`, with a single spec outcome; `ScStateRelA` and `ScPlacedA` hold after, FL4 writes inside the
  SC's object, and `BudgetPostA` (x86 `BudgetPost`) describes the new refills.

No named premise. Hypotheses, as x86's `budget_check_refines`: the current SC (`hcs`: FL4's `CUR_SC` word; `hcur`:
the spec's `cur_sc`, = `SchedRelA.curScW` at `JAtZA`) is a configured SC of `C` (`hc`, `hk`, `ha`) that is not
round-robin (`hrr`, seL4 asserts it); its amounts are positive, sum below `2 ^ 64` and to at least `MIN_BUDGET`
(`hpos` / `hsum` / `hmin`, l4v `valid_refills`); the platform's `MAX_RELEASE_TIME` / `MIN_BUDGET` are the spec's
(`hmrt` / `hmb`, x86's platform facts; `hmb` is gen 1's, both to move into the `[P]` platform record at the join).
-/
import Fl4ProofsA64.P3.ScRingA
import Fl4SpecA64.Ext.SchedBudget
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-! ## Amounts (x86 `ScBudget`) -/

/-- The sum of the amounts (x86 `lsum`). -/
def lsumA (rs : List sporadic.Refill) : Nat := (rs.map fun r => r.amount.val).sum

/-- All amounts are positive (x86 `Pos`). -/
def PosA (rs : List sporadic.Refill) : Prop := ∀ r ∈ rs, 0 < r.amount.val

theorem lsumA_eq_map (rs : List sporadic.Refill) :
    lsumA rs = ((rs.map toRefillA).map fun r => r.rAmount.toNat).sum := by
  simp [lsumA, toRefillA, Function.comp]; rfl

theorem lsumA_append (a b : List sporadic.Refill) : lsumA (a ++ b) = lsumA a + lsumA b := by
  simp [lsumA]

theorem lsumA_cons (r : sporadic.Refill) (a : List sporadic.Refill) : lsumA (r :: a) = r.amount.val + lsumA a := by
  simp [lsumA]

theorem lsumA_single (r : sporadic.Refill) : lsumA [r] = r.amount.val := by simp [lsumA]

theorem le_lsumA {rs : List sporadic.Refill} {r : sporadic.Refill} (h : r ∈ rs) : r.amount.val ≤ lsumA rs := by
  induction rs with
  | nil => cases h
  | cons a l ih =>
    rw [lsumA_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem getLastD_eqA {rs : List sporadic.Refill} (hne : rs ≠ []) : rs.getLastD zRA = rs.getLast hne := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast hne]; rfl

theorem split_lastA {rs : List sporadic.Refill} (hne : rs ≠ []) : rs = rs.dropLast ++ [rs.getLastD zRA] := by
  rw [getLastD_eqA hne, List.dropLast_concat_getLast]

theorem lsum_schedUsedLA {m : Nat} {rs : List sporadic.Refill} (hne : rs ≠ []) {nw : sporadic.Refill}
    (hno : (rs.getLastD zRA).amount.val + nw.amount.val < 2 ^ 64) :
    lsumA (schedUsedLA m rs nw) = lsumA rs + nw.amount.val := by
  have e := split_lastA hne
  have hl : lsumA rs = lsumA rs.dropLast + (rs.getLastD zRA).amount.val := by
    conv_lhs => rw [e]
    rw [lsumA_append, lsumA_single]
  unfold schedUsedLA
  dsimp only
  split_ifs
  · rw [lsumA_append, lsumA_single]; simp only; rw [wadd_val hno]; omega
  · rw [lsumA_append, lsumA_single]; simp only; rw [wadd_val hno]; omega
  · rw [lsumA_append, lsumA_single]

theorem pos_schedUsedLA {m : Nat} {rs : List sporadic.Refill} (hP : PosA rs) (hne : rs ≠ [])
    {nw : sporadic.Refill} (hno : (rs.getLastD zRA).amount.val + nw.amount.val < 2 ^ 64) (hn : 0 < nw.amount.val) :
    PosA (schedUsedLA m rs nw) := by
  have hd : ∀ r ∈ rs.dropLast, 0 < r.amount.val := fun r hr => hP r (List.dropLast_subset _ hr)
  unfold schedUsedLA
  dsimp only
  split_ifs
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact hd r hr
    · simp only [List.mem_singleton] at hr; subst hr; simp only; rw [wadd_val hno]; omega
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact hd r hr
    · simp only [List.mem_singleton] at hr; subst hr; simp only; rw [wadd_val hno]; omega
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact hP r hr
    · simp only [List.mem_singleton] at hr; subst hr; exact hn

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

theorem refills_neL {s : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) : L.refills s sc ≠ [] := by
  rw [refills_consA hW]; simp

theorem single_iffA {s : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) :
    L.rhead s sc = L.rtail s sc ↔ (L.refills s sc).length = 1 := by
  rw [hW.single_iff, refills_lengthA]

/-- The spec state with the SC at `p` given FL4's refills of `sc` (x86 `specAt`). -/
abbrev specAtA (σ : Fl4SpecA64.State Unit) (p : Fl4SpecA64.ObjRef) (sc : U64) (x : Fl4SpecA64.SchedContext)
    (n : Nat) (s : S) : Fl4SpecA64.State Unit :=
  updKSc σ p (.schedContext { x with scRefills := (L.refills s sc).map toRefillA } n)

/-! ## The overrun loop -/

/-- **The overrun loop refines `handle_overrun`** (x86 `loop0_refines`). -/
theorem headRefillOverrunWith_eqA (limit : Fl4SpecA64.Ticks)
    {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.SchedContext} {n : Nat}
    {u : Fl4SpecA64.Ticks} (hk : σ.kheap p = some (.schedContext x n)) (hne : x.scRefills ≠ []) :
    Fl4SpecA64.headRefillOverrunWith (Z := Unit) limit p u σ =
      some (decide ((Fl4SpecA64.refillHd x).rAmount ≤ u ∧ (Fl4SpecA64.refillHd x).rTime < limit)) := by
  show Option.bind (Fl4SpecA64.readRefillHead p σ) (fun _ => Fl4Spec.Lookup.oreturn _ σ) = _
  rw [readRefillHead_eqA hk hne]; rfl

theorem loop0_refinesWithA {s0 : S} {σ0 : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {sc : U64}
    {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ0.kheap p = some (.schedContext x n)) (hx : ScRel1A st s0 sc x n)
    (limit : Fl4SpecA64.Ticks) (mrt period : U64) (hmrt : mrt.bv = limit) (hper : L.rperiod s0 sc = period)
    (hpos : PosA (L.refills s0 sc)) (hsum : lsumA (L.refills s0 sc) < 2 ^ 64)
    (usage fuel : U64) (hu : usage.val ≤ fuel.val) :
    sporadic.budget_check_loop0 st s0 sc mrt period usage fuel ⦃ s1 u1 =>
      RingAtA st s0 s1 sc n ∧ PosA (LawfulStore.refills (st := st) s1 sc) ∧
      lsumA (LawfulStore.refills (st := st) s1 sc) = lsumA (L.refills s0 sc) ∧
      ¬ (((LawfulStore.refills (st := st) s1 sc).headD zRA).amount ≤ u1 ∧
        ((LawfulStore.refills (st := st) s1 sc).headD zRA).time < mrt) ∧
      Fl4SpecA64.handleOverrunWith (Z := Unit) limit p usage.bv σ0 =
        ({(u1.bv, specAtA (st := st) σ0 p sc x n s1)}, False) ⦄ := by
  have hkk : ∀ s : S, (specAtA (st := st) σ0 p sc x n s).kheap p =
      some (.schedContext { x with scRefills := (L.refills s sc).map toRefillA } n) := fun s => updKSc_same _ _ _
  have hper' : x.scPeriod = period.bv := by rw [hx.period, hper]
  have h00 : specAtA (st := st) σ0 p sc x n s0 = σ0 := by
    show updKSc σ0 p (.schedContext { x with scRefills := (L.refills s0 sc).map toRefillA } n) = σ0
    rw [← hx.refills]; exact updKSc_selfA hk
  unfold sporadic.budget_check_loop0
  apply loop.spec_decr_nat (measure := fun y => y.2.2.val)
    (inv := fun y => RingAtA st s0 y.1 sc n ∧ PosA (L.refills y.1 sc) ∧
      lsumA (L.refills y.1 sc) = lsumA (L.refills s0 sc) ∧ y.2.1.val ≤ y.2.2.val ∧
      Fl4SpecA64.handleOverrunWith (Z := Unit) limit p usage.bv σ0 =
        Fl4SpecA64.handleOverrunWith (Z := Unit) limit p y.2.1.bv (specAtA (st := st) σ0 p sc x n y.1))
  · rintro ⟨x0, x1, x2⟩ ⟨hR, hP, hS, hle, hsp⟩
    dsimp only at hR hP hS hle hsp
    have hW := hR.wf
    have hne := refills_neL hW
    have hne' : ((L.refills x0 sc).map toRefillA) ≠ [] := by simpa using hne
    set hd := (L.refills x0 sc).headD zRA with hhd
    have hdm : hd ∈ L.refills x0 sc := by
      obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil hne; rw [hhd, e]; exact List.mem_cons_self
    have hpos0 := hP hd hdm
    have hC : Fl4SpecA64.the (Fl4SpecA64.headRefillOverrunWith (Z := Unit) limit p x1.bv
        (specAtA (st := st) σ0 p sc x n x0)) = true ↔ (hd.amount ≤ x1 ∧ hd.time < mrt) := by
      rw [headRefillOverrunWith_eqA limit (hkk x0) hne', refillHd_mapA rfl hne, the_someA, decide_eq_true_iff, ← hhd]
      simp only [toRefillA, ← u64_le_bvA, ← hmrt, ← u64_lt_bvA]
    have fin : ¬ (hd.amount ≤ x1 ∧ hd.time < mrt) →
        RingAtA st s0 x0 sc n ∧ PosA (L.refills x0 sc) ∧ lsumA (L.refills x0 sc) = lsumA (L.refills s0 sc) ∧
        ¬ (((L.refills x0 sc).headD zRA).amount ≤ x1 ∧ ((L.refills x0 sc).headD zRA).time < mrt) ∧
        Fl4SpecA64.handleOverrunWith (Z := Unit) limit p usage.bv σ0 =
          ({(x1.bv, specAtA (st := st) σ0 p sc x n x0)}, False) :=
      fun hnc => ⟨hR, hP, hS, hnc, by
        rw [hsp]; unfold Fl4SpecA64.handleOverrunWith
        exact wl_doneSc (C := fun usage s => Fl4SpecA64.the (Fl4SpecA64.headRefillOverrunWith (Z := Unit) limit p usage s) = true)
          (B := fun usage => Fl4SpecA64.chargeEntireHeadRefill p usage) (fun h => hnc (hC.1 h))⟩
    unfold sporadic.budget_check_loop0.body
    refine WP.spec_bind (sporadic.head.spec _ _) ?_
    rintro h h_post
    rw [head_eqA hW, ← hhd] at h_post
    subst h_post
    split
    · rename_i hA
      split
      · rename_i hT
        split
        · -- a head with no budget: ruled out, refill amounts are positive
          rename_i hz
          exfalso
          rw [hz] at hpos0; simp at hpos0
        · split
          · rename_i hf
            exfalso
            have : x1.val = 0 := by rw [hf] at hle; simpa using hle
            rw [UScalar.le_equiv] at hA; omega
          · rename_i hf
            step as ⟨fuel1, fuel1_post⟩
            refine WP.spec_bind (sporadic.single.spec _ _) ?_
            rintro b b_post
            have hA' : hd.amount.val ≤ x1.val := by rw [UScalar.le_equiv] at hA; exact hA
            have hu1 : (core.num.U64.wrapping_sub x1 hd.amount).val = x1.val - hd.amount.val := wsub_val hA'
            have hspc := chargeEntire_eqA (hkk x0) rfl hne (per := period) hper' x1.bv
            have hstep : Fl4SpecA64.handleOverrunWith (Z := Unit) limit p x1.bv (specAtA (st := st) σ0 p sc x n x0) =
                Fl4SpecA64.handleOverrunWith (Z := Unit) limit p (x1.bv - (toRefillA hd).rAmount)
                  (updKSc σ0 p (.schedContext
                    { x with scRefills := (chargeLA x.scRefillMax period (L.refills x0 sc)).map toRefillA } n)) := by
              unfold Fl4SpecA64.handleOverrunWith
              rw [wl_stepSc (C := fun usage s =>
                  Fl4SpecA64.the (Fl4SpecA64.headRefillOverrunWith (Z := Unit) limit p usage s) = true)
                (B := fun usage => Fl4SpecA64.chargeEntireHeadRefill p usage) (hC.2 ⟨hA, hT⟩) hspc, updKSc_updKSc]
            have hcont : ∀ s1 : S, RingAtA st s0 s1 sc n →
                L.refills s1 sc = chargeLA x.scRefillMax period (L.refills x0 sc) →
                PosA (L.refills s1 sc) → lsumA (L.refills s1 sc) = lsumA (L.refills s0 sc) →
                RingAtA st s0 s1 sc n ∧ PosA (L.refills s1 sc) ∧ lsumA (L.refills s1 sc) = lsumA (L.refills s0 sc) ∧
                  (core.num.U64.wrapping_sub x1 hd.amount).val ≤ fuel1.val ∧
                  Fl4SpecA64.handleOverrunWith (Z := Unit) limit p usage.bv σ0 = Fl4SpecA64.handleOverrunWith (Z := Unit) limit p
                    (core.num.U64.wrapping_sub x1 hd.amount).bv (specAtA (st := st) σ0 p sc x n s1) ∧
                  fuel1.val < x2.val := by
              intro s1 h1 hl1 hp1 hs1
              refine ⟨h1, hp1, hs1, ?_, ?_, ?_⟩
              · rw [hu1, fuel1_post]; omega
              · rw [hsp, hstep, core.num.U64.wrapping_sub_bv_eq]
                show _ = Fl4SpecA64.handleOverrunWith (Z := Unit) limit p _
                  (updKSc σ0 p (.schedContext { x with scRefills := (L.refills s1 sc).map toRefillA } n))
                rw [hl1]; rfl
              · rw [fuel1_post]
                have : x2.val ≠ 0 := fun e => hf (UScalar.eq_of_val_eq (by simpa using e))
                omega
            split
            · -- a single refill: a period later
              rename_i hb
              have h1 : (L.refills x0 sc).length = 1 := (single_iffA hW).1 (by rw [b_post] at hb; simpa using hb)
              step as ⟨i1, i1_post⟩
              refine WP.spec_bind (set_head_ringA hR _) ?_
              rintro s1 ⟨hR1, hl1⟩
              obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil hne
              have hl : l = [] := by rw [e] at h1; simpa using h1
              subst hl
              have hl1' : L.refills s1 sc = chargeLA x.scRefillMax period (L.refills x0 sc) := by
                rw [hl1, e]; unfold chargeLA; simp only [List.length_cons, List.length_nil, ↓reduceIte,
                  List.headD_cons, List.tail_cons, i1_post]
                rw [e] at hhd; simp only [List.headD_cons] at hhd; rw [hhd]
              simp only [lift, bind_ok, WP.spec_ok]
              refine hcont s1 hR1 hl1' ?_ ?_
              · rw [hl1, e]; intro r hr
                simp only [List.tail_cons, List.mem_singleton] at hr; subst hr
                simpa using hpos0
              · have ha : hd = a := by rw [hhd, e]; rfl
                rw [hl1, ← hS, e]; simp [lsumA, ha]
            · -- pop the head and schedule it a period later
              rename_i hb
              have hneq : L.rhead x0 sc ≠ L.rtail x0 sc := by rw [b_post] at hb; simpa using hb
              have h2 : (L.refills x0 sc).length ≠ 1 := fun e => hneq ((single_iffA hW).2 e)
              obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil hne
              have hlne : l ≠ [] := by rintro rfl; exact h2 (by rw [e]; rfl)
              have ha : hd = a := by rw [hhd, e]; rfl
              have hno : (l.getLastD zRA).amount.val + a.amount.val < 2 ^ 64 := by
                have hS' := hS
                rw [e, lsumA_cons] at hS'
                have h3 := le_lsumA (rs := l) (r := l.getLastD zRA)
                  (by rw [getLastD_eqA hlne]; exact List.getLast_mem hlne)
                omega
              refine WP.spec_bind (Pₘ := fun s3 => RingAtA st s0 s3 sc n ∧
                L.refills s3 sc = chargeLA x.scRefillMax period (L.refills x0 sc) ∧ PosA (L.refills s3 sc) ∧
                lsumA (L.refills s3 sc) = lsumA (L.refills s0 sc)) ?_ ?_
              · refine WP.spec_bind (pop_head_ringA hR hneq) ?_
                rintro ⟨old, s2⟩ ⟨hold, hR2, hl2⟩
                rw [← hhd] at hold
                subst hold
                step as ⟨i1, i1_post⟩
                refine WP.spec_mono (schedule_used_ringA hR2 _) ?_
                rintro s3 ⟨hR3, hl3⟩
                have htl : L.refills s2 sc = l := by rw [hl2, e]; rfl
                refine ⟨hR3, ?_, ?_, ?_⟩
                · rw [hl3, htl, hR2.mx, hx.max, e]
                  unfold chargeLA
                  simp only [List.headD_cons, List.tail_cons, i1_post, ← ha]
                  rw [if_neg (by simpa using hlne)]
                · rw [hl3, htl]
                  exact pos_schedUsedLA (fun r hr => hP r (by rw [e]; exact List.mem_cons_of_mem _ hr)) hlne
                    (by rw [ha]; simpa using hno) (by simpa using hpos0)
                · rw [hl3, htl, lsum_schedUsedLA hlne (by rw [ha]; simpa using hno), ← hS, e, lsumA_cons, ← ha]
                  simp only; omega
              · rintro s3 ⟨hR3, hl3', hp3, hs3⟩
                simp only [lift, bind_ok, WP.spec_ok]
                exact hcont s3 hR3 hl3' hp3 hs3
      · rename_i hT
        simp only [WP.spec_ok]
        exact fin fun h => hT h.2
    · rename_i hA
      simp only [WP.spec_ok]
      exact fin fun h => hA h.1
  · exact ⟨RingAtA.refl hx.wf, hpos, rfl, hu, by rw [h00]⟩

/-! ## The insufficient-head loop -/

theorem refillHeadInsufficientWith_eqA (minimum : Fl4SpecA64.Ticks) {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef}
    {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext x n)) (hne : x.scRefills ≠ []) :
    Fl4SpecA64.refillHeadInsufficientWith (Z := Unit) minimum p σ =
      some (decide ((Fl4SpecA64.refillHd x).rAmount < minimum)) := by
  show Option.bind (Fl4SpecA64.readRefillHead p σ) (fun h => Fl4Spec.Lookup.oreturn _ σ) = _
  rw [readRefillHead_eqA hk hne]; rfl

/-- `merge_nonoverlapping_head_refill` on the list (x86 `mergeL`). -/
def mergeLA (rs : List sporadic.Refill) : List sporadic.Refill :=
  ⟨core.num.U64.wrapping_sub (rs.tail.headD zRA).time (rs.headD zRA).amount,
    core.num.U64.wrapping_add (rs.tail.headD zRA).amount (rs.headD zRA).amount⟩ :: rs.tail.tail

/-- `merge_nonoverlapping_head_refill` on a related SC (x86 `mergeNH_eq`). -/
theorem mergeNH_eqA {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) {rs : List sporadic.Refill} (hx : x.scRefills = rs.map toRefillA)
    (h2 : 2 ≤ rs.length) :
    Fl4SpecA64.mergeNonoverlappingHeadRefill (Z := Unit) p σ =
      ({((), updKSc σ p (.schedContext { x with scRefills := (mergeLA rs).map toRefillA } n))}, False) := by
  obtain ⟨a, b, l, rfl⟩ : ∃ a b l, rs = a :: b :: l := by
    match rs, h2 with
    | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
  have hne' : x.scRefills ≠ [] := by rw [hx]; simp
  unfold Fl4SpecA64.mergeNonoverlappingHeadRefill
  rw [nd_bind_oneSc (refillPopHead_eqA hk hne'), nd_bind_oneSc (updateRefillHd_eqA (updKSc_same _ _ _) _),
    updateRefillHd_eqA (updKSc_same _ _ _), updKSc_updKSc, updKSc_updKSc]
  congr 4
  simp [hx, mergeLA, Fl4SpecA64.refillHd, Fl4SpecA64.the, toRefillA, core.num.U64.wrapping_add_bv_eq,
    core.num.U64.wrapping_sub_bv_eq]

/-- **The insufficient-head loop refines `head_insufficient_loop`** (x86 `loop1_refines`), for positive amounts
whose sum is at least the minimum budget. -/
theorem loop1_refinesWithA {s0 s1 : S} {σ0 : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {sc : U64}
    {x : Fl4SpecA64.SchedContext} {n : Nat}
    (h1 : RingAtA st s0 s1 sc n) (hpos : PosA (L.refills s1 sc)) (hsum : lsumA (L.refills s1 sc) < 2 ^ 64)
    (minimum : Fl4SpecA64.Ticks) (mb : U64) (hmb : mb.bv = minimum) (hmin : mb.val ≤ lsumA (L.refills s1 sc))
    (fuel2 : U64) (hf : (L.refills s1 sc).length ≤ fuel2.val) :
    sporadic.budget_check_loop1 st s1 sc mb fuel2 ⦃ s2 => RingAtA st s0 s2 sc n ∧
      PosA (LawfulStore.refills (st := st) s2 sc) ∧
      lsumA (LawfulStore.refills (st := st) s2 sc) = lsumA (L.refills s1 sc) ∧
      ¬ ((LawfulStore.refills (st := st) s2 sc).headD zRA).amount < mb ∧
      Fl4SpecA64.headInsufficientLoopWith (Z := Unit) minimum p (specAtA (st := st) σ0 p sc x n s1) =
        ({((), specAtA (st := st) σ0 p sc x n s2)}, False) ⦄ := by
  have hkk : ∀ s : S, (specAtA (st := st) σ0 p sc x n s).kheap p =
      some (.schedContext { x with scRefills := (L.refills s sc).map toRefillA } n) := fun s => updKSc_same _ _ _
  unfold sporadic.budget_check_loop1
  apply loop.spec_decr_nat (measure := fun y => y.2.val)
    (inv := fun y => RingAtA st s0 y.1 sc n ∧ PosA (L.refills y.1 sc) ∧
      lsumA (L.refills y.1 sc) = lsumA (L.refills s1 sc) ∧ (L.refills y.1 sc).length ≤ y.2.val ∧
      Fl4SpecA64.headInsufficientLoopWith (Z := Unit) minimum p (specAtA (st := st) σ0 p sc x n s1) =
        Fl4SpecA64.headInsufficientLoopWith (Z := Unit) minimum p (specAtA (st := st) σ0 p sc x n y.1))
  · rintro ⟨x0, x1⟩ ⟨hR, hP, hS, hle, hsp⟩
    dsimp only at hR hP hS hle hsp
    have hW := hR.wf
    have hne := refills_neL hW
    have hne' : ((L.refills x0 sc).map toRefillA) ≠ [] := by simpa using hne
    set hd := (L.refills x0 sc).headD zRA with hhd
    have hC : Fl4SpecA64.the (Fl4SpecA64.refillHeadInsufficientWith (Z := Unit) minimum p
        (specAtA (st := st) σ0 p sc x n x0)) = true ↔ hd.amount < mb := by
      rw [refillHeadInsufficientWith_eqA minimum (hkk x0) hne', refillHd_mapA rfl hne, the_someA, decide_eq_true_iff, ← hhd]
      simp only [toRefillA, ← hmb, ← u64_lt_bvA]
    have fin : ¬ hd.amount < mb → RingAtA st s0 x0 sc n ∧ PosA (L.refills x0 sc) ∧
        lsumA (L.refills x0 sc) = lsumA (L.refills s1 sc) ∧ ¬ ((L.refills x0 sc).headD zRA).amount < mb ∧
        Fl4SpecA64.headInsufficientLoopWith (Z := Unit) minimum p (specAtA (st := st) σ0 p sc x n s1) =
          ({((), specAtA (st := st) σ0 p sc x n x0)}, False) := fun hnc => ⟨hR, hP, hS, by rw [← hhd]; exact hnc, by
      rw [hsp]; unfold Fl4SpecA64.headInsufficientLoopWith
      exact wl_doneSc (C := fun _ s => Fl4SpecA64.the (Fl4SpecA64.refillHeadInsufficientWith (Z := Unit) minimum p s) = true)
        (B := fun _ => Fl4SpecA64.mergeNonoverlappingHeadRefill p) (fun h => hnc (hC.1 h))⟩
    unfold sporadic.budget_check_loop1.body
    refine WP.spec_bind (sporadic.head.spec _ _) ?_
    rintro r r_post
    rw [head_eqA hW, ← hhd] at r_post
    subst r_post
    split
    · rename_i hlt
      refine WP.spec_bind (sporadic.single.spec _ _) ?_
      rintro b b_post
      split
      · rename_i hb
        exfalso
        have h1' : (L.refills x0 sc).length = 1 := (single_iffA hW).1 (by rw [b_post] at hb; simpa using hb)
        obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil hne
        have hl : l = [] := by rw [e] at h1'; simpa using h1'
        subst hl
        have ha : hd = a := by rw [hhd, e]; rfl
        have : lsumA (L.refills x0 sc) = a.amount.val := by rw [e]; simp [lsumA]
        rw [UScalar.lt_equiv] at hlt
        rw [ha] at hlt; omega
      · rename_i hb
        have hneq : L.rhead x0 sc ≠ L.rtail x0 sc := by rw [b_post] at hb; simpa using hb
        have h2 : (L.refills x0 sc).length ≠ 1 := fun e => hneq ((single_iffA hW).2 e)
        split
        · rename_i hfp
          step as ⟨fuel21, fuel21_post⟩
          have hx1 : 0 < x1.val := by have := hfp; rw [GT.gt, UScalar.lt_equiv] at this; simpa using this
          obtain ⟨a, c, l, e⟩ : ∃ a c l, L.refills x0 sc = a :: c :: l := by
            match h : L.refills x0 sc with
            | [] => exact absurd h hne
            | [a] => exact absurd (by rw [h]; rfl) h2
            | a :: c :: l => exact ⟨a, c, l, rfl⟩
          have ha : hd = a := by rw [hhd, e]; rfl
          have hno : c.amount.val + a.amount.val < 2 ^ 64 := by
            have := hS; rw [e, lsumA_cons, lsumA_cons] at this; omega
          refine WP.spec_bind (pop_head_ringA hR hneq) ?_
          rintro ⟨old, s2⟩ ⟨hold, hR2, hl2⟩
          rw [← hhd] at hold
          subst hold
          have htl : L.refills s2 sc = c :: l := by rw [hl2, e]; rfl
          refine WP.spec_bind (sporadic.head.spec _ _) ?_
          rintro h h_post
          rw [head_eqA hR2.wf, htl] at h_post
          simp only [List.headD_cons] at h_post
          subst h
          step as ⟨i1, i1_post⟩
          step as ⟨i2, i2_post⟩
          refine WP.spec_bind (set_head_ringA hR2 _) ?_
          rintro s3 ⟨hR3, hl3⟩
          have hl3' : L.refills s3 sc = mergeLA (L.refills x0 sc) := by
            rw [hl3, htl, e]; simp only [mergeLA, List.tail_cons, List.headD_cons, i1_post, i2_post, ← ha]
          simp only [WP.spec_ok]
          refine ⟨hR3, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hl3']; intro q hq
            rw [e] at hq; simp only [mergeLA, List.tail_cons, List.headD_cons, List.mem_cons] at hq
            rcases hq with rfl | hq
            · simp only; rw [wadd_val hno]; have := hP c (by rw [e]; simp); omega
            · exact hP q (by rw [e]; simp [hq])
          · rw [hl3', ← hS, e]; simp only [mergeLA, List.tail_cons, List.headD_cons, lsumA_cons]
            rw [wadd_val hno]; omega
          · rw [hl3', e, fuel21_post]; rw [e] at hle
            simp only [mergeLA, List.tail_cons, List.length_cons] at hle ⊢
            omega
          · rw [hsp]; unfold Fl4SpecA64.headInsufficientLoopWith
            rw [wl_stepSc (C := fun _ s => Fl4SpecA64.the (Fl4SpecA64.refillHeadInsufficientWith (Z := Unit) minimum p s) = true)
              (B := fun _ => Fl4SpecA64.mergeNonoverlappingHeadRefill p) (hC.2 hlt)
              (mergeNH_eqA (hkk x0) rfl (by rw [e]; simp)), updKSc_updKSc]
            show _ = Fl4Spec.NonDet.whileLoop _ _ ()
              (updKSc σ0 p (.schedContext { x with scRefills := (L.refills s3 sc).map toRefillA } n))
            rw [hl3']
          · rw [fuel21_post]; omega
        · rename_i hfp
          exfalso
          have : x1.val = 0 := by
            rw [GT.gt, UScalar.lt_equiv] at hfp; simp at hfp; omega
          have := hW.size_pos; rw [← refills_lengthA] at this; omega
    · rename_i hlt
      simp only [WP.spec_ok]
      exact fin hlt
  · exact ⟨h1, hpos, rfl, hf, rfl⟩

end

/-! ## `refill_budget_check` (x86 `ScBudgetTop`) -/

/-- The spec's `refill_budget_check` after `handle_overrun` (x86 `specTail`). -/
def specTailWithA (limit minimum : Fl4SpecA64.Ticks) (scPtr : Fl4SpecA64.ObjRef) (usage' : Fl4SpecA64.Ticks) : Fl4SpecA64.SMonad Unit Unit := do
  let head ← Fl4SpecA64.getRefillHead scPtr
  Fl4Spec.NonDet.when (usage' > 0 ∧ head.rTime < limit) <| do
    let sc ← Fl4SpecA64.getSchedContext scPtr
    let used ← pure { rTime := head.rTime + sc.scPeriod, rAmount := usage' : Fl4SpecA64.Refill }
    Fl4SpecA64.updateRefillHd scPtr fun r => { r with rAmount := head.rAmount - usage' }
    Fl4SpecA64.updateRefillHd scPtr fun r => { r with rTime := head.rTime + usage' }
    Fl4SpecA64.scheduleUsed scPtr used
  Fl4SpecA64.headInsufficientLoopWith minimum scPtr

theorem refillBudgetCheckWith_eqA (limit minimum : Fl4SpecA64.Ticks) {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.SchedContext}
    {n : Nat} (hcur : σ.curSc = p) (hk : σ.kheap p = some (.schedContext x n)) (hrr : x.scPeriod ≠ 0)
    (u : Fl4SpecA64.Ticks) :
    Fl4SpecA64.refillBudgetCheckWith (Z := Unit) limit minimum u σ = (Fl4SpecA64.handleOverrunWith limit p u >>= fun u' => specTailWithA limit minimum p u') σ := by
  unfold Fl4SpecA64.refillBudgetCheckWith
  rw [nd_gets_bindSc, hcur, nd_bind_oneSc (isRoundRobin_eqA hk),
    nd_bind_oneSc (assert_trueSc (by simpa using hrr) σ)]
  rfl

/-- The charge after the overrun loop, on the lists (x86 `postBody_eq`). -/
theorem postBody_eqA {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {y : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) {hd : sporadic.Refill} {tl : List sporadic.Refill}
    (hx : y.scRefills = (hd :: tl).map toRefillA) {per : U64} (hper : y.scPeriod = per.bv)
    (head : Fl4SpecA64.Refill) (hh : head = toRefillA hd) (u : U64) :
    (do
      let sc ← Fl4SpecA64.getSchedContext p
      let used ← pure { rTime := head.rTime + sc.scPeriod, rAmount := u.bv : Fl4SpecA64.Refill }
      Fl4SpecA64.updateRefillHd p fun r => { r with rAmount := head.rAmount - u.bv }
      Fl4SpecA64.updateRefillHd p fun r => { r with rTime := head.rTime + u.bv }
      Fl4SpecA64.scheduleUsed (Z := Unit) p used) σ =
      ({((), updKSc σ p (.schedContext { y with scRefills := (schedUsedLA y.scRefillMax
        (⟨core.num.U64.wrapping_add hd.time u, core.num.U64.wrapping_sub hd.amount u⟩ :: tl)
        ⟨core.num.U64.wrapping_add hd.time per, u⟩).map toRefillA } n))}, False) := by
  rw [nd_bind_oneSc (getSchedContext_eqA hk), nd_pure_bindSc, nd_bind_oneSc (updateRefillHd_eqA hk _)]
  rw [nd_bind_oneSc (updateRefillHd_eqA (updKSc_same _ _ _) _), updKSc_updKSc]
  have hused : ({ rTime := head.rTime + y.scPeriod, rAmount := u.bv } : Fl4SpecA64.Refill) =
      toRefillA ⟨core.num.U64.wrapping_add hd.time per, u⟩ := by
    rw [hh, hper]; simp [toRefillA, core.num.U64.wrapping_add_bv_eq]
  rw [hused, scheduleUsed_eqA (updKSc_same _ _ _)
    (rs := ⟨core.num.U64.wrapping_add hd.time u, core.num.U64.wrapping_sub hd.amount u⟩ :: tl)
    (by simp [hx, hh, toRefillA, Fl4SpecA64.the, core.num.U64.wrapping_add_bv_eq, core.num.U64.wrapping_sub_bv_eq])
    (by simp), updKSc_updKSc]

/-- What `refill_budget_check` leaves (x86 `BudgetPost`): the SC at `p` with new refills, non-empty, positive,
summing below `2 ^ 64`, the head holding at least `MIN_BUDGET`. -/
def BudgetPostWithA (minimum : Fl4SpecA64.Ticks) (σ σ' : Fl4SpecA64.State Unit) (p : Fl4SpecA64.ObjRef) : Prop :=
  ∀ y m, σ.kheap p = some (.schedContext y m) → ∃ y', σ' = updKSc σ p (.schedContext y' m) ∧
    y' = { y with scRefills := y'.scRefills } ∧ y'.scRefills ≠ [] ∧
    (∀ r ∈ y'.scRefills, 0 < r.rAmount.toNat) ∧ (y'.scRefills.map fun r => r.rAmount.toNat).sum < 2 ^ 64 ∧
    minimum ≤ (Fl4SpecA64.refillHd y').rAmount

abbrev BudgetPostA := BudgetPostWithA Fl4SpecA64.MIN_BUDGET

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **`budget_check` refines `refill_budget_check`** (x86 `budget_check_refines`, on `ScStateRelA`). -/
theorem budget_check_refinesWithA (limit minimum : Fl4SpecA64.Ticks) {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState} {s : S} (a : A)
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s σ) (P : ScPlacedA th ksb C m σ) {sc : U64}
    (hcs : L.cscW s = sc) (hcur : σ.curSc = scNameA m sc) (hc : sc ∈ C) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (ha : Fl4SpecA64.scActive x = true)
    (hmrt : sporadic.max_release_time ar a ⦃ mrt => mrt.bv = limit ⦄)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = minimum ⦄)
    (hrr : L.rperiod s sc ≠ 0#u64) (hpos : PosA (L.refills s sc)) (hsum : lsumA (L.refills s sc) < 2 ^ 64)
    (hmin : minimum.toNat ≤ lsumA (L.refills s sc)) (usage : U64) :
    sporadic.budget_check st ar s a usage ⦃ s' => ∃ σ', Fl4SpecA64.refillBudgetCheckWith (Z := Unit) limit minimum usage.bv σ =
      ({((), σ')}, False) ∧ ScStateRelA st C m s' σ' ∧ ScPlacedA th ksb C m σ' ∧ WritesIn st s s' (ScObjA sc n) ∧
      BudgetPostWithA minimum σ σ' (scNameA m sc) ∧ RingAtA st s s' sc n ⦄ := by
  obtain ⟨x', n', hk', hxw⟩ := h.sc sc hc
  rw [hk] at hk'; cases hk'
  have hx := hxw.strong ha
  have hrr' : x.scPeriod ≠ 0 := by
    rw [hx.period]; intro e; exact hrr (eq_of_bv (by rw [e]; rfl))
  have hkk : ∀ s' : S, (specAtA (st := st) σ (scNameA m sc) sc x n s').kheap (scNameA m sc) =
      some (.schedContext { x with scRefills := (L.refills s' sc).map toRefillA } n) := fun s' => updKSc_same _ _ _
  have hspec := refillBudgetCheckWith_eqA limit minimum (σ := σ) hcur hk hrr' usage.bv
  unfold sporadic.budget_check
  refine WP.spec_bind (LawfulStore.cur_cpu_spec s) ?_
  rintro i rfl
  refine WP.spec_bind (obj.node_get.spec s _ _) ?_
  rintro i1 hi1
  obtain rfl : sc = i1 := (hi1.trans hcs).symm
  refine WP.spec_bind hmrt ?_
  intro mrt hmrt'
  refine WP.spec_bind (obj.Sc.period.spec s sc) ?_
  rintro period period_post
  have hu : usage.val ≤ layout.WALK_FUEL.val := by
    have := usage.hBounds; rw [walk_fuel_val]; simp [U64.size] at this ⊢; omega
  refine WP.spec_bind (loop0_refinesWithA hk hx limit mrt period hmrt' period_post.symm hpos hsum usage _ hu) ?_
  rintro ⟨s1, u1⟩ ⟨hR1, hP1, hS1, hex, hov⟩
  have hW1 := hR1.wf
  have hne1 := refills_neL hW1
  refine WP.spec_bind (sporadic.head.spec _ _) ?_
  rintro hh0 h_post
  rw [head_eqA hW1] at h_post
  subst h_post
  have hne1' : ((L.refills s1 sc).map toRefillA) ≠ [] := by simpa using hne1
  obtain ⟨q, l, e⟩ := List.exists_cons_of_ne_nil hne1
  generalize hhd : (L.refills s1 sc).headD zRA = hd at *
  have hq : hd = q := by rw [← hhd, e]; rfl
  have hdm : hd ∈ L.refills s1 sc := by rw [hq, e]; exact List.mem_cons_self
  have hcond : (u1.bv > 0 ∧ (toRefillA hd).rTime < limit) ↔ (u1 > 0#u64 ∧ hd.time < mrt) := by
    simp only [toRefillA, ← hmrt', ← u64_lt_bvA, GT.gt]
    rw [u64_lt_bvA]; rfl
  -- the charge after the overrun loop
  refine WP.spec_bind (Pₘ := fun s2 => RingAtA st s s2 sc n ∧ PosA (L.refills s2 sc) ∧
      lsumA (L.refills s2 sc) = lsumA (L.refills s sc) ∧
      specTailWithA limit minimum (scNameA m sc) u1.bv (specAtA (st := st) σ (scNameA m sc) sc x n s1) =
        Fl4SpecA64.headInsufficientLoopWith (Z := Unit) minimum (scNameA m sc)
          (specAtA (st := st) σ (scNameA m sc) sc x n s2)) ?_ ?_
  · by_cases hc1 : u1 > 0#u64 ∧ hd.time < mrt
    · have hgt : hd.amount > u1 := by
        by_contra hle
        refine hex ⟨?_, hc1.2⟩
        rw [GT.gt, UScalar.lt_equiv] at hle; rw [UScalar.le_equiv]; omega
      simp only [hc1.1, hc1.2, hgt, ↓reduceIte]
      step as ⟨i2, i2_post⟩
      step as ⟨i3, i3_post⟩
      step as ⟨i4, i4_post⟩
      refine WP.spec_bind (set_head_ringA hR1 _) ?_
      rintro s3 ⟨hR3, hl3⟩
      refine WP.spec_mono (schedule_used_ringA hR3 _) ?_
      rintro s4 ⟨hR4, hl4⟩
      have hgt' : u1.val < hd.amount.val := by rw [GT.gt, UScalar.lt_equiv] at hgt; exact hgt
      have hu0 : 0 < u1.val := by have := hc1.1; rw [GT.gt, UScalar.lt_equiv] at this; simpa using this
      have hi4 : i4.val = hd.amount.val - u1.val := by rw [i4_post]; exact wsub_val (by omega)
      have hl3' : L.refills s3 sc = ⟨i3, i4⟩ :: l := by rw [hl3, e]; rfl
      have hS1' : lsumA (L.refills s1 sc) = hd.amount.val + lsumA l := by rw [e, lsumA_cons, hq]
      have hno : ((⟨i3, i4⟩ :: l : List sporadic.Refill).getLastD zRA).amount.val + u1.val < 2 ^ 64 := by
        by_cases hl : l = []
        · subst hl; simp only [List.getLastD_cons, List.getLastD_nil]
          rw [hi4]; have := le_lsumA hdm; rw [hS1] at this; omega
        · rw [getLastD_eqA (by simp), List.getLast_cons hl]
          have := le_lsumA (rs := l) (List.getLast_mem hl)
          rw [hS1] at hS1'; omega
      refine ⟨hR4, ?_, ?_, ?_⟩
      · rw [hl4, hl3']
        refine pos_schedUsedLA (fun r hr => ?_) (by simp) hno hu0
        rcases List.mem_cons.1 hr with rfl | hr
        · show 0 < i4.val; omega
        · exact hP1 r (by rw [e]; exact List.mem_cons_of_mem _ hr)
      · rw [hl4, hl3', lsum_schedUsedLA (by simp) hno, lsumA_cons, ← hS1, hS1']
        simp only; omega
      · unfold specTailWithA
        rw [nd_bind_oneSc (getRefillHead_eqA (hkk s1) hne1'), refillHd_mapA rfl hne1, hhd, Fl4Spec.NonDet.when,
          if_pos (hcond.2 hc1), nd_bind_oneSc (postBody_eqA (hkk s1) (hd := q) (tl := l) (by rw [e])
            (per := period) (by rw [hx.period, period_post]) (toRefillA hd) (by rw [hq]) u1), updKSc_updKSc]
        show Fl4SpecA64.headInsufficientLoopWith minimum (scNameA m sc)
            (updKSc σ (scNameA m sc) (.schedContext { x with scRefills := _ } n)) =
          Fl4SpecA64.headInsufficientLoopWith minimum (scNameA m sc)
            (updKSc σ (scNameA m sc) (.schedContext { x with scRefills := (L.refills s4 sc).map toRefillA } n))
        rw [hl4, hl3', hR3.mx, hx.max, i2_post, i3_post, i4_post, hq]
    · have hfin : specTailWithA limit minimum (scNameA m sc) u1.bv (specAtA (st := st) σ (scNameA m sc) sc x n s1) =
          Fl4SpecA64.headInsufficientLoopWith (Z := Unit) minimum (scNameA m sc)
            (specAtA (st := st) σ (scNameA m sc) sc x n s1) := by
        unfold specTailWithA
        rw [nd_bind_oneSc (getRefillHead_eqA (hkk s1) hne1'), refillHd_mapA rfl hne1, hhd, Fl4Spec.NonDet.when,
          if_neg (fun h => hc1 (hcond.1 h))]
        exact nd_pure_bindSc _ _ _
      by_cases hu0 : u1 > 0#u64
      · have ht' : ¬ hd.time < mrt := fun h => hc1 ⟨hu0, h⟩
        rw [if_pos hu0, if_neg ht']
        exact (WP.spec_ok _).2 ⟨hR1, hP1, hS1, hfin⟩
      · rw [if_neg hu0]
        exact (WP.spec_ok _).2 ⟨hR1, hP1, hS1, hfin⟩
  · rintro s2 ⟨hR2, hP2, hS2, ht2⟩
    refine WP.spec_bind hmb ?_
    intro mb hmb'
    refine WP.spec_bind (obj.Sc.refill_max.spec s2 sc) ?_
    rintro i2 i2_post
    step as ⟨fuel2, fuel2_post⟩
    have hf2 : (L.refills s2 sc).length ≤ fuel2.val := by
      have h1 := hR2.wf.size_le; have h2 := hR2.wf.le_abs
      have h3 := absMax_lt (n + Fl4SpecA64.minSchedContextBits)
      rw [fuel2_post, refills_lengthA, wadd_val (by rw [i2_post]; simp; omega), i2_post]; simp; omega
    have hmbv : mb.val = minimum.toNat := by rw [← hmb']; rfl
    refine WP.spec_mono (loop1_refinesWithA (σ0 := σ) (p := scNameA m sc) (x := x) hR2 hP2 (by rw [hS2]; exact hsum) minimum mb
      hmb' (by rw [hS2, hmbv]; exact hmin) fuel2 hf2) ?_
    rintro s3 ⟨hR3, hp3, hs3, hm3, hl⟩
    obtain ⟨hS3, hP3, hw3⟩ := h.ringAtA P hc hk hx hR3
    refine ⟨_, by rw [hspec, nd_bind_oneSc hov, ht2, hl], hS3, hP3, hw3, (fun y m' hy => ?_), hR3⟩
    rw [hk] at hy; cases hy
    have hne3 := refills_neL hR3.wf
    refine ⟨_, rfl, rfl, by simpa using hne3, fun r hr => ?_, ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      simpa [toRefillA] using hp3 q hq
    · rw [← lsumA_eq_map, hs3, hS2]; exact hsum
    · obtain ⟨q, l, e⟩ := List.exists_cons_of_ne_nil hne3
      have hh : Fl4SpecA64.refillHd { x with scRefills := (L.refills s3 sc).map toRefillA } = toRefillA q := by
        unfold Fl4SpecA64.refillHd; simp [e]; rfl
      rw [hh, ← hmb']
      rw [e] at hm3; simp only [List.headD_cons] at hm3
      rw [u64_lt_bvA] at hm3
      show mb.bv ≤ q.amount.bv
      rw [BitVec.le_def]; rw [BitVec.lt_def] at hm3; omega


/-- The fixed-constant variant used by the existing l4v refinement. -/
theorem budget_check_refinesA {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState} {s : S} (a : A)
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s σ) (P : ScPlacedA th ksb C m σ) {sc : U64}
    (hcs : L.cscW s = sc) (hcur : σ.curSc = scNameA m sc) (hc : sc ∈ C) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (ha : Fl4SpecA64.scActive x = true)
    (hmrt : sporadic.max_release_time ar a ⦃ mrt => mrt.bv = Fl4SpecA64.MAX_RELEASE_TIME ⦄)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hrr : L.rperiod s sc ≠ 0#u64) (hpos : PosA (L.refills s sc)) (hsum : lsumA (L.refills s sc) < 2 ^ 64)
    (hmin : Fl4SpecA64.MIN_BUDGET.toNat ≤ lsumA (L.refills s sc)) (usage : U64) :
    sporadic.budget_check st ar s a usage ⦃ s' => ∃ σ', Fl4SpecA64.refillBudgetCheck (Z := Unit) usage.bv σ =
      ({((), σ')}, False) ∧ ScStateRelA st C m s' σ' ∧ ScPlacedA th ksb C m σ' ∧ WritesIn st s s' (ScObjA sc n) ∧
      BudgetPostA σ σ' (scNameA m sc) ⦄ := by
  refine WP.spec_mono
    (budget_check_refinesWithA Fl4SpecA64.MAX_RELEASE_TIME Fl4SpecA64.MIN_BUDGET
      a h P hcs hcur hc hk ha hmrt hmb hrr hpos hsum hmin usage) ?_
  rintro s' ⟨σ', he, hrel, hplaced, hw, hp, _⟩
  exact ⟨σ', he, hrel, hplaced, hw, hp⟩

end

end

end Fl4ProofsA64.P3.Sched
