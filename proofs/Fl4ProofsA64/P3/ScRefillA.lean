/-
P3 (aarch64, A64-P3-MCS gen 1): **the refill-ring operations and the `charge_budget` leaves against
`Fl4SpecA64`**, at `ScStateRelA` / `ScPlacedA` (`P3/ScRelA`).

FL4's AArch64 `sporadic::{sc_active, is_round_robin, ready, capacity, sufficient, pop_head, get, put}` and
`sched::charge_budget`'s SC part are the x86 text (A64 P1's `Refill` re-checks them), so the x86 leaves port with
the objects named `scNameA m sc` and the relation `ScStateRelA` in place of x86's `SchedRel`:
* **`sc_active_refinesA`** (new; x86 reads `sc_active` through `ScRelW.active_of_rmax`): `sporadic::sc_active` is
  l4v's `get_sc_active`.
* **`is_round_robin_refinesA`** (x86 `ScChargeG`'s `hrr`): `sporadic::is_round_robin` is l4v's `is_round_robin`.
* **`ready_refinesA`** (x86 `ScDonate.ready_refines`): `sporadic::ready` is l4v's `get_sc_refill_ready` of an active
  SC, given the view's clock is FL4's current core's (`htime`, = `SchedRelA.time` at `JAtZA`).
* **`sufficient_refinesA`** (x86 `ScDonate.sufficient_refines`): `sporadic::sufficient` is
  `get_sc_refill_sufficient`, given the platform's `MIN_BUDGET` is the spec's (`hmb`, x86's hypothesis of the same
  shape, the platform fact x86 carries as `minBudget`; A64 P2's `WcetConst` makes the word constant).
* **`pop_head_refinesA`** (x86 `ScRing.pop_head_ring` + `SchedRel.ringAt` + `ScSpec.refillPopHead_eq`): on a ring of
  at least two refills (`hne`, l4v's callers pop only then), `sporadic::pop_head` is `refill_pop_head`; the relation
  and the placement hold after, FL4 writes only the SC's head index.
* **`rr_reset_refinesA`** (x86 `ScCharge6.rr_reset_refines` + `ScCharge2.refillResetRr_eq`): `charge_budget`'s
  round-robin branch (the tail's amount moves to the head) is `refill_reset_rr`.
* **`consumed_refinesA`** (x86 `ScCharge1.SchedRel.set_sc_consumed`, `consumed_refines`): `charge_budget`'s
  `sc.consumed += used` is `update_sched_context … sc_consumed_update (+ used)`.
Each leaf on a writing operation returns the spec's single outcome, `ScStateRelA` and `ScPlacedA` at it, and FL4's
writes inside the SC's object (`WritesIn … (ScObjA sc n)`, so `ScPlacedA.th_out` / `.ks_out` frame every other
relation).

No named premise. Case hypotheses only: `hc` (`sc ∈ C`), `hk` (the spec object), `ha` (active), `hne` (two refills);
`htime` / `hmb` as above.
-/
import Fl4ProofsA64.P3.ScSpecA
import Fl4SpecA64.Ext.SchedControl
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-! ## Words -/

theorem gt_iff_valSc {a b : U64} : a > b ↔ b.val < a.val := by
  simp [GT.gt, UScalar.lt_equiv]

theorem u64_le_bvSc (a b : U64) : a ≤ b ↔ a.bv ≤ b.bv := by
  rw [UScalar.le_equiv, BitVec.le_def]; rfl

theorem u64_eq_of_bvSc {a b : U64} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; cases h; rfl

theorem obj.Sc.consumed.specSc (s : S) (sc : obj.Sc) :
    obj.Sc.consumed st sc s ⦃ v => v = L.mem s (scWA sc 8#u64) ⦄ := by
  unfold obj.Sc.consumed; step*; simp_all [scWA, layout.sc.CONSUMED]

theorem obj.Sc.set_consumed.specSc (s : S) (sc : obj.Sc) (v : U64) :
    obj.Sc.set_consumed st sc s v ⦃ s' => s' = L.wr s (scWA sc 8#u64) v ⦄ := by
  unfold obj.Sc.set_consumed; step*; simp_all [scWA, layout.sc.CONSUMED]

/-- Writing a ring slot leaves the header words (x86 `hdr_putS_head'`). -/
theorem mem_putS_hdrSc {s : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) {i : U64}
    (hi : i.val < (L.rmax s sc).val) (r : sporadic.Refill) {K : U64} (hK : K.val < 96) (hK8 : K.val % 8 = 0) :
    L.mem (L.putS s sc i r) (scWA sc K) = L.mem s (scWA sc K) := by
  obtain ⟨h8, hb, hfit⟩ := hW.bounds
  obtain ⟨-, -, -, -, -, hin⟩ := hW.inside
  obtain ⟨g1, g2, -⟩ := hin i hi
  have hv := scWA_val (sc := sc) (K := K) (by omega)
  unfold LawfulStore.putS
  rw [L.mem_wr_ne (by unfold Aligned; rw [g2]; omega) (by unfold Aligned; rw [hv]; omega) (by rw [g2, hv]; omega),
    L.mem_wr_ne (by unfold Aligned; rw [g1]; omega) (by unfold Aligned; rw [hv]; omega) (by rw [g1, hv]; omega)]

/-- Writing a ring slot writes inside the object. -/
theorem writesIn_putSSc {s : S} {sc : obj.Sc} {n : Nat} (hW : RefillsWF st s sc (n + Fl4SpecA64.minSchedContextBits))
    {i : U64} (hi : i.val < (L.rmax s sc).val) (r : sporadic.Refill) :
    WritesIn st s (L.putS s sc i r) (ScObjA sc n) := by
  obtain ⟨h8, hb, hfit⟩ := hW.bounds
  obtain ⟨-, -, -, -, -, hin⟩ := hW.inside
  obtain ⟨g1, g2, -⟩ := hin i hi
  have a1 : Aligned (rtA sc i) := by unfold Aligned; rw [g1]; omega
  have a2 : Aligned (raA sc i) := by unfold Aligned; rw [g2]; omega
  refine ((writesIn_wr (st := st) (s := s) (v := r.time) a1).trans
    (writesIn_wr (st := st) (s := L.wr s (rtA sc i) r.time) (v := r.amount) a2)).mono fun b hb' => ?_
  rcases hb' with rfl | rfl
  · exact ⟨by rw [g1]; omega, by rw [g1]; omega⟩
  · exact ⟨by rw [g2]; omega, by rw [g2]; omega⟩

/-! ## Reads -/

/-- **`sc_active` is `get_sc_active`.** -/
theorem sc_active_refinesA {C : Set U64} {m : Fl4SpecA64.McState} {s : S} {σ : Fl4SpecA64.State Unit}
    (h : ScStateRelA st C m s σ) {sc : obj.Sc} (hc : sc ∈ C) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) :
    sporadic.sc_active st s sc ⦃ b => Fl4SpecA64.getScActive (Z := Unit) (scNameA m sc) σ = ({(b, σ)}, False) ⦄ := by
  obtain ⟨x', n', hk', hx⟩ := h.sc sc hc
  rw [hk] at hk'; cases hk'
  unfold sporadic.sc_active
  step with obj.Sc.refill_max.spec as ⟨i, hi⟩
  rw [getScActive_eqA hk]
  simp only [Fl4SpecA64.scActive, Fl4SpecA64.activeSc, ← hx.max, hi]
  congr 3

/-- **`is_round_robin` is `is_round_robin`.** -/
theorem is_round_robin_refinesA {C : Set U64} {m : Fl4SpecA64.McState} {s : S} {σ : Fl4SpecA64.State Unit}
    (h : ScStateRelA st C m s σ) {sc : obj.Sc} (hc : sc ∈ C) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) :
    sporadic.is_round_robin st s sc ⦃ b =>
      Fl4SpecA64.isRoundRobin (Z := Unit) (scNameA m sc) σ = ({(b, σ)}, False) ⦄ := by
  obtain ⟨x', n', hk', hx⟩ := h.sc sc hc
  rw [hk] at hk'; cases hk'
  refine WP.spec_mono (sporadic.is_round_robin.spec s sc) ?_
  rintro b rfl
  rw [isRoundRobin_eqA hk]
  congr 3
  refine decide_eq_decide.2 ?_
  rw [hx.period]
  exact ⟨fun e => u64_eq_of_bvSc (by rw [e]; rfl), fun e => by rw [e]; rfl⟩

/-- **`ready` is `get_sc_refill_ready`** (x86 `ready_refines`). -/
theorem ready_refinesA {C : Set U64} {m : Fl4SpecA64.McState} {s : S} {σ : Fl4SpecA64.State Unit}
    (h : ScStateRelA st C m s σ) (htime : σ.curTime = (L.curTime s).bv) {sc : obj.Sc} (hc : sc ∈ C)
    {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : Fl4SpecA64.scActive x = true) :
    sporadic.ready st s sc ⦃ b =>
      Fl4SpecA64.getScRefillReady (Z := Unit) (scNameA m sc) σ = ({(b, σ)}, False) ⦄ := by
  obtain ⟨x', n', hk', hx⟩ := h.sc sc hc
  rw [hk] at hk'; cases hk'
  replace hx := hx.strong ha
  have hW := hx.wf
  have hne : x.scRefills ≠ [] := by rw [hx.refills]; exact refills_neA hW
  refine WP.spec_mono (sporadic.ready.spec s sc) ?_
  rintro b rfl
  rw [getScRefillReady_eqA hk hne, refillHd_eqA hW hx.refills, htime]
  congr 3
  unfold Fl4SpecA64.refillReady Fl4SpecA64.refillReady'
  simp only [toRefillA]
  refine decide_eq_decide.2 ?_
  rw [u64_le_bvSc]
  exact iff_of_eq (congrArg (· ≤ _) (BitVec.add_zero _))

private theorem sufficientWith_refinesA {C : Set U64} {m : Fl4SpecA64.McState} {s : S} (a : A) {σ : Fl4SpecA64.State Unit}
    (h : ScStateRelA st C m s σ) {sc : obj.Sc} (hc : sc ∈ C) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (ha : Fl4SpecA64.scActive x = true) (usage : U64)
    (minimum : Fl4SpecA64.Ticks) (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = minimum ⦄) :
    sporadic.sufficient st ar s a sc usage ⦃ b =>
      decide (minimum ≤ Fl4SpecA64.refillCapacity usage.bv (Fl4SpecA64.refillHd x)) = b ⦄ := by
  obtain ⟨x', n', hk', hx⟩ := h.sc sc hc
  rw [hk] at hk'; cases hk'
  replace hx := hx.strong ha
  have hW := hx.wf
  have hd : Fl4SpecA64.refillHd x = toRefillA (L.refill s sc (L.rhead s sc)) := refillHd_eqA hW hx.refills
  unfold sporadic.sufficient sporadic.capacity
  step with sporadic.head.spec as ⟨r, r_post⟩
  rw [hd, ← r_post]
  by_cases hu : usage > r.amount
  · simp only [hu, ↓reduceIte, bind_ok]
    refine WP.spec_bind hmb ?_
    intro mb hmb'
    simp only [WP.spec_ok]
    have hlt : r.amount.bv < usage.bv := by
      have := (gt_iff_valSc).1 hu; rw [BitVec.lt_def]; exact this
    unfold Fl4SpecA64.refillCapacity
    simp only [toRefillA, hlt, ↓reduceIte]
    refine decide_eq_decide.2 ?_
    rw [← hmb', GE.ge, UScalar.le_equiv, BitVec.le_def]; rfl
  · simp only [hu, ↓reduceIte]
    have hle : usage.val ≤ r.amount.val := by have := (gt_iff_valSc).not.1 hu; omega
    have hsub : (r.amount - usage) ⦃ d => d.val = r.amount.val - usage.val ⦄ := by step*
    refine WP.spec_bind hsub ?_
    intro d hd'
    refine WP.spec_bind hmb ?_
    intro mb hmb'
    simp only [WP.spec_ok]
    have hnlt : ¬ r.amount.bv < usage.bv := by rw [BitVec.lt_def]; exact Nat.not_lt.2 hle
    unfold Fl4SpecA64.refillCapacity
    simp only [toRefillA, hnlt, ↓reduceIte]
    refine decide_eq_decide.2 ?_
    have hdb : d.bv = r.amount.bv - usage.bv := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hle)]
      exact hd'
    rw [← hmb', ← hdb, GE.ge, UScalar.le_equiv, BitVec.le_def]; rfl

/-- **`sufficient` is `get_sc_refill_sufficient`** (x86 `sufficient_refines`), given the platform's minimum budget is
the spec's. -/
theorem sufficient_refinesA {C : Set U64} {m : Fl4SpecA64.McState} {s : S} (a : A) {σ : Fl4SpecA64.State Unit}
    (h : ScStateRelA st C m s σ) {sc : obj.Sc} (hc : sc ∈ C) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (ha : Fl4SpecA64.scActive x = true) (usage : U64)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) :
    sporadic.sufficient st ar s a sc usage ⦃ b =>
      Fl4SpecA64.getScRefillSufficient (Z := Unit) (scNameA m sc) usage.bv σ = ({(b, σ)}, False) ⦄ := by
  have hne : x.scRefills ≠ [] := by
    obtain ⟨y, j, hy, R⟩ := h.sc sc hc
    rw [hk] at hy
    cases hy
    have R' := R.strong ha
    rw [R'.refills]
    exact refills_neA R'.wf
  refine WP.spec_mono (sufficientWith_refinesA a h hc hk ha usage Fl4SpecA64.MIN_BUDGET hmb) ?_
  intro b hb
  rw [getScRefillSufficient_eqA hk hne]
  unfold Fl4SpecA64.refillSufficient
  rw [hb]

/-- [P] AArch64's concrete minimum-budget operation agrees with the FL4 timer. -/
def Fl4MinBudgetAgreeA (ar : machine.Arch A) (a : A) : Prop :=
  sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.fl4MinBudget ⦄

/-- The FL4 comparison used by the live Reply and timeout tail. -/
theorem fl4_sufficient_refinesA {C : Set U64} {m : Fl4SpecA64.McState} {s : S} (a : A) {σ : Fl4SpecA64.State Unit}
    (h : ScStateRelA st C m s σ) {sc : obj.Sc} (hc : sc ∈ C) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (ha : Fl4SpecA64.scActive x = true) (usage : U64)
    (hmb : Fl4MinBudgetAgreeA ar a) :
    sporadic.sufficient st ar s a sc usage ⦃ b =>
      Fl4SpecA64.fl4RefillSufficient usage.bv (Fl4SpecA64.refillHd x) = b ⦄ :=
  sufficientWith_refinesA a h hc hk ha usage Fl4SpecA64.fl4MinBudget hmb

/-! ## Writes -/

/-- **`pop_head` is `refill_pop_head`** on a ring of at least two refills (x86 `pop_head_ring`, `SchedRel.ringAt`,
`refillPopHead_eq`). -/
theorem pop_head_refinesA {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState} {s : S}
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s σ) (P : ScPlacedA th ksb C m σ) {sc : obj.Sc}
    (hc : sc ∈ C) {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : Fl4SpecA64.scActive x = true) (hne : L.rhead s sc ≠ L.rtail s sc) :
    sporadic.pop_head st s sc ⦃ r s' => ∃ σ', Fl4SpecA64.refillPopHead (Z := Unit) (scNameA m sc) σ =
      ({(toRefillA r, σ')}, False) ∧ ScStateRelA st C m s' σ' ∧ ScPlacedA th ksb C m σ' ∧
      WritesIn st s s' (ScObjA sc n) ⦄ := by
  obtain ⟨x', n', hk', hx⟩ := h.sc sc hc
  rw [hk] at hk'; cases hk'
  have h1 := hx.strong ha
  have hW := h1.wf
  have hne' : x.scRefills ≠ [] := by rw [h1.refills]; exact refills_neA hW
  refine WP.spec_mono (sporadic.pop_head.eq s sc) ?_
  rintro ⟨r, s'⟩ ⟨rfl, hs'⟩
  obtain ⟨h8, hb, hfit⟩ := hW.bounds
  obtain ⟨-, -, -, hh, -, -⟩ := hW.inside
  have hah : Aligned (headA sc) := by unfold Aligned; rw [hh]; omega
  have hW' : RefillsWF st s' sc (n + Fl4SpecA64.minSchedContextBits) := by
    rw [hs']; exact hW.wr_head (nextIdx_lt hW.head_lt)
  have hw : WritesIn st s s' (ScObjA sc n) := by
    rw [hs']; exact (writesIn_wr hah).mono fun b e => by subst e; exact ⟨by rw [hh]; omega, by rw [hh]; omega⟩
  have hhdr : ∀ K : U64, K.val < 80 → K.val % 8 = 0 → L.mem s' (scWA sc K) = L.mem s (scWA sc K) := by
    intro K hK hK8
    have hv := scWA_val (sc := sc) (K := K) (by omega)
    rw [hs']
    exact L.mem_wr_ne hah (by unfold Aligned; rw [hv]; omega) (by rw [hh, hv]; omega)
  have hx1 := h1.ring hW' hhdr
  have el : (L.refills s' sc).map toRefillA = x.scRefills.tail := by
    rw [refills_popA hW hne hs', h1.refills]; simp
  rw [el] at hx1
  obtain ⟨hS', hP'⟩ := h.upd P hc hk hw hx1.toW
  refine ⟨_, ?_, hS', hP', hw⟩
  rw [refillPopHead_eqA hk hne', refillHd_eqA hW h1.refills]

/-- **`charge_budget`'s round-robin branch is `refill_reset_rr`** (x86 `rr_reset_refines`, `refillResetRr_eq`). -/
theorem rr_reset_coreA {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState} {s : S}
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s σ) (P : ScPlacedA th ksb C m σ) {sc : obj.Sc}
    (hc : sc ∈ C) {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : Fl4SpecA64.scActive x = true) :
    (do
      let hi ← obj.Sc.refill_head st sc s
      let ti ← obj.Sc.refill_tail st sc s
      let h ← sporadic.get st s sc hi
      let t ← sporadic.get st s sc ti
      let i ← lift (core.num.U64.wrapping_add h.amount t.amount)
      let s4 ← sporadic.put st s sc hi { h with amount := i }
      sporadic.put st s4 sc ti { t with amount := 0#u64 }) ⦃ s' => ∃ σ',
        Fl4SpecA64.refillResetRr (Z := Unit) (scNameA m sc) σ = ({((), σ')}, False) ∧ ScStateRelA st C m s' σ' ∧
        ScPlacedA th ksb C m σ' ∧ WritesIn st s s' (ScObjA sc n) ∧
        L.mem s' (scWA sc 16#u64) = L.mem s (scWA sc 16#u64) ⦄ := by
  obtain ⟨x', n', hk', hx⟩ := h.sc sc hc
  rw [hk] at hk'; cases hk'
  have h1 := hx.strong ha
  have hW := h1.wf
  step with obj.Sc.refill_head.spec as ⟨hi, hhi⟩
  step with obj.Sc.refill_tail.spec as ⟨ti, hti⟩
  step with sporadic.get.spec as ⟨hr, hhr⟩
  step with sporadic.get.spec as ⟨tr, htr⟩
  simp only [lift, bind_ok]
  step with sporadic.put.spec as ⟨s4, hs4⟩
  refine WP.spec_mono (sporadic.put.spec s4 sc ti _) ?_
  rintro s5 rfl
  subst hhi hti hhr htr hs4
  obtain ⟨h8, hb, hfit⟩ := hW.bounds
  have hhl := hW.head_lt
  set r1 : sporadic.Refill := ⟨(L.refill s sc (L.rhead s sc)).time, core.num.U64.wrapping_add
    (L.refill s sc (L.rhead s sc)).amount (L.refill s sc (L.rtail s sc)).amount⟩ with hr1
  set r2 : sporadic.Refill := ⟨(L.refill s sc (L.rtail s sc)).time, 0#u64⟩ with hr2
  have W1 : RefillsWF st (L.putS s sc (L.rhead s sc) r1) sc (n + Fl4SpecA64.minSchedContextBits) := hW.putS hhl
  have e1 : L.refills (L.putS s sc (L.rhead s sc) r1) sc = r1 :: (L.refills s sc).tail := by
    rw [refills_ofA (hW.size_putS hhl) (fun k hk => hW.rf_set_head (by have := hW.size_le; omega)),
      refills_set_headA hW]
  have hm1 : L.rmax (L.putS s sc (L.rhead s sc) r1) sc = L.rmax s sc := rmax_putS h8 (by omega)
  have et : L.rtail (L.putS s sc (L.rhead s sc) r1) sc = L.rtail s sc := rtail_putS h8 (by omega)
  have htl : (L.rtail s sc).val < (L.rmax (L.putS s sc (L.rhead s sc) r1) sc).val := by rw [hm1]; exact hW.tail_lt
  have ep : L.putS (L.putS s sc (L.rhead s sc) r1) sc (L.rtail s sc) r2 =
      L.putS (L.putS s sc (L.rhead s sc) r1) sc (L.rtail (L.putS s sc (L.rhead s sc) r1) sc) r2 := by rw [et]
  have W2 := W1.putS (r := r2) htl
  have hrs : L.refills (L.putS (L.putS s sc (L.rhead s sc) r1) sc (L.rtail s sc) r2) sc =
      rrResetLA (L.refills s sc) := by
    rw [ep, refills_set_tailA W1 r2, e1]
    unfold rrResetLA
    rw [← head_eqA hW, ← refills_tail_eqA hW]
  have hhdr : ∀ K : U64, K.val < 80 → K.val % 8 = 0 →
      L.mem (L.putS (L.putS s sc (L.rhead s sc) r1) sc (L.rtail s sc) r2) (scWA sc K) = L.mem s (scWA sc K) :=
    fun K hK hK8 => (mem_putS_hdrSc W1 htl r2 (by omega) hK8).trans (mem_putS_hdrSc hW hhl r1 (by omega) hK8)
  have hw : WritesIn st s (L.putS (L.putS s sc (L.rhead s sc) r1) sc (L.rtail s sc) r2) (ScObjA sc n) :=
    ((writesIn_putSSc hW hhl r1).trans (writesIn_putSSc W1 htl r2)).mono fun b hb' => by
      rcases hb' with e | e <;> exact e
  have hx1 := h1.ring W2 hhdr
  rw [hrs] at hx1
  obtain ⟨hS', hP'⟩ := h.upd P hc hk hw hx1.toW
  have hne : L.refills s sc ≠ [] := by rw [refills_consA hW]; simp
  exact ⟨_, refillResetRr_eqA hk h1.refills hne, hS', hP', hw, hhdr _ (by simp) (by simp)⟩

/-- The refill reset preserves the SC relation and the SC object footprint. -/
theorem rr_reset_refinesA {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState} {s : S}
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s σ) (P : ScPlacedA th ksb C m σ) {sc : obj.Sc}
    (hc : sc ∈ C) {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : Fl4SpecA64.scActive x = true) :
    (do
      let hi ← obj.Sc.refill_head st sc s
      let ti ← obj.Sc.refill_tail st sc s
      let h ← sporadic.get st s sc hi
      let t ← sporadic.get st s sc ti
      let i ← lift (core.num.U64.wrapping_add h.amount t.amount)
      let s4 ← sporadic.put st s sc hi { h with amount := i }
      sporadic.put st s4 sc ti { t with amount := 0#u64 }) ⦃ s' => ∃ σ',
        Fl4SpecA64.refillResetRr (Z := Unit) (scNameA m sc) σ = ({((), σ')}, False) ∧ ScStateRelA st C m s' σ' ∧
        ScPlacedA th ksb C m σ' ∧ WritesIn st s s' (ScObjA sc n) ⦄ := by
  refine WP.spec_mono (rr_reset_coreA h P hc hk ha) ?_
  rintro s' ⟨σ', he, hs, hp, hw, _⟩
  exact ⟨σ', he, hs, hp, hw⟩

/-- **`charge_budget`'s `consumed` update is `update_sched_context … sc_consumed`** (x86 `SchedRel.set_sc_consumed`,
`consumed_refines`). -/
theorem consumed_refinesA {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState} {s : S}
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s σ) (P : ScPlacedA th ksb C m σ) {sc : obj.Sc}
    (hc : sc ∈ C) {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (used : U64) :
    (do
      let i ← obj.Sc.consumed st sc s
      let total ← lift (core.num.U64.wrapping_add i used)
      obj.Sc.set_consumed st sc s total) ⦃ s' => ∃ σ',
        Fl4SpecA64.updateSchedContext (Z := Unit) (scNameA m sc)
          (fun y => { y with scConsumed := y.scConsumed + used.bv }) σ = ({((), σ')}, False) ∧
        ScStateRelA st C m s' σ' ∧ ScPlacedA th ksb C m σ' ∧ WritesIn st s s' (ScObjA sc n) ⦄ := by
  obtain ⟨x', n', hk', hx⟩ := h.sc sc hc
  rw [hk] at hk'; cases hk'
  step with obj.Sc.consumed.specSc as ⟨i, hi⟩
  simp only [lift, bind_ok]
  refine WP.spec_mono (obj.Sc.set_consumed.specSc s sc _) ?_
  rintro s' rfl
  obtain ⟨hx', hw⟩ := hx.set_consumed (core.num.U64.wrapping_add i used)
  obtain ⟨hS', hP'⟩ := h.upd P hc hk hw hx'
  refine ⟨_, ?_, hS', hP', hw⟩
  rw [updateSchedContext_eqA hk, core.num.U64.wrapping_add_bv_eq, hi, ← hx.consumed]

end

end

end Fl4ProofsA64.P3.Sched
