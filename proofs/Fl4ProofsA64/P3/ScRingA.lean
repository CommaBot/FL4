/-
P3 (aarch64, A64-P3-MCS gen 2): **the refill ring as a list** and **the spec's refill-list operations** on a related
SC, for `refill_budget_check` (x86 `P3/ScRing`, the rest of `P3/ScBudgetSpec`, `P3/ScFrame`'s `wl_done` /
`wl_step`; ported).

FL4's AArch64 `sporadic::{set_head, set_tail, add_tail, pop_head, schedule_used}` are the x86 text (extraction
diffed: SAME) and A64 P1's `Refill` is the x86 text re-checked; `Fl4SpecA64`'s `SchedContext` refill operations are
the x86 port's (diffed). So the x86 lemmas port with `scWA` / `toRefillA` / `zRA` and `updKSc σ p (.schedContext x n)`
for x86's `updSc σ p x n`:
* **`RingAtA s0 s sc n`** (x86 `RingAt`): from `s0` to `s` only `sc`'s ring was written (its head / tail index words
  and its refill slots, `RingWA`) and it is well formed. `set_head_ringA`, `set_tail_ringA`, `add_tail_ringA`,
  `pop_head_ringA`, `schedule_used_ringA` (x86 `set_head_ring` …): the ring operations keep it and act on
  `L.refills` as list operations (`schedUsedLA` for `schedule_used`, x86 `schedUsedL`).
* **`ScStateRelA.ringAtA`** (x86 `SchedRel.ringAt`, on `ScStateRelA`): after a ring step of a configured SC of `C`,
  the relation and the placement hold for the spec state with that SC's refills replaced by FL4's list, and FL4 wrote
  inside the SC's object (`RingWA ⊆ ScObjA`).
* Spec side (x86 `ScBudgetSpec`): `getRefills_eqA`, `refillSingle_eqA`, `refillFull_eqA`, `refillAddTail_eqA`,
  **`scheduleUsed_eqA`** (`schedule_used` is `schedUsedLA`), `updKSc_selfA`, `headRefillOverrun_eqA`,
  `chargeLA` / **`chargeEntire_eqA`** (`charge_entire_head_refill`); `wl_doneSc` / `wl_stepSc` (x86 `ScFrame`).

No named premise.
-/
import Fl4ProofsA64.P3.ScRefillA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-! ## The spec's while loop (x86 `ScFrame`) -/

section While
open Fl4Spec
variable {σ α : Type} {C : α → σ → Prop} {B : α → NonDet σ α}

theorem reach_stuckSc {r : α} {s : σ} (h : ¬ C r s) {r1 : α} {s1 : σ}
    (hr : NonDet.WhileReach C B r s r1 s1) : r1 = r ∧ s1 = s := by
  induction hr with
  | start => exact ⟨rfl, rfl⟩
  | step _ hc _ ih => obtain ⟨rfl, rfl⟩ := ih; exact absurd hc h

/-- A loop whose condition fails returns at once (x86 `wl_done`). -/
theorem wl_doneSc {r : α} {s : σ} (h : ¬ C r s) : NonDet.whileLoop C B r s = ({(r, s)}, False) := by
  unfold NonDet.whileLoop
  refine Prod.ext (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩) (eq_false ?_)
  · cases hx with
    | done _ => rfl
    | step hc _ _ => exact absurd hc h
  · rw [Set.mem_singleton_iff] at hx; subst hx; exact NonDet.WhileResults.done h
  · rintro (⟨r', s', hr, hc, -⟩ | ⟨f, hf0, hf⟩)
    · obtain ⟨rfl, rfl⟩ := reach_stuckSc h hr; exact h hc
    · have := (hf 0).1; rw [hf0] at this; exact h this

theorem reach_detSc {r r' : α} {s s' : σ} (hc : C r s) (hb : B r s = ({(r', s')}, False)) {r1 : α} {s1 : σ} :
    NonDet.WhileReach C B r s r1 s1 ↔ (r1 = r ∧ s1 = s) ∨ NonDet.WhileReach C B r' s' r1 s1 := by
  constructor
  · intro h
    induction h with
    | start => exact Or.inl ⟨rfl, rfl⟩
    | step h2 hc2 hm ih =>
      rcases ih with ⟨rfl, rfl⟩ | ih
      · rw [hb] at hm
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact Or.inr NonDet.WhileReach.start
      · exact Or.inr (NonDet.WhileReach.step ih hc2 hm)
  · rintro (⟨rfl, rfl⟩ | h)
    · exact .start
    · have h0 : NonDet.WhileReach C B r s r' s' :=
        NonDet.WhileReach.step NonDet.WhileReach.start hc (by rw [hb]; rfl)
      induction h with
      | start => exact h0
      | step _ hc2 hm ih => exact NonDet.WhileReach.step ih hc2 hm

/-- One deterministic round of a loop (x86 `wl_step`). -/
theorem wl_stepSc {r r' : α} {s s' : σ} (hc : C r s) (hb : B r s = ({(r', s')}, False)) :
    NonDet.whileLoop C B r s = NonDet.whileLoop C B r' s' := by
  unfold NonDet.whileLoop
  refine Prod.ext (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩) (propext ⟨?_, ?_⟩)
  · cases hx with
    | done h => exact absurd hc h
    | step _ hm hw =>
      rw [hb] at hm
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact hw
  · exact NonDet.WhileResults.step hc (by rw [hb]; rfl) hx
  · rintro (⟨r1, s1, hr, hc1, hf⟩ | ⟨f, hf0, hf⟩)
    · rcases (reach_detSc hc hb).1 hr with ⟨rfl, rfl⟩ | hr'
      · rw [hb] at hf; exact hf.elim
      · exact Or.inl ⟨r1, s1, hr', hc1, hf⟩
    · right
      refine ⟨fun n => f (n + 1), ?_, fun n => hf (n + 1)⟩
      have := (hf 0).2; rw [hf0, hb] at this
      simpa using this
  · rintro (⟨r1, s1, hr, hc1, hf⟩ | ⟨f, hf0, hf⟩)
    · exact Or.inl ⟨r1, s1, (reach_detSc hc hb).2 (Or.inr hr), hc1, hf⟩
    · right
      refine ⟨fun n => Nat.casesOn n (r, s) f, rfl, fun n => ?_⟩
      cases n with
      | zero => exact ⟨hc, by show f 0 ∈ (B r s).1; rw [hf0, hb]; rfl⟩
      | succ n => exact hf n

end While

section
variable {σ α β : Type}

theorem nd_pure_applySc (a : α) (s : σ) : (pure a : Fl4Spec.NonDet σ α) s = ({(a, s)}, False) := rfl

theorem nd_pure_bindSc (a : α) (f : α → Fl4Spec.NonDet σ β) (s : σ) : (pure a >>= f) s = f a s := by
  rw [nd_bind_applySc, nd_pure_applySc]; ext <;> simp

theorem assert_trueSc {P : Prop} (h : P) (s : σ) : Fl4Spec.NonDet.assert P s = ({((), s)}, False) := by
  simp [Fl4Spec.NonDet.assert, h]

end

/-! ## The ring (x86 `ScRing`) -/

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- The words of `sc`'s ring: the head and tail indices and the slots (x86 `RingW`). -/
def RingWA (st : machine.Store S) [L : LawfulStore st] (s0 : S) (sc b : U64) : Prop :=
  b = headA sc ∨ b = tailA sc ∨ (sc.val + 96 ≤ b.val ∧ b.val < sc.val + 96 + 16 * (L.rmax s0 sc).val)

/-- Only `sc`'s ring changed since `s0`, and it is well formed (x86 `RingAt`). -/
structure RingAtA (st : machine.Store S) [L : LawfulStore st] (s0 s : S) (sc : U64) (n : Nat) : Prop where
  w : WritesIn st s0 s (RingWA st s0 sc)
  wf : RefillsWF st s sc (n + Fl4SpecA64.minSchedContextBits)
  mx : L.rmax s sc = L.rmax s0 sc

theorem RingAtA.refl {s : S} {sc : U64} {n : Nat} (h : RefillsWF st s sc (n + Fl4SpecA64.minSchedContextBits)) :
    RingAtA st s s sc n :=
  ⟨WritesIn.refl _ _, h, rfl⟩

theorem RingAtA.putS {s0 s : S} {sc : U64} {n : Nat} (h : RingAtA st s0 s sc n) {i : U64}
    (hi : i.val < (L.rmax s sc).val) (r : sporadic.Refill) : RingAtA st s0 (L.putS s sc i r) sc n := by
  obtain ⟨-, -, -, -, -, hin⟩ := h.wf.inside
  obtain ⟨h1, h2, -⟩ := hin i hi
  obtain ⟨h8, -, -⟩ := h.wf.bounds
  have a1 : Aligned (rtA sc i) := by unfold Aligned; rw [h1]; omega
  have a2 : Aligned (raA sc i) := by unfold Aligned; rw [h2]; omega
  have w := (writesIn_wr (st := st) (s := s) (v := r.time) a1).trans
    (writesIn_wr (st := st) (s := L.wr s (rtA sc i) r.time) (v := r.amount) a2)
  have hm := h.mx
  refine ⟨(h.w.trans w).mono fun b hb => ?_, h.wf.putS hi, ?_⟩
  · rcases hb with hb | rfl | rfl
    · exact hb
    · right; right; rw [h1, ← hm]; omega
    · right; right; rw [h2, ← hm]; omega
  · rw [← hm]; exact rmax_putS h8 (by have := h.wf.bounds; omega)

theorem RingAtA.wr_head {s0 s : S} {sc : U64} {n : Nat} (h : RingAtA st s0 s sc n) {v : U64}
    (hv : v.val < (L.rmax s sc).val) : RingAtA st s0 (L.wr s (headA sc) v) sc n := by
  obtain ⟨-, -, -, hh, -, -⟩ := h.wf.inside
  obtain ⟨h8, -, -⟩ := h.wf.bounds
  have ah : Aligned (headA sc) := by unfold Aligned; rw [hh]; omega
  exact ⟨(h.w.trans (writesIn_wr ah)).mono fun b hb => by rcases hb with hb | rfl; exact hb; exact Or.inl rfl,
    h.wf.wr_head hv, by rw [rmax_wr_head h8]; exact h.mx⟩

theorem RingAtA.wr_tail {s0 s : S} {sc : U64} {n : Nat} (h : RingAtA st s0 s sc n) {v : U64}
    (hv : v.val < (L.rmax s sc).val) : RingAtA st s0 (L.wr s (tailA sc) v) sc n := by
  obtain ⟨-, -, -, -, ht, -⟩ := h.wf.inside
  obtain ⟨h8, -, -⟩ := h.wf.bounds
  have at' : Aligned (tailA sc) := by unfold Aligned; rw [ht]; omega
  exact ⟨(h.w.trans (writesIn_wr at')).mono fun b hb => by
      rcases hb with hb | rfl; exact hb; exact Or.inr (Or.inl rfl),
    h.wf.wr_tail hv, by rw [rmax_wr_tail h8]; exact h.mx⟩

theorem refills_addA {s s' : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb)
    (hnf : L.size s sc < (L.rmax s sc).val) {r : sporadic.Refill} {nt : U64}
    (hnt : nt = nextIdx (L.rmax s sc) (L.rtail s sc)) (hs' : s' = L.putS (L.wr s (tailA sc) nt) sc nt r) :
    L.refills s' sc = L.refills s sc ++ [r] := by
  obtain ⟨hn, hrf, -, -⟩ := hW.add hnf hnt hs'
  rw [refills_ofA hn (fun k hk => hrf k (by omega))]
  unfold LawfulStore.refills
  rw [List.range_succ, List.map_append, List.map_singleton, if_pos rfl]
  congr 1
  exact List.map_congr_left fun k hk => by rw [if_neg (by have := List.mem_range.1 hk; omega)]

theorem set_head_ringA {s0 s : S} {sc : U64} {n : Nat} (h : RingAtA st s0 s sc n) (r : sporadic.Refill) :
    sporadic.set_head st s sc r ⦃ s' => RingAtA st s0 s' sc n ∧ L.refills s' sc = r :: (L.refills s sc).tail ⦄ := by
  refine WP.spec_mono (sporadic.set_head.eq s sc r) ?_
  rintro s' rfl
  refine ⟨h.putS h.wf.head_lt r, ?_⟩
  rw [refills_ofA (h.wf.size_putS h.wf.head_lt) (fun k hk => h.wf.rf_set_head (by have := h.wf.size_le; omega)),
    refills_set_headA h.wf]

theorem set_tail_ringA {s0 s : S} {sc : U64} {n : Nat} (h : RingAtA st s0 s sc n) (r : sporadic.Refill) :
    sporadic.set_tail st s sc r ⦃ s' => RingAtA st s0 s' sc n ∧
      L.refills s' sc = (L.refills s sc).dropLast ++ [r] ⦄ := by
  refine WP.spec_mono (sporadic.set_tail.eq s sc r) ?_
  rintro s' rfl
  exact ⟨h.putS h.wf.tail_lt r, refills_set_tailA h.wf r⟩

theorem add_tail_ringA {s0 s : S} {sc : U64} {n : Nat} (h : RingAtA st s0 s sc n)
    (hnf : L.size s sc < (L.rmax s sc).val) (r : sporadic.Refill) :
    sporadic.add_tail st s sc r ⦃ s' => RingAtA st s0 s' sc n ∧ L.refills s' sc = L.refills s sc ++ [r] ⦄ := by
  refine WP.spec_mono (sporadic.add_tail.eq s sc r) ?_
  rintro s' rfl
  obtain ⟨h8, -, -⟩ := h.wf.bounds
  have h1 := h.wr_tail (v := nextIdx (L.rmax s sc) (L.rtail s sc)) (nextIdx_lt h.wf.tail_lt)
  exact ⟨h1.putS (by rw [rmax_wr_tail h8]; exact nextIdx_lt h.wf.tail_lt) r, refills_addA h.wf hnf rfl rfl⟩

theorem pop_head_ringA {s0 s : S} {sc : U64} {n : Nat} (h : RingAtA st s0 s sc n)
    (hne : L.rhead s sc ≠ L.rtail s sc) :
    sporadic.pop_head st s sc ⦃ r s' => r = (L.refills s sc).headD zRA ∧ RingAtA st s0 s' sc n ∧
      L.refills s' sc = (L.refills s sc).tail ⦄ := by
  refine WP.spec_mono (sporadic.pop_head.eq s sc) ?_
  rintro ⟨r, s'⟩ ⟨rfl, rfl⟩
  exact ⟨head_eqA h.wf, h.wr_head (nextIdx_lt h.wf.head_lt), refills_popA h.wf hne rfl⟩

/-- `schedule_used` on the list (x86 `schedUsedL`). -/
def schedUsedLA (m : Nat) (rs : List sporadic.Refill) (new : sporadic.Refill) : List sporadic.Refill :=
  let t := rs.getLastD zRA
  if new.time ≤ core.num.U64.wrapping_add t.time t.amount then
    rs.dropLast ++ [⟨t.time, core.num.U64.wrapping_add t.amount new.amount⟩]
  else if rs.length = m then
    rs.dropLast ++ [⟨core.num.U64.wrapping_sub new.time t.amount, core.num.U64.wrapping_add t.amount new.amount⟩]
  else rs ++ [new]

theorem schedule_used_ringA {s0 s : S} {sc : U64} {n : Nat} (h : RingAtA st s0 s sc n) (new : sporadic.Refill) :
    sporadic.schedule_used st s sc new ⦃ s' => RingAtA st s0 s' sc n ∧
      L.refills s' sc = schedUsedLA (L.rmax s sc).val (L.refills s sc) new ⦄ := by
  have hW := h.wf
  have htl := refills_tail_eqA hW
  have hlen := refills_lengthA (st := st) s sc
  unfold sporadic.schedule_used
  refine WP.spec_bind (sporadic.tail.spec s sc) ?_
  rintro t rfl
  rw [htl]
  step as ⟨i, i_post⟩
  split
  · rename_i hc
    step as ⟨i1, i1_post⟩
    refine WP.spec_mono (set_tail_ringA h _) ?_
    rintro s' ⟨h', e⟩
    refine ⟨h', ?_⟩
    rw [e]; unfold schedUsedLA
    rw [if_pos (by rw [← i_post]; exact hc), ← i1_post]
  · rename_i hc
    step with sporadic.full.spec as ⟨b, b_post⟩
    split
    · rename_i hb
      step as ⟨i1, i1_post⟩
      step as ⟨i2, i2_post⟩
      refine WP.spec_mono (set_tail_ringA h _) ?_
      rintro s' ⟨h', e⟩
      refine ⟨h', ?_⟩
      rw [e]; unfold schedUsedLA
      have hf : (L.refills s sc).length = (L.rmax s sc).val := by
        rw [hlen, ← hW.ringSize_val]; rw [b_post] at hb; have := of_decide_eq_true hb; rw [this]
      rw [if_neg (by rw [← i_post]; exact hc), if_pos hf, ← i1_post, ← i2_post]
    · rename_i hb
      have hnf : L.size s sc < (L.rmax s sc).val := by
        have := hW.size_le
        rw [b_post] at hb; have hne := of_decide_eq_false (by simpa using hb)
        rw [← hW.ringSize_val]
        have : (ringSize (L.rmax s sc) (L.rhead s sc) (L.rtail s sc)).val ≠ (L.rmax s sc).val :=
          fun e => hne e
        rw [hW.ringSize_val] at this ⊢; omega
      refine WP.spec_mono (add_tail_ringA h hnf new) ?_
      rintro s' ⟨h', e⟩
      refine ⟨h', ?_⟩
      rw [e]; unfold schedUsedLA
      rw [if_neg (by rw [← i_post]; exact hc), if_neg (by rw [hlen]; omega)]

/-- A ring step keeps the header words below the head index (x86 `RingAt.hdr`). -/
theorem RingAtA.hdr {s0 s : S} {sc : U64} {n : Nat} (h : RingAtA st s0 s sc n) {K : U64} (hK : K.val < 80)
    (hK8 : K.val % 8 = 0) : L.mem s (scWA sc K) = L.mem s0 (scWA sc K) := by
  obtain ⟨h8, hb, hfit⟩ := h.wf.bounds
  obtain ⟨-, -, -, hh, ht, -⟩ := h.wf.inside
  have hv := scWA_val (sc := sc) (K := K) (by omega)
  refine h.w.mem_eq (by unfold Aligned; rw [hv]; omega) ?_
  rintro (e | e | ⟨e1, -⟩)
  · have := congrArg UScalar.val e; rw [hv, hh] at this; omega
  · have := congrArg UScalar.val e; rw [hv, ht] at this; omega
  · rw [hv] at e1; omega

theorem RingAtA.period {s0 s : S} {sc : U64} {n : Nat} (h : RingAtA st s0 s sc n) :
    L.rperiod s sc = L.rperiod s0 sc := by
  simp only [LawfulStore.rperiod, periodA_eqS]
  exact h.hdr (by simp) (by simp)

/-- The ring words of a related SC are words of its object. -/
theorem RingWA.in_obj {ii : Prop} {s0 : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hx : ScRelWA st ii s0 sc x n) (hW : RefillsWF st s0 sc (n + Fl4SpecA64.minSchedContextBits)) {b : U64}
    (hb : RingWA st s0 sc b) : ScObjA sc n b := by
  obtain ⟨-, -, -, hh, ht, -⟩ := hW.inside
  refine hx.in_obj ?_
  have hm : 0 < (L.rmax s0 sc).val := by have := hW.min_le; simp at this; omega
  rcases hb with rfl | rfl | ⟨b1, b2⟩
  · exact ⟨by rw [hh]; omega, by rw [hh]; omega⟩
  · exact ⟨by rw [ht]; omega, by rw [ht]; omega⟩
  · exact ⟨by omega, b2⟩

/-- **The relation after ring steps** (x86 `SchedRel.ringAt`): the spec state with `sc`'s refills replaced by FL4's
list is related, placed, and FL4 wrote inside `sc`'s object. -/
theorem ScStateRelA.ringAtA {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState} {s0 s : S}
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s0 σ) (P : ScPlacedA th ksb C m σ) {sc : U64} (hc : sc ∈ C)
    {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hx : ScRel1A st s0 sc x n) (hR : RingAtA st s0 s sc n) :
    ScStateRelA st C m s (updKSc σ (scNameA m sc)
        (.schedContext { x with scRefills := (L.refills s sc).map toRefillA } n)) ∧
      ScPlacedA th ksb C m (updKSc σ (scNameA m sc)
        (.schedContext { x with scRefills := (L.refills s sc).map toRefillA } n)) ∧
      WritesIn st s0 s (ScObjA sc n) := by
  have hw : WritesIn st s0 s (ScObjA sc n) := hR.w.mono fun b hb => RingWA.in_obj (hx.toW (ii := True)) hx.wf hb
  have hx1 := hx.ring hR.wf fun K hK hK8 => hR.hdr hK hK8
  obtain ⟨h1, h2⟩ := h.upd P hc hk hw hx1.toW
  exact ⟨h1, h2, hw⟩

end

/-! ## The spec's refill-list operations (x86 `ScBudgetSpec`) -/

section Spec
open Fl4SpecA64
variable {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}

theorem getRefills_eqA (hk : σ.kheap p = some (.schedContext x n)) :
    getRefills (Z := Unit) p σ = ({(x.scRefills, σ)}, False) := by
  unfold getRefills; rw [nd_bind_oneSc (getSchedContext_eqA hk)]; rfl

theorem refillSingle_eqA (hk : σ.kheap p = some (.schedContext x n)) :
    refillSingle (Z := Unit) p σ = ({(decide (x.scRefills.length = 1), σ)}, False) := by
  unfold refillSingle refillSize
  rw [nd_bind_oneSc (nd_bind_oneSc (getRefills_eqA hk) _)]; rfl

theorem refillFull_eqA (hk : σ.kheap p = some (.schedContext x n)) :
    refillFull (Z := Unit) p σ = ({(decide (x.scRefills.length = x.scRefillMax), σ)}, False) := by
  unfold refillFull
  rw [nd_bind_oneSc (getSchedContext_eqA hk)]; rfl

theorem refillAddTail_eqA (hk : σ.kheap p = some (.schedContext x n)) (r : Refill) :
    refillAddTail (Z := Unit) p r σ =
      ({((), updKSc σ p (.schedContext { x with scRefills := x.scRefills ++ [r] } n))}, False) :=
  updateSchedContext_eqA hk _

theorem updKSc_selfA (hk : σ.kheap p = some (.schedContext x n)) : updKSc σ p (.schedContext x n) = σ := by
  unfold updKSc
  have : Function.update σ.kheap p (some (.schedContext x n)) = σ.kheap := by
    funext q; by_cases e : q = p
    · subst e; simp [hk]
    · simp [e]
  rw [this]

theorem headRefillOverrun_eqA (hk : σ.kheap p = some (.schedContext x n)) (hne : x.scRefills ≠ []) (u : Ticks) :
    headRefillOverrun (Z := Unit) p u σ = some (decide ((refillHd x).rAmount ≤ u ∧
      (refillHd x).rTime < MAX_RELEASE_TIME)) := by
  show Option.bind (readRefillHead p σ) (fun h => Fl4Spec.Lookup.oreturn _ σ) = _
  rw [readRefillHead_eqA hk hne]; rfl

end Spec

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

theorem u64_le_bvA (a b : U64) : a ≤ b ↔ a.bv ≤ b.bv := by
  rw [UScalar.le_equiv, BitVec.le_def]; rfl

theorem u64_lt_bvA (a b : U64) : a < b ↔ a.bv < b.bv := by
  rw [UScalar.lt_equiv, BitVec.lt_def]; rfl

/-- **`schedule_used` refines `schedule_used`** on the lists (x86 `scheduleUsed_eq`). -/
theorem scheduleUsed_eqA {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) {rs : List sporadic.Refill} (hx : x.scRefills = rs.map toRefillA)
    (hne : rs ≠ []) (nw : sporadic.Refill) :
    Fl4SpecA64.scheduleUsed (Z := Unit) p (toRefillA nw) σ =
      ({((), updKSc σ p (.schedContext
        { x with scRefills := (schedUsedLA x.scRefillMax rs nw).map toRefillA } n))}, False) := by
  have hne' : x.scRefills ≠ [] := by rw [hx]; simpa using hne
  unfold Fl4SpecA64.scheduleUsed
  rw [nd_bind_oneSc (getRefills_eqA hk), nd_bind_oneSc (assert_trueSc hne' σ),
    nd_bind_oneSc (getRefillTail_eqA hk hne')]
  have htl : Fl4SpecA64.refillTl x = toRefillA (rs.getLastD zRA) := by
    unfold Fl4SpecA64.refillTl; rw [hx]; exact the_getLast_mapA hne
  rw [htl]
  set t := rs.getLastD zRA with ht
  have hmerge : Fl4SpecA64.canMergeRefill (toRefillA t) (toRefillA nw) ↔
      nw.time ≤ core.num.U64.wrapping_add t.time t.amount := by
    unfold Fl4SpecA64.canMergeRefill toRefillA
    rw [u64_le_bvA, core.num.U64.wrapping_add_bv_eq]
  have hd : (x.scRefills.dropLast) = (rs.dropLast).map toRefillA := by rw [hx, List.map_dropLast]
  have hlast : Fl4SpecA64.the x.scRefills.getLast? = toRefillA t := by rw [hx]; exact the_getLast_mapA hne
  unfold schedUsedLA
  simp only [← ht]
  by_cases hc : nw.time ≤ core.num.U64.wrapping_add t.time t.amount
  · rw [if_pos (hmerge.2 hc), if_pos hc, updateRefillTl_eqA hk]
    congr 4
    rw [hd, hlast, List.map_append, List.map_singleton]
    simp [toRefillA, core.num.U64.wrapping_add_bv_eq]
  · rw [if_neg (fun h => hc (hmerge.1 h)), if_neg hc, nd_bind_oneSc (refillFull_eqA hk)]
    by_cases hf : rs.length = x.scRefillMax
    · have hf' : x.scRefills.length = x.scRefillMax := by rw [hx, List.length_map]; exact hf
      simp only [hf', decide_true, not_true_eq_false, ↓reduceIte, hf]
      rw [nd_bind_oneSc (updateRefillTl_eqA hk _)]
      rw [updateRefillTl_eqA (updKSc_same _ _ _), updKSc_updKSc]
      congr 4
      simp only [List.dropLast_concat, List.getLast?_append, List.getLast?_singleton, Option.some_or]
      rw [hd, hlast, List.map_append, List.map_singleton]
      simp [Fl4SpecA64.the, toRefillA, core.num.U64.wrapping_add_bv_eq, core.num.U64.wrapping_sub_bv_eq]
    · have hf' : ¬ x.scRefills.length = x.scRefillMax := by rw [hx, List.length_map]; exact hf
      simp only [hf', decide_false, not_false_eq_true, ↓reduceIte, hf, Bool.false_eq_true]
      rw [refillAddTail_eqA hk, hx, List.map_append, List.map_singleton]

/-- `charge_entire_head_refill` on the list (x86 `chargeL`). -/
def chargeLA (m : Nat) (per : U64) (rs : List sporadic.Refill) : List sporadic.Refill :=
  if rs.length = 1 then [⟨core.num.U64.wrapping_add (rs.headD zRA).time per, (rs.headD zRA).amount⟩]
  else schedUsedLA m rs.tail ⟨core.num.U64.wrapping_add (rs.headD zRA).time per, (rs.headD zRA).amount⟩

/-- **`charge_entire_head_refill` on a related SC** (x86 `chargeEntire_eq`). -/
theorem chargeEntire_eqA {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) {rs : List sporadic.Refill} (hx : x.scRefills = rs.map toRefillA)
    (hne : rs ≠ []) {per : U64} (hper : x.scPeriod = per.bv) (u : Fl4SpecA64.Ticks) :
    Fl4SpecA64.chargeEntireHeadRefill (Z := Unit) p u σ =
      ({(u - (toRefillA (rs.headD zRA)).rAmount,
        updKSc σ p (.schedContext { x with scRefills := (chargeLA x.scRefillMax per rs).map toRefillA } n))},
        False) := by
  have hne' : x.scRefills ≠ [] := by rw [hx]; simpa using hne
  have hhd := refillHd_mapA hx hne
  unfold Fl4SpecA64.chargeEntireHeadRefill
  rw [nd_bind_oneSc (getRefillHead_eqA hk hne'), nd_bind_oneSc (getSchedContext_eqA hk),
    nd_bind_oneSc (refillSingle_eqA hk), hhd, hper]
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold chargeLA
  by_cases h1 : (a :: l).length = 1
  · have hl : l = [] := by simpa using h1
    subst hl
    have h1' : (x.scRefills.length = 1) := by rw [hx]; rfl
    simp only [h1', decide_true, ↓reduceIte, h1]
    rw [nd_bind_oneSc (updateRefillHd_eqA hk _)]
    show ({(_, _)}, False) = _
    congr 4
    rw [hx]
    simp [toRefillA, Fl4SpecA64.the, core.num.U64.wrapping_add_bv_eq, hper]
  · have h1' : ¬ (x.scRefills.length = 1) := by rw [hx, List.length_map]; exact h1
    simp only [h1', decide_false, Bool.false_eq_true, ↓reduceIte, h1]
    rw [nd_bind_oneSc (refillPopHead_eqA hk hne'), hhd]
    have hl : l ≠ [] := by rintro rfl; exact h1 rfl
    have hx1 : ({ x with scRefills := x.scRefills.tail } : Fl4SpecA64.SchedContext).scRefills = l.map toRefillA := by
      rw [hx]; rfl
    have e := scheduleUsed_eqA (σ := updKSc σ p (.schedContext { x with scRefills := x.scRefills.tail } n)) (p := p)
      (n := n) (updKSc_same _ _ _) hx1 hl ⟨core.num.U64.wrapping_add a.time per, a.amount⟩
    have et : toRefillA ⟨core.num.U64.wrapping_add a.time per, a.amount⟩ =
        { rTime := (toRefillA a).rTime + per.bv, rAmount := (toRefillA a).rAmount } := by
      simp [toRefillA, core.num.U64.wrapping_add_bv_eq]
    simp only [List.headD_cons]
    rw [← et, nd_bind_oneSc e, updKSc_updKSc]
    simp only [h1, ↓reduceIte, List.headD_cons, List.tail_cons]
    rw [hper]; rfl

end

end

end Fl4ProofsA64.P3.Sched
