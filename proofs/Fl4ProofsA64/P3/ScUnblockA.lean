/-
P3 (aarch64, A64-P3-MCS gen 4): **the merge loop of `refill_unblock_check`** on the refill ring (x86
`P3/ScUnblock`'s `overlap_iff`, `merge_eq`, `unblock_loop_refines`, ported to `RingAtA` / `specAtA` in the style of
`ScBudgetA.loop1_refinesA`).

* **`refillHeadOverlapping_eqA`**, **`overlap_iffA`** (x86 `overlap_iff`): the spec's `refill_head_overlapping` of a
  related SC is FL4's `head_overlapping`.
* **`mergeOA`** / **`mergeO_eqA`** (x86 `mergeHd` / `merge_eq`): `merge_overlapping_refills` on the list.
* **`unblock_loop_refinesA`** (x86 `unblock_loop_refines`): FL4's `unblock_check_loop` (fuel at least the ring
  size) keeps `RingAtA` and refines `refill_head_overlapping_loop` on `specAtA` (single outcome).

No named premise; no hypothesis beyond the ring and the fuel bound.
-/
import Fl4ProofsA64.P3.ScDonA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec -/

section Spec
open Fl4SpecA64
variable {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}

theorem refillHeadOverlapping_eqA (hk : σ.kheap p = some (.schedContext x n)) :
    refillHeadOverlapping (Z := Unit) p σ = some (decide (x.scRefills.length > 1 ∧
      (the x.scRefills.tail.head?).rTime ≤ (refillHd x).rTime + (refillHd x).rAmount)) := by
  show Option.bind (readSchedContext p σ) (fun sc => Fl4Spec.Lookup.oreturn _ σ) = _
  rw [readSchedContext_eqA hk]; rfl

end Spec

/-- `merge_overlapping_refills` on FL4's list (x86 `mergeHd`): the head absorbs the next refill's amount. -/
def mergeOA (rs : List sporadic.Refill) : List sporadic.Refill :=
  { rs.headD zRA with amount := wa (rs.tail.headD zRA).amount (rs.headD zRA).amount } :: rs.tail.tail

/-- **`merge_overlapping_refills` on a related SC** (x86 `merge_eq`). -/
theorem mergeO_eqA {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) {rs : List sporadic.Refill} (hx : x.scRefills = rs.map toRefillA)
    (h2 : 2 ≤ rs.length) :
    Fl4SpecA64.mergeOverlappingRefills (Z := Unit) p σ =
      ({((), updKSc σ p (.schedContext { x with scRefills := (mergeOA rs).map toRefillA } n))}, False) := by
  obtain ⟨a, b, l, rfl⟩ : ∃ a b l, rs = a :: b :: l := by
    match rs, h2 with
    | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
  have hne' : x.scRefills ≠ [] := by rw [hx]; simp
  unfold Fl4SpecA64.mergeOverlappingRefills
  rw [nd_bind_oneSc (refillPopHead_eqA hk hne'), updateRefillHd_eqA (updKSc_same _ _ _), updKSc_updKSc]
  congr 4
  simp [hx, mergeOA, Fl4SpecA64.refillHd, Fl4SpecA64.the, Fl4SpecA64.mergeRefill, toRefillA,
    core.num.U64.wrapping_add_bv_eq]

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- **The spec's overlap test is FL4's** (x86 `overlap_iff`). -/
theorem overlap_iffA {s : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) {σ : Fl4SpecA64.State Unit}
    {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext x n))
    (hx : x.scRefills = (L.refills s sc).map toRefillA) :
    Fl4SpecA64.the (Fl4SpecA64.refillHeadOverlapping (Z := Unit) p σ) = true ↔ L.headOverlapping s sc = true := by
  rw [refillHeadOverlapping_eqA hk, the_someA, decide_eq_true_iff, hx, List.length_map, refills_lengthA]
  unfold LawfulStore.headOverlapping
  by_cases e : L.rhead s sc = L.rtail s sc
  · have := (hW.single_iff).1 e
    simp [e, this]
  · have h2 := hW.size_two e
    have e0 : L.refill s sc (L.rhead s sc) = L.rf s sc 0 := (rf0_eqA hW).symm
    have e1 : L.refill s sc (nextIdx (L.rmax s sc) (L.rhead s sc)) = L.rf s sc 1 := by
      rw [LawfulStore.rf]; congr 1; apply UScalar.eq_of_val_eq
      rw [nextIdx_val hW.head_lt, hW.ix_val]
    have hl : (L.refills s sc).map toRefillA = toRefillA (L.rf s sc 0) :: toRefillA (L.rf s sc 1) ::
        ((List.range (L.size s sc - 2)).map (fun k => toRefillA (L.rf s sc (k + 2)))) := by
      unfold LawfulStore.refills
      obtain ⟨m, hm⟩ : ∃ m, L.size s sc = m + 2 := ⟨L.size s sc - 2, by omega⟩
      rw [hm, List.range_succ_eq_map, List.range_succ_eq_map]
      simp [Function.comp]
    have hd : Fl4SpecA64.refillHd x = toRefillA (L.rf s sc 0) := by
      unfold Fl4SpecA64.refillHd; rw [hx, hl]; rfl
    simp only [e, ite_false, e0, e1, decide_eq_true_iff, hd]
    rw [hl]
    simp only [List.tail_cons, List.head?_cons, the_someA, toRefillA, u64_le_bvA,
      core.num.U64.wrapping_add_bv_eq, List.length_cons, List.length_map, List.length_range]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩

/-- **The merge loop refines `refill_head_overlapping_loop`** (x86 `unblock_loop_refines`), on a ring with fuel at
least its size. -/
theorem unblock_loop_refinesA {s0 s1 : S} {σ0 : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {sc : U64}
    {x : Fl4SpecA64.SchedContext} {n : Nat} (h1 : RingAtA st s0 s1 sc n) (fuel : U64)
    (hf : (L.refills s1 sc).length ≤ fuel.val) :
    sporadic.unblock_check_loop st s1 sc fuel ⦃ s2 => RingAtA st s0 s2 sc n ∧
      Fl4SpecA64.refillHeadOverlappingLoop (Z := Unit) p (specAtA (st := st) σ0 p sc x n s1) =
        ({((), specAtA (st := st) σ0 p sc x n s2)}, False) ⦄ := by
  have hkk : ∀ s : S, (specAtA (st := st) σ0 p sc x n s).kheap p =
      some (.schedContext { x with scRefills := (L.refills s sc).map toRefillA } n) := fun s => updKSc_same _ _ _
  unfold sporadic.unblock_check_loop
  apply loop.spec_decr_nat (measure := fun y => y.2.val)
    (inv := fun y => RingAtA st s0 y.1 sc n ∧ (L.refills y.1 sc).length ≤ y.2.val ∧
      Fl4SpecA64.refillHeadOverlappingLoop (Z := Unit) p (specAtA (st := st) σ0 p sc x n s1) =
        Fl4SpecA64.refillHeadOverlappingLoop (Z := Unit) p (specAtA (st := st) σ0 p sc x n y.1))
  · rintro ⟨x0, x1⟩ ⟨hR, hle, hsp⟩
    dsimp only at hR hle hsp
    have hW := hR.wf
    have hC : Fl4SpecA64.the (Fl4SpecA64.refillHeadOverlapping (Z := Unit) p
        (specAtA (st := st) σ0 p sc x n x0)) = true ↔ L.headOverlapping x0 sc = true :=
      overlap_iffA hW (hkk x0) rfl
    unfold sporadic.unblock_check_loop.body
    refine WP.spec_bind (sporadic.head_overlapping.spec _ _) ?_
    rintro b rfl
    split
    · rename_i hov
      have hneq : L.rhead x0 sc ≠ L.rtail x0 sc := by
        intro e; simp [LawfulStore.headOverlapping, e] at hov
      have h2 : 2 ≤ (L.refills x0 sc).length := by rw [refills_lengthA]; exact hW.size_two hneq
      split
      · rename_i hfp
        step as ⟨fuel21, fuel21_post⟩
        have hx1 : 0 < x1.val := by have := hfp; rw [GT.gt, UScalar.lt_equiv] at this; simpa using this
        obtain ⟨a, c, l, e⟩ : ∃ a c l, L.refills x0 sc = a :: c :: l := by
          match h : L.refills x0 sc with
          | [] => rw [h] at h2; simp at h2
          | [a] => rw [h] at h2; simp at h2
          | a :: c :: l => exact ⟨a, c, l, rfl⟩
        refine WP.spec_bind (pop_head_ringA hR hneq) ?_
        rintro ⟨old, s2⟩ ⟨hold, hR2, hl2⟩
        have hold' : old = a := by rw [hold, e]; rfl
        subst hold'
        have htl : L.refills s2 sc = c :: l := by rw [hl2, e]; rfl
        refine WP.spec_bind (sporadic.head.spec _ _) ?_
        rintro h h_post
        rw [head_eqA hR2.wf, htl] at h_post
        simp only [List.headD_cons] at h_post
        subst h_post
        step as ⟨i, i_post⟩
        refine WP.spec_bind (set_head_ringA hR2 _) ?_
        rintro s3 ⟨hR3, hl3⟩
        have hl3' : L.refills s3 sc = mergeOA (L.refills x0 sc) := by
          rw [hl3, htl, e]; simp only [mergeOA, List.tail_cons, List.headD_cons, i_post]
        simp only [WP.spec_ok]
        refine ⟨hR3, ?_, ?_, ?_⟩
        · rw [hl3', e, fuel21_post]; rw [e] at hle
          simp only [mergeOA, List.tail_cons, List.length_cons] at hle ⊢
          omega
        · rw [hsp]; unfold Fl4SpecA64.refillHeadOverlappingLoop
          rw [wl_stepSc (C := fun _ s => Fl4SpecA64.the (Fl4SpecA64.refillHeadOverlapping (Z := Unit) p s) = true)
            (B := fun _ => Fl4SpecA64.mergeOverlappingRefills p) (hC.2 hov)
            (mergeO_eqA (hkk x0) rfl h2), updKSc_updKSc]
          show _ = Fl4Spec.NonDet.whileLoop _ _ ()
            (updKSc σ0 p (.schedContext { x with scRefills := (L.refills s3 sc).map toRefillA } n))
          rw [hl3']
        · rw [fuel21_post]; omega
      · rename_i hfp
        exfalso
        have : x1.val = 0 := by
          rw [GT.gt, UScalar.lt_equiv] at hfp; simp at hfp; omega
        omega
    · rename_i hov
      simp only [WP.spec_ok]
      refine ⟨hR, ?_⟩
      rw [hsp]; unfold Fl4SpecA64.refillHeadOverlappingLoop
      exact wl_doneSc (C := fun _ s => Fl4SpecA64.the (Fl4SpecA64.refillHeadOverlapping (Z := Unit) p s) = true)
        (B := fun _ => Fl4SpecA64.mergeOverlappingRefills p) (fun h => hov (hC.1 h))
  · exact ⟨h1, hf, rfl⟩

end

end

end Fl4ProofsA64.P3.Sched
