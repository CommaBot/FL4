/-
P3 (aarch64, A64-P3-MCS gen 4): **the merge loop of `refill_unblock_check`** on the refill ring (x86
`P3/ScUnblock`'s `overlap_iff`, `merge_eq`, `unblock_loop_refines`, ported to `RingAtA` / `specAtA` in the style of
`ScBudgetA.loop1_refinesA`).

* **`refillHeadOverlapping_eqA`**, **`overlap_iffA`** (x86 `overlap_iff`): the spec's `refill_head_overlapping` of a
  related SC is FL4's `head_overlapping`.
* **`mergeOA`** / **`mergeO_eqA`** (x86 `mergeHd` / `merge_eq`): `merge_overlapping_refills` on the list.
* **`unblock_loop_refinesA`** (x86 `unblock_loop_refines`): FL4's `unblock_check_loop` (fuel at least the ring
  size) keeps `RingAtA` and refines `refill_head_overlapping_loop` on `specAtA` (single outcome).
* **`unblock_check_refinesA`** (x86 `unblock_check_refines`): FL4's `sporadic::unblock_check` of an active related SC
  has the single outcome of l4v `refill_unblock_check`, keeping `ScStateRelA` / `ScPlacedA`; FL4 writes inside the SC
  and the current core's `REPROGRAM` word (`hal` / `hout`: placement, from `SchedSRA`'s `scp.ks_out` and the node
  layout at the `SchedSRA` lift, gen 5).

No named premise. Hypotheses: the ring / fuel bound, `htime` (= `SchedRelNoStA.time`), `hal` / `hout` (placement).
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
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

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

/-- The SC footprint after one SC's refills change is the footprint before. -/
theorem ScFootA.back {C : Set U64} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit} {sc : U64}
    {x y : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) {a : U64}
    (h : ScFootA C m (updKSc σ (scNameA m sc) (.schedContext y n)) a) : ScFootA C m σ a := by
  obtain ⟨c, hc, x2, n2, hk2, ho⟩ := h
  by_cases e : scNameA m c = scNameA m sc
  · rw [e, updKSc_same] at hk2
    injection hk2 with hk2; injection hk2 with _ hn
    exact ⟨c, hc, x, n, by rw [e]; exact hk, by rw [hn]; exact ho⟩
  · rw [updKSc_kheap, Function.update_of_ne e] at hk2
    exact ⟨c, hc, x2, n2, hk2, ho⟩

/-- **`unblock_check` refines `refill_unblock_check`** (x86 `unblock_check_refines`), on the SC relation of an
active SC of `C`, given the view's clock is FL4's (`htime`) and the current core's `REPROGRAM` word (`addr`) aligned
and off every related SC (placement). After: the SC relation and placement, FL4 wrote inside the SC and `addr`, and
either nothing changed (gen 5: on either side) or the spec is `σ` with the SC's refills replaced and
`reprogram_timer` set, `addr` holding 1. -/
theorem unblock_check_refinesA {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState} {s : S}
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s σ) (P : ScPlacedA th ksb C m σ) {sc : U64} (hc : sc ∈ C)
    {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : Fl4SpecA64.scActive x = true) (htime : σ.curTime = (L.curTime s).bv)
    (hal : Aligned (L.nodeAt s (L.cpu s) layout.node.REPROGRAM))
    (hout : ∀ a, ScFootA C m σ a → a.val ≠ (L.nodeAt s (L.cpu s) layout.node.REPROGRAM).val) :
    sporadic.unblock_check st s sc ⦃ s' => ∃ σ', Fl4SpecA64.refillUnblockCheck (Z := Unit) (scNameA m sc) σ =
      ({((), σ')}, False) ∧ ScStateRelA st C m s' σ' ∧ ScPlacedA th ksb C m σ' ∧
      WritesIn st s s' (fun b => ScObjA sc n b ∨ b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ∧
      L.mem s' (scCoreA sc) = L.mem s (scCoreA sc) ∧
      ((σ' = σ ∧ s' = s) ∨ ∃ y : Fl4SpecA64.SchedContext, y = { x with scRefills := y.scRefills } ∧
        σ' = { updKSc σ (scNameA m sc) (.schedContext y n) with reprogramTimer := true } ∧
        L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) = 1#u64) ⦄ := by
  obtain ⟨x', n', hk', hx⟩ := h.sc sc hc
  rw [hk] at hk'; cases hk'
  have hx1 := hx.strong ha
  have hW := hx1.wf
  have hne : x.scRefills ≠ [] := by rw [hx1.refills]; exact refills_neA hW
  unfold sporadic.unblock_check
  refine WP.spec_bind (is_round_robin_refinesA h hc hk) ?_
  rintro b hb
  by_cases hrob : b = true
  · rw [if_pos hrob, WP.spec_ok]
    refine ⟨σ, ?_, h, P, WritesIn.refl _ _, rfl, Or.inl ⟨rfl, rfl⟩⟩
    unfold Fl4SpecA64.refillUnblockCheck
    rw [nd_bind_oneSc hb, nd_bind_oneSc (getScRefillReady_eqA hk hne)]
    simp only [Fl4Spec.NonDet.when]
    rw [if_neg (by simp [hrob])]; rfl
  · rw [if_neg hrob]
    refine WP.spec_bind (ready_refinesA h htime hc hk ha) ?_
    rintro b1 hb1
    have hspec0 : ∀ σ', Fl4SpecA64.refillUnblockCheck (Z := Unit) (scNameA m sc) σ = σ' ↔
        (Fl4Spec.NonDet.when (b1 = true ∧ ¬ b = true) (do
          let ct ← Fl4Spec.NonDet.gets fun s : Fl4SpecA64.State Unit => s.curTime
          Fl4SpecA64.updateRefillHd (scNameA m sc) fun r => { r with rTime := ct }
          Fl4Spec.NonDet.modify fun s : Fl4SpecA64.State Unit => { s with reprogramTimer := true }
          Fl4SpecA64.refillHeadOverlappingLoop (scNameA m sc))) σ = σ' := by
      intro σ'
      unfold Fl4SpecA64.refillUnblockCheck
      rw [nd_bind_oneSc hb, nd_bind_oneSc hb1]
    by_cases hrd : b1 = true
    · rw [if_pos hrd]
      refine WP.spec_bind (sporadic.cur_time.spec s) ?_
      rintro now rfl
      refine WP.spec_bind (sporadic.head.spec s sc) ?_
      rintro hd rfl
      refine WP.spec_bind (set_head_ringA (RingAtA.refl hW) _) ?_
      rintro s1 ⟨hR1, hl1⟩
      obtain ⟨hS1, hP1, hw1⟩ := h.ringAtA P hc hk hx1 hR1
      refine WP.spec_bind (LawfulStore.cur_cpu_spec s1) ?_
      rintro cpu rfl
      refine WP.spec_bind (obj.node_set.spec s1 _ _ _) ?_
      rintro s2 rfl
      have eaddr : L.nodeAt s1 (L.cpu s1) layout.node.REPROGRAM = L.nodeAt s (L.cpu s) layout.node.REPROGRAM := by
        rw [nodeAt_of_ksb hR1.w.1, hR1.w.2.1]
      rw [eaddr]
      set addr := L.nodeAt s (L.cpu s) layout.node.REPROGRAM with haddr
      set x1 : Fl4SpecA64.SchedContext := { x with scRefills := (L.refills s1 sc).map toRefillA } with hx1d
      set σ1 := updKSc σ (scNameA m sc) (.schedContext x1 n) with hσ1
      set σ2 : Fl4SpecA64.State Unit := { σ1 with reprogramTimer := true } with hσ2
      have hw2 : WritesIn st s1 (L.wr s1 addr 1#u64) (· = addr) := writesIn_wr hal
      have hS2 : ScStateRelA st C m (L.wr s1 addr 1#u64) σ2 :=
        hS1.frame (fun a ha hf => hw2.mem_eq ha (fun e => hout a (ScFootA.back hk hf) (by rw [e])))
          (fun _ _ => rfl)
      have hP2 : ScPlacedA th ksb C m σ2 := ScPlacedA.of_kheap hP1 (fun _ _ => rfl)
      have hk2 : σ2.kheap (scNameA m sc) = some (.schedContext x1 n) := updKSc_same _ _ _
      obtain ⟨x2, n2, hk2', hx2⟩ := hS2.sc sc hc
      rw [hk2] at hk2'; cases hk2'
      have hx2' := hx2.strong ha
      refine WP.spec_bind (obj.Sc.refill_max.spec _ _) ?_
      rintro i rfl
      step as ⟨fuel, fuel_post⟩
      have hfuel : (L.refills (L.wr s1 addr 1#u64) sc).length ≤ fuel.val := by
        have := hx2'.wf.size_le; have := hx2'.wf.le_abs
        have := absMax_lt (n + Fl4SpecA64.minSchedContextBits)
        have h1v : (1#u64 : U64).val = 1 := by simp
        rw [refills_lengthA, fuel_post, wadd_val (by rw [h1v]; omega), h1v]; omega
      refine WP.spec_mono (unblock_loop_refinesA (σ0 := σ2) (p := scNameA m sc) (x := x1) (n := n)
        (RingAtA.refl hx2'.wf) fuel hfuel) ?_
      rintro s3 ⟨hR3, hl3⟩
      obtain ⟨hS3, hP3, hw3⟩ := hS2.ringAtA hP2 hc hk2 hx2' hR3
      have e2 : specAtA (st := st) σ2 (scNameA m sc) sc x1 n (L.wr s1 addr 1#u64) = σ2 := by
        show updKSc σ2 _ (.schedContext { x1 with scRefills := _ } n) = σ2
        rw [← hx2'.refills]; exact updKSc_selfA hk2
      rw [e2] at hl3
      have hnot : ¬ ScObjA sc n addr := fun ho => hout addr ⟨sc, hc, x, n, hk, ho⟩ rfl
      have hcF := hx.hdr (K := 16#u64) (by simp) (by simp)
      have hcE : scCoreA sc = scWA sc 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
      refine ⟨_, ?_, hS3, hP3, ?_, ?_, Or.inr ⟨{ x with scRefills := (L.refills s3 sc).map toRefillA }, rfl,
        by simp only [specAtA, hσ2, hσ1, updKSc, Function.update_idem] <;> rfl, ?_⟩⟩
      · rw [hspec0]
        simp only [Fl4Spec.NonDet.when]
        rw [if_pos ⟨hrd, hrob⟩, nd_gets_bindSc, nd_bind_oneSc (updateRefillHd_eqA hk _)]
        rw [nd_bind_oneSc (m := Fl4Spec.NonDet.modify fun s : Fl4SpecA64.State Unit => { s with reprogramTimer := true })
          rfl]
        have ex : { x with scRefills := { Fl4SpecA64.the x.scRefills.head? with rTime := σ.curTime } ::
            x.scRefills.tail } = x1 := by
          rw [hx1d]; congr 1
          rw [hl1, hx1.refills, refills_consA hW]
          simp only [List.map_cons, List.tail_cons, List.head?_cons, the_someA]
          rw [← rf0_eqA hW, htime]; rfl
        rw [ex]; exact hl3
      · exact ((hw1.trans hw2).trans hw3).mono fun b hb => by
          rcases hb with (hb | hb) | hb
          · exact Or.inl hb
          · exact Or.inr hb
          · exact Or.inl hb
      · rw [hcE, hR3.hdr (by simp) (by simp), L.mem_wr_ne hal hcF.1
          (fun e => hout _ ⟨sc, hc, x, n, hk, hx.in_obj hcF.2⟩ (by rw [e])), hR1.hdr (by simp) (by simp)]
      · rw [hw3.mem_eq hal hnot]; exact L.mem_wr_same hal
    · rw [if_neg hrd, WP.spec_ok]
      refine ⟨σ, ?_, h, P, WritesIn.refl _ _, rfl, Or.inl ⟨rfl, rfl⟩⟩
      rw [hspec0]
      simp only [Fl4Spec.NonDet.when]
      rw [if_neg (by simp [hrd])]; rfl

end

end

end Fl4ProofsA64.P3.Sched
