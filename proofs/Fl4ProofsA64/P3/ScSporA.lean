/-
P3 (aarch64, A64-P3-MCS gen 5): **`refill_unblock_check` on `SchedSRA`** (ruling 23:14Z gen-5 item 1) and the
spec-side facts it needs (x86 `P3/ScInvU`, ported).

* **`RefOKA.merge`**, **`merge_loop_resultA`**, **`unblock_resultA`** (x86 `RefOK.merge`, `merge_loop_result`,
  `unblock_result`): an outcome of `refill_unblock_check` is the state itself, or the SC replaced by one whose refills
  are `RefOKA` (if they were) with the head ready now; the merge keeps the sum (no wrap below `2 ^ 64`).
* **`unblock_invA`** (x86 `Inv.unblock`, its `rd` / `refills` / `rr` / `ntfnSc` parts; gen 6: `rel` / `sorted` /
  `back` too, with x86's `hnr`: when the head is ready, no release-queue member is bound to the SC): `refill_unblock_check` of an
  active SC keeps `ScInvA` and `RdA` (no case hypothesis: `SchedSRA` carries `RefOKA` / `RRokA`).
* **`SchedSRA.keepW`**: what a write inside the SC footprint and one node word of the current core keeps.
* **`SchedSRA.unblock_checkA`**: FL4's `unblock_check` of an active related SC has the single outcome of
  `refill_unblock_check`, and `SchedSRA` holds after (gen 4's `unblock_check_refinesA` lifted), with the frame
  **`UnbFrA`** (FL4 writes in the SC footprint and the `REPROGRAM` word; the spec keeps every non-SC object, the
  action and the queues; gen 10: and the SC sizes, `SSzA`).

No named premise. Hypotheses: `hc` / `hk` / `ha` (the SC is a related active SC).
-/
import Fl4ProofsA64.P3.ScUnblockA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec side (x86 `ScInvU`) -/

section Spec
open Fl4SpecA64

theorem sufficient_of_refOKA {y : SchedContext} (h : RefOKA y) : refillSufficient 0 (refillHd y) = true := by
  unfold refillSufficient refillCapacity
  have h0 : ¬ (refillHd y).rAmount < 0 := by rw [BitVec.lt_def]; simp
  simp only [h0, ↓reduceIte, decide_eq_true_eq]
  have e : (refillHd y).rAmount - 0 = (refillHd y).rAmount := by bv_omega
  rw [e]; exact h.2.2.2

theorem ready_nowA (σ : State Unit) (r : Refill) (h : r.rTime = σ.curTime) : refillReady σ.curTime r = true := by
  show refillReady' 0 σ.curTime r = true
  unfold refillReady'; rw [h]; simp

theorem sum_consA (r : Refill) (l : List Refill) :
    ((r :: l).map fun r => r.rAmount.toNat).sum = r.rAmount.toNat + (l.map fun r => r.rAmount.toNat).sum := by simp

/-- The refills after `merge_overlapping_refills` (x86 `mergeHd`). -/
def mergeHdA (x : SchedContext) : List Refill :=
  mergeRefill (refillHd x) (the x.scRefills.tail.head?) :: x.scRefills.tail.tail

/-- `merge_overlapping_refills` on the spec's list (x86 `merge_eq`). -/
theorem merge_eqSA {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (hne : x.scRefills ≠ []) :
    mergeOverlappingRefills (Z := Unit) p σ =
      ({((), updKSc σ p (.schedContext { x with scRefills := mergeHdA x } n))}, False) := by
  unfold mergeOverlappingRefills
  rw [nd_bind_oneSc (refillPopHead_eqA hk hne), updateRefillHd_eqA (updKSc_same _ _ _), updKSc_updKSc]
  rfl

/-- The merge of the two head refills keeps `RefOKA` and the head's time (x86 `RefOK.merge`). -/
theorem RefOKA.merge {y : SchedContext} (h : RefOKA y) (h2 : y.scRefills.length > 1) :
    RefOKA { y with scRefills := mergeHdA y } ∧
      (refillHd { y with scRefills := mergeHdA y }).rTime = (refillHd y).rTime := by
  obtain ⟨-, hpos, hsum, hmin⟩ := h
  obtain ⟨a, b, l, e⟩ : ∃ a b l, y.scRefills = a :: b :: l := by
    match h : y.scRefills, h2 with
    | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
  have hd : refillHd y = a := by unfold refillHd; rw [e]; rfl
  have hm : mergeHdA y = mergeRefill a b :: l := by unfold mergeHdA; rw [hd, e]; rfl
  rw [e] at hpos hsum
  simp only [sum_consA] at hsum
  have hno : (b.rAmount + a.rAmount).toNat = b.rAmount.toNat + a.rAmount.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hpa := hpos a (by simp)
  have hpb := hpos b (by simp)
  have hhd : refillHd { y with scRefills := mergeHdA y } = mergeRefill a b := by
    unfold refillHd; simp only [hm]; rfl
  refine ⟨⟨by simp [hm], fun r hr => ?_, ?_, ?_⟩, by rw [hhd, hd]; rfl⟩
  · simp only [hm, List.mem_cons] at hr
    rcases hr with rfl | hr
    · show 0 < (b.rAmount + a.rAmount).toNat; omega
    · exact hpos r (by simp [hr])
  · simp only [hm, sum_consA]
    show (b.rAmount + a.rAmount).toNat + _ < _; omega
  · rw [hhd]; rw [hd] at hmin
    show MIN_BUDGET ≤ b.rAmount + a.rAmount
    rw [BitVec.le_def] at hmin ⊢; rw [hno]; omega

theorem mergeHdA_time {y : SchedContext} (h2 : y.scRefills.length > 1) :
    (refillHd { y with scRefills := mergeHdA y }).rTime = (refillHd y).rTime := by
  obtain ⟨a, b, l, e⟩ : ∃ a b l, y.scRefills = a :: b :: l := by
    match h : y.scRefills, h2 with
    | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
  have hd : refillHd y = a := by unfold refillHd; rw [e]; rfl
  unfold mergeHdA; rw [hd, e]; rfl

/-- What `refill_head_overlapping_loop` leaves (x86 `merge_loop_result`). -/
theorem merge_loop_resultA {σa : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σa.kheap p = some (.schedContext y n)) {r : Unit} {σ' : State Unit}
    (hres : Fl4Spec.NonDet.WhileResults (fun _ s => the (refillHeadOverlapping (Z := Unit) p s) = true)
      (fun _ => mergeOverlappingRefills (Z := Unit) p) () σa (r, σ')) :
    ∃ z, σ' = updKSc σa p (.schedContext z n) ∧ (RefOKA y → RefOKA z) ∧ (refillHd z).rTime = (refillHd y).rTime ∧
      z = { y with scRefills := z.scRefills } ∧ (y.scRefills ≠ [] → z.scRefills ≠ []) := by
  suffices key : ∀ (u : Unit) (σ1 : State Unit) (res : Unit × State Unit),
      Fl4Spec.NonDet.WhileResults (fun _ s => the (refillHeadOverlapping (Z := Unit) p s) = true)
        (fun _ => mergeOverlappingRefills (Z := Unit) p) u σ1 res →
      ∀ z, σ1 = updKSc σa p (.schedContext z n) → (RefOKA y → RefOKA z) →
        (refillHd z).rTime = (refillHd y).rTime → z = { y with scRefills := z.scRefills } →
        (y.scRefills ≠ [] → z.scRefills ≠ []) →
      ∃ z', res.2 = updKSc σa p (.schedContext z' n) ∧ (RefOKA y → RefOKA z') ∧
        (refillHd z').rTime = (refillHd y).rTime ∧ z' = { y with scRefills := z'.scRefills } ∧
        (y.scRefills ≠ [] → z'.scRefills ≠ []) by
    have h0 : σa = updKSc σa p (.schedContext y n) := (updKSc_selfA hk).symm
    exact key () σa (r, σ') hres y h0 id rfl rfl id
  intro u σ1 res hw
  induction hw with
  | done _ => intro z h1 h2 h3 h4 h5; exact ⟨z, h1, h2, h3, h4, h5⟩
  | step hc hm _ ih =>
    intro z h1 h2 h3 h4 _
    subst h1
    have hkz : (updKSc σa p (.schedContext z n)).kheap p = some (.schedContext z n) := updKSc_same _ _ _
    have hlen : z.scRefills.length > 1 := by
      have := hc
      rw [refillHeadOverlapping_eqA hkz, the_someA, decide_eq_true_iff] at this
      exact this.1
    rw [merge_eqSA hkz (by intro e; rw [e] at hlen; simp at hlen), Set.mem_singleton_iff] at hm
    cases hm
    refine ih { z with scRefills := mergeHdA z } (updKSc_updKSc _ _ _ _)
      (fun hy => ((h2 hy).merge hlen).1) ((mergeHdA_time hlen).trans h3) ?_ (fun _ => by simp [mergeHdA])
    rw [h4]

/-- **What `refill_unblock_check` leaves** (x86 `unblock_result`). -/
theorem unblock_resultA {σ : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) (hne : y.scRefills ≠ []) {r : Unit} {σ' : State Unit}
    (hm : (r, σ') ∈ (refillUnblockCheck (Z := Unit) p σ).1) :
    σ' = σ ∨
    ∃ z, σ' = updKSc { σ with reprogramTimer := true } p (.schedContext z n) ∧ (RefOKA y → RefOKA z) ∧
      (refillHd z).rTime = σ.curTime ∧ z = { y with scRefills := z.scRefills } ∧ y.scPeriod ≠ 0 ∧
      refillReady σ.curTime (refillHd y) = true := by
  unfold refillUnblockCheck at hm
  rw [nd_bind_oneSc (isRoundRobin_eqA hk), nd_bind_oneSc (getScRefillReady_eqA hk hne)] at hm
  simp only [Fl4Spec.NonDet.when] at hm
  split_ifs at hm with hc
  · rw [nd_gets_bindSc, nd_bind_oneSc (updateRefillHd_eqA hk _)] at hm
    rw [nd_bind_oneSc (show Fl4Spec.NonDet.modify (fun s : State Unit => { s with reprogramTimer := true })
      (updKSc σ p (.schedContext
        { y with scRefills := { the y.scRefills.head? with rTime := σ.curTime } :: y.scRefills.tail } n)) =
      ({((), updKSc { σ with reprogramTimer := true } p (.schedContext
        { y with scRefills := { the y.scRefills.head? with rTime := σ.curTime } :: y.scRefills.tail } n))}, False)
      from rfl)] at hm
    set y1 : SchedContext :=
      { y with scRefills := { the y.scRefills.head? with rTime := σ.curTime } :: y.scRefills.tail }
    have hk1 : (updKSc { σ with reprogramTimer := true } p (.schedContext y1 n)).kheap p =
        some (.schedContext y1 n) := updKSc_same _ _ _
    have hR1 : RefOKA y → RefOKA y1 := by
      intro hR
      obtain ⟨-, hpos, hsum, hmin⟩ := hR
      obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil hne
      have hd : refillHd y = a := by unfold refillHd; rw [e]; rfl
      have hy1 : y1.scRefills = { a with rTime := σ.curTime } :: l := by
        show { the y.scRefills.head? with rTime := σ.curTime } :: y.scRefills.tail = _
        rw [e]; rfl
      rw [e] at hpos hsum
      refine ⟨by rw [hy1]; simp, fun q hq => ?_, ?_, ?_⟩
      · rw [hy1, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hpos a (by simp)
        · exact hpos q (by simp [hq])
      · rw [hy1]; simpa using hsum
      · have : refillHd y1 = { a with rTime := σ.curTime } := by unfold refillHd; rw [hy1]; rfl
        rw [this]; rw [hd] at hmin; exact hmin
    have ht1 : (refillHd y1).rTime = σ.curTime := by
      show (the ({ the y.scRefills.head? with rTime := σ.curTime } :: y.scRefills.tail).head?).rTime = _
      rfl
    obtain ⟨z, h1, h2, h3, h4, -⟩ := merge_loop_resultA hk1 hm
    refine Or.inr ⟨z, h1.trans (updKSc_updKSc _ _ _ _), fun hy => h2 (hR1 hy), h3.trans ht1, ?_,
      by simpa using hc.2, by simpa using hc.1⟩
    rw [h4]
  · have hm' : (r, σ') ∈ ({((), σ)} : Set (Unit × State Unit)) := hm
    rw [Set.mem_singleton_iff] at hm'
    cases hm'
    exact Or.inl rfl

/-- **`refill_unblock_check` of an active SC keeps `ScInvA` and `RdA`** (x86 `Inv.unblock`'s `rd`, `refills`,
`rr`, `ntfnSc` parts; with `SchedSRA`'s `RefOKA` the merge cannot wrap, ruling 23:14Z item 3). -/
theorem unblock_invA {m : McState} {σ σ' : State Unit} (hI : ScInvA m σ) (hR : RdA σ) {p : ObjRef}
    {y : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext y n)) (ha : scActive y = true)
    (hnr : refillReady σ.curTime (refillHd y) = true → y.scPeriod ≠ 0 →
      ∀ u ∈ σ.releaseQueue, ∀ x, σ.kheap u = some (.tcb x) → x.tcbSchedContext ≠ some p) {r : Unit}
    (hm : (r, σ') ∈ (refillUnblockCheck (Z := Unit) p σ).1) : ScInvA m σ' ∧ RdA σ' := by
  have hne : y.scRefills ≠ [] := hI.ne hk ha
  rcases unblock_resultA hk hne hm with rfl | ⟨z, rfl, hzR, hzt, hzy, hper, hrdy⟩
  · exact ⟨hI, hR⟩
  have hkp : ∀ q, q ≠ p → (updKSc { σ with reprogramTimer := true } p (.schedContext z n)).kheap q = σ.kheap q :=
    fun q hq => by simp [updKSc, hq]
  have hkz : (updKSc { σ with reprogramTimer := true } p (.schedContext z n)).kheap p = some (.schedContext z n) :=
    updKSc_same _ _ _
  have hzact : scActive z = scActive y := by rw [hzy]
  have hzper : z.scPeriod = y.scPeriod := by rw [hzy]
  have hzOK : RefOKA z := hzR (hI.refills p y n hk ha hper)
  have back : ∀ q o, (updKSc { σ with reprogramTimer := true } p (.schedContext z n)).kheap q = some o →
      (∀ w k, o ≠ .schedContext w k) → σ.kheap q = some o := fun q o hq ho => by
    by_cases e : q = p
    · subst e; rw [hkz] at hq; cases hq; exact absurd rfl (ho z n)
    · rw [hkp q e] at hq; exact hq
  have hnr' := hnr hrdy hper
  have hRQ := hI.relKeep (σ' := updKSc { σ with reprogramTimer := true } p (.schedContext z n)) rfl
    (fun u _ x hx => ⟨x, by rw [hkp u (fun e => by rw [e, hk] at hx; cases hx)]; exact hx, rfl⟩)
    (fun u hu x q hx hq => hkp q (fun e => hnr' u hu x hx (e ▸ hq)))
  refine ⟨⟨fun q w k hw => ?_, fun q w k hw => ?_, fun q x hx => ?_, fun q x hx => ?_, hRQ.1, hRQ.2,
    fun u x q hx hq => ?_, fun u x q hx hq => hI.tcbScNotIdle u x q (back u _ hx (fun _ _ h => by cases h)) hq⟩,
    fun u x hx hc => ?_⟩
  · by_cases e : q = p
    · subst e; rw [hkz] at hw; cases hw; intro _ _; exact hzOK
    · rw [hkp q e] at hw; exact hI.refills q w k hw
  · by_cases e : q = p
    · subst e; rw [hkz] at hw; cases hw; intro _ hp0; exact absurd (hzper.symm.trans hp0) hper
    · rw [hkp q e] at hw; exact hI.rr q w k hw
  · exact hI.ntfnIdle q x (back q _ hx (fun _ _ h => by cases h))
  · exact hI.ntfnIdleOf q x (back q _ hx (fun _ _ h => by cases h))
  · have hx0 := back u _ hx (fun _ _ h => by cases h)
    obtain ⟨w, k, hw, hb⟩ := hI.back u x q hx0 hq
    by_cases e : q = p
    · subst e; rw [hk] at hw; cases hw
      exact ⟨z, n, hkz, by rw [hzy]; exact hb⟩
    · exact ⟨w, k, by rw [hkp q e]; exact hw, hb⟩
  · have hx0 := back u _ hx (fun _ _ h => by cases h)
    intro x' scp w k h1 h2 h3 h4 h5
    rw [hx] at h1; cases h1
    by_cases e : scp = p
    · subst e; rw [hkz] at h3; cases h3
      exact ⟨ready_nowA _ _ hzt, sufficient_of_refOKA hzOK⟩
    · rw [hkp scp e] at h3
      exact hR u x hx0 hc x scp w k hx0 h2 h3 h4 h5

end Spec

/-! ## The FL4 side -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **What a write inside the SC footprint and one node word of the current core keeps** (the node words of every
core but that one, the kernel-state block below the nodes, every word of a TCB of `Z.T`). -/
theorem SchedSRN.keepNodeWordsA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {W : U64 → Prop} (hw : WritesIn st s s' W) {Offsets : U64 → Prop}
    (hoff : ∀ o, Offsets o → o.val < 4288)
    (hW : ∀ b, W b → ScFootA Z.C m σ b ∨ ∃ o, Offsets o ∧ b = L.nodeAt s (L.cpu s) o) :
    (∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → (∀ k, Offsets k → o.val ≠ k.val) →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o)) ∧
    (∀ K : U64, K.val < 223488 → K.val % 8 = 0 → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K)) ∧
    (∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 → L.mem s' (wa t K) = L.mem s (wa t K)) := by
  obtain ⟨nn, -, hn, hcs⟩ := H.csN
  have hcl : ∀ c ∈ Z.Cs, c.val < 128 := fun c hc => by have := (hcs c).1 hc; omega
  have hf := H.ksFit
  have hkb := H.ksb_al
  have hcp := hcl _ H.sch.cpuCs
  have hA (o : U64) (ho : Offsets o) :
      (L.nodeAt s (L.cpu s) o).val = (L.ksb s).val + 223488 + (L.cpu s).val * 4288 + o.val :=
    nodeAt_valSc hf hcp (hoff o ho)
  have keep : ∀ b, Aligned b → ¬ ScFootA Z.C m σ b → (∀ o, Offsets o → b.val ≠ (L.nodeAt s (L.cpu s) o).val) →
      L.mem s' b = L.mem s b :=
    fun b hb h1 h2 => hw.mem_eq hb fun hwb => (hW b hwb).elim h1 (fun ⟨o, ho, e⟩ => h2 o ho (by rw [e]))
  have ksOff : ∀ b : U64, (L.ksb s).val ≤ b.val → b.val < (L.ksb s).val + ksSizeA → ¬ ScFootA Z.C m σ b :=
    fun b h1 h2 hfb => by have := H.scp.ks_out hfb; omega
  unfold ksSizeA at hf ksOff
  refine ⟨fun c hc o ho h8 hne => ?_, fun K hK h8 => ?_, fun t ht K hK h8 => ?_⟩
  · have hv := nodeAt_valSc (s := s) H.ksFit (hcl c hc) ho
    have hc' := hcl c hc
    exact keep _ (by unfold Aligned; rw [hv]; omega) (ksOff _ (by rw [hv]; omega) (by rw [hv]; omega))
      (by
        intro k hk
        have := hne k hk
        have := hoff k hk
        rw [hv, hA k hk]
        omega)
  · have hv : (wa (L.ksb s) K).val = (L.ksb s).val + K.val := by rw [wa_valm]; omega
    exact keep _ (by unfold Aligned; rw [hv]; omega) (ksOff _ (by rw [hv]; omega) (by rw [hv]; omega))
      (by intro k hk; rw [hv, hA k hk]; omega)
  · have hT := H.core.tcbs t ht
    have hfit := hT.fits
    have hal := hT.align
    have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; omega
    have hks := H.tcb_ks ht
    unfold ksSizeA at hks
    refine keep _ (by unfold Aligned; rw [hv]; omega) (fun hfb => ?_) (by intro k hk; have hklt := hoff k hk; rw [hv, hA k hk]; omega)
    have := H.scp.th_out hfb ((H.thT t).2 ht)
    simp only [ObjKindA.size] at this
    omega

theorem SchedSRN.keepW {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {W : U64 → Prop} (hw : WritesIn st s s' W) {o0 : U64} (ho0 : o0.val < 4288)
    (hW : ∀ b, W b → ScFootA Z.C m σ b ∨ b = L.nodeAt s (L.cpu s) o0) :
    (∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ o0.val →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o)) ∧
    (∀ K : U64, K.val < 223488 → K.val % 8 = 0 → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K)) ∧
    (∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 → L.mem s' (wa t K) = L.mem s (wa t K)) := by
  obtain ⟨hn, hg, ht⟩ := H.keepNodeWordsA (Offsets := fun o => o = o0) hw
    (fun o e => e.symm ▸ ho0) (fun b hb => (hW b hb).imp id fun e => ⟨o0, rfl, e⟩)
  exact ⟨fun c hc o ho h8 he => hn c hc o ho h8 (fun k ek => by rw [ek]; exact he), hg, ht⟩

/-- **The frame of the sporadic unblock** (gen 5): FL4 writes in the SC footprint and the current core's `REPROGRAM`
word; the spec keeps every object but the SCs, the action, the queues and the clock. -/
structure UnbFrA (Z : XSetsA) (m : Fl4SpecA64.McState) (s s' : S) (σ σ' : Fl4SpecA64.State Unit) : Prop where
  wr : WritesIn st s s' (fun b => ScFootA Z.C m σ b ∨ b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM)
  obj : ∀ q o, σ.kheap q = some o → (∀ y n, o ≠ .schedContext y n) → σ'.kheap q = some o
  act : σ'.schedulerAction = σ.schedulerAction
  rq : σ'.readyQueues = σ.readyQueues
  rel : σ'.releaseQueue = σ.releaseQueue
  time : σ'.curTime = σ.curTime
  cur : σ'.curThread = σ.curThread
  /-- (gen 10) The SC objects keep their sizes (`SSzA`, for `MFrA`). -/
  sz : SSzA σ σ'

theorem UnbFrA.refl (Z : XSetsA) (m : Fl4SpecA64.McState) (s : S) (σ : Fl4SpecA64.State Unit) :
    UnbFrA (st := st) Z m s s σ σ :=
  ⟨WritesIn.refl _ _, fun _ _ h _ => h, rfl, rfl, rfl, rfl, rfl, SSzA.refl σ⟩

/-- The current core's `REPROGRAM` word is aligned and off the SC footprint. -/
theorem SchedSRN.reprA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) :
    Aligned (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ∧
      ∀ a, ScFootA Z.C m σ a → a.val ≠ (L.nodeAt s (L.cpu s) layout.node.REPROGRAM).val := by
  obtain ⟨nn, -, hn, hcs⟩ := H.csN
  have hcp : (L.cpu s).val < 128 := by have := (hcs _).1 H.sch.cpuCs; omega
  have hf := H.ksFit
  have hkb := H.ksb_al
  have hr : layout.node.REPROGRAM = 56#u64 := by unfold layout.node.REPROGRAM; rfl
  have hv : (L.nodeAt s (L.cpu s) layout.node.REPROGRAM).val = (L.ksb s).val + 223488 + (L.cpu s).val * 4288 + 56 := by
    rw [nodeAt_valSc (o := layout.node.REPROGRAM) hf hcp (by rw [hr]; simp), hr]; simp
  unfold ksSizeA at hf
  refine ⟨by unfold Aligned; rw [hv]; omega, fun a ha => ?_⟩
  have := H.scp.ks_out ha
  unfold ksSizeA at this
  rw [hv]; omega

/-- **`unblock_check` on `SchedSRA`** (ruling 23:14Z gen-5 item 1; gen 4's `unblock_check_refinesA` lifted): the
single outcome of `refill_unblock_check`, `SchedSRA` after, the frame `UnbFrA`. -/
theorem SchedSRA.unblock_checkA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (ha : Fl4SpecA64.scActive x = true)
    (hnr : Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd x) = true → x.scPeriod ≠ 0 →
      ∀ u ∈ σ.releaseQueue, ∀ y, σ.kheap u = some (.tcb y) → y.tcbSchedContext ≠ some (scNameA m sc)) :
    sporadic.unblock_check st s sc ⦃ s' => ∃ σ', Fl4SpecA64.refillUnblockCheck (Z := Unit) (scNameA m sc) σ =
      ({((), σ')}, False) ∧ SchedSRA st Z m κ s' σ' ∧ UnbFrA (st := st) Z m s s' σ σ' ⦄ := by
  obtain ⟨hal, hout⟩ := H.reprA
  refine WP.spec_mono (unblock_check_refinesA H.scr H.scp hc hk ha H.sch.time hal hout) ?_
  rintro s' ⟨σ', hsp, hS, hP, hw, hcc, ⟨e1, e2⟩ | ⟨y, -, rfl, hrep⟩⟩
  · rw [e1] at hsp; rw [e2]; exact ⟨σ, hsp, H, UnbFrA.refl Z m s σ⟩
  obtain ⟨hI', hR'⟩ := unblock_invA H.inv H.rd hk ha hnr (r := ()) (by rw [hsp]; exact Set.mem_singleton _)
  have hw' : WritesIn st s s' (fun b => ScFootA Z.C m σ b ∨ b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) :=
    hw.mono fun b hb => hb.imp (fun h => ⟨sc, hc, x, n, hk, h⟩) id
  have hr56 : layout.node.REPROGRAM.val = 56 := by unfold layout.node.REPROGRAM; rfl
  obtain ⟨nK, gK, tK⟩ := H.keepW hw' (by rw [hr56]; omega) (fun b hb => hb)
  have hne : ∀ q o, σ.kheap q = some o → (∀ y n, o ≠ .schedContext y n) → q ≠ scNameA m sc :=
    fun q o hq ho e => by rw [e, hk] at hq; cases hq; exact ho x n rfl
  have hobj : ∀ q o, σ.kheap q = some o → (∀ y n, o ≠ .schedContext y n) →
      (({ updKSc σ (scNameA m sc) (.schedContext y n) with reprogramTimer := true } :
        Fl4SpecA64.State Unit)).kheap q = some o :=
    fun q o hq ho => by simp [updKSc, hne q o hq ho, hq]
  have tw : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64 ∨ K = 3592#u64 ∨
      K = 3480#u64 ∨ K = 3488#u64) → L.mem s' (wa t K) = L.mem s (wa t K) := fun t ht K hK =>
    tK t ht K (by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hcore : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    H.core.agree hw.1 (fun u hu => ⟨tw u hu 3480#u64 (by simp), tw u hu 3488#u64 (by simp)⟩)
      (fun c hc o h1 h2 h3 => nK c hc o h1 h2 (by rw [hr56]; omega)) (fun u hu => tw u hu 3592#u64 (by simp))
      (fun u hu => tw u hu 3520#u64 (by simp)) (fun u hu => tw u hu 3448#u64 (by simp))
  have hkt : ∀ q u, σ.kheap q = some (.tcb u) →
      (({ updKSc σ (scNameA m sc) (.schedContext y n) with reprogramTimer := true } :
        Fl4SpecA64.State Unit)).kheap q = some (.tcb u) := fun q u hq => hobj q _ hq (fun _ _ h => by cases h)
  refine ⟨_, hsp, ?_, ⟨hw', hobj, rfl, rfl, rfl, rfl, rfl, SSzA.of_upd hk rfl⟩⟩
  refine H.rebuildS (Q' := Z.Q) hw.1 hw.2.1 (fun c hc o h1 h2 h3 h4 => nK c hc o (by omega) h2 (by rw [hr56]; exact h4))
    (fun K hK => gK K (by rcases hK with rfl | rfl <;> simp) (by rcases hK with rfl | rfl <;> simp))
    (fun t ht K hK => tw t ht K (by rcases hK with h | h | h | h <;> simp [h])) hS hP
    (fun t ht u hu => ⟨u, hkt _ u hu, rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by show true = _; rw [hrep]; simp)
    (by
      show σ.schedulerAction = _
      rw [nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION]) (by rw [hr56]; simp [layout.node.SCHED_ACTION])]
      exact H.sch.act)
    H.actOn hR' hI' hcore (fun p hp => H.rest.rq p hp) H.rest.rqDom rfl
    ⟨fun d p u hu => let ⟨w, h1, h2⟩ := H.run.1 d p u hu; ⟨w, hkt _ w h1, h2⟩,
      fun u hu => let ⟨w, h1, h2⟩ := H.run.2 u hu; ⟨w, hkt _ w h1, h2⟩⟩
    (fun c' hc' => by
      by_cases e : c' = sc
      · rw [e]; exact hcc
      obtain ⟨y', k, hky, hy⟩ := H.scr.sc c' hc'
      have h16 := hy.hdr (K := 16#u64) (by simp) (by simp)
      have hcE : scCoreA c' = scWA c' 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
      refine hw.mem_eq (H.scCoreFoot hc').1 (fun hb => hb.elim (fun ho => ?_) (fun eb => ?_))
      · rw [hcE] at ho; exact H.scp.disj c' hc' sc hc e y' k x n hky hk _ (hy.in_obj h16.2) ho
      · exact hout _ (H.scCoreFoot hc').2 (by rw [eb]))

end

end

end Fl4ProofsA64.P3.Sched
