import Fl4ProofsA64.P3.ScCheckA
import Fl4ProofsA64.P3.ScSchedA

/-! The exact abstract refill updates used by local ConfigureFlags.
The initial refill starts at the view's current time.
-/

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec

noncomputable section

/-- The refills `refill_new` leaves: the budget now, and an empty tail for a
round-robin SC. -/
def cfgNewRefillsA (now b per : Ticks) : List Refill :=
  if per = 0 then [{ rTime := now, rAmount := b }, { rTime := now, rAmount := 0 }]
  else [{ rTime := now, rAmount := b }]

/-- The SC after `refill_new`. -/
def cfgNewScA (x : SchedContext) (now : Ticks) (mr : Nat) (b per : Ticks) : SchedContext :=
  { x with scPeriod := per, scBudget := b, scRefillMax := mr, scRefills := cfgNewRefillsA now b per }

theorem cfgRefillNew_eqA {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (mr : Nat) (b per : Ticks) :
    refillNew (Z := Unit) p mr b per σ = ({((), updKSc σ p (.schedContext (cfgNewScA x σ.curTime mr b per) n))}, False) := by
  have k : ∀ (z : SchedContext) (σ' : State Unit), (updKSc σ' p (.schedContext z n)).kheap p = some (.schedContext z n) :=
    fun z σ' => updKSc_same σ' p (.schedContext z n)
  unfold refillNew
  rw [nd_gets_bindSc, nd_bind_oneSc (updateSchedContext_eqA hk _), nd_bind_oneSc (updateSchedContext_eqA (k _ _) _),
    nd_bind_oneSc (updateSchedContext_eqA (k _ _) _), nd_pure_bindSc, nd_bind_oneSc (updateSchedContext_eqA (k _ _) _)]
  simp only [updKSc_updKSc]
  unfold maybeAddEmptyTail
  rw [nd_bind_oneSc (isRoundRobin_eqA (k _ _))]
  unfold NonDet.when
  by_cases hp : per = 0
  · simp only [scRefillsUpdate, scRefillMaxUpdate, scBudgetUpdate, scPeriodUpdate, hp, decide_true, ↓reduceIte]
    rw [nd_bind_oneSc (getRefillHead_eqA (k _ _) (by simp)), nd_pure_bindSc, refillAddTail_eqA (k _ _), updKSc_updKSc]
    simp [cfgNewScA, cfgNewRefillsA, refillHd, Fl4SpecA64.the, hp]
  · simp only [scRefillsUpdate, scRefillMaxUpdate, scBudgetUpdate, scPeriodUpdate, hp, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    unfold cfgNewScA cfgNewRefillsA
    rw [if_neg hp]
    rfl

/-- The head refill after `refill_update`'s move to the current time (spec). -/
def cfgUpdateHeadA (H : Refill) (now : Ticks) : Refill := if refillReady now H = true then { H with rTime := now } else H

theorem cfgUpdateHeadA_amount (H : Refill) (now : Ticks) : (cfgUpdateHeadA H now).rAmount = H.rAmount := by
  unfold cfgUpdateHeadA; split <;> rfl

/-- The ring after `refill_update`, from the (moved) head. -/
def cfgUpdateListA (H : Refill) (np nb : Ticks) : List Refill :=
  if nb ≤ H.rAmount then
    (if np = 0 then [{ H with rAmount := nb }, { rTime := H.rTime, rAmount := 0 }] else [{ H with rAmount := nb }])
  else [H, { rTime := H.rTime + np, rAmount := nb - H.rAmount }]

/-- `refill_update` on the spec's list. -/
def cfgUpdatedRefillsA (H : Refill) (now np nb : Ticks) : List Refill := cfgUpdateListA (cfgUpdateHeadA H now) np nb

/-- The SC with a new ring and configuration. -/
def cfgUpdateScA (x : SchedContext) (l : List Refill) (np nb : Ticks) (nm : Nat) : SchedContext :=
  { x with scRefills := l, scRefillMax := nm, scPeriod := np, scBudget := nb }

/-- The SC after `refill_update`. -/
def cfgUpdatedScA (x : SchedContext) (now np nb : Ticks) (nm : Nat) : SchedContext :=
  cfgUpdateScA x (cfgUpdatedRefillsA (refillHd x) now np nb) np nb nm

theorem cfgRefillUpdate_eqA {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (np nb : Ticks) (nm : Nat) :
    refillUpdate (Z := Unit) p np nb nm σ = ({((), updKSc σ p (.schedContext (cfgUpdatedScA x σ.curTime np nb nm) n))}, False) := by
  have k : ∀ (z : SchedContext) (σ' : State Unit), (updKSc σ' p (.schedContext z n)).kheap p = some (.schedContext z n) :=
    fun z σ' => updKSc_same σ' p (.schedContext z n)
  have hne : ∀ y : SchedContext, ∀ r : Refill, y.scRefills = [r] → y.scRefills ≠ [] := fun y r h => by simp [h]
  -- the rest, once the head is known
  have tail : ∀ (H : Refill) (σ1 : State Unit) (y : SchedContext),
      σ1.kheap p = some (.schedContext y n) → y.scRefills = [H] → y.scPeriod = np →
      σ1 = updKSc σ p (.schedContext (cfgUpdateScA x [H] np nb nm) n) →
      (do
        let head ← getRefillHead (Z := Unit) p
        if nb ≤ head.rAmount
        then do
          updateRefillHd p fun refill => { refill with rAmount := nb }
          maybeAddEmptyTail p
        else do
          let unused ← pure (nb - head.rAmount)
          let new ← pure { rTime := head.rTime + np, rAmount := unused : Refill }
          refillAddTail p new) σ1 = ({((), updKSc σ p (.schedContext (cfgUpdateScA x (cfgUpdateListA H np nb) np nb nm) n))}, False) := by
    intro H σ1 y hy hyr hyp e1
    subst e1
    have ey : y = cfgUpdateScA x [H] np nb nm := by
      simp only [updKSc_same, Option.some.injEq, KernelObject.schedContext.injEq] at hy
      exact hy.1.symm
    subst ey
    have hd : refillHd (cfgUpdateScA x [H] np nb nm) = H := rfl
    rw [nd_bind_oneSc (getRefillHead_eqA hy (hne _ H hyr)), hd]
    unfold cfgUpdateListA
    by_cases hb : nb ≤ H.rAmount
    · rw [if_pos hb, if_pos hb, nd_bind_oneSc (updateRefillHd_eqA hy _)]
      unfold maybeAddEmptyTail
      rw [nd_bind_oneSc (isRoundRobin_eqA (k _ _))]
      unfold Fl4Spec.NonDet.when
      by_cases hp : np = 0
      · rw [if_pos hp]
        split
        · rw [nd_bind_oneSc (getRefillHead_eqA (k _ _) (by simp [cfgUpdateScA])), nd_pure_bindSc,
            refillAddTail_eqA (k _ _), updKSc_updKSc, updKSc_updKSc]
          rfl
        · rename_i hp0; exact absurd (decide_eq_true hp) hp0
      · rw [if_neg hp]
        split
        · rename_i hp0; exact absurd (of_decide_eq_true hp0) hp
        · rw [updKSc_updKSc]; rfl
    · rw [if_neg hb, if_neg hb, nd_pure_bindSc, nd_pure_bindSc, refillAddTail_eqA hy, updKSc_updKSc]
      rfl
  unfold refillUpdate
  rw [nd_bind_oneSc (updateSchedContext_eqA hk _), nd_bind_oneSc (updateSchedContext_eqA (k _ _) _),
    nd_bind_oneSc (updateSchedContext_eqA (k _ _) _), nd_bind_oneSc (updateSchedContext_eqA (k _ _) _)]
  simp only [updKSc_updKSc]
  rw [nd_bind_oneSc (getScRefillReady_eqA (k _ _) (hne _ (refillHd x) rfl))]
  unfold cfgUpdatedScA cfgUpdatedRefillsA cfgUpdateHeadA Fl4Spec.NonDet.when
  split
  · rename_i h0
    have hr : refillReady σ.curTime (refillHd x) = true := h0
    rw [if_pos hr, nd_bind_assocSc, nd_gets_bindSc, nd_bind_oneSc (updateRefillHd_eqA (k _ _) _), updKSc_updKSc]
    exact tail _ _ _ (k _ _) rfl rfl rfl
  · rename_i h0
    have hr : ¬ refillReady σ.curTime (refillHd x) = true := h0
    rw [if_neg hr, nd_bind_oneSc (show Fl4Spec.NonDet.pure (σ := State Unit) () _ = _ from rfl)]
    exact tail _ _ _ (k _ _) rfl rfl rfl

theorem cfgNewSc_okA (x : SchedContext) (now : Ticks) (mr : Nat) {b : Ticks} (per : Ticks) (hb : MIN_BUDGET ≤ b) :
    (per ≠ 0 → RefOKA (cfgNewScA x now mr b per)) ∧ (per = 0 → RRokA (cfgNewScA x now mr b per)) := by
  have hpos : 0 < b.toNat := by
    have h0 : 0 < MIN_BUDGET := MIN_BUDGET_pos'; rw [BitVec.lt_def] at h0; rw [BitVec.le_def] at hb; omega
  have hlt := b.isLt
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · unfold RefOKA cfgNewScA cfgNewRefillsA; rw [if_neg hp]
    refine ⟨by simp, fun r hr => ?_, by simpa using hlt, by unfold refillHd; exact hb⟩
    simp only [List.mem_singleton] at hr; subst hr; exact hpos
  · unfold RRokA cfgNewScA cfgNewRefillsA; rw [if_pos hp]
    refine ⟨by simp, by simpa using hlt, by unfold refillHd; exact hb⟩

/-- The refills `refill_update` leaves are valid for a periodic SC whose old
head held at least `MIN_BUDGET`, for a budget of at least `MIN_BUDGET`. -/
theorem cfgUpdateSc_okA (x : SchedContext) {H : Refill} (now : Ticks) {np nb : Ticks} (nm : Nat)
    (hH : MIN_BUDGET ≤ H.rAmount) (hb : MIN_BUDGET ≤ nb) (hnp : np ≠ 0) :
    RefOKA (cfgUpdateScA x (cfgUpdatedRefillsA H now np nb) np nb nm) := by
  have hm0 : 0 < MIN_BUDGET := MIN_BUDGET_pos'; rw [BitVec.lt_def] at hm0
  rw [BitVec.le_def] at hH hb
  unfold RefOKA cfgUpdateScA cfgUpdatedRefillsA cfgUpdateListA
  have ha : (cfgUpdateHeadA H now).rAmount = H.rAmount := cfgUpdateHeadA_amount H now
  by_cases hc : nb ≤ (cfgUpdateHeadA H now).rAmount
  · rw [if_pos hc, if_neg hnp]
    refine ⟨by simp, fun r hr => ?_, by simpa using nb.isLt, by unfold refillHd; rw [BitVec.le_def]; exact hb⟩
    simp only [List.mem_singleton] at hr; subst hr; show 0 < nb.toNat; omega
  · rw [if_neg hc]
    have hc' : H.rAmount.toNat < nb.toNat := by rw [← ha]; rw [BitVec.le_def] at hc; omega
    have hsub : (nb - (cfgUpdateHeadA H now).rAmount).toNat = nb.toNat - H.rAmount.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha]; omega), ha]
    refine ⟨by simp, fun r hr => ?_, ?_, by
      unfold refillHd; show MIN_BUDGET ≤ (cfgUpdateHeadA H now).rAmount; rw [BitVec.le_def, ha]; exact hH⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [ha]; omega
      · show 0 < (nb - (cfgUpdateHeadA H now).rAmount).toNat; rw [hsub]; omega
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      show (cfgUpdateHeadA H now).rAmount.toNat + ((nb - (cfgUpdateHeadA H now).rAmount).toNat + 0) < 2 ^ 64
      rw [hsub, ha]; have := nb.isLt; omega

section Concrete

open Aeneas Aeneas.Std Result fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The concrete ring after resetting an SC's refills. -/
def cfgNewRingA (now batch period : U64) : List sporadic.Refill :=
  if period = 0#u64 then [⟨now, batch⟩, ⟨now, 0#u64⟩] else [⟨now, batch⟩]

/-- **FL4's `refill_new`**: writes inside the object, keeps the header words
other than the period, the ring size and the ring indices, and leaves the
ring `cfgNewRingA`. -/
theorem cfg_refill_new_wordsA {s : S} {sc : U64} {n : Nat} (hP : Placed sc (n + Fl4SpecA64.minSchedContextBits)) (m b p : U64)
    (hm2 : 2 ≤ m.val) (hmx : m.val ≤ absMax (n + Fl4SpecA64.minSchedContextBits))
    (hct : Aligned (L.nodeA s layout.node.CUR_TIME) ∧ ¬ ScObjA sc n (L.nodeA s layout.node.CUR_TIME)) :
    sporadic.refill_new st s sc m b p ⦃ s' => WritesIn st s s' (ScObjA sc n) ∧ RefillsWF st s' sc (n + Fl4SpecA64.minSchedContextBits) ∧
      L.rperiod s' sc = p ∧ L.rmax s' sc = m ∧ L.refills s' sc = cfgNewRingA (L.curTime s) b p ∧
      ∀ K : U64, K.val < 96 → K.val % 8 = 0 → K.val ≠ 0 → K.val ≠ 72 → K.val ≠ 80 → K.val ≠ 88 →
        L.mem s' (scWA sc K) = L.mem s (scWA sc K) ⦄ := by
  obtain ⟨h8, hb, hfit⟩ := hP.bounds hm2 hmx
  have hpA : (periodA sc).val = sc.val := by
    rw [periodA_eqS, scWA_val (by change sc.val + 0 < 2^64; omega)]
    simp
  have hmA : (maxA sc).val = sc.val + 72 := by
    rw [maxA_eqS, scWA_val (by change sc.val + 72 < 2^64; omega)]
    rfl
  have hhA : (headA sc).val = sc.val + 80 := by
    rw [headA_eqS, scWA_val (by change sc.val + 80 < 2^64; omega)]
    rfl
  have htA : (tailA sc).val = sc.val + 88 := by
    rw [tailA_eqS, scWA_val (by change sc.val + 88 < 2^64; omega)]
    rfl
  let RW : U64 → Prop := fun a => ScObjA sc n a ∧ ¬ ∃ K : U64, K.val < 96 ∧ K.val % 8 = 0 ∧ K.val ≠ 0 ∧
    K.val ≠ 72 ∧ K.val ≠ 80 ∧ K.val ≠ 88 ∧ a = scWA sc K
  have hRW : ∀ a : U64, sc.val ≤ a.val → a.val < sc.val + 96 + 16 * m.val →
      (a.val = sc.val ∨ a.val = sc.val + 72 ∨ a.val = sc.val + 80 ∨ a.val = sc.val + 88 ∨ sc.val + 96 ≤ a.val) →
      RW a := by
    intro a h1 h2 h3
    refine ⟨⟨h1, by omega⟩, ?_⟩
    rintro ⟨K, hK, -, h0, h72, h80, h88, rfl⟩
    rw [scWA_val (by omega)] at h3; omega
  have wH : ∀ {s0 : S} {a v : U64}, (a = periodA sc ∨ a = maxA sc ∨ a = headA sc ∨ a = tailA sc) →
      WritesIn st s0 (L.wr s0 a v) RW := by
    intro s0 a v ha
    have hv : a.val = sc.val ∨ a.val = sc.val + 72 ∨ a.val = sc.val + 80 ∨ a.val = sc.val + 88 := by
      rcases ha with rfl | rfl | rfl | rfl <;> omega
    have hal : Aligned a := by unfold Aligned; rcases hv with h | h | h | h <;> rw [h] <;> omega
    refine (writesIn_wr hal).mono fun b' hb' => ?_
    subst hb'; exact hRW _ (by omega) (by omega) (by omega)
  have wR : ∀ {s0 s1 : S} {k : Nat}, L.rmax s0 sc = m → RingAtA st s0 s1 sc k → WritesIn st s0 s1 RW := by
    intro s0 s1 k hm h
    refine h.w.mono fun b' hb' => ?_
    rcases hb' with rfl | rfl | ⟨h1, h2⟩
    · exact hRW _ (by omega) (by omega) (by omega)
    · exact hRW _ (by omega) (by omega) (by omega)
    · rw [hm] at h2; exact hRW _ (by omega) h2 (by omega)
  have hfin : ∀ {s' : S}, WritesIn st s s' RW → WritesIn st s s' (ScObjA sc n) ∧
      ∀ K : U64, K.val < 96 → K.val % 8 = 0 → K.val ≠ 0 → K.val ≠ 72 → K.val ≠ 80 → K.val ≠ 88 →
        L.mem s' (scWA sc K) = L.mem s (scWA sc K) := by
    intro s' hw
    refine ⟨hw.mono fun _ h => h.1, fun K h1 h2 h3 h4 h5 h6 => hw.mem_eq ?_ fun h => h.2 ⟨K, h1, h2, h3, h4, h5, h6, rfl⟩⟩
    unfold Aligned; rw [scWA_val (by omega)]; omega
  have hctRW : ¬ RW (L.nodeA s layout.node.CUR_TIME) := fun h => hct.2 h.1
  unfold sporadic.refill_new
  step with obj.Sc.set_period.spec as ⟨s1, s1_post⟩
  step with obj.Sc.set_refill_head.spec as ⟨s2, s2_post⟩
  step with obj.Sc.set_refill_tail.spec as ⟨s3, s3_post⟩
  step with obj.Sc.set_refill_max.spec as ⟨s4, s4_post⟩
  have hW4 : RefillsWF st s4 sc (n + Fl4SpecA64.minSchedContextBits) := by subst s4_post s3_post s2_post; exact RefillsWF.reset hP (by simpa using hm2) hmx
  have hh4 : L.rhead s4 sc = 0#u64 := by
    subst s4_post s3_post s2_post; rw [rhead_wr_max h8, rhead_wr_tail h8, rhead_wr_head h8]
  have hm4 : L.rmax s4 sc = m := by subst s4_post; rw [rmax_wr_max h8]
  have hp4 : L.rperiod s4 sc = p := by
    subst s4_post s3_post s2_post s1_post; rw [rperiod_wr_max h8, rperiod_wr_tail h8, rperiod_wr_head h8,
      rperiod_wr_period h8]
  have hs4 : L.size s4 sc = 1 := by
    subst s4_post s3_post s2_post
    simp only [LawfulStore.size, rhead_wr_max h8, rhead_wr_tail h8, rhead_wr_head h8,
      rtail_wr_max h8, rtail_wr_tail h8]; simp [ringN]
  have hw4 : WritesIn st s s4 RW := by
    have w1 : WritesIn st s s1 RW := by rw [s1_post]; exact wH (Or.inl rfl)
    have w2 : WritesIn st s1 s2 RW := by rw [s2_post]; exact wH (Or.inr (Or.inr (Or.inl rfl)))
    have w3 : WritesIn st s2 s3 RW := by rw [s3_post]; exact wH (Or.inr (Or.inr (Or.inr rfl)))
    have w4 : WritesIn st s3 s4 RW := by rw [s4_post]; exact wH (Or.inr (Or.inl rfl))
    exact WritesIn.trans1 (WritesIn.trans1 (WritesIn.trans1 w1 w2) w3) w4
  have hct4 : L.curTime s4 = L.curTime s := by
    simp only [LawfulStore.curTime]
    rw [show L.nodeA s4 layout.node.CUR_TIME = L.nodeA s layout.node.CUR_TIME by
      simp only [LawfulStore.nodeA, LawfulStore.nodeAt, hw4.1, hw4.2.1]]
    exact hw4.mem_eq hct.1 hctRW
  step with sporadic.cur_time.spec as ⟨now, now_post⟩
  rw [hct4] at now_post
  subst now_post
  have h0 : (0#u64).val < (L.rmax s4 sc).val := by rw [hm4]; simp; omega
  step with sporadic.put.spec as ⟨s5, s5_post⟩
  subst s5_post
  set s5 := L.putS s4 sc 0#u64 ⟨L.curTime s, b⟩ with hs5d
  have h5 : RingAtA st s4 s5 sc n := (RingAtA.refl hW4).putS h0 _
  have hm5 : L.rmax s5 sc = m := h5.mx.trans hm4
  have hrs5 : L.refills s5 sc = [⟨L.curTime s, b⟩] := by
    have hsz : L.size s5 sc = 1 := by rw [hs5d, hW4.size_putS h0, hs4]
    unfold LawfulStore.refills; rw [hsz]
    simp only [List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [LawfulStore.rf, h5.wf.ix_zero, hs5d, rhead_putS h8 (by simp; omega), hh4, refill_putS_same h8]
  have per : ∀ {s' : S}, RingAtA st s4 s' sc n → L.rperiod s' sc = p := by
    intro s' h'
    have := h'.hdr (K := 0#u64) (by simp) (by simp)
    simp only [LawfulStore.rperiod, periodA_eqS] at hp4 ⊢; rw [this]; exact hp4
  unfold sporadic.maybe_add_empty_tail
  step with sporadic.is_round_robin.spec as ⟨rr, rr_post⟩
  rw [per h5] at rr_post
  split
  · rename_i hrr
    have hp0 : p = 0#u64 := by rw [rr_post] at hrr; simpa using hrr
    step with sporadic.head.spec as ⟨r, r_post⟩
    have er : r = ⟨L.curTime s, b⟩ := by rw [r_post, head_eqA h5.wf, hrs5]; rfl
    have hsz5 : L.size s5 sc = 1 := by rw [← refills_lengthA, hrs5]; rfl
    refine WP.spec_mono (add_tail_ringA h5 (by rw [hsz5, h5.mx, hm4]; omega) _) ?_
    rintro s' ⟨h', e'⟩
    obtain ⟨hw, hK⟩ := hfin (WritesIn.trans1 hw4 (wR hm4 h'))
    refine ⟨hw, h'.wf, per h', h'.mx.trans hm4, ?_, hK⟩
    rw [e', hrs5, er]; unfold cfgNewRingA; rw [if_pos hp0]; rfl
  · rename_i hrr
    have hp0 : ¬ p = 0#u64 := by rw [rr_post] at hrr; simpa using hrr
    rw [WP.spec_ok]
    obtain ⟨hw, hK⟩ := hfin (WritesIn.trans1 hw4 (wR hm4 h5))
    refine ⟨hw, h5.wf, per h5, hm5, ?_, hK⟩
    rw [hrs5]; unfold cfgNewRingA; rw [if_neg hp0]

/-- The head refill after `refill_update`'s move to the current time. -/
def cfgUpdateHeadWordA (h : sporadic.Refill) (now : U64) : sporadic.Refill :=
  if h.time ≤ now then ⟨now, h.amount⟩ else h

/-- `refill_update` on the list. -/
def cfgUpdatedRingA (h : sporadic.Refill) (now p b : U64) : List sporadic.Refill :=
  let h' := cfgUpdateHeadWordA h now
  if b ≤ h'.amount then
    (if p = 0#u64 then [⟨h'.time, b⟩, ⟨h'.time, 0#u64⟩] else [⟨h'.time, b⟩])
  else [h', ⟨core.num.U64.wrapping_add h'.time p, core.num.U64.wrapping_sub b h'.amount⟩]

/-- **FL4's `refill_update`**: writes inside the object, keeps the header
words other than the period, the ring size and the ring indices, and leaves
the ring `cfgUpdatedRingA`. -/
theorem cfg_refill_update_wordsA {s : S} {sc : U64} {n : Nat} (hW : RefillsWF st s sc (n + Fl4SpecA64.minSchedContextBits)) (p b m : U64)
    (hm2 : 2 ≤ m.val) (hmx : m.val ≤ absMax (n + Fl4SpecA64.minSchedContextBits))
    (hct : Aligned (L.nodeA s layout.node.CUR_TIME) ∧ ¬ ScObjA sc n (L.nodeA s layout.node.CUR_TIME)) :
    sporadic.refill_update st s sc p b m ⦃ s' => WritesIn st s s' (ScObjA sc n) ∧ RefillsWF st s' sc (n + Fl4SpecA64.minSchedContextBits) ∧
      L.rperiod s' sc = p ∧ L.rmax s' sc = m ∧
      L.refills s' sc = cfgUpdatedRingA (L.refill s sc (L.rhead s sc)) (L.curTime s) p b ∧
      ∀ K : U64, K.val < 96 → K.val % 8 = 0 → K.val ≠ 0 → K.val ≠ 72 → K.val ≠ 80 → K.val ≠ 88 →
        L.mem s' (scWA sc K) = L.mem s (scWA sc K) ⦄ := by
  have hP := hW.placed
  obtain ⟨h8, hb, hfit⟩ := hP.bounds hm2 hmx
  obtain ⟨-, hpA, hmA, hhA, htA, -⟩ := hW.inside
  have hi0 : sc.val + 96 + 16 * (0#u64).val + 16 ≤ 2 ^ 64 := by simp; omega
  -- the words `refill_update` writes
  let RW : U64 → Prop := fun a => ScObjA sc n a ∧ ¬ ∃ K : U64, K.val < 96 ∧ K.val % 8 = 0 ∧ K.val ≠ 0 ∧
    K.val ≠ 72 ∧ K.val ≠ 80 ∧ K.val ≠ 88 ∧ a = scWA sc K
  have hRW : ∀ a : U64, sc.val ≤ a.val → a.val < sc.val + 96 + 16 * m.val →
      (a.val = sc.val ∨ a.val = sc.val + 72 ∨ a.val = sc.val + 80 ∨ a.val = sc.val + 88 ∨ sc.val + 96 ≤ a.val) →
      RW a := by
    intro a h1 h2 h3
    refine ⟨⟨h1, by omega⟩, ?_⟩
    rintro ⟨K, hK, -, h0, h72, h80, h88, rfl⟩
    rw [scWA_val (by omega)] at h3; omega
  have wH : ∀ {s0 : S} {a v : U64}, (a = periodA sc ∨ a = maxA sc ∨ a = headA sc ∨ a = tailA sc) →
      WritesIn st s0 (L.wr s0 a v) RW := by
    intro s0 a v ha
    have hv : a.val = sc.val ∨ a.val = sc.val + 72 ∨ a.val = sc.val + 80 ∨ a.val = sc.val + 88 := by
      rcases ha with rfl | rfl | rfl | rfl <;> omega
    have hal : Aligned a := by unfold Aligned; rcases hv with h | h | h | h <;> rw [h] <;> omega
    refine (writesIn_wr hal).mono fun b' hb' => ?_
    subst hb'; exact hRW _ (by omega) (by omega) (by omega)
  -- the ring of size `m` from `s0`: slots below `m`
  have wR : ∀ {s0 s1 : S} {k : Nat}, L.rmax s0 sc = m → RingAtA st s0 s1 sc k → WritesIn st s0 s1 RW := by
    intro s0 s1 k hm h
    refine h.w.mono fun b' hb' => ?_
    rcases hb' with rfl | rfl | ⟨h1, h2⟩
    · exact hRW _ (by omega) (by omega) (by omega)
    · exact hRW _ (by omega) (by omega) (by omega)
    · rw [hm] at h2; exact hRW _ (by omega) h2 (by omega)
  have hfin : ∀ {s' : S}, WritesIn st s s' RW → WritesIn st s s' (ScObjA sc n) ∧
      ∀ K : U64, K.val < 96 → K.val % 8 = 0 → K.val ≠ 0 → K.val ≠ 72 → K.val ≠ 80 → K.val ≠ 88 →
        L.mem s' (scWA sc K) = L.mem s (scWA sc K) := by
    intro s' hw
    refine ⟨hw.mono fun _ h => h.1, fun K h1 h2 h3 h4 h5 h6 => hw.mem_eq ?_ fun h => h.2 ⟨K, h1, h2, h3, h4, h5, h6, rfl⟩⟩
    unfold Aligned; rw [scWA_val (by omega)]; omega
  have hctRW : ¬ RW (L.nodeA s layout.node.CUR_TIME) := fun h => hct.2 h.1
  unfold sporadic.refill_update
  step with sporadic.head.spec as ⟨h, h_post⟩
  step with sporadic.put.spec as ⟨s1, s1_post⟩
  step with obj.Sc.set_refill_head.spec as ⟨s2, s2_post⟩
  step with obj.Sc.set_refill_tail.spec as ⟨s3, s3_post⟩
  step with obj.Sc.set_refill_max.spec as ⟨s4, s4_post⟩
  step with obj.Sc.set_period.spec as ⟨s5, s5_post⟩
  have hW4 : RefillsWF st s4 sc (n + Fl4SpecA64.minSchedContextBits) := by subst s4_post s3_post s2_post; exact RefillsWF.reset hP (by simpa using hm2) hmx
  have hW5 : RefillsWF st s5 sc (n + Fl4SpecA64.minSchedContextBits) := by subst s5_post; exact hW4.wr_period
  have hh5 : L.rhead s5 sc = 0#u64 := by
    subst s5_post s4_post s3_post s2_post
    rw [rhead_wr_period h8, rhead_wr_max h8, rhead_wr_tail h8, rhead_wr_head h8]
  have hm5 : L.rmax s5 sc = m := by
    subst s5_post s4_post; rw [rmax_wr_period h8, rmax_wr_max h8]
  have hp5 : L.rperiod s5 sc = p := by subst s5_post; rw [rperiod_wr_period h8]
  have hs5 : L.size s5 sc = 1 := by
    subst s5_post s4_post s3_post s2_post
    simp only [LawfulStore.size, rhead_wr_period h8, rhead_wr_max h8, rhead_wr_tail h8, rhead_wr_head h8,
      rtail_wr_period h8, rtail_wr_max h8, rtail_wr_tail h8]; simp [ringN]
  have hr5 : L.refill s5 sc 0#u64 = h := by
    subst s5_post s4_post s3_post s2_post s1_post
    rw [refill_wr_hdr' h8 hi0 (Or.inl rfl), refill_wr_hdr' h8 hi0 (Or.inr (Or.inl rfl)),
      refill_wr_hdr' h8 hi0 (Or.inr (Or.inr (Or.inr rfl))), refill_wr_hdr' h8 hi0 (Or.inr (Or.inr (Or.inl rfl))),
      refill_putS_same h8]
  have hw5 : WritesIn st s s5 RW := by
    have w1 : WritesIn st s s1 RW := by
      obtain ⟨-, -, -, -, -, hin⟩ := hW.inside
      have h0 : (0#u64).val < (L.rmax s sc).val := by have := hW.min_le; simp at this ⊢; omega
      obtain ⟨e1, e2, -⟩ := hin _ h0
      have a1 : Aligned (rtA sc 0#u64) := by unfold Aligned; rw [e1]; omega
      have a2 : Aligned (raA sc 0#u64) := by unfold Aligned; rw [e2]; omega
      rw [s1_post]
      refine ((writesIn_wr (st := st) (s := s) (v := h.time) a1).trans
        (writesIn_wr (st := st) (s := L.wr s (rtA sc 0#u64) h.time) (v := h.amount) a2)).mono fun b' hb' => ?_
      rcases hb' with rfl | rfl
      · exact hRW _ (by rw [e1]; omega) (by rw [e1]; simp; omega) (by rw [e1]; omega)
      · exact hRW _ (by rw [e2]; omega) (by rw [e2]; simp; omega) (by rw [e2]; omega)
    have w2 : WritesIn st s1 s2 RW := by rw [s2_post]; exact wH (Or.inr (Or.inr (Or.inl rfl)))
    have w3 : WritesIn st s2 s3 RW := by rw [s3_post]; exact wH (Or.inr (Or.inr (Or.inr rfl)))
    have w4 : WritesIn st s3 s4 RW := by rw [s4_post]; exact wH (Or.inr (Or.inl rfl))
    have w5 : WritesIn st s4 s5 RW := by rw [s5_post]; exact wH (Or.inl rfl)
    exact WritesIn.trans1 (WritesIn.trans1 (WritesIn.trans1 (WritesIn.trans1 w1 w2) w3) w4) w5
  have hct5 : L.curTime s5 = L.curTime s := by
    simp only [LawfulStore.curTime]
    rw [show L.nodeA s5 layout.node.CUR_TIME = L.nodeA s layout.node.CUR_TIME by
      simp only [LawfulStore.nodeA, LawfulStore.nodeAt, hw5.1, hw5.2.1]]
    exact hw5.mem_eq hct.1 hctRW
  have hrs5 : L.refills s5 sc = [h] := by
    unfold LawfulStore.refills; rw [hs5]
    simp only [List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [LawfulStore.rf, hW5.ix_zero, hh5, hr5]
  step with sporadic.ready.spec as ⟨rb, rb_post⟩
  rw [hh5, hr5, hct5] at rb_post
  have h0 : (0#u64).val < (L.rmax s5 sc).val := by rw [hm5]; simp; omega
  -- after the move to the current time
  have key : (if rb = true then do
        let now ← sporadic.cur_time st s5
        let r ← sporadic.head st s5 sc
        sporadic.set_head st s5 sc { r with time := now }
      else ok s5) ⦃ s6 => RingAtA st s5 s6 sc n ∧ L.refills s6 sc = [cfgUpdateHeadWordA h (L.curTime s)] ⦄ := by
    split
    · rename_i hrb
      step with sporadic.cur_time.spec as ⟨now, now_post⟩
      step with sporadic.head.spec as ⟨r, r_post⟩
      rw [hh5, hr5] at r_post
      refine WP.spec_mono (set_head_ringA (RingAtA.refl hW5) _) ?_
      rintro s6 ⟨h6, e6⟩
      refine ⟨h6, ?_⟩
      rw [e6, hrs5]
      have : h.time ≤ L.curTime s := by rw [rb_post] at hrb; simpa using hrb
      unfold cfgUpdateHeadWordA; rw [if_pos this, now_post, hct5, r_post]; rfl
    · rename_i hrb
      rw [WP.spec_ok]
      refine ⟨RingAtA.refl hW5, ?_⟩
      have : ¬ h.time ≤ L.curTime s := by rw [rb_post] at hrb; simpa using hrb
      rw [hrs5]; unfold cfgUpdateHeadWordA; rw [if_neg this]
  refine WP.spec_bind key ?_
  rintro s6 ⟨h6, e6⟩
  have hW6 := h6.wf
  have hm6 : L.rmax s6 sc = m := h6.mx.trans hm5
  have per : ∀ {s' : S}, RingAtA st s5 s' sc n → L.rperiod s' sc = p := by
    intro s' h'
    have := h'.hdr (K := 0#u64) (by simp) (by simp)
    simp only [LawfulStore.rperiod, periodA_eqS] at hp5 ⊢; rw [this]; exact hp5
  step with sporadic.head.spec as ⟨hd, hd_post⟩
  have ehd : hd = cfgUpdateHeadWordA h (L.curTime s) := by
    rw [hd_post, head_eqA hW6, e6]; rfl
  split
  · rename_i hge
    refine WP.spec_bind (set_head_ringA h6 _) ?_
    rintro s7 ⟨h7, e7⟩
    rw [e6] at e7
    simp only [List.tail_cons] at e7
    have hsz7 : L.size s7 sc = 1 := by rw [← refills_lengthA, e7]; rfl
    unfold sporadic.maybe_add_empty_tail
    step with sporadic.is_round_robin.spec as ⟨rr, rr_post⟩
    rw [per h7] at rr_post
    split
    · rename_i hrr
      have hp0 : p = 0#u64 := by rw [rr_post] at hrr; simpa using hrr
      step with sporadic.head.spec as ⟨r, r_post⟩
      have er : r = ⟨hd.time, b⟩ := by rw [r_post, head_eqA h7.wf, e7]; rfl
      refine WP.spec_mono (add_tail_ringA h7 (by rw [hsz7, h7.mx, hm5]; omega) _) ?_
      rintro s' ⟨h', e'⟩
      obtain ⟨hw, hK⟩ := hfin (WritesIn.trans1 hw5 (wR hm5 h'))
      refine ⟨hw, h'.wf, per h', h'.mx.trans hm5, ?_, hK⟩
      rw [e', e7, er, ← h_post]
      unfold cfgUpdatedRingA; rw [← ehd, if_pos hge, if_pos hp0]; rfl
    · rename_i hrr
      have hp0 : ¬ p = 0#u64 := by rw [rr_post] at hrr; simpa using hrr
      rw [WP.spec_ok]
      obtain ⟨hw, hK⟩ := hfin (WritesIn.trans1 hw5 (wR hm5 h7))
      refine ⟨hw, h7.wf, per h7, h7.mx.trans hm5, ?_, hK⟩
      rw [e7, ← h_post]
      unfold cfgUpdatedRingA; rw [← ehd, if_pos hge, if_neg hp0]
  · rename_i hlt
    simp only [lift, bind_ok]
    step as ⟨i1, i1_post⟩
    have hlt' : hd.amount.val < b.val := by simp only [ge_iff_le, UScalar.le_equiv, not_le] at hlt; exact hlt
    have ei1 : i1 = core.num.U64.wrapping_sub b hd.amount :=
      UScalar.eq_of_val_eq (by rw [wsub_val (by omega)]; omega)
    have hsz6 : L.size s6 sc = 1 := by rw [← refills_lengthA, e6]; rfl
    refine WP.spec_mono (add_tail_ringA h6 (by rw [hsz6, hm6]; omega) _) ?_
    rintro s' ⟨h', e'⟩
    obtain ⟨hw, hK⟩ := hfin (WritesIn.trans1 hw5 (wR hm5 h'))
    refine ⟨hw, h'.wf, per h', h'.mx.trans hm5, ?_, hK⟩
    rw [e', e6, ei1, ← h_post]
    unfold cfgUpdatedRingA; rw [← ehd, if_neg (fun h' => hlt h')]; rfl

end Concrete

end

end Fl4ProofsA64.P3.Sched
