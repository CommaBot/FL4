/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1e (2/2): the preemption point** (l4v `preemption_point_reads_respects`;
port of `Fl4ProofsA64/P4/ConfInvPreempt.lean`, second half).

`preemptionPoint` counts a work unit and asks `workUnitsLimitReached`; the work-unit counter is compared by `ReadsEquivX`, so both runs take
the same branch. The checking branch runs `updateTimeStamp` (a function of compared counters, `ConfPreemptX1`), `getActiveIRQ` (the oracle at
`irqState + 1` and the IRQ masks: compared), the domain-expiry test and reads the running scheduling context's `active` flag and refill. Each
decision is the same in both runs, so both runs throw together or return together, in `ReadsEquivX`/`AffectsEquivX` states.

**Named premise `[P]`**: the running scheduling context is readable (`aag.canRead s.curSc`): the subject runs on its own SC. No `sorry`.
-/
import Fl4Proofs.P4.ConfPreemptX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-! ### The checking branch -/

theorem readScActive_congr {p : ObjRef} {s t : State DetExt} (h : s.kheap p = t.kheap p) : readScActive p s = readScActive p t := by
  unfold readScActive readSchedContext readObject
  rcases hk : t.kheap p with _ | ko
  · simp [bind, ReaderT.bind, h, hk]
  · cases ko <;> simp [bind, ReaderT.bind, h, hk, Lookup.oreturn, Lookup.ofail]

theorem readScRefillSufficient_congr {p : ObjRef} {u : Ticks} {s t : State DetExt} (h : s.kheap p = t.kheap p) :
    readScRefillSufficient p u s = readScRefillSufficient p u t := by
  unfold readScRefillSufficient readRefillHead readSchedContext readObject
  rcases hk : t.kheap p with _ | ko
  · simp [bind, ReaderT.bind, h, hk]
  · cases ko <;> simp [bind, ReaderT.bind, h, hk, Lookup.oreturn, Lookup.ofail, Lookup.oassert] <;> split <;> simp [Lookup.ofail, Lookup.oreturn]

/-- The answer of `getActiveIRQ true` as a function of the masks and the IRQ counter. -/
def gaiRes (ms : MachineState) : Option Irq :=
  if ms.irqMasks (irqOracle (ms.irqState + 1)) = true ∨ irqOracle (ms.irqState + 1) = 0xFF ∨
    (true = true ∧ irqOracle (ms.irqState + 1) ∈ nonKernelIRQs) then none
  else some (irqOracle (ms.irqState + 1))

theorem gai_mem {ms ms' : MachineState} {r : Option Irq} (h : (r, ms') ∈ (getActiveIRQ true ms).1) :
    ms' = { ms with irqState := ms.irqState + 1 } ∧ r = gaiRes ms := by
  unfold getActiveIRQ at h
  obtain ⟨y1, hy1, h1⟩ := h
  have e1 : y1 = (ms.irqMasks, ms) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := h1
  have e2 : y2 = ((), { ms with irqState := ms.irqState + 1 }) := hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := h2
  have e3 : y3 = (irqOracle (ms.irqState + 1), { ms with irqState := ms.irqState + 1 }) := hy3
  subst e3
  dsimp only at h3
  by_cases hc : (ms.irqMasks (irqOracle (ms.irqState + 1)) = true ∨ irqOracle (ms.irqState + 1) = 0xFF ∨
    (true = true ∧ irqOracle (ms.irqState + 1) ∈ nonKernelIRQs))
  · rw [if_pos hc] at h3
    have e : (r, ms') = (none, { ms with irqState := ms.irqState + 1 }) := h3
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hg : gaiRes ms = none := by unfold gaiRes; exact if_pos hc
    exact ⟨e2, by rw [hg]; exact e1⟩
  · rw [if_neg hc] at h3
    have e : (r, ms') = (some (irqOracle (ms.irqState + 1)), { ms with irqState := ms.irqState + 1 }) := h3
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hg : gaiRes ms = some (irqOracle (ms.irqState + 1)) := by unfold gaiRes; exact if_neg hc
    exact ⟨e2, by rw [hg]; exact e1⟩

/-- **`preemptionPoint` respects the equivalence** (l4v `preemption_point_reads_respects`): both runs are preempted or neither is; the states stay equivalent. -/
theorem preemptionPoint_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hcur : aag.canRead s.curSc) {x y : Except Unit Unit × State DetExt}
    (hx : x ∈ ((preemptionPoint : PMonad DetExt Unit) s).1) (hy : y ∈ ((preemptionPoint : PMonad DetExt Unit) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold preemptionPoint at hx hy
  rcases bindE_mem hx with ⟨a, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
  swap
  · exact (liftE_err h1).elim
  rcases bindE_mem hy with ⟨b, t1, g1, hy1⟩ | ⟨e, t1, g1, -⟩
  swap
  · exact (liftE_err g1).elim
  have e1 := updateWU_mem (liftE_okD h1)
  have f1 := updateWU_mem (liftE_okD g1)
  obtain ⟨-, es1⟩ := Prod.mk.inj e1
  obtain ⟨-, et1⟩ := Prod.mk.inj f1
  rw [es1] at hx1
  rw [et1] at hy1
  have hwu : s.exst.workUnitsCompletedInternal = t.exst.workUnitsCompletedInternal := hI.workUnits
  have hI1 : ReadsEquivX aag (wuSet s (s.exst.workUnitsCompletedInternal + 1)) (wuSet t (t.exst.workUnitsCompletedInternal + 1)) :=
    hI.wuSet (by rw [hwu])
  have hA1 := hA.wuSet (s.exst.workUnitsCompletedInternal + 1) (t.exst.workUnitsCompletedInternal + 1)
  obtain ⟨bx, hbx, hx2⟩ := orChoiceE_wl hx1
  obtain ⟨by', hby, hy2⟩ := orChoiceE_wl hy1
  have hbb : bx = by' := by
    rw [hbx, hby]
    show decide (workUnitsLimit ≤ s.exst.workUnitsCompletedInternal + 1) = decide (workUnitsLimit ≤ t.exst.workUnitsCompletedInternal + 1)
    rw [hwu]
  subst hbb
  cases bx
  · -- not at the limit: `returnOk ()`
    have ex := returnOkE_mem hx2
    have ey := returnOkE_mem hy2
    rw [ex, ey]
    exact ⟨rfl, hI1, hA1⟩
  · -- the checking branch
    try simp only [↓reduceIte] at hx2 hy2
    rcases bindE_mem hx2 with ⟨u2, s2, h2, hx3⟩ | ⟨e, s2, h2, -⟩
    swap
    · exact (liftE_err h2).elim
    rcases bindE_mem hy2 with ⟨v2, t2, g2, hy3⟩ | ⟨e, t2, g2, -⟩
    swap
    · exact (liftE_err g2).elim
    have e2 := resetWU_mem (liftE_okD h2)
    have f2 := resetWU_mem (liftE_okD g2)
    obtain ⟨-, es2⟩ := Prod.mk.inj e2
    obtain ⟨-, et2⟩ := Prod.mk.inj f2
    rw [es2] at hx3
    rw [et2] at hy3
    have hI2 := hI1.wuSet (rfl : (0 : Word) = 0)
    have hA2 := hA1.wuSet 0 0
    rcases bindE_mem hx3 with ⟨u3, s3, h3, hx4⟩ | ⟨e, s3, h3, -⟩
    swap
    · exact (liftE_err h3).elim
    rcases bindE_mem hy3 with ⟨v3, t3, g3, hy4⟩ | ⟨e, t3, g3, -⟩
    swap
    · exact (liftE_err g3).elim
    have e3 := uts_mem (liftE_okD h3)
    have f3 := uts_mem (liftE_okD g3)
    obtain ⟨-, es3⟩ := Prod.mk.inj e3
    obtain ⟨-, et3⟩ := Prod.mk.inj f3
    rw [es3] at hx4
    rw [et3] at hy4
    have hI3 := hI2.ts
    have hA3 := hA2.ts (by
      unfold tsArgs
      simp only [hI2.timeState, hI2.lastMachineTime, hI2.curTime, hI2.consumedTime, hI2.domainTime])
    -- `getActiveIRQ`
    rcases bindE_mem hx4 with ⟨irq, s4, h4, hx5⟩ | ⟨e, s4, h4, -⟩
    swap
    · exact (liftE_err h4).elim
    rcases bindE_mem hy4 with ⟨irq', t4, g4, hy5⟩ | ⟨e, t4, g4, -⟩
    swap
    · exact (liftE_err g4).elim
    obtain ⟨ms4, hs4, hm4⟩ := doMachineOp_mem (liftE_okD h4)
    obtain ⟨mt4, ht4, hn4⟩ := doMachineOp_mem (liftE_okD g4)
    obtain ⟨hms4, hirq⟩ := gai_mem hm4
    obtain ⟨hmt4, hirq'⟩ := gai_mem hn4
    dsimp only at hs4 ht4 hirq hirq'
    have hgai : irq = irq' := by
      rw [hirq, hirq']
      unfold gaiRes
      rw [hI3.irqMasks, hI3.irqState]
    subst hgai
    have hI4 : ReadsEquivX aag s4 t4 := by
      rw [hs4, ht4, hms4, hmt4]
      exact hI3.irqSet (by rw [hI3.irqState])
    have hA4 : AffectsEquivX aag l s4 t4 := by
      rw [hs4, ht4, hms4, hmt4]
      exact hA3.irqSet _ _
    have hcur4 : aag.canRead s4.curSc := by
      have : s4.curSc = s.curSc := by rw [hs4]; rfl
      rw [this]; exact hcur
    -- the domain-expiry test
    rcases bindE_mem hx5 with ⟨ex, s5, h5, hx6⟩ | ⟨e, s5, h5, -⟩
    swap
    · exact (liftE_err h5).elim
    rcases bindE_mem hy5 with ⟨ex', t5, g5, hy6⟩ | ⟨e, t5, g5, -⟩
    swap
    · exact (liftE_err g5).elim
    obtain ⟨hex, hs5⟩ := liftE_gets h5
    obtain ⟨hex', ht5⟩ := liftE_gets g5
    have hexx : ex = ex' := by
      rw [hex, hex']
      unfold isCurDomainExpired
      rw [hI4.domainTime]
    subst hexx
    rw [hs5] at hx6
    rw [ht5] at hy6
    -- the running scheduling context
    rcases bindE_mem hx6 with ⟨c, s6, h6, hx7⟩ | ⟨e, s6, h6, -⟩
    swap
    · exact (liftE_err h6).elim
    rcases bindE_mem hy6 with ⟨c', t6, g6, hy7⟩ | ⟨e, t6, g6, -⟩
    swap
    · exact (liftE_err g6).elim
    obtain ⟨hc, hs6⟩ := liftE_gets h6
    obtain ⟨hc', ht6⟩ := liftE_gets g6
    have hcc : c = c' := by
      rw [hc, hc']
      exact hI4.curSc (Or.inl hcur4)
    subst hcc
    rw [hs6] at hx7
    rw [ht6] at hy7
    rcases bindE_mem hx7 with ⟨cons, s7, h7, hx8⟩ | ⟨e, s7, h7, -⟩
    swap
    · exact (liftE_err h7).elim
    rcases bindE_mem hy7 with ⟨cons', t7, g7, hy8⟩ | ⟨e, t7, g7, -⟩
    swap
    · exact (liftE_err g7).elim
    obtain ⟨hco, hs7⟩ := liftE_gets h7
    obtain ⟨hco', ht7⟩ := liftE_gets g7
    have hcoo : cons = cons' := by
      rw [hco, hco']
      exact hI4.consumedTime
    subst hcoo
    rw [hs7] at hx8
    rw [ht7] at hy8
    have hkh : s4.kheap c = t4.kheap c := by
      rw [hc]
      exact (hI4.states (aag.objAbs s4.curSc) hcur4).kheap s4.curSc rfl
    rcases bindE_mem hx8 with ⟨act, s8, h8, hx9⟩ | ⟨e, s8, h8, -⟩
    swap
    · exact (liftE_err h8).elim
    rcases bindE_mem hy8 with ⟨act', t8, g8, hy9⟩ | ⟨e, t8, g8, -⟩
    swap
    · exact (liftE_err g8).elim
    obtain ⟨hac, hs8⟩ := getsThe_mem' (liftE_okD h8)
    obtain ⟨hac', ht8⟩ := getsThe_mem' (liftE_okD g8)
    dsimp only at hac hac' hs8 ht8
    have hact : act = act' := by
      have e1 : readScActive c s4 = readScActive c t4 := readScActive_congr hkh
      rw [e1] at hac
      rw [hac] at hac'
      exact Option.some.inj hac'
    subst hact
    rw [hs8] at hx9
    rw [ht8] at hy9
    rcases bindE_mem hx9 with ⟨suf, s9, h9, hx10⟩ | ⟨e, s9, h9, -⟩
    swap
    · exact (liftE_err h9).elim
    rcases bindE_mem hy9 with ⟨suf', t9, g9, hy10⟩ | ⟨e, t9, g9, -⟩
    swap
    · exact (liftE_err g9).elim
    obtain ⟨hsu, hs9⟩ := liftE_gets h9
    obtain ⟨hsu', ht9⟩ := liftE_gets g9
    have hsuu : suf = suf' := by
      rw [hsu, hsu']
      exact readScRefillSufficient_congr hkh
    subst hsuu
    rw [hs9] at hx10
    rw [ht9] at hy10
    unfold NonDetE.whenE at hx10 hy10
    split_ifs at hx10 hy10 with hP
    · rw [throwE_mem hx10, throwE_mem hy10]
      exact ⟨rfl, hI4, hA4⟩
    · rw [returnOkE_mem hx10, returnOkE_mem hy10]
      exact ⟨rfl, hI4, hA4⟩

end

end Fl4Proofs.P4
