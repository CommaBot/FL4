/-
P4 (DESIGN.md §9), confidentiality **C5 Slice B2, `handleYield` and `preemptionPath`** at `Z = DetExt`, on `ConfBudget`.

`handleYield` charges the rest of the head refill (`chargeBudget head.rAmount false`) and then writes `scConsumed` from the values read **before** the charge
(the spec's quirk, mirrored). `preemptionPath` is the preemption branch of the kernel entry: `checkBudget` (schedulable current thread), or `chargeBudget` /
a zero `consumedTime` (otherwise), then `maybeHandleInterrupt true`.

Premises are those of `ConfBudget` (single-state), plus, for `preemptionPath`, `MhiPre` [S] (the premises of `maybeHandleInterrupt_rr` after the prefix; per run, over its
outcomes). `PostponePre` (release queue sorted, readable threads read readable contexts) is per run.
-/
import Fl4ProofsA64.P4.ConfBudget

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- **`handleYield` respects the equivalence.** `hy'` (single-state, over the head refill): the charge of `head.rAmount` leaves a ready, sufficient context. -/
theorem handleYield_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n))
    (hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt))
    (hctsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc) (hsw : SwOk aag s)
    (hscr : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    (hY : ∀ hd, (hd, s) ∈ ((getRefillHead s.curSc : SMonad DetExt Refill) s).1 →
      ∀ u ∈ ((chargeMid hd.rAmount : SMonad DetExt Unit) s).1, PostponePre aag l u.2)
    (hYt : ∀ hd, (hd, s) ∈ ((getRefillHead s.curSc : SMonad DetExt Refill) s).1 →
      ∀ u ∈ ((chargeMid hd.rAmount : SMonad DetExt Unit) t).1, PostponePre aag l u.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((handleYield : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((handleYield : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have hcs : s.curSc = t.curSc := hI.curSc (Or.inl hp)
  have hkp : s.kheap s.curSc = t.kheap s.curSc := kheap_eq_of_obs hI hA (Or.inl hp)
  unfold handleYield at hx hy
  refine Agree.rrb (P := RRP aag l) (Agree.gets hcs) ?_ x hx y hy
  intro a ha ha' x hx y hy
  obtain rfl : a = s.curSc := (Prod.mk.inj (show (a, s) = (s.curSc, s) from ha)).1
  refine Agree.rrb (P := RRP aag l) (Agree.getSchedContext hkp) ?_ x hx y hy
  intro sc hsc hsc' x hx y hy
  refine Agree.rrb (P := RRP aag l) (Agree.gets hI.consumedTime) ?_ x hx y hy
  intro cons hc hc' x hx y hy
  refine Agree.rrb (P := RRP aag l) (Agree.getsThe (f := readRefillHead s.curSc) (readRefillHead_congr hkp)) ?_ x hx y hy
  intro hd hh hh' x hx y hy
  obtain ⟨w, hw, hx2⟩ := bind_mem hx
  obtain ⟨w', hw', hy2⟩ := bind_mem hy
  obtain ⟨hI1, hA1⟩ := chargeBudget_rr aag l hI hA hd.rAmount false hp hct hSc hxt hctsc hsw hscr
    (fun u hu => ⟨fun h => absurd h (by simp), hY hd hh u hu⟩) (fun u hu => hYt hd hh u hu) hw hw'
  obtain ⟨c1, n1, hk1, ex⟩ := updateSchedContext_mem hx2
  obtain ⟨c2, n2, hk2, ey⟩ := updateSchedContext_mem hy2
  have hk := kheap_eq_of_obs hI1 hA1 (Or.inl hp)
  obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj (hk1.symm.trans (hk.trans hk2)))
  rw [ex, ey]
  exact ⟨hI1.write_same _ (fun _ h => KernelObject.noConfusion h), hA1.write_same _ (fun _ h => KernelObject.noConfusion h)⟩

/-- `preemptionPath` before the interrupt handling. -/
def ppPre : SMonad DetExt Unit := do
  let ct ← NonDet.gets fun s : State DetExt => s.curThread
  let sched ← NonDet.gets (schedulable ct)
  if sched then do
    let _ ← checkBudget
    pure ()
  else do
    let csc ← NonDet.gets fun s : State DetExt => s.curSc
    let active ← getScActive csc
    if active
    then do
      let consumed ← NonDet.gets fun s : State DetExt => s.consumedTime
      chargeBudget consumed false
    else NonDet.modify fun s : State DetExt => { s with consumedTime := 0 }

/-- `preemptionPath` is `ppPre` then `maybeHandleInterrupt true`. -/
theorem pp_split {σ : State DetExt} {x : Unit × State DetExt} (h : x ∈ ((preemptionPath : SMonad DetExt Unit) σ).1) :
    ∃ r ∈ ((ppPre : SMonad DetExt Unit) σ).1, x ∈ ((maybeHandleInterrupt true : SMonad DetExt Unit) r.2).1 := by
  unfold preemptionPath at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  dsimp only at h2
  by_cases hs : y2.1 = true
  · rw [if_pos hs] at h2
    obtain ⟨c, hc, hx3⟩ := bind_mem h2
    refine ⟨((), c.2), ?_, hx3⟩
    unfold ppPre
    refine bind_mem' ⟨y1, hy1, bind_mem' ⟨y2, hy2, ?_⟩⟩
    rw [if_pos hs]
    exact bind_mem' ⟨c, hc, rfl⟩
  · rw [if_neg hs] at h2
    obtain ⟨c1, hc1, h3⟩ := bind_mem h2
    obtain ⟨c2, hc2, h4⟩ := bind_mem h3
    by_cases ha : c2.1 = true
    · rw [if_pos ha] at h4
      obtain ⟨c3, hc3, h5⟩ := bind_mem h4
      obtain ⟨c4, hc4, hx3⟩ := bind_mem h5
      refine ⟨c4, ?_, hx3⟩
      unfold ppPre
      refine bind_mem' ⟨y1, hy1, bind_mem' ⟨y2, hy2, ?_⟩⟩
      rw [if_neg hs]
      refine bind_mem' ⟨c1, hc1, bind_mem' ⟨c2, hc2, ?_⟩⟩
      rw [if_pos ha]
      exact bind_mem' ⟨c3, hc3, hc4⟩
    · rw [if_neg ha] at h4
      obtain ⟨c3, hc3, hx3⟩ := bind_mem h4
      refine ⟨c3, ?_, hx3⟩
      unfold ppPre
      refine bind_mem' ⟨y1, hy1, bind_mem' ⟨y2, hy2, ?_⟩⟩
      rw [if_neg hs]
      refine bind_mem' ⟨c1, hc1, bind_mem' ⟨c2, hc2, ?_⟩⟩
      rw [if_neg ha]
      exact hc3

/-- The premises of `maybeHandleInterrupt_rr`, for the pair of states after the preemption prefix. -/
def MhiPre (aag : PASA L) (s t : State DetExt) : Prop :=
  (∀ irq, gaiRes s.machineState = some irq → irq > maxIRQ ∨ aag.canReadIrq irq) ∧
  (∀ irq, gaiRes s.machineState = some irq → irq ≤ maxIRQ → s.interruptStates irq ≠ .irqReserved) ∧
  (∀ irq, gaiRes s.machineState = some irq → irq ≤ maxIRQ → s.interruptStates irq = .irqSignal →
    IrqSigPre aag irq (irqSet s (s.machineState.irqState + 1))) ∧
  (∀ irq, gaiRes s.machineState = some irq → irq ≤ maxIRQ → s.interruptStates irq = .irqSignal →
    IrqSigPre aag irq (irqSet t (t.machineState.irqState + 1)))

/-- **The preemption prefix respects the equivalence** (`checkBudget` of a schedulable thread, else `chargeBudget` of an active context, else the consumed time reset). -/
theorem ppPre_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n))
    (hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt))
    (hctsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc) (hsw : SwOk aag s)
    (hscr : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    (hpre : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) s).1, NoTimeoutPre true u.2 ∧ PostponePre aag l u.2)
    (hpreT : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) t).1, PostponePre aag l u.2)
    {r r' : Unit × State DetExt} (hr : r ∈ ((ppPre : SMonad DetExt Unit) s).1) (hr' : r' ∈ ((ppPre : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag r.2 r'.2 ∧ AffectsEquiv aag l r.2 r'.2 := by
  have hcs : s.curSc = t.curSc := hI.curSc (Or.inl hp)
  have hkp : s.kheap s.curSc = t.kheap s.curSc := kheap_eq_of_obs hI hA (Or.inl hp)
  obtain ⟨xt, hxt'⟩ := hxt
  have hxt_t : t.kheap s.curThread = some (.tcb xt) := by rw [← kheap_eq_of_obs hI hA (Or.inl hct)]; exact hxt'
  unfold ppPre at hr hr'
  refine Agree.rrb (P := RRP aag l) (Agree.gets hI.curThread) ?_ r hr r' hr'
  intro ct hc hc' r hr r' hr'
  obtain rfl : ct = s.curThread := (Prod.mk.inj (show (ct, s) = (s.curThread, s) from hc)).1
  refine Agree.rrb (P := RRP aag l) (Agree.gets (f := schedulable s.curThread)
    (schedulable_agree hI hA hct hxt' hxt_t (hctsc xt hxt'))) ?_ r hr r' hr'
  intro sched hs1 hs1' r hr r' hr'
  by_cases hsc : sched = true
  · rw [if_pos hsc] at hr hr'
    obtain ⟨c, hc, hr2⟩ := bind_mem hr
    obtain ⟨c', hc', hr2'⟩ := bind_mem hr'
    have e : r = ((), c.2) := pure_mem hr2
    have e' : r' = ((), c'.2) := pure_mem hr2'
    obtain ⟨-, hI3, hA3⟩ := checkBudget_rr aag l hI hA hp hct hSc ⟨xt, hxt'⟩ hctsc hsw hscr hpre hpreT hc hc'
    rw [e, e']; exact ⟨hI3, hA3⟩
  · rw [if_neg hsc] at hr hr'
    refine Agree.rrb (P := RRP aag l) (Agree.gets hcs) ?_ r hr r' hr'
    intro csc hc1 hc1' r hr r' hr'
    obtain rfl : csc = s.curSc := (Prod.mk.inj (show (csc, s) = (s.curSc, s) from hc1)).1
    refine Agree.rrb (P := RRP aag l) (Agree.getsThe (f := readScActive s.curSc) (readScActive_congr hkp)) ?_ r hr r' hr'
    intro act ha ha' r hr r' hr'
    by_cases hact : act = true
    · rw [if_pos hact] at hr hr'
      refine Agree.rrb (P := RRP aag l) (Agree.gets hI.consumedTime) ?_ r hr r' hr'
      intro cons hc2 hc2' r hr r' hr'
      obtain rfl : cons = s.consumedTime := (Prod.mk.inj (show (cons, s) = (s.consumedTime, s) from hc2)).1
      exact chargeBudget_rr aag l hI hA s.consumedTime false hp hct hSc ⟨xt, hxt'⟩ hctsc hsw hscr
        (fun u hu => ⟨fun h => absurd h (by simp), (hpre u hu).2⟩) hpreT hr hr'
    · rw [if_neg hact] at hr hr'
      rw [(show r = ((), { s with consumedTime := 0 }) from hr), (show r' = ((), { t with consumedTime := 0 }) from hr')]
      exact ⟨hI.consSet 0, hA.consSet 0⟩

/-- **`preemptionPath` respects the equivalence** (`MhiPre` [S]: the interrupt premises over the outcomes of the preemption prefix, one pair per outcome pair). -/
theorem preemptionPath_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n))
    (hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt))
    (hctsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc) (hsw : SwOk aag s)
    (hscr : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    (hpre : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) s).1, NoTimeoutPre true u.2 ∧ PostponePre aag l u.2)
    (hpreT : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) t).1, PostponePre aag l u.2)
    (hM : ∀ r ∈ ((ppPre : SMonad DetExt Unit) s).1, ∀ r' ∈ ((ppPre : SMonad DetExt Unit) t).1, MhiPre aag r.2 r'.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((preemptionPath : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((preemptionPath : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨r, hr, hx2⟩ := pp_split hx
  obtain ⟨r', hr', hy2⟩ := pp_split hy
  obtain ⟨hI1, hA1⟩ := ppPre_rr aag l hI hA hp hct hSc hxt hctsc hsw hscr hpre hpreT hr hr'
  obtain ⟨h1, h2, h3, h4⟩ := hM r hr r' hr'
  exact maybeHandleInterrupt_rr aag l hI1 hA1 h1 h2 h3 h4 hx2 hy2

end

end Fl4ProofsA64.P4
