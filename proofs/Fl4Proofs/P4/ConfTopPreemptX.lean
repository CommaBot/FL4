/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: `preemptionPath`** (A64 `ConfPreempt2`): `checkBudget` of a schedulable thread, else the
charge of an active context or the reset of the consumed time, then `maybeHandleInterrupt true`.
Premises, single-state: those of `chargeBudget_rrX`, and [S] `IrqOkX` (a delivered line is readable and not a signal line). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfTopBudgetX3
import Fl4Proofs.P4.ConfPreemptX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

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
    refine ⟨y1, hy1, y2, hy2, ?_⟩
    dsimp only
    rw [if_pos hs]
    exact ⟨c, hc, rfl⟩
  · rw [if_neg hs] at h2
    obtain ⟨c1, hc1, h3⟩ := bind_mem h2
    obtain ⟨c2, hc2, h4⟩ := bind_mem h3
    by_cases ha : c2.1 = true
    · rw [if_pos ha] at h4
      obtain ⟨c3, hc3, h5⟩ := bind_mem h4
      obtain ⟨c4, hc4, hx3⟩ := bind_mem h5
      refine ⟨c4, ?_, hx3⟩
      unfold ppPre
      refine ⟨y1, hy1, y2, hy2, ?_⟩
      dsimp only
      rw [if_neg hs]
      refine ⟨c1, hc1, c2, hc2, ?_⟩
      dsimp only
      rw [if_pos ha]
      exact ⟨c3, hc3, hc4⟩
    · rw [if_neg ha] at h4
      obtain ⟨c3, hc3, hx3⟩ := bind_mem h4
      refine ⟨c3, ?_, hx3⟩
      unfold ppPre
      refine ⟨y1, hy1, y2, hy2, ?_⟩
      dsimp only
      rw [if_neg hs]
      refine ⟨c1, hc1, c2, hc2, ?_⟩
      dsimp only
      rw [if_neg ha]
      exact hc3

/-- **The preemption prefix respects the equivalence** (`checkBudget` of a schedulable thread, else `chargeBudget` of an active context, else the consumed time reset). -/
theorem ppPre_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n))
    (hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt))
    (hctsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc) (hsw : SwOkX aag s)
    (hscr : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    (hpre : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) s).1, NoTimeoutPre true u.2 ∧ PostponePre aag l u.2)
    (hpreT : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) t).1, PostponePre aag l u.2)
    {r r' : Unit × State DetExt} (hr : r ∈ ((ppPre : SMonad DetExt Unit) s).1) (hr' : r' ∈ ((ppPre : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag r.2 r'.2 ∧ AffectsEquivX aag l r.2 r'.2 := by
  have hcs : s.curSc = t.curSc := hI.curSc (Or.inl hp)
  have hkp : s.kheap s.curSc = t.kheap s.curSc := kheap_obsX hI hA (Or.inl hp)
  obtain ⟨xt, hxt'⟩ := hxt
  have hxt_t : t.kheap s.curThread = some (.tcb xt) := by rw [← kheap_obsX hI hA (Or.inl hct)]; exact hxt'
  unfold ppPre at hr hr'
  refine Agree.rrb (P := RRP aag l) (Agree.gets hI.curThread) ?_ r hr r' hr'
  intro ct hc hc' r hr r' hr'
  obtain rfl : ct = s.curThread := (Prod.mk.inj (show (ct, s) = (s.curThread, s) from hc)).1
  refine Agree.rrb (P := RRP aag l) (Agree.gets (f := schedulable s.curThread)
    (schedulable_agreeX hI hct (fun y sc hk hc => by
    have e : y = xt := KernelObject.tcb.inj (Option.some.inj (hk.symm.trans hxt'))
    exact hctsc xt hxt' sc (e ▸ hc)))) ?_ r hr r' hr'
  intro sched hs1 hs1' r hr r' hr'
  by_cases hsc : sched = true
  · rw [if_pos hsc] at hr hr'
    obtain ⟨c, hc, hr2⟩ := bind_mem hr
    obtain ⟨c', hc', hr2'⟩ := bind_mem hr'
    have e : r = ((), c.2) := pure_mem hr2
    have e' : r' = ((), c'.2) := pure_mem hr2'
    obtain ⟨-, hI3, hA3⟩ := checkBudget_rrX aag l hI hA hp hct hSc ⟨xt, hxt'⟩ hctsc hsw hscr hpre hpreT hc hc'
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
      exact chargeBudget_rrX aag l hI hA s.consumedTime false hp hct hSc ⟨xt, hxt'⟩ hctsc hsw hscr
        (fun u hu => ⟨fun h => absurd h (by simp), (hpre u hu).2⟩) hpreT hr hr'
    · rw [if_neg hact] at hr hr'
      rw [(show r = ((), { s with consumedTime := 0 }) from hr), (show r' = ((), { t with consumedTime := 0 }) from hr')]
      exact ⟨hI.consSet 0, hA.consSet 0⟩

/-- **`preemptionPath` respects the equivalence** ([S] `IrqOkX` for the line delivered after the prefix). -/
theorem preemptionPath_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n))
    (hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt))
    (hctsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc) (hsw : SwOkX aag s)
    (hscr : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    (hpre : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) s).1, NoTimeoutPre true u.2 ∧ PostponePre aag l u.2)
    (hpreT : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) t).1, PostponePre aag l u.2)
    (hM : ∀ r ∈ ((ppPre : SMonad DetExt Unit) s).1, ∀ irq, gaiRes r.2.machineState = some irq → IrqOkX aag r.2 irq)
    {x y : Unit × State DetExt} (hx : x ∈ ((preemptionPath : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((preemptionPath : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨r, hr, hx2⟩ := pp_split hx
  obtain ⟨r', hr', hy2⟩ := pp_split hy
  obtain ⟨hI1, hA1⟩ := ppPre_rrX aag l hI hA hp hct hSc hxt hctsc hsw hscr hpre hpreT hr hr'
  exact maybeHandleInterrupt_rrX aag l true hI1 hA1 (hM r hr) hx2 hy2

end

end Fl4Proofs.P4
