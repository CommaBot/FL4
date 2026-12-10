/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: the budget check with budget left, and the two events that need nothing else**
(`.interrupt` on a non-signal line, `.hypervisorEvent`).

The charging branch of `checkBudget` (`chargeBudget`, `endTimeslice`, `postpone`) is not covered here. Premises, single-state, on the state after
`updateTimeStamp`: [S] `BudgetOkX` (the current context is readable and its head refill covers the consumed time); for `.hypervisorEvent` also
[S] the domain has not expired (so the thread is not restarted); [S] `IrqOkX` for the delivered line. No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfTopIrqX
import Fl4Proofs.P4.ConfTopKernelX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- [S] The current context is readable and has budget for the consumed time. -/
def BudgetOkX (aag : PASX L) (σ : State DetExt) : Prop :=
  aag.canRead σ.curSc ∧ readScRefillSufficient σ.curSc σ.consumedTime σ = some true

theorem BudgetOkX.transfer {aag : PASX L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (h : BudgetOkX aag s) : BudgetOkX aag t := by
  have hc : s.curSc = t.curSc := hI.curSc (Or.inl h.1)
  have hk : s.kheap s.curSc = t.kheap s.curSc := (hI.states _ h.1).kheap s.curSc rfl
  refine ⟨hc ▸ h.1, ?_⟩
  rw [← hc, ← hI.consumedTime, ← readScRefillSufficient_congr hk]
  exact h.2

/-- **`checkBudget` with budget left** only reads. -/
theorem checkBudget_suffX {σ : State DetExt} (h : readScRefillSufficient σ.curSc σ.consumedTime σ = some true)
    {x : Bool × State DetExt} (hx : x ∈ ((checkBudget : SMonad DetExt Bool) σ).1) :
    x = (!isCurDomainExpired σ, σ) := by
  unfold checkBudget at hx
  obtain ⟨a, ha, h1⟩ := bind_mem hx
  have ea : a = (σ.curSc, σ) := ha
  rw [ea] at h1
  obtain ⟨b, hb, h2⟩ := bind_mem h1
  have eb : b = (σ.consumedTime, σ) := hb
  rw [eb] at h2
  obtain ⟨c, hc, h3⟩ := bind_mem h2
  have hc1 : c ∈ ((NonDet.assertOpt (readScRefillSufficient σ.curSc σ.consumedTime σ) : SMonad DetExt Bool) σ).1 := hc
  rw [h] at hc1
  have ec : c = (true, σ) := hc1
  rw [ec] at h3
  simp only [↓reduceIte] at h3
  obtain ⟨d, hd, h4⟩ := bind_mem h3
  have ed : d = (isCurDomainExpired σ, σ) := hd
  rw [ed] at h4
  exact h4

/-- **`checkBudgetRestart` with budget left in a live domain** only reads and answers `true`. -/
theorem checkBudgetRestart_suffX {σ : State DetExt} (h : readScRefillSufficient σ.curSc σ.consumedTime σ = some true)
    (hd : isCurDomainExpired σ = false) {x : Bool × State DetExt}
    (hx : x ∈ ((checkBudgetRestart : SMonad DetExt Bool) σ).1) : x = (true, σ) := by
  unfold checkBudgetRestart at hx
  obtain ⟨a, ha, h1⟩ := bind_mem hx
  rw [checkBudget_suffX h ha, hd] at h1
  obtain ⟨b, hb, h2⟩ := bind_mem h1
  have eb : b = (σ.curThread, σ) := hb
  rw [eb] at h2
  obtain ⟨c, hc, h3⟩ := bind_mem h2
  unfold getThreadState at hc
  obtain ⟨y, -, ec⟩ := threadGet_memZ hc
  rw [ec] at h3
  obtain ⟨e, he, h4⟩ := bind_mem h3
  rcases when_memS he with ⟨hn, -⟩ | ⟨-, ee⟩
  · exact absurd rfl hn.1
  · rw [ee] at h4
    exact h4

/-- The event stage of an event that cannot be preempted is the event's own run. -/
theorem evStage_liftX {ev : Event} {m : SMonad DetExt Unit} (e : (handleEvent ev : PMonad DetExt Unit) = withoutPreemption m)
    {s : State DetExt} {x : Except Unit Unit × State DetExt} (hx : x ∈ (evStageX ev s).1) :
    ∃ z ∈ (m s).1, x.2 = z.2 := by
  unfold evStageX at hx
  rw [e] at hx
  obtain ⟨r, hr, h1⟩ := bind_mem (m := ExceptT.run (withoutPreemption m : PMonad DetExt Unit)) hx
  obtain ⟨a, s', ha, er⟩ := liftE_mem (m := m) hr
  rw [er] at h1
  have ex : x = (Except.ok a, s') := h1
  exact ⟨(a, s'), ha, by rw [ex]⟩

/-- **The `.interrupt` event** with budget left, on a spurious or non-signal interrupt. -/
theorem interrupt_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hB : BudgetOkX aag (tsF s)) (hok : ∀ irq, gaiRes (tsF s).machineState = some irq → IrqOkX aag (tsF s) irq) :
    ∀ x ∈ (evStageX .interrupt s).1, ∀ y ∈ (evStageX .interrupt t).1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  intro x hx y hy
  have e : (handleEvent .interrupt : PMonad DetExt Unit) = withoutPreemption (do
      updateTimeStamp; let _ ← checkBudget; maybeHandleInterrupt false) := rfl
  obtain ⟨zx, hzx, ex⟩ := evStage_liftX e hx
  obtain ⟨zy, hzy, ey⟩ := evStage_liftX e hy
  obtain ⟨a, ha, h1⟩ := bind_mem hzx
  obtain ⟨b, hb, g1⟩ := bind_mem hzy
  have uab := updateTimeStamp_rrX aag l hI hA ha hb
  rw [uts_mem ha] at h1 uab
  rw [uts_mem hb] at g1 uab
  obtain ⟨hI1, hA1⟩ := uab
  obtain ⟨c, hc, h2⟩ := bind_mem h1
  obtain ⟨d, hd, g2⟩ := bind_mem g1
  rw [checkBudget_suffX hB.2 hc] at h2
  rw [checkBudget_suffX (hB.transfer hI1).2 hd] at g2
  rw [ex, ey]
  exact maybeHandleInterrupt_rrX aag l false hI1 hA1 hok h2 g2

/-- **The `.hypervisorEvent` event** with budget left in a live domain (x86 has no hypervisor fault). -/
theorem hypervisor_rrX (aag : PASX L) (l : L) (ht : HypFaultType) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hB : BudgetOkX aag (tsF s)) (hd : isCurDomainExpired (tsF s) = false) :
    ∀ x ∈ (evStageX (.hypervisorEvent ht) s).1, ∀ y ∈ (evStageX (.hypervisorEvent ht) t).1,
      ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  intro x hx y hy
  have e : (handleEvent (.hypervisorEvent ht) : PMonad DetExt Unit) = withoutPreemption (do
      updateTimeStamp
      let restart ← checkBudgetRestart
      NonDet.when restart <| do
        let thread ← NonDet.gets fun s : State DetExt => s.curThread
        handleHypervisorFault thread ht) := rfl
  obtain ⟨zx, hzx, ex⟩ := evStage_liftX e hx
  obtain ⟨zy, hzy, ey⟩ := evStage_liftX e hy
  obtain ⟨a, ha, h1⟩ := bind_mem hzx
  obtain ⟨b, hb, g1⟩ := bind_mem hzy
  have uab := updateTimeStamp_rrX aag l hI hA ha hb
  rw [uts_mem ha] at h1 uab
  rw [uts_mem hb] at g1 uab
  obtain ⟨hI1, hA1⟩ := uab
  have hdt : isCurDomainExpired (tsF t) = false := by
    have : isCurDomainExpired (tsF s) = isCurDomainExpired (tsF t) := by
      unfold isCurDomainExpired; rw [hI1.domainTime]
    rw [← this]; exact hd
  have fin : ∀ (σ : State DetExt) (z : Unit × State DetExt), BudgetOkX aag σ → isCurDomainExpired σ = false →
      z ∈ ((checkBudgetRestart >>= fun restart => NonDet.when (restart = true) (do
        let thread ← NonDet.gets fun s : State DetExt => s.curThread
        handleHypervisorFault thread ht) : SMonad DetExt Unit) σ).1 → z.2 = σ := by
    intro σ z hB hd hz
    obtain ⟨c, hc, h2⟩ := bind_mem hz
    rw [checkBudgetRestart_suffX hB.2 hd hc] at h2
    rcases when_memS h2 with ⟨-, h3⟩ | ⟨-, e3⟩
    · obtain ⟨d, hd', h4⟩ := bind_mem h3
      have ed : d = (σ.curThread, σ) := hd'
      rw [ed] at h4
      cases ht
      have ez : z = ((), σ) := h4
      rw [ez]
    · rw [e3]
  rw [ex, ey, fin _ _ hB hd h1, fin _ _ (hB.transfer hI1) hdt g1]
  exact ⟨hI1, hA1⟩

end

end Fl4Proofs.P4
