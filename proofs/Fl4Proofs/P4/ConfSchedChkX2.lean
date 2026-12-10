/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1: `checkDomainTime` in two runs**.
A silent `rescheduleRequired` is invisible; `SchedRelX` is kept by `rescheduleRequired` and `checkDomainTime`.
Scope hypotheses: `hms`/`hmt` (`PasRefined.domMap`), `DomainsDistinct`; **[S]** `hsw`: the `switchThread` candidate is
readable or silent; `hsc`: the context of a candidate is readable. Port of the A64 `ConfSchedChk`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfSchedChkX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- **A silent `rescheduleRequired`**: invisible to both equivalences, and the action becomes `chooseNewThread`. -/
theorem rescheduleRequired_silentX (aag : PASX L) (l : L) {σ : State DetExt}
    (hp : ∀ p t, σ.kheap p = some (.tcb t) → aag.objAbs p ∈ aag.domainAbs t.tcbDomain) (hd : aag.DomainsDistinct)
    (hs : SilentActX aag l σ) {x : Unit × State DetExt} (hx : x ∈ ((rescheduleRequired : SMonad DetExt Unit) σ).1) :
    SchedEqX aag σ x.2 ∧ AffectsEquivX aag l σ x.2 ∧ x.2.curThread = σ.curThread ∧ x.2.schedulerAction = .chooseNewThread := by
  have act : ∀ u : State DetExt, SchedEqX aag σ u → AffectsEquivX aag l σ u → u.curThread = σ.curThread →
      x.2 = schedUpd u .chooseNewThread →
      SchedEqX aag σ x.2 ∧ AffectsEquivX aag l σ x.2 ∧ x.2.curThread = σ.curThread ∧ x.2.schedulerAction = .chooseNewThread := by
    intro u hS hA hct e
    rw [e]
    exact ⟨hS.trans (SchedEqX.actUpd (SchedEqX.refl aag u) u.schedulerAction .chooseNewThread u.reprogramTimer u.reprogramTimer),
      hA.trans (AffectsEquivX.actUpd (AffectsEquivX.refl aag l u) u.schedulerAction .chooseNewThread u.reprogramTimer
        u.reprogramTimer), hct, rfl⟩
  rcases resched_out hx with e | ⟨p, y, ha, -, hk, e⟩
  · exact act σ (SchedEqX.refl aag σ) (AffectsEquivX.refl aag l σ) rfl e
  · obtain ⟨hr, haf⟩ := silent_domain hp hd hk (hs p ha)
    obtain ⟨hS, hA⟩ := rqMap_silent (σ := σ) (l := l) hr haf y.tcbPriority (tcbSchedEnqueue p)
    exact act _ hS hA rfl e

/-- One `rescheduleRequired` in both runs keeps `SchedRelX`. -/
theorem rescheduleRequired_relX (aag : PASX L) (l : L) {s t : State DetExt} (hR : SchedRelX aag l s t)
    (hms : ∀ p x, s.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain)
    (hmt : ∀ p x, t.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : aag.DomainsDistinct)
    (hsw : ∀ p, s.schedulerAction = .switchThread p → aag.canRead p ∨ SilentX aag l p)
    (hsc : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    {x y : Unit × State DetExt} (hx : x ∈ ((rescheduleRequired : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((rescheduleRequired : SMonad DetExt Unit) t).1) : SchedRelX aag l x.2 y.2 := by
  have silent : SilentActX aag l s → SilentActX aag l t → SchedRelX aag l x.2 y.2 := by
    intro hSs hSt
    obtain ⟨e1, a1, c1, s1⟩ := rescheduleRequired_silentX aag l hms hd hSs hx
    obtain ⟨e2, a2, c2, s2⟩ := rescheduleRequired_silentX aag l hmt hd hSt hy
    exact ⟨(e1.symm.trans hR.eq).trans e2, (a1.symm.trans hR.aff).trans a2, by rw [c1, c2]; exact hR.ct,
      Or.inl (s1.trans s2.symm)⟩
  rcases hR.act with ha | ⟨hSs, hSt⟩
  · by_cases hrd : ∃ p, s.schedulerAction = .switchThread p ∧ aag.canRead p
    · obtain ⟨p, hact, hp⟩ := hrd
      have hI := hR.eq.reads hR.ct ha
      have hs' : SwOkX aag s := fun q hq => by
        rw [hact] at hq
        cases hq
        exact hp
      obtain ⟨hI', hA', -, -, hx1, hy1⟩ := rescheduleRequired_rrX aag l hI hR.aff hs' hsc hx hy
      exact ⟨hI'.sched, hA', hI'.curThread, Or.inl (hx1.trans hy1.symm)⟩
    · refine silent (fun q hq => ?_) (fun q hq => ?_)
      · rcases hsw q hq with h | h
        · exact absurd ⟨q, hq, h⟩ hrd
        · exact h
      · rw [← ha] at hq
        rcases hsw q hq with h | h
        · exact absurd ⟨q, hq, h⟩ hrd
        · exact h
  · exact silent hSs hSt

/-- **`checkDomainTime`**: the expiry test reads the equal `domainTime`; the expired branch sets the flag and reschedules. -/
theorem checkDomainTime_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hR : SchedRelX aag l s t)
    (hms : ∀ p x, s.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain)
    (hmt : ∀ p x, t.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : aag.DomainsDistinct)
    (hsw : ∀ p, s.schedulerAction = .switchThread p → aag.canRead p ∨ SilentX aag l p)
    (hsc : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    {x y : Unit × State DetExt} (hx : x ∈ ((checkDomainTime : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((checkDomainTime : SMonad DetExt Unit) t).1) : SchedRelX aag l x.2 y.2 := by
  unfold checkDomainTime at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  have e1 : y1 = (isCurDomainExpired s, s) := hy1
  have f1 : z1 = (isCurDomainExpired t, t) := hz1
  rw [e1] at h1
  rw [f1] at g1
  dsimp only at h1 g1
  have hdt : s.domainTime = t.domainTime := (hR.eq 0 .resumeCurThread).domainTime
  have hexp : isCurDomainExpired s = isCurDomainExpired t := by unfold isCurDomainExpired; rw [hdt]
  rcases when_memS h1 with ⟨hc, h2⟩ | ⟨hc, e⟩ <;> rcases when_memS g1 with ⟨hc', g2⟩ | ⟨hc', f⟩
  · obtain ⟨a1, ha1, h3⟩ := bind_mem h2
    obtain ⟨b1, hb1, g3⟩ := bind_mem g2
    have ea : a1 = ((), { s with reprogramTimer := true }) := ha1
    have fb : b1 = ((), { t with reprogramTimer := true }) := hb1
    rw [ea] at h3
    rw [fb] at g3
    exact rescheduleRequired_relX aag l (hR.reprog true true) hms hmt hd hsw hsc h3 g3
  · exact absurd (hexp ▸ hc) hc'
  · exact absurd (hexp ▸ hc') hc
  · rw [e, f]
    exact hR

end

end Fl4Proofs.P4
