/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: `callKernel` over `scheduleX_rr2`** (`callKernel_rrX2`; the A64 `callKernel_rrV2`).

`xss_callKernel_rr` with no `hChk` and no `hArm`: the scheduler asks `hSev : sev_PreX` on the exits of `evStageX` (the event with its
preemption path), not on the entry of `handleEvent`. `hE`, `AwInvX`, `hSc` and `ActOneX` are as before.
[S] `sev_PreX`, `hSc`, `ActOneX`. [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfSchedEntryArmX
import Fl4Proofs.P4.ConfTopKernelX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- **The kernel entry, the scheduler's premises taken at its entry.** -/
theorem callKernel_rrX2 [X86HwP] (aag : PASX L) (l : L) (ev : Event) {s t : State DetExt}
    (hE : ∀ x ∈ (evStageX ev s).1, ∀ y ∈ (evStageX ev t).1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2)
    (hAw : ∀ x ∈ (evStageX ev s).1, AwInvX aag l x.2) (hAwT : ∀ y ∈ (evStageX ev t).1, AwInvX aag l y.2)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hSev : ∀ x ∈ (evStageX ev s).1, ∀ y ∈ (evStageX ev t).1, sev_PreX aag l x.2 y.2)
    (hSc : ∀ x ∈ (evStageX ev s).1, ∀ y ∈ (evStageX ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1,
      ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1, ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1,
      ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1,
      ScPreX aag l z.2 z'.2)
    (hAct : ∀ x ∈ (evStageX ev s).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) x.2).1, ActOneX aag z.2)
    (hActT : ∀ y ∈ (evStageX ev t).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) y.2).1, ActOneX aag z.2) :
    ∀ a ∈ ((callKernel ev : SMonad DetExt Unit) s).1, ∀ b ∈ ((callKernel ev : SMonad DetExt Unit) t).1, KernOutX aag l a.2 b.2 := by
  rw [callKernel_eqX]
  intro a ha b hb
  obtain ⟨x, hx, ha1⟩ := bind_mem ha
  obtain ⟨y, hy, hb1⟩ := bind_mem hb
  obtain ⟨z, hz, ha2⟩ := bind_mem ha1
  obtain ⟨w, hw, hb2⟩ := bind_mem hb1
  obtain ⟨hI1, hA1⟩ := hE x hx y hy
  have hR : AwRelX aag l x.2 y.2 :=
    ⟨hI1.sched, hA1, hI1.curThread, Or.inl hI1.schedulerAction, hAw x hx, hAwT y hy⟩
  obtain ⟨hS, hAf, hc1, hc2, hCt⟩ := scheduleX_rr2 aag l hR hd hcls (hSev x hx y hy) (hSc x hx y hy) hz hw
  exact activate_stageX aag l hS hAf hCt (hc1.trans hc2.symm) (hAct x hx z hz) (hActT y hy w hw) ha2 hb2

end

end Fl4Proofs.P4
