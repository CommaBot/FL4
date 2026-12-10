/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4: `fl4CallKernel` over `scheduleX_rr2`** (`xc4w_callKernel_rr2`; the same step as
`callKernel_rrX2` for `callKernel`). `xfl_callKernel_rr` asks `hChk` and `hArm` on the states after `awaken` and `checkDomainTime`; here
the scheduler asks `hSev : sev_PreX` once, on the states the exit starts from (the ends of the firing sequence). The event stage, the
firing sequence and the other premises are those of `xfl_callKernel_rr`; runs that fire differently are still not covered.
[S] `sev_PreX`, `hSc`, `ActOneX`, `XflOk`, `AwInvX`. [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfFl4TopKernelX
import Fl4Proofs.P4.ConfTopKernelSevX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- **The kernel entry along a common firing sequence, the scheduler's premises taken at its entry.** -/
theorem xc4w_callKernel_rr2 [X86HwP] (aag : PASX L) (l : L) (rep : Bool) (ev : Event) (tr : List (Option (ObjRef × Badge)))
    {s t : State DetExt}
    (hE : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2)
    (hOk : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, XflOk aag l tr x.2 y.2)
    (hAw : ∀ x ∈ (xflEv rep ev s).1, ∀ u, XflFires tr x.2 u → AwInvX aag l u)
    (hAwT : ∀ y ∈ (xflEv rep ev t).1, ∀ v, XflFires tr y.2 v → AwInvX aag l v)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hSev : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      sev_PreX aag l u v)
    (hSc : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      ∀ a ∈ ((awaken : SMonad DetExt Unit) u).1, ∀ b ∈ ((awaken : SMonad DetExt Unit) v).1,
      ∀ a' ∈ ((checkDomainTime : SMonad DetExt Unit) a.2).1, ∀ b' ∈ ((checkDomainTime : SMonad DetExt Unit) b.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) a'.2.curThread (schedulable a'.2.curThread a'.2) a'.2.schedulerAction a'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) b'.2.curThread (schedulable b'.2.curThread b'.2) b'.2.schedulerAction b'.2).1,
      ScPreX aag l z.2 z'.2)
    (hAct : ∀ x ∈ (xflEv rep ev s).1, ∀ u, XflFires tr x.2 u → ∀ z ∈ ((schedule : SMonad DetExt Unit) u).1, ActOneX aag z.2)
    (hActT : ∀ y ∈ (xflEv rep ev t).1, ∀ v, XflFires tr y.2 v → ∀ z ∈ ((schedule : SMonad DetExt Unit) v).1, ActOneX aag z.2) :
    ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      ∀ a ∈ ((xflExit) u).1, ∀ b ∈ ((xflExit) v).1, KernOutX aag l a.2 b.2 := by
  intro x hx y hy u v hu hv a ha b hb
  obtain ⟨hI, hA⟩ := hE x hx y hy
  obtain ⟨I, A⟩ := xfl_fires_rr aag l tr hI hA (hOk x hx y hy) hu hv
  have hR : AwRelX aag l u v := ⟨I.sched, A, I.curThread, Or.inl I.schedulerAction, hAw x hx u hu, hAwT y hy v hv⟩
  unfold xflExit at ha hb
  obtain ⟨z, hz, ha1⟩ := bind_mem ha
  obtain ⟨w, hw, hb1⟩ := bind_mem hb
  obtain ⟨hS, hAf, hc1, hc2, hCt⟩ := scheduleX_rr2 aag l hR hd hcls (hSev x hx y hy u v hu hv) (hSc x hx y hy u v hu hv) hz hw
  exact activate_stageX aag l hS hAf hCt (hc1.trans hc2.symm) (hAct x hx u hu z hz) (hActT y hy v hv w hw) ha1 hb1

end

end Fl4Proofs.P4
