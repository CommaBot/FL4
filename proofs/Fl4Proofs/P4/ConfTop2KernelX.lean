/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 Wave 2: `callKernel` from the entry pair, every event and every scheduler action**:
`xss_callKernel_rr` with its `hE` discharged by `event_rrX`.
[S] `EventPreX` and `xss_callKernel_rr`'s premises (`ArmSwPreX`: a pending `switchThread` is allowed). [P] `X86HwP`; [P]
`FaultAddrAgreeX` inside the `vmFaultEvent` case of `EventPreX`. No [J]/[W], no hook.
-/
import Fl4Proofs.P4.ConfSyscallKernelX
import Fl4Proofs.P4.ConfTopKernelSwX
import Fl4Proofs.P4.ConfTopKernelSevX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem callKernel_event_rr2 [X86HwP] (aag : PASX L) (l : L) (ev : Event) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hev : EventPreX aag l s t ev)
    (hAw : ∀ x ∈ (evStageX ev s).1, AwInvX aag l x.2) (hAwT : ∀ y ∈ (evStageX ev t).1, AwInvX aag l y.2)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hChk : ∀ x ∈ (evStageX ev s).1, ∀ y ∈ (evStageX ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1,
      ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1, ChkPreX aag l u.2 v.2)
    (hArm : ∀ x ∈ (evStageX ev s).1, ∀ y ∈ (evStageX ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1,
      ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1, ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1,
      ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1, ArmSwPreX aag l u'.2 v'.2)
    (hSc : ∀ x ∈ (evStageX ev s).1, ∀ y ∈ (evStageX ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1,
      ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1, ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1,
      ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1,
      ScPreX aag l z.2 z'.2)
    (hAct : ∀ x ∈ (evStageX ev s).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) x.2).1, ActOneX aag z.2)
    (hActT : ∀ y ∈ (evStageX ev t).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) y.2).1, ActOneX aag z.2) :
    ∀ a ∈ ((callKernel ev : SMonad DetExt Unit) s).1, ∀ b ∈ ((callKernel ev : SMonad DetExt Unit) t).1, KernOutX aag l a.2 b.2 :=
  xss_callKernel_rr aag l ev (event_rrX hI hA hev) hAw hAwT hd hcls hChk hArm hSc hAct hActT

/-- The same over `callKernel_rrX2`: the scheduler asks `sev_PreX` on the exits of the event stage instead of `ChkPreX` and `ArmSwPreX`. -/
theorem callKernel_event_rr3 [X86HwP] (aag : PASX L) (l : L) (ev : Event) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hev : EventPreX aag l s t ev)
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
    ∀ a ∈ ((callKernel ev : SMonad DetExt Unit) s).1, ∀ b ∈ ((callKernel ev : SMonad DetExt Unit) t).1, KernOutX aag l a.2 b.2 :=
  callKernel_rrX2 aag l ev (event_rrX hI hA hev) hAw hAwT hd hcls hSev hSc hAct hActT

end

end Fl4Proofs.P4
