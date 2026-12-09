/-
P4 (DESIGN.md §9), X2 W4, x86: **the kernel exit and the `call_kernel` frame** shared by the six entries.
`kernelExit_iv`: the exit half of `fl4CallKernel` (`fl4Awaken`, `schedule`, `activateThread`) keeps `Integrity` and `PasRefined` from a
`SigInv` state (the timer wake-ups signal bound notifications). `callKernel_integrity_of_event`: `fl4CallKernel rep ev` is integrity-safe
as soon as the event half (`fl4HandleEvent` with the preemption handler, errors included) is, ending in a `SigInv` state; each entry
(`kernelEntryIrq_integrity`, the syscall / fault / user-exception entries) only has to supply that. Policy flags `mayEditReadyQueues`,
`mayActivate`, `mayFireTimers`; `[X86HwP]` through `schedule`. No other premise.
-/
import Fl4Proofs.P4.AcIrqTop

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {S : Set ObjRef}

theorem kernelExit_iv [X86HwP] (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers) :
    IV aag (fun s : State Unit => SigInv aag S s)
      (do fl4Awaken; schedule; activateThread : SMonad Unit Unit) (fun _ s => PasRefined aag s) := by
  intro s1 hs x hx
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem hx
  have A2 := fl4Awaken_iv hm hfire s1 hs (u2, s2) h3
  obtain ⟨⟨u3, s3⟩, h5, h6⟩ := bind_mem h4
  have Sch := schedule_piv hm s2 A2.2.pas (u3, s3) h5
  have Act := activateThread_ivI hm hact (I := fun _ => True) (fun _ _ h _ => h) (fun _ _ _ h _ => h)
    (fun _ _ _ _ h _ _ _ _ => h) (fun _ _ h _ => h) s3 ⟨Sch.2, trivial⟩ x h6
  exact ⟨A2.1.trans (Sch.1.trans Act.1), Act.2.1⟩

theorem callKernel_integrity_of_event [X86HwP] (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate)
    (hfire : aag.mayFireTimers) (rep : Bool) (ev : Event) (P : State Unit → Prop)
    (hEv : ∀ σ, P σ → ∀ x ∈ ((ExceptT.run (NonDetE.handleE (fl4HandleEvent rep ev)
      (fun _ => withoutPreemption preemptionPath)) : SMonad Unit (Except Unit Unit)) σ).1,
      Integrity aag σ x.2 ∧ SigInv aag S x.2) :
    IV aag P (fl4CallKernel rep ev : SMonad Unit Unit) (fun _ s => PasRefined aag s) := by
  intro σ hs x hx
  unfold fl4CallKernel at hx
  obtain ⟨⟨r1, s1⟩, h1, h2⟩ := bind_mem hx
  have E := hEv σ hs (r1, s1) h1
  have X := kernelExit_iv (S := S) hm hact hfire s1 E.2 x h2
  exact ⟨E.1.trans X.1, X.2⟩

end

end Fl4Proofs.P4
