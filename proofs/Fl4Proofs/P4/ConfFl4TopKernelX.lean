/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: FL4's kernel entry `fl4CallKernel`** (`Fl4Spec/Ext/Entry`): the event with
`fl4HandleEvent rep`, FL4's TCB timers, `schedule`, `activateThread`.

`xfl_callKernel_split` splits every run of `fl4CallKernel` into the event stage, a firing sequence and the exit.
`xfl_callKernel_rr` relates two such runs **that fire the same sequence** `tr`; runs that fire differently (or on hidden
notifications) are not covered. [S] the event stage's relation `hE` (as in `callKernel_rrX`), `XflOk`, and `AwInvX`, `ChkPreX`,
`ArmSwPreX`, `ScPreX`, `ActOneX` on the states of the earlier stages. [P] `X86HwP`. No [J]/[W].
-/
import Fl4Spec.Ext.Entry
import Fl4Proofs.P4.ConfFl4AwakenX
import Fl4Proofs.P4.ConfTopKernelSwX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The event stage of `fl4CallKernel`. -/
def xflEv (rep : Bool) (ev : Event) : SMonad DetExt (Except Unit Unit) :=
  ExceptT.run (NonDetE.handleE (fl4HandleEvent rep ev : PMonad DetExt Unit)
    (fun _ => (withoutPreemption preemptionPath : PMonad DetExt Unit)))

/-- What follows the timers. -/
def xflExit : SMonad DetExt Unit := do
  schedule
  activateThread

theorem xfl_callKernel_eq (rep : Bool) (ev : Event) : (fl4CallKernel rep ev : SMonad DetExt Unit) =
    (do let _ ← xflEv rep ev; fl4Awaken; schedule; activateThread) := rfl

/-- **Every run of `fl4CallKernel`** is an event stage, a firing sequence and the exit. -/
theorem xfl_callKernel_split (rep : Bool) (ev : Event) {s : State DetExt} {a : Unit × State DetExt}
    (ha : a ∈ ((fl4CallKernel rep ev : SMonad DetExt Unit) s).1) :
    ∃ x ∈ (xflEv rep ev s).1, ∃ tr u, XflFires tr x.2 u ∧ a ∈ ((xflExit) u).1 := by
  rw [xfl_callKernel_eq] at ha
  obtain ⟨x, hx, h1⟩ := bind_mem ha
  obtain ⟨w, hw, h2⟩ := bind_mem h1
  obtain ⟨tr, ht⟩ := (xfl_awaken_iff x.2 w.2).mp hw
  exact ⟨x, hx, tr, w.2, ht, h2⟩

/-- **The kernel entry along a common firing sequence.** -/
theorem xfl_callKernel_rr [X86HwP] (aag : PASX L) (l : L) (rep : Bool) (ev : Event) (tr : List (Option (ObjRef × Badge)))
    {s t : State DetExt}
    (hE : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2)
    (hOk : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, XflOk aag l tr x.2 y.2)
    (hAw : ∀ x ∈ (xflEv rep ev s).1, ∀ u, XflFires tr x.2 u → AwInvX aag l u)
    (hAwT : ∀ y ∈ (xflEv rep ev t).1, ∀ v, XflFires tr y.2 v → AwInvX aag l v)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hChk : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      ∀ a ∈ ((awaken : SMonad DetExt Unit) u).1, ∀ b ∈ ((awaken : SMonad DetExt Unit) v).1, ChkPreX aag l a.2 b.2)
    (hArm : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      ∀ a ∈ ((awaken : SMonad DetExt Unit) u).1, ∀ b ∈ ((awaken : SMonad DetExt Unit) v).1,
      ∀ a' ∈ ((checkDomainTime : SMonad DetExt Unit) a.2).1, ∀ b' ∈ ((checkDomainTime : SMonad DetExt Unit) b.2).1,
      ArmSwPreX aag l a'.2 b'.2)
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
  obtain ⟨hS, hAf, hc1, hc2, hCt⟩ := xss_schedule_rr aag l hR hd hcls (hChk x hx y hy u v hu hv) (hArm x hx y hy u v hu hv)
    (hSc x hx y hy u v hu hv) hz hw
  exact activate_stageX aag l hS hAf hCt (hc1.trans hc2.symm) (hAct x hx u hu z hz) (hActT y hy v hv w hw) ha1 hb1

end

end Fl4Proofs.P4
