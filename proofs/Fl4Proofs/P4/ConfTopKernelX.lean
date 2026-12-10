/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: the kernel entry `callKernel`**, the composition (A64 `ConfTopKernel`).

`callKernel ev = (handleE (handleEvent ev) (withoutPreemption preemptionPath)) ; schedule ; activateThread`.
* `KernOutX` (l4v's kernel-exit relation): `SchedEqX`, `AffectsEquivX`, and either the same `curThread` and `schedulerAction` or both current
  threads silent. It is not `ReadsEquivX`: after a switch into a hidden domain the two current threads may differ.
* `activate_stageX`: `activateThread` after `schedule` gives `KernOutX`.
* `callKernel_rrX`: the event stage's relation `hE` (on its outcomes only; each event arm discharges it) composed with `schedule_eq_rrX` and
  `activateThread_rrX`.
Premises, all single-state or on the outcomes of earlier stages: [S] `AwInvX` after the event stage, `ChkPreX`, `ArmPreX` (no `switchThread`
arm), `ScPreX`, `ActOneX` (no pending `yieldTo`). [P] `X86HwP`. No [J]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfSchedMainX
import Fl4Proofs.P4.ConfSchedActX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The kernel-exit relation (module docstring). -/
def KernOutX (aag : PASX L) (l : L) (s t : State DetExt) : Prop :=
  SchedEqX aag s t ∧ AffectsEquivX aag l s t ∧
    ((s.curThread = t.curThread ∧ s.schedulerAction = t.schedulerAction) ∨
      (SilentX aag l s.curThread ∧ SilentX aag l t.curThread))

/-- On the first branch the full `ReadsEquivX` is back. -/
theorem KernOutX.reads {aag : PASX L} {l : L} {s t : State DetExt} (h : KernOutX aag l s t)
    (hd : s.curThread = t.curThread ∧ s.schedulerAction = t.schedulerAction) :
    ReadsEquivX aag s t ∧ AffectsEquivX aag l s t :=
  ⟨h.1.reads hd.1 hd.2, h.2.1⟩

theorem KernOutX.of_reads {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) :
    KernOutX aag l s t := ⟨hI.sched, hA, Or.inl ⟨hI.curThread, hI.schedulerAction⟩⟩

/-- [S] The facts `activateThread_rrX` needs of a state after `schedule`: the current thread has a TCB with no pending `yieldTo`, and a
readable current thread has a readable scheduling context. -/
def ActOneX (aag : PASX L) (s : State DetExt) : Prop :=
  ∃ x : Tcb, s.kheap s.curThread = some (.tcb x) ∧ x.tcbYieldTo = none ∧
    (aag.canRead s.curThread → ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc)

/-- **`activateThread` after `schedule`** gives the exit relation (`hCt`, `hact`: the output of the scheduling step). -/
theorem activate_stageX (aag : PASX L) (l : L) {s t : State DetExt} (hR : SchedEqX aag s t) (hA : AffectsEquivX aag l s t)
    (hCt : CtOutX aag l s.curThread t.curThread) (hact : s.schedulerAction = t.schedulerAction) (hs : ActOneX aag s)
    (ht : ActOneX aag t) {a b : Unit × State DetExt} (ha : a ∈ ((activateThread : SMonad DetExt Unit) s).1)
    (hb : b ∈ ((activateThread : SMonad DetExt Unit) t).1) : KernOutX aag l a.2 b.2 := by
  obtain ⟨x, hxs, hxy, hxsc⟩ := hs
  obtain ⟨y, hyt, hyy, -⟩ := ht
  refine activateThread_rrX aag l hR hA hxs hyt hxy hyy ?_ ha hb
  rcases hCt with ⟨heq, hrd | hsil⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨heq, hact, hrd, hxsc hrd⟩
  · exact Or.inr ⟨hsil, by rw [← heq]; exact hsil⟩
  · exact Or.inr ⟨h1, h2⟩

/-- The event stage of `callKernel`: the event with the preemption path as its error handler. -/
def evStageX (ev : Event) : SMonad DetExt (Except Unit Unit) :=
  ExceptT.run (NonDetE.handleE (handleEvent ev : PMonad DetExt Unit) (fun _ => (withoutPreemption preemptionPath : PMonad DetExt Unit)))

theorem callKernel_eqX (ev : Event) : (callKernel ev : SMonad DetExt Unit) =
    (do let _ ← evStageX ev; schedule; activateThread) := rfl

/-- **`callKernel` respects the equivalence** (l4v `call_kernel`): the exit relation `KernOutX`. -/
theorem callKernel_rrX [X86HwP] (aag : PASX L) (l : L) (ev : Event) {s t : State DetExt}
    (hE : ∀ x ∈ (evStageX ev s).1, ∀ y ∈ (evStageX ev t).1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2)
    (hAw : ∀ x ∈ (evStageX ev s).1, AwInvX aag l x.2) (hAwT : ∀ y ∈ (evStageX ev t).1, AwInvX aag l y.2)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hChk : ∀ x ∈ (evStageX ev s).1, ∀ y ∈ (evStageX ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1,
      ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1, ChkPreX aag l u.2 v.2)
    (hArm : ∀ x ∈ (evStageX ev s).1, ∀ y ∈ (evStageX ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1,
      ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1, ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1,
      ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1, ArmPreX aag l u'.2 v'.2)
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
  obtain ⟨hS, hAf, hc1, hc2, hCt⟩ := schedule_eq_rrX aag l hR hd hcls (hChk x hx y hy) (hArm x hx y hy) (hSc x hx y hy) hz hw
  exact activate_stageX aag l hS hAf hCt (hc1.trans hc2.symm) (hAct x hx z hz) (hActT y hy w hw) ha2 hb2

end

end Fl4Proofs.P4
