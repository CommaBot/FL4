/-
P4 (DESIGN.md §9), confidentiality **C5 Slice D3a: the kernel entry `callKernel`**, part 1 (the exit relation and the stages).

`callKernel ev = (handleE (handleEvent ev) (withoutPreemption preemptionPath)) ; schedule ; activateThread`.
* `KernOut aag l s t` (l4v's kernel-exit relation): `SchedEq`, `AffectsEquiv`, and either the same `curThread` and `schedulerAction` or both current threads silent. It is **not** `ReadsEquiv`: after a switch into a hidden domain the two current threads differ.
  `KernOut.reads`: on the first branch `ReadsEquiv ∧ AffectsEquiv` are back (`SchedEq.reads`).
* `ActPre`: the facts `activateThread_rr` needs of the state after `schedule` (single-state per run; the readable-branch ones are guarded by the branch).
* `activate_stage`: `activateThread` after `schedule` gives `KernOut`.
Named premises: `ActPre` (after `schedule`), the handler's `hh` (guarded by the event's error outcome). No free `∀ σ` hook. No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfTopSys
import Fl4ProofsA64.P4.ConfSchedAct
import Fl4ProofsA64.P4.ConfSchedChk
import Fl4ProofsA64.P4.ConfSchedMain
import Fl4ProofsA64.P4.ConfPreempt2
import Fl4ProofsA64.P4.ConfTopEvent

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

/-- The kernel-exit relation (module docstring). -/
def KernOut (aag : PASA L) (l : L) (s t : State DetExt) : Prop :=
  SchedEq aag s t ∧ AffectsEquiv aag l s t ∧
    ((s.curThread = t.curThread ∧ s.schedulerAction = t.schedulerAction) ∨ (Silent aag l s.curThread ∧ Silent aag l t.curThread))

/-- On the first branch the full `ReadsEquiv` is back. -/
theorem KernOut.reads {aag : PASA L} {l : L} {s t : State DetExt} (h : KernOut aag l s t)
    (hd : s.curThread = t.curThread ∧ s.schedulerAction = t.schedulerAction) : ReadsEquiv aag s t ∧ AffectsEquiv aag l s t :=
  ⟨h.1.reads hd.1 hd.2, h.2.1⟩

theorem KernOut.of_reads {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) : KernOut aag l s t :=
  ⟨hI.sched, hA, Or.inl ⟨hI.curThread, hI.schedulerAction⟩⟩

/-- The single-state facts of `activateThread` on a state after `schedule`: the current thread has a TCB with no `yieldTo`, and a readable current thread has a readable scheduling context. -/
def ActOne (aag : PASA L) (s : State DetExt) : Prop :=
  ∃ x : Tcb, s.kheap s.curThread = some (.tcb x) ∧ x.tcbYieldTo = none ∧ (aag.canRead s.curThread → ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc)

/-- **`activateThread` after `schedule`** gives the exit relation (`hCt`, `hact`: the output of the scheduling step). -/
theorem activate_stage (aag : PASA L) (l : L) {s t : State DetExt} (hR : SchedEq aag s t) (hA : AffectsEquiv aag l s t)
    (hCt : CtOut aag l s.curThread t.curThread) (hact : s.schedulerAction = t.schedulerAction) (hs : ActOne aag s) (ht : ActOne aag t)
    {a b : Unit × State DetExt} (ha : a ∈ ((activateThread : SMonad DetExt Unit) s).1) (hb : b ∈ ((activateThread : SMonad DetExt Unit) t).1) :
    KernOut aag l a.2 b.2 := by
  obtain ⟨x, hxs, hxy, hxsc⟩ := hs
  obtain ⟨y, hyt, hyy, -⟩ := ht
  refine activateThread_rr aag l hR hA hxs hyt hxy hyy ?_ ha hb
  rcases hCt with ⟨heq, hrd | hsil⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨heq, hact, hrd, hxsc hrd⟩
  · exact Or.inr ⟨hsil, by rw [← heq]; exact hsil⟩
  · exact Or.inr ⟨h1, h2⟩

/-- The pre-scheduling relation from the event's output (`AwInv` single-state per run). -/
theorem awRel_of_reads {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : AwInv aag l s) (ht : AwInv aag l t) :
    AwRel aag l s t := ⟨hI.sched, hA, hI.curThread, Or.inl hI.schedulerAction, hs, ht⟩

/-- The event stage of `callKernel`: the event with the preemption path as its error handler. -/
def evStage (ev : Event) : SMonad DetExt (Except Unit Unit) :=
  ExceptT.run (NonDetE.handleE (handleEvent ev : PMonad DetExt Unit) (fun _ => (withoutPreemption preemptionPath : PMonad DetExt Unit)))

theorem callKernel_eq (ev : Event) : (callKernel ev : SMonad DetExt Unit) =
    (do let _ ← evStage ev; schedule; activateThread) := rfl

/-- **`callKernel` respects the equivalence** (l4v `call_kernel`; the scheduling step is `schedule_eq_rr`, the case of equal post-check actions): the exit relation `KernOut`.
The event stage is `front_rr` (`ConfTopEvent`): `hE` is the event arm's theorem (`syscallEvent_rr`, `interrupt_rr`, `unknownSyscall_rr`, `userLevelFault_rr`, `vmFault_rr`, `hypervisor_rr`), `hP` the preemption-path premises `PpPre` on an event error.
Premises, all named and guarded by the outcome they speak about: `hAw` (`AwInv` after the event stage), `hAct` (`ActOne` after `schedule`), and the scheduler's `hd` / `hcls` / `hChk` / `hArm` / `hSc` (`ConfSchedMain`, over the monadic exits). -/
theorem callKernel_rr (aag : PASA L) (l : L) (ev : Event) {s t : State DetExt} (hE : ERun aag l (handleEvent ev : PMonad DetExt Unit) s t)
    (hP : ∀ s1 t1, (Except.error (), s1) ∈ ((handleEvent ev : PMonad DetExt Unit) s).1 →
      (Except.error (), t1) ∈ ((handleEvent ev : PMonad DetExt Unit) t).1 → PpPre aag l s1 t1)
    (hAw : ∀ x ∈ (evStage ev s).1, AwInv aag l x.2) (hAwT : ∀ y ∈ (evStage ev t).1, AwInv aag l y.2)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (hChk : ∀ x ∈ (evStage ev s).1, ∀ y ∈ (evStage ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1, ChkPre aag l u.2 v.2)
    (hArm : ∀ x ∈ (evStage ev s).1, ∀ y ∈ (evStage ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1, ArmPre aag l u'.2 v'.2)
    (hSc : ∀ x ∈ (evStage ev s).1, ∀ y ∈ (evStage ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1, ScPre aag l z.2 z'.2)
    (hAct : ∀ x ∈ (evStage ev s).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) x.2).1, ActOne aag z.2)
    (hActT : ∀ y ∈ (evStage ev t).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) y.2).1, ActOne aag z.2) :
    ∀ a ∈ ((callKernel ev : SMonad DetExt Unit) s).1, ∀ b ∈ ((callKernel ev : SMonad DetExt Unit) t).1, KernOut aag l a.2 b.2 := by
  rw [callKernel_eq]
  intro a ha b hb
  obtain ⟨x, hx, ha1⟩ := bind_mem ha
  obtain ⟨y, hy, hb1⟩ := bind_mem hb
  obtain ⟨z, hz, ha2⟩ := bind_mem ha1
  obtain ⟨w, hw, hb2⟩ := bind_mem hb1
  obtain ⟨hI1, hA1⟩ := front_rr aag l ev hE hP hx hy
  obtain ⟨hS, hAf, hc1, hc2, hCt⟩ := schedule_eq_rr aag l (awRel_of_reads hI1 hA1 (hAw x hx) (hAwT y hy)) hd hcls
    (hChk x hx y hy) (hArm x hx y hy) (hSc x hx y hy) hz hw
  exact activate_stage aag l hS hAf hCt (hc1.trans hc2.symm) (hAct x hx z hz) (hActT y hy w hw) ha2 hb2

end

end Fl4ProofsA64.P4
