/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, the scheduler relation `SchedEq`** (Architect ruling R1, option (b)).

`ReadsEquiv` compares `curThread` and `schedulerAction` unconditionally, so it cannot be the relation of the scheduler step: with the current domain
unreadable and the unreadable ready queues different, `chooseThread` picks different threads (and `awaken` wakes different unreadable threads, which
sets the action differently). `SchedEq aag s t` is `ReadsEquiv` **without** those two fields: for every choice `(c, a)` of current thread and action,
the two states with `(c, a)` written in are `ReadsEquiv`. So it is an equivalence relation (`refl`, `symm`, `trans`), every state-update lemma of `ReadsEquiv` that does not touch
the two fields lifts by `fun c a => h c a |>.lemma` (the update commutes with the write), and `ReadsEquiv` is recovered when the two fields agree (`SchedEq.reads`).

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfEquiv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z] {L : Type}

/-- The state with the current thread and the scheduler action replaced. -/
abbrev setCA (s : State Z) (c : ObjRef) (a : SchedulerAction) : State Z := { s with curThread := c, schedulerAction := a }

theorem StatesEquivFor.setCA {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State Z}
    (h : StatesEquivFor P Q R S s t) (c : ObjRef) (a : SchedulerAction) :
    StatesEquivFor P Q R S (setCA s c a) (setCA t c a) where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

/-- `ReadsEquiv` for every value of the current thread and the scheduler action: those two fields are not compared. -/
def SchedEq (aag : PASA L) (s t : State Z) : Prop := ∀ c a, ReadsEquiv aag (setCA s c a) (setCA t c a)

theorem SchedEq.refl (aag : PASA L) (s : State Z) : SchedEq aag s s := fun c a => ReadsEquiv.refl _ _

theorem SchedEq.symm {aag : PASA L} {s t : State Z} (h : SchedEq aag s t) : SchedEq aag t s := fun c a => (h c a).symm

theorem SchedEq.trans {aag : PASA L} {s t u : State Z} (h : SchedEq aag s t) (h' : SchedEq aag t u) : SchedEq aag s u :=
  fun c a => (h c a).trans (h' c a)

/-- `ReadsEquiv` is `SchedEq` plus the two fields. -/
theorem ReadsEquiv.sched {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) : SchedEq aag s t := fun c a =>
  { h with states := fun d hd => StatesEquivFor.setCA (h.states d hd) c a, curThread := rfl, schedulerAction := rfl }

/-- The recovery lemma: `SchedEq` and equal current thread and scheduler action give `ReadsEquiv`. -/
theorem SchedEq.reads {aag : PASA L} {s t : State Z} (h : SchedEq aag s t) (hc : s.curThread = t.curThread)
    (ha : s.schedulerAction = t.schedulerAction) : ReadsEquiv aag s t := by
  have e2 : setCA t s.curThread s.schedulerAction = t := by unfold setCA; rw [hc, ha]
  have := h s.curThread s.schedulerAction
  rw [e2] at this
  exact this

end

end Fl4ProofsA64.P4
