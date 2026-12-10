/-
P4 (DESIGN.md §9), confidentiality **C3, frame lemma: ready queues and scheduler fields** (`tcb_sched_enqueue`/`dequeue`,
`reschedule_required`, `possible_switch_to`; l4v `equiv_for S ready_queues`, `scheduler_action`, `cur_domain`).

`rqUpd s d p q` replaces the ready queue of domain `d` at priority `p`. `_same`: both runs write the same queue; `_unobs`: domain
`d` is not observed (no label of `d` is read by the equivalence's label set), the queues may differ. The scheduler action,
`curThread`, `curDomain` and `curSc` are **compared** by `ReadsEquiv`, so a step that changes them must change them identically
(`schedUpd_same`); a wake-up of an unobserved thread leaves them alone or sets them equally in both runs (the target's domain is
its label's).

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfFrame

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [ExtView Z]

/-- The state with the ready queue of domain `d` at priority `p` replaced by `q`. -/
def rqUpd (s : State Z) (d : Domain) (p : Priority) (q : ReadyQueue) : State Z :=
  { s with readyQueues := Function.update s.readyQueues d (Function.update (s.readyQueues d) p q) }

/-- The state with the scheduler action replaced. -/
def schedUpd (s : State Z) (a : SchedulerAction) : State Z := { s with schedulerAction := a }

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State Z}

theorem rqUpd_same (h : StatesEquivFor P Q R S s t) (d : Domain) (p : Priority) (q : ReadyQueue) :
    StatesEquivFor P Q R S (rqUpd s d p q) (rqUpd t d p q) where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := fun x hx => by
    by_cases e : x = d
    · subst e; simp [rqUpd, h.readyQueues x hx]
    · simp [rqUpd, Function.update_of_ne e, h.readyQueues x hx]
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

theorem rqUpd_unobs (h : StatesEquivFor P Q R S s t) {d : Domain} (hd : ¬ S d) (p p' : Priority) (q q' : ReadyQueue) :
    StatesEquivFor P Q R S (rqUpd s d p q) (rqUpd t d p' q') where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := fun x hx => by
    have e : x ≠ d := fun e => hd (e ▸ hx)
    simp [rqUpd, Function.update_of_ne e, h.readyQueues x hx]
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

/-- The scheduler action is not part of `StatesEquivFor`. -/
theorem schedUpd_eq (h : StatesEquivFor P Q R S s t) (a a' : SchedulerAction) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.schedUpd s a) (Fl4ProofsA64.P4.schedUpd t a') where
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

end StatesEquivFor

theorem ReadsEquiv.rqUpd_same {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) (d : Domain) (p : Priority) (q : ReadyQueue) :
    ReadsEquiv aag (rqUpd s d p q) (rqUpd t d p q) :=
  { h with states := fun dd hd => StatesEquivFor.rqUpd_same (h.states dd hd) d p q }

/-- A ready queue of a domain none of whose labels the subject reads may differ. -/
theorem ReadsEquiv.rqUpd_unobs {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) {d : Domain}
    (hd : ¬ aag.canReadDomain d) (p p' : Priority) (q q' : ReadyQueue) : ReadsEquiv aag (rqUpd s d p q) (rqUpd t d p' q') :=
  { h with states := fun dd hdd => StatesEquivFor.rqUpd_unobs (h.states dd hdd) (fun ⟨l, hl, e⟩ => hd ⟨l, hl, by
      have e' : l = dd := e
      rw [e']; exact hdd⟩) p p' q q' }

theorem AffectsEquiv.rqUpd_same {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) (d : Domain) (p : Priority)
    (q : ReadyQueue) : AffectsEquiv aag l (rqUpd s d p q) (rqUpd t d p q) :=
  fun hc => StatesEquivFor.rqUpd_same (h hc) d p q

theorem AffectsEquiv.rqUpd_unobs {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) {d : Domain}
    (hd : ¬ aag.canAffectDomain l d) (p p' : Priority) (q q' : ReadyQueue) :
    AffectsEquiv aag l (rqUpd s d p q) (rqUpd t d p' q') :=
  fun hc => StatesEquivFor.rqUpd_unobs (h hc) (fun hS => hd ⟨hc, hS⟩) p p' q q'

/-- `ReadsEquiv` fixes the scheduler action: a step changes it identically in both runs. -/
theorem ReadsEquiv.schedUpd_same {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) (a : SchedulerAction) :
    ReadsEquiv aag (schedUpd s a) (schedUpd t a) :=
  { h with states := fun dd hd => StatesEquivFor.schedUpd_eq (h.states dd hd) a a, schedulerAction := rfl }

theorem AffectsEquiv.schedUpd_any {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) (a a' : SchedulerAction) :
    AffectsEquiv aag l (schedUpd s a) (schedUpd t a') :=
  fun hc => StatesEquivFor.schedUpd_eq (h hc) a a'

end

end Fl4ProofsA64.P4
