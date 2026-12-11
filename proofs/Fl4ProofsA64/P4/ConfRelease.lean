/-
P4 (DESIGN.md §9), confidentiality **C3, frame lemma: removal from the release queue** (`tcb_release_remove`, the
`possible_switch_to` / `reschedule` tail; MCS, no l4v counterpart).

`relDeq s t b` removes the thread `t` from the release queue and sets `reprogramTimer := b` (not compared: time is an input).
The filter by label and the removal of one thread commute, so a removal of the **same** thread keeps every per-label restriction
and the combined readable restriction (`ReadsEquiv.releaseQueue`) equal, whatever the label of `t`. (Insertion into the release
queue orders by refill times and is a later lemma.)

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfFrame

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [ExtView Z]

/-- The state with `t` removed from the release queue and `reprogramTimer` set to `b`. -/
def relDeq (s : State Z) (t : ObjRef) (b : Bool) : State Z :=
  { s with releaseQueue := tcbSchedDequeue t s.releaseQueue, reprogramTimer := b }

theorem filter_dequeue_comm (P : ObjRef → Prop) (t : ObjRef) (l : List ObjRef) :
    (tcbSchedDequeue t l).filter (fun x => decide (P x)) = tcbSchedDequeue t (l.filter (fun x => decide (P x))) := by
  unfold tcbSchedDequeue
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro x _
  simp [Bool.and_comm]

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s s' : State Z}

theorem relDeq (h : StatesEquivFor P Q R S s s') (t : ObjRef) (b b' : Bool) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.relDeq s t b) (Fl4ProofsA64.P4.relDeq s' t b') where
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
  releaseQueue := by
    show (tcbSchedDequeue t s.releaseQueue).filter _ = (tcbSchedDequeue t s'.releaseQueue).filter _
    rw [filter_dequeue_comm, filter_dequeue_comm, h.releaseQueue]

end StatesEquivFor

/-- Removing the same thread from the release queue, in both runs. -/
theorem ReadsEquiv.relDeq {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) (x : ObjRef) (b b' : Bool) :
    ReadsEquiv aag (Fl4ProofsA64.P4.relDeq s x b) (Fl4ProofsA64.P4.relDeq t x b') :=
  { h with
    states := fun d hd => StatesEquivFor.relDeq (h.states d hd) x b b'
    releaseQueue := by
      show (tcbSchedDequeue x s.releaseQueue).filter _ = (tcbSchedDequeue x t.releaseQueue).filter _
      rw [filter_dequeue_comm, filter_dequeue_comm, h.releaseQueue] }

theorem AffectsEquiv.relDeq {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) (x : ObjRef) (b b' : Bool) :
    AffectsEquiv aag l (Fl4ProofsA64.P4.relDeq s x b) (Fl4ProofsA64.P4.relDeq t x b') :=
  fun hc => StatesEquivFor.relDeq (h hc) x b b'

theorem StatesEquivFor.reprogram {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s s' : State Z}
    (h : StatesEquivFor P Q R S s s') (b b' : Bool) :
    StatesEquivFor P Q R S { s with reprogramTimer := b } { s' with reprogramTimer := b' } where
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

/-- `reprogramTimer` is not compared: any value in either run. -/
theorem ReadsEquiv.reprogram {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) (b b' : Bool) :
    ReadsEquiv aag { s with reprogramTimer := b } { t with reprogramTimer := b' } :=
  { h with states := fun d hd => StatesEquivFor.reprogram (h.states d hd) b b' }

theorem AffectsEquiv.reprogram {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) (b b' : Bool) :
    AffectsEquiv aag l { s with reprogramTimer := b } { t with reprogramTimer := b' } :=
  fun hc => StatesEquivFor.reprogram (h hc) b b'

end

end Fl4ProofsA64.P4
