/-
P4 (DESIGN.md §9), confidentiality **C3 frame lemmas for scheduling-context steps** (what E1's `ConfNtfnReturnSc` and the donation
steps need beyond `ConfFrame`/`ConfFrame2`/`ConfSched`).

* `NonArch` for the MCS objects: `schedContext`, `reply` (and `cnode`), so `write_same` / `write_unobs` / `write_unobs2` apply to
  scheduling-context and reply-object writes: an SC is an ordinary `kheap` object (its fields are compared as the object).
* `curScUpd s c`: the current scheduling context replaced. `curSc` is not part of `StatesEquivFor`; `ReadsEquiv.curSc` compares it
  only when its label is readable. `ReadsEquiv.curScUpd_same`: both runs set the same value; `curScUpd_unobs`: the runs set values
  whose labels the subject cannot read (the comparison is then vacuous); `AffectsEquiv.curScUpd_any`.

Not here (named so nobody looks for them): the **release-queue insertion** (only the deletion `relDeq` exists in `ConfRelease`; an
insertion is ordered by the release time, which the equivalence compares through the readable-label filter, so it needs the SC's
time field and is left to the donation stage).

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSched
import Fl4ProofsA64.P4.ConfRelease

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [ExtView Z]

theorem NonArch.schedContext (sc : SchedContext) (n : Nat) : NonArch (.schedContext sc n) := fun _ h => KernelObject.noConfusion h
theorem NonArch.reply (r : Reply) : NonArch (.reply r) := fun _ h => KernelObject.noConfusion h
theorem NonArch.cnode (sz : Nat) (cs : CnodeContents) : NonArch (.cnode sz cs) := fun _ h => KernelObject.noConfusion h

/-- The state with the current scheduling context replaced. -/
def curScUpd (s : State Z) (c : ObjRef) : State Z := { s with curSc := c }

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State Z}

/-- `curSc` is not part of `StatesEquivFor`. -/
theorem curScUpd_eq (h : StatesEquivFor P Q R S s t) (c c' : ObjRef) :
    StatesEquivFor P Q R S (curScUpd s c) (curScUpd t c') where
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

/-- Both runs make the same scheduling context current. -/
theorem ReadsEquiv.curScUpd_same {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) (c : ObjRef) :
    ReadsEquiv aag (curScUpd s c) (curScUpd t c) :=
  { h with
    states := fun d hd => StatesEquivFor.curScUpd_eq (h.states d hd) c c
    curSc := fun _ => rfl }

/-- The runs make different scheduling contexts current, neither readable to the subject. -/
theorem ReadsEquiv.curScUpd_unobs {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) {c c' : ObjRef}
    (hc : ¬ SubjectReads aag.policy aag.subject (aag.objAbs c)) (hc' : ¬ SubjectReads aag.policy aag.subject (aag.objAbs c')) :
    ReadsEquiv aag (curScUpd s c) (curScUpd t c') :=
  { h with
    states := fun d hd => StatesEquivFor.curScUpd_eq (h.states d hd) c c'
    curSc := fun hh => absurd hh (fun h' => h'.elim hc hc') }

theorem AffectsEquiv.curScUpd_any {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) (c c' : ObjRef) :
    AffectsEquiv aag l (curScUpd s c) (curScUpd t c') :=
  fun hc => StatesEquivFor.curScUpd_eq (h hc) c c'

end

end Fl4ProofsA64.P4
