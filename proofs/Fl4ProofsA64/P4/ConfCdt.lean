/-
P4 (DESIGN.md §9), confidentiality **C3, frame lemma: CDT and original-cap writes** (cap transfer: `cap_insert`, `set_cdt`,
`set_original`; l4v `equiv_for (P ∘ fst) cdt`, `is_original_cap`).

`cdtUpd s slot v` sets the CDT parent of `slot`, `origUpd s slot b` its original-cap flag. `_same`: both runs write the same
value at `slot`; `_unobs`: the label of `slot.1` is not observed. A Grant transfer stays inside one label
(`PolicyWfNI.grant_same`), so its CDT edges are within the observed labels or entirely within an unobserved one.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfFrame

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [ExtView Z]

/-- The state with the CDT parent of `slot` set to `v`. -/
def cdtUpd (s : State Z) (slot : CslotPtr) (v : Option CslotPtr) : State Z :=
  { s with cdt := Function.update s.cdt slot v }

/-- The state with the original-cap flag of `slot` set to `b`. -/
def origUpd (s : State Z) (slot : CslotPtr) (b : Bool) : State Z :=
  { s with isOriginalCap := Function.update s.isOriginalCap slot b }

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State Z}

theorem cdtUpd_same (h : StatesEquivFor P Q R S s t) (slot : CslotPtr) (v : Option CslotPtr) :
    StatesEquivFor P Q R S (cdtUpd s slot v) (cdtUpd t slot v) where
  kheap := h.kheap
  machine := h.machine
  cdt := fun x hx => by
    by_cases e : x = slot
    · subst e; simp [cdtUpd]
    · simp [cdtUpd, Function.update_of_ne e, h.cdt x hx]
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

theorem cdtUpd_unobs (h : StatesEquivFor P Q R S s t) {slot : CslotPtr} (hs : ¬ P slot.1) (v v' : Option CslotPtr) :
    StatesEquivFor P Q R S (cdtUpd s slot v) (cdtUpd t slot v') where
  kheap := h.kheap
  machine := h.machine
  cdt := fun x hx => by
    have e : x ≠ slot := fun e => hs (e ▸ hx)
    simp [cdtUpd, Function.update_of_ne e, h.cdt x hx]
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

theorem origUpd_same (h : StatesEquivFor P Q R S s t) (slot : CslotPtr) (b : Bool) :
    StatesEquivFor P Q R S (origUpd s slot b) (origUpd t slot b) where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := fun x hx => by
    by_cases e : x = slot
    · subst e; simp [origUpd]
    · simp [origUpd, Function.update_of_ne e, h.isOriginal x hx]
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

theorem origUpd_unobs (h : StatesEquivFor P Q R S s t) {slot : CslotPtr} (hs : ¬ P slot.1) (b b' : Bool) :
    StatesEquivFor P Q R S (origUpd s slot b) (origUpd t slot b') where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := fun x hx => by
    have e : x ≠ slot := fun e => hs (e ▸ hx)
    simp [origUpd, Function.update_of_ne e, h.isOriginal x hx]
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

theorem ReadsEquiv.cdtUpd_same {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) (slot : CslotPtr) (v : Option CslotPtr) :
    ReadsEquiv aag (cdtUpd s slot v) (cdtUpd t slot v) :=
  { h with states := fun d hd => StatesEquivFor.cdtUpd_same (h.states d hd) slot v }

theorem ReadsEquiv.cdtUpd_unobs {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) {slot : CslotPtr}
    (hs : ¬ aag.canRead slot.1) (v v' : Option CslotPtr) : ReadsEquiv aag (cdtUpd s slot v) (cdtUpd t slot v') :=
  { h with states := fun d hd => StatesEquivFor.cdtUpd_unobs (h.states d hd) (fun e => hs (by
      show SubjectReads aag.policy aag.subject (aag.objAbs slot.1)
      have e' : aag.objAbs slot.1 = d := e
      rw [e']; exact hd)) v v' }

theorem AffectsEquiv.cdtUpd_same {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) (slot : CslotPtr)
    (v : Option CslotPtr) : AffectsEquiv aag l (cdtUpd s slot v) (cdtUpd t slot v) :=
  fun hc => StatesEquivFor.cdtUpd_same (h hc) slot v

theorem AffectsEquiv.cdtUpd_unobs {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) {slot : CslotPtr}
    (hs : ¬ aag.canAffect l slot.1) (v v' : Option CslotPtr) : AffectsEquiv aag l (cdtUpd s slot v) (cdtUpd t slot v') :=
  fun hc => StatesEquivFor.cdtUpd_unobs (h hc) (fun e => hs ⟨hc, e⟩) v v'

theorem ReadsEquiv.origUpd_same {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) (slot : CslotPtr) (b : Bool) :
    ReadsEquiv aag (origUpd s slot b) (origUpd t slot b) :=
  { h with states := fun d hd => StatesEquivFor.origUpd_same (h.states d hd) slot b }

theorem ReadsEquiv.origUpd_unobs {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) {slot : CslotPtr}
    (hs : ¬ aag.canRead slot.1) (b b' : Bool) : ReadsEquiv aag (origUpd s slot b) (origUpd t slot b') :=
  { h with states := fun d hd => StatesEquivFor.origUpd_unobs (h.states d hd) (fun e => hs (by
      show SubjectReads aag.policy aag.subject (aag.objAbs slot.1)
      have e' : aag.objAbs slot.1 = d := e
      rw [e']; exact hd)) b b' }

theorem AffectsEquiv.origUpd_same {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) (slot : CslotPtr)
    (b : Bool) : AffectsEquiv aag l (origUpd s slot b) (origUpd t slot b) :=
  fun hc => StatesEquivFor.origUpd_same (h hc) slot b

theorem AffectsEquiv.origUpd_unobs {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) {slot : CslotPtr}
    (hs : ¬ aag.canAffect l slot.1) (b b' : Bool) : AffectsEquiv aag l (origUpd s slot b) (origUpd t slot b') :=
  fun hc => StatesEquivFor.origUpd_unobs (h hc) (fun e => hs ⟨hc, e⟩) b b'

end

end Fl4ProofsA64.P4
