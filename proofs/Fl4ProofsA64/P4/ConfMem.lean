/-
P4 (DESIGN.md §9), confidentiality **C3, frame lemma: memory writes** (IPC message copy, buffer writes; l4v `equiv_machine_state`
under `do_machine_op (storeWord ..)`).

`memUpd s W v` writes the bytes `v a` at the addresses `W` of `underlyingMemory`. `_same`: both runs write the same bytes: every
equivalence is kept. `_unobs`: the runs write (possibly different) bytes at addresses the equivalence does not observe.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfFrame

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [ExtView Z]

/-- The state with the bytes `v a` written at the addresses `W`. -/
def memUpd (s : State Z) (W : Word → Prop) (v : Word → Word8) : State Z :=
  { s with machineState := { s.machineState with
      underlyingMemory := fun a => if W a then v a else s.machineState.underlyingMemory a } }

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State Z}

/-- Both runs write the same bytes at the same addresses. -/
theorem memUpd_same (h : StatesEquivFor P Q R S s t) (W : Word → Prop) (v : Word → Word8) :
    StatesEquivFor P Q R S (memUpd s W v) (memUpd t W v) where
  kheap := h.kheap
  machine := ⟨fun a ha => by by_cases hw : W a <;> simp [memUpd, hw, h.machine.1 a ha], h.machine.2⟩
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

/-- The runs write different bytes, at addresses the equivalence does not observe. -/
theorem memUpd_unobs (h : StatesEquivFor P Q R S s t) {W : Word → Prop} (hW : ∀ a, W a → ¬ P a) (v v' : Word → Word8) :
    StatesEquivFor P Q R S (memUpd s W v) (memUpd t W v') where
  kheap := h.kheap
  machine := ⟨fun a ha => by simp [memUpd, show ¬ W a from fun hw => hW a hw ha, h.machine.1 a ha], h.machine.2⟩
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

theorem ReadsEquiv.memUpd_same {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) (W : Word → Prop) (v : Word → Word8) :
    ReadsEquiv aag (memUpd s W v) (memUpd t W v) :=
  { h with states := fun d hd => StatesEquivFor.memUpd_same (h.states d hd) W v }

theorem ReadsEquiv.memUpd_unobs {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) {W : Word → Prop}
    (hW : ∀ a, W a → ¬ aag.canRead a) (v v' : Word → Word8) : ReadsEquiv aag (memUpd s W v) (memUpd t W v') :=
  { h with states := fun d hd => StatesEquivFor.memUpd_unobs (h.states d hd) (fun a ha e => hW a ha (by
      show SubjectReads aag.policy aag.subject (aag.objAbs a)
      have e' : aag.objAbs a = d := e
      rw [e']; exact hd)) v v' }

theorem AffectsEquiv.memUpd_same {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) (W : Word → Prop)
    (v : Word → Word8) : AffectsEquiv aag l (memUpd s W v) (memUpd t W v) :=
  fun hc => StatesEquivFor.memUpd_same (h hc) W v

theorem AffectsEquiv.memUpd_unobs {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) {W : Word → Prop}
    (hW : ∀ a, W a → ¬ aag.canAffect l a) (v v' : Word → Word8) : AffectsEquiv aag l (memUpd s W v) (memUpd t W v') :=
  fun hc => StatesEquivFor.memUpd_unobs (h hc) (fun a ha e => hW a ha ⟨hc, e⟩) v v'

end

end Fl4ProofsA64.P4
