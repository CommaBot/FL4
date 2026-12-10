/-
P4 (DESIGN.md §9), confidentiality **the embedding `State Unit → State DetExt` for the witnesses** (`WitObj` at `DetExt`).

The witness families (`ConfWit*`, ≈5,700 lines) are states at `Z = Unit`, which serve the C3 tops still stated at `Unit` (`ConfSendDonate`, `ConfReplyTop`, `AcInvQcapA`, ...). The C4 invoke theorems
(E2's `capMove_rr`, `capDeleteOne_rr`, `rec_del`, ...) are stated at `Z = DetExt`. `emb` embeds a `Unit` state in `DetExt` with the initial extension (`extInit`: no CDT child lists, no work units), so the
two runs of a witness pair share their extension and `ExtView` is equal; `trunc (emb s) = s`, `PasRefined` / `ReadsEquiv` / `AffectsEquiv` carry over, and the `DetExt` witnesses are `emb` of the `Unit` ones.
No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfTruncRd
import Fl4ProofsA64.P4.ConfEquiv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

/-- A `Unit` state as a `DetExt` state with the initial extension. -/
def emb (s : State Unit) : State DetExt := State.mk s.toAbstractState StateExt.extInit

theorem trunc_emb (s : State Unit) : trunc (emb s) = s := by cases s; rfl

theorem emb_kheap (s : State Unit) : (emb s).kheap = s.kheap := rfl

theorem pasRefined_emb {aag : PASA L} {s : State Unit} : PasRefined aag (emb s) ↔ PasRefined aag s := by
  rw [← pasRefined_trunc, trunc_emb]

theorem StatesEquivFor.emb {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State Unit}
    (h : StatesEquivFor P Q R S s t) : StatesEquivFor P Q R S (emb s) (emb t) where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := fun _ _ => rfl
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

theorem ReadsEquiv.emb {aag : PASA L} {s t : State Unit} (h : ReadsEquiv aag s t) : ReadsEquiv aag (emb s) (emb t) where
  states := fun d hd => StatesEquivFor.emb (h.states d hd)
  curThread := h.curThread
  curDomain := h.curDomain
  schedulerAction := h.schedulerAction
  irqState := h.irqState
  curTime := h.curTime
  consumedTime := h.consumedTime
  domainTime := h.domainTime
  domSched := h.domSched
  curSc := h.curSc
  workUnits := rfl
  timeState := h.timeState
  lastMachineTime := h.lastMachineTime
  irqMasks := h.irqMasks
  releaseQueue := h.releaseQueue

theorem AffectsEquiv.emb {aag : PASA L} {l : L} {s t : State Unit} (h : AffectsEquiv aag l s t) : AffectsEquiv aag l (emb s) (emb t) :=
  fun hc => StatesEquivFor.emb (h hc)

theorem emb_injective {s t : State Unit} (h : emb s = emb t) : s = t := by
  have := congrArg trunc h
  rwa [trunc_emb, trunc_emb] at this

end

end Fl4ProofsA64.P4
