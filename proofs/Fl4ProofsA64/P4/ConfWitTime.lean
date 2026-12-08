/-
P4 (DESIGN.md §9), confidentiality **freeze-gate witnesses for Slice B (time and budget) at `DetExt`**, one-label policy `wAag gF ExL.lo`.

The state `wtS o` is `fixF (emb (wuS o))`: the subject's thread `1` current and running with the scheduling context `7` (`scW 1`: one ready, sufficient refill)
bound to it, the hidden notification `0` differing between the runs (`o = nIdle` / `nAct`), and the environment fields the base state leaves unspecified fixed:
`curSc = 7`, `consumedTime = 0`, `domainTime = 1`, an empty release queue, every IRQ masked. `fixF` keeps `ReadsEquiv` / `AffectsEquiv` (the fields it sets are equal in the two runs).
-/
import Fl4ProofsA64.P4.ConfWitScArm
import Fl4ProofsA64.P4.ConfPreempt2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- The environment fields the witness fixes. -/
def fixF (σ : State DetExt) : State DetExt :=
  { σ with curSc := 7, consumedTime := 0, domainTime := 1, releaseQueue := [],
           machineState := { σ.machineState with irqMasks := fun _ => true } }

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem fixF (h : StatesEquivFor P Q R S s t) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.fixF s) (Fl4ProofsA64.P4.fixF t) where
  kheap := h.kheap
  machine := ⟨h.machine.1, h.machine.2⟩
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := rfl

end StatesEquivFor

theorem ReadsEquiv.fixF {L : Type} {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) :
    ReadsEquiv aag (Fl4ProofsA64.P4.fixF s) (Fl4ProofsA64.P4.fixF t) :=
  { h with states := fun d hd => (h.states d hd).fixF, curSc := fun _ => rfl, consumedTime := rfl, domainTime := rfl, irqMasks := rfl, releaseQueue := rfl }

theorem AffectsEquiv.fixF {L : Type} {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) :
    AffectsEquiv aag l (Fl4ProofsA64.P4.fixF s) (Fl4ProofsA64.P4.fixF t) := fun hc => StatesEquivFor.fixF (h hc)

/-- The witness state. -/
def wtS (o : Notification) : State DetExt := fixF (emb (wuS o))

theorem wt_equiv : ReadsEquiv (wAag gF ExL.lo) (wtS nIdle) (wtS nAct) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (wtS nIdle) (wtS nAct) :=
  ⟨wuS_equiv.1.fixF, wuS_equiv.2.fixF⟩

theorem wt_ne : wtS nIdle ≠ wtS nAct := fun h => by
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp [wtS, fixF, emb, wuS, updK, wsT, jS, jK, fBase, nIdle, nAct, curUpd, schedUpd] at this

end

end Fl4ProofsA64.P4
