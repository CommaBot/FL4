/-
P4 (DESIGN.md §9), confidentiality **C4, the IRQ invocations** (`invokeIrqControl` / `invokeIrqHandler`; l4v `invoke_irq_control_reads_respects`, `invoke_irq_handler_reads_respects`).

* `AckIrq`: `doMachineOp (maskInterrupt false irq)` (or the GICv3 deactivate, which asserts and then masks): it writes the machine's `irqMasks` only, which `EquivMachine` does not compare (`doMachineOp_irqMask_rr`).
* `IRQControl irq handlerSlot controlSlot`: `setIrqState .irqSignal irq` (`setIrqState_rr`) then `capInsert` of the IRQ-handler cap (`capInsert_rr`; both slots observed, the invoking subject's).
* `SetIRQHandler irq cap slot`: the IRQ's slot is `(interruptIrqNode irq, [])`, read equal in both runs when the IRQ is observed; `capDeleteOne` of it (`capDeleteOne_rr`, with its named premises) then `capInsert`.
* `ClearIRQHandler irq`: `capDeleteOne` of the IRQ's slot.

Named premises: `hirq` (the IRQ is observed: `canReadIrq`, from the IRQ-handler cap the invoker holds), `hnode` (the IRQ's CNode is observed), and `capDeleteOne_rr`'s (`FinalObs`, `hF`). The arch IRQ control invocations (`archIRQControl`) are not covered (C6). No `sorry`.
-/
import Fl4ProofsA64.P4.ConfInvDelOne
import Fl4ProofsA64.P4.ConfInvIrq
import Fl4ProofsA64.P4.ConfInvRecDel
import Fl4ProofsA64.P4.ConfCapInsert
import Fl4ProofsA64.P4.ConfResolve

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The state with the IRQ mask array replaced. -/
def mskSt (σ : State Unit) (m : Irq → Bool) : State Unit := { σ with machineState := { σ.machineState with irqMasks := m } }

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State Unit}

theorem mskSt (h : StatesEquivFor P Q R S s t) (a b : Irq → Bool) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.mskSt s a) (Fl4ProofsA64.P4.mskSt t b) where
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
  releaseQueue := h.releaseQueue

end StatesEquivFor

theorem ReadsEquiv.mskSt {aag : PASA L} {s t : State Unit} (h : ReadsEquiv aag s t) (a b : Irq → Bool) :
    ReadsEquiv aag (Fl4ProofsA64.P4.mskSt s a) (Fl4ProofsA64.P4.mskSt t b) where
  states := fun P hP => (h.states P hP).mskSt a b
  curThread := h.curThread
  curDomain := h.curDomain
  schedulerAction := h.schedulerAction
  irqState := h.irqState
  curSc := h.curSc
  curTime := h.curTime
  consumedTime := h.consumedTime
  domainTime := h.domainTime
  workUnits := h.workUnits
  timeState := h.timeState
  lastMachineTime := h.lastMachineTime
  releaseQueue := h.releaseQueue

theorem AffectsEquiv.mskSt {aag : PASA L} {l : L} {s t : State Unit} (h : AffectsEquiv aag l s t) (a b : Irq → Bool) :
    AffectsEquiv aag l (Fl4ProofsA64.P4.mskSt s a) (Fl4ProofsA64.P4.mskSt t b) :=
  fun hc => StatesEquivFor.mskSt (h hc) a b

/-- A machine operation that only rewrites the IRQ masks respects the equivalence. -/
theorem doMachineOp_irqMask_rr (aag : PASA L) (l : L) {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {mop : MachineMonad Unit} (hmop : ∀ (ms : MachineState) (z : Unit × MachineState), z ∈ (mop ms).1 → ∃ m, z.2 = { ms with irqMasks := m })
    {x y : Unit × State Unit} (hx : x ∈ ((doMachineOp mop : SMonad Unit Unit) s).1) (hy : y ∈ ((doMachineOp mop : SMonad Unit Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨ms, hs, hz⟩ := doMachineOp_mem hx
  obtain ⟨ms', hs', hz'⟩ := doMachineOp_mem hy
  obtain ⟨m, hm⟩ := hmop _ _ hz
  obtain ⟨m', hm'⟩ := hmop _ _ hz'
  dsimp only at hm hm'
  rw [hs, hs', hm, hm']
  exact ⟨hI.mskSt m m', hA.mskSt m m'⟩

/-- `AckIrq`. -/
theorem ackIrq_rr (aag : PASA L) (l : L) {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {irq : Irq}
    {x y : Unit × State Unit} (hx : x ∈ ((archInvokeIrqHandler (.aCKIrq irq) : SMonad Unit Unit) s).1)
    (hy : y ∈ ((archInvokeIrqHandler (.aCKIrq irq) : SMonad Unit Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold archInvokeIrqHandler at hx hy
  refine doMachineOp_irqMask_rr aag l hI hA (mop := if config_ARM_GIC_V3 then deactivateInterrupt irq else maskInterrupt false irq) ?_ hx hy
  intro ms z hz
  split at hz
  · unfold deactivateInterrupt at hz
    obtain ⟨y1, hy1, h1⟩ := hz
    unfold maskInterrupt at h1
    have e : y1 = ((), ms) := hy1.2
    exact ⟨Function.update ms.irqMasks irq false, by rw [(Prod.mk.inj (show z = _ from h1)).2, e]⟩
  · unfold maskInterrupt at hz
    exact ⟨Function.update ms.irqMasks irq false, (Prod.mk.inj (show z = _ from hz)).2⟩

/-- The IRQ's slot is read equal in both runs when the IRQ is observed. -/
theorem irqNode_agree {aag : PASA L} {s t : State Unit} (hI : ReadsEquiv aag s t) {irq : Irq} (hirq : aag.canReadIrq irq) :
    s.interruptIrqNode irq = t.interruptIrqNode irq :=
  (hI.states (aag.irqAbs irq) hirq).irqNode irq rfl

/-- `ClearIRQHandler`: `capDeleteOne` of the IRQ's slot. -/
theorem clearIrqHandler_rr (aag : PASA L) (l : L) {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (ps : PasRefined aag s) (pt : PasRefined aag t) (hwf : PolicyWfNI aag) {irq : Irq} (hirq : aag.canReadIrq irq)
    (hnode : aag.canRead (s.interruptIrqNode irq))
    (hfs : ∀ cap, capsOfState s (s.interruptIrqNode irq, []) = some cap → FinalObs aag s cap)
    (hft : ∀ cap, capsOfState t (s.interruptIrqNode irq, []) = some cap → FinalObs aag t cap)
    (hF : ∀ cap, capsOfState s (s.interruptIrqNode irq, []) = some cap → isFinalCap' cap s → ∀ x ∈ ((fastFinalise cap true : SMonad Unit Unit) s).1,
      ∀ y ∈ ((fastFinalise cap true : SMonad Unit Unit) t).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    {x y : Unit × State Unit} (hx : x ∈ ((invokeIrqHandler (.clearIRQHandler irq) : SMonad Unit Unit) s).1)
    (hy : y ∈ ((invokeIrqHandler (.clearIRQHandler irq) : SMonad Unit Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold invokeIrqHandler at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  have e1 : y1 = ((s.interruptIrqNode irq, []), s) := hy1
  have f1 : z1 = ((t.interruptIrqNode irq, []), t) := hz1
  subst e1 f1
  have hn := irqNode_agree hI hirq
  dsimp only at h1 g1
  rw [← hn] at g1
  exact capDeleteOne_rr aag l hI hA hnode (CdtSame.ofPas ps hwf _) (CdtSame.ofPas pt hwf _) hfs hft hF h1 g1

/-- `SetIRQHandler`: `capDeleteOne` of the IRQ's slot, then `capInsert` of the notification cap into it. -/
theorem setIrqHandler_rr (aag : PASA L) (l : L) {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (ps : PasRefined aag s) (pt : PasRefined aag t) (hwf : PolicyWfNI aag) {irq : Irq} {cap : Cap} {slot : CslotPtr} (hirq : aag.canReadIrq irq)
    (hnode : aag.canRead (s.interruptIrqNode irq)) (hslot : aag.canRead slot.1)
    (hfs : ∀ c, capsOfState s (s.interruptIrqNode irq, []) = some c → FinalObs aag s c)
    (hft : ∀ c, capsOfState t (s.interruptIrqNode irq, []) = some c → FinalObs aag t c)
    (hF : ∀ c, capsOfState s (s.interruptIrqNode irq, []) = some c → isFinalCap' c s → ∀ x ∈ ((fastFinalise c true : SMonad Unit Unit) s).1,
      ∀ y ∈ ((fastFinalise c true : SMonad Unit Unit) t).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    {x y : Unit × State Unit} (hx : x ∈ ((invokeIrqHandler (.setIRQHandler irq cap slot) : SMonad Unit Unit) s).1)
    (hy : y ∈ ((invokeIrqHandler (.setIRQHandler irq cap slot) : SMonad Unit Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold invokeIrqHandler at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  have e1 : y1 = ((s.interruptIrqNode irq, []), s) := hy1
  have f1 : z1 = ((t.interruptIrqNode irq, []), t) := hz1
  subst e1 f1
  have hn := irqNode_agree hI hirq
  dsimp only at h1 g1
  rw [← hn] at g1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  obtain ⟨hI2, hA2⟩ := capDeleteOne_rr aag l hI hA hnode (CdtSame.ofPas ps hwf _) (CdtSame.ofPas pt hwf _) hfs hft hF hy2 hz2
  exact capInsert_rr aag l hI2 hA2 hslot hnode h2 g2

/-- `IRQControl irq handlerSlot controlSlot`: `setIrqState .irqSignal` then `capInsert` of the new IRQ-handler cap. -/
theorem irqControl_rr (aag : PASA L) (l : L) {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {irq : Irq}
    {handlerSlot controlSlot : CslotPtr} (hc : aag.canRead controlSlot.1) (hh : aag.canRead handlerSlot.1) {x y : Unit × State Unit}
    (hx : x ∈ ((do setIrqState .irqSignal irq; capInsert (.irqHandlerCap irq) controlSlot handlerSlot : SMonad Unit Unit) s).1)
    (hy : y ∈ ((do setIrqState .irqSignal irq; capInsert (.irqHandlerCap irq) controlSlot handlerSlot : SMonad Unit Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨hI1, hA1⟩ := setIrqState_rr aag l hI hA hy1 hz1
  exact capInsert_rr aag l hI1 hA1 hc hh h1 g1

end

end Fl4ProofsA64.P4
