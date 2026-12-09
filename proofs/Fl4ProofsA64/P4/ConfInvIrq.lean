/-
P4 (DESIGN.md §9), confidentiality **C4, IRQ state writes**: `setIrqState` (l4v `set_irq_state_reads_respects`), and `emptySlot` with an IRQ-handler cleanup cap.

`setIrqState st irq` writes `interruptStates irq` and, through `maskInterrupt`, the machine's `irqMasks irq`. The same value is written at the same IRQ in both runs, so `StatesEquivFor`'s `irqStates` clause is kept
(whether or not `irq` is observed); the IRQ masks are not in `EquivMachine` (memory and device state only). No premise; no `sorry`.
-/
import Fl4ProofsA64.P4.ConfInvFinal2
import Fl4ProofsA64.P4.AcFinEmpty
import Fl4ProofsA64.P4.AcUtReset1

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The state after `setIrqState st irq`. -/
def irqSt (σ : State DetExt) (irq : Irq) (st : IrqState) : State DetExt :=
  { σ with interruptStates := Function.update σ.interruptStates irq st,
           machineState := { σ.machineState with irqMasks := Function.update σ.machineState.irqMasks irq (decide (st = .irqInactive)) } }

theorem setIrqState_mem {σ : State DetExt} {st : IrqState} {irq : Irq} {x : Unit × State DetExt}
    (h : x ∈ ((setIrqState st irq : SMonad DetExt Unit) σ).1) : x = ((), irqSt σ irq st) := by
  unfold setIrqState at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  have e : y = ((), { σ with interruptStates := Function.update σ.interruptStates irq st }) := hy
  subst e
  obtain ⟨ms', hs, hm⟩ := doMachineOp_mem h1
  have hm' : ms' = { σ.machineState with irqMasks := Function.update σ.machineState.irqMasks irq (decide (st = .irqInactive)) } := by
    unfold maskInterrupt at hm
    exact (Prod.mk.inj hm).2
  refine Prod.ext rfl ?_
  show x.2 = irqSt σ irq st
  rw [hs, hm']
  rfl

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem irqSt (h : StatesEquivFor P Q R S s t) (irq : Irq) (st : IrqState) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.irqSt s irq st) (Fl4ProofsA64.P4.irqSt t irq st) where
  kheap := h.kheap
  machine := ⟨h.machine.1, h.machine.2⟩
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := fun i hi => by
    show Function.update s.interruptStates irq st i = Function.update t.interruptStates irq st i
    by_cases e : i = irq
    · subst e; simp [Function.update_self]
    · simp [Function.update_of_ne e, h.irqStates i hi]
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

theorem ReadsEquiv.irqSt {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (irq : Irq) (st : IrqState) :
    ReadsEquiv aag (Fl4ProofsA64.P4.irqSt s irq st) (Fl4ProofsA64.P4.irqSt t irq st) where
  states := fun P hP => (h.states P hP).irqSt irq st
  curThread := h.curThread
  curDomain := h.curDomain
  schedulerAction := h.schedulerAction
  irqState := h.irqState
  curSc := h.curSc
  curTime := h.curTime
  consumedTime := h.consumedTime
  domainTime := h.domainTime
  domSched := h.domSched
  workUnits := h.workUnits
  timeState := h.timeState
  lastMachineTime := h.lastMachineTime
  irqMasks := by
    show Function.update s.machineState.irqMasks irq _ = Function.update t.machineState.irqMasks irq _
    rw [h.irqMasks]
  releaseQueue := h.releaseQueue

theorem AffectsEquiv.irqSt {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (irq : Irq) (st : IrqState) :
    AffectsEquiv aag l (Fl4ProofsA64.P4.irqSt s irq st) (Fl4ProofsA64.P4.irqSt t irq st) :=
  fun hc => StatesEquivFor.irqSt (h hc) irq st

/-- **`setIrqState` respects the equivalence**: the same state is written at the same IRQ in both runs. -/
theorem setIrqState_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {st : IrqState} {irq : Irq}
    {x y : Unit × State DetExt} (hx : x ∈ ((setIrqState st irq : SMonad DetExt Unit) s).1) (hy : y ∈ ((setIrqState st irq : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  rw [setIrqState_mem hx, setIrqState_mem hy]
  exact ⟨hI.irqSt irq st, hA.irqSt irq st⟩

/-- **`emptySlot` with an IRQ-handler cleanup cap.** -/
theorem emptySlot_rr_irq (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {slot : CslotPtr}
    {irq : Irq} (hsl : aag.canRead slot.1) (hcs : CdtSame aag s slot) (hct : CdtSame aag t slot)
    (hps : CdtParentSame aag s slot) (hpt : CdtParentSame aag t slot) {x y : Unit × State DetExt}
    (hx : x ∈ ((emptySlot slot (.irqHandlerCap irq) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((emptySlot slot (.irqHandlerCap irq) : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨cap, hc, hx'⟩ := emptySlot_decomp hx
  obtain ⟨cap', hc', hy'⟩ := emptySlot_decomp hy
  have hkh : s.kheap slot.1 = t.kheap slot.1 := kheap_eq_of_obs hI hA (Or.inl hsl)
  have hcaps : capsOfState s slot = capsOfState t slot := by unfold capsOfState; rw [hkh]
  obtain rfl : cap = cap' := by
    rw [hcaps] at hc
    exact Option.some.inj (hc.symm.trans hc')
  obtain ⟨p, c⟩ := slot
  rcases hx' with ⟨hn, rfl⟩ | ⟨hn, s2, h2, hz⟩ <;> rcases hy' with ⟨hn', rfl⟩ | ⟨hn', t2, h2', hz'⟩
  · exact ⟨hI, hA⟩
  · exact absurd hn hn'
  · exact absurd hn' hn
  · obtain ⟨I2, A2⟩ := setCap_rr aag l (hI.emS hcs hct hps hpt) (hA.emS hcs hct hps hpt) hsl h2 h2'
    exact setIrqState_rr aag l I2 A2 hz hz'

/-- **`emptySlot` for every cleanup cap** (`archPostCapDeletion` is `return ()`: only the IRQ-handler cleanup does anything). -/
theorem emptySlot_rr_any (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {slot : CslotPtr}
    {cl : Cap} (hsl : aag.canRead slot.1) (hcs : CdtSame aag s slot) (hct : CdtSame aag t slot)
    (hps : CdtParentSame aag s slot) (hpt : CdtParentSame aag t slot) {x y : Unit × State DetExt}
    (hx : x ∈ ((emptySlot slot cl : SMonad DetExt Unit) s).1) (hy : y ∈ ((emptySlot slot cl : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  by_cases h : ∃ irq, cl = .irqHandlerCap irq
  · obtain ⟨irq, rfl⟩ := h
    exact emptySlot_rr_irq aag l hI hA hsl hcs hct hps hpt hx hy
  · exact emptySlot_rr aag l hI hA hsl (fun irq e => h ⟨irq, e⟩) hcs hct hps hpt hx hy

end

end Fl4ProofsA64.P4
