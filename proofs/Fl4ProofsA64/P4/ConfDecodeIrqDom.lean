/-
P4 (DESIGN.md §9), confidentiality **C4 decode, IRQ and domain invocations** (l4v `decode_irq_control_invocation_reads_respects`,
`decode_irq_handler_invocation_reads_respects`, `decode_domain_invocation`): `NdSimE`.

* `decodeDomainInvocation`: the set-domain arm reads no state (the thread cap comes from the extra caps); the schedule arms read the
  domain schedule (`domainList`, `domainStartIndex`), which is **not** part of `ReadsEquiv` (state-independent configuration, `ConfEquiv`
  header: C5) and is the named premise **`hdl`** [S]; **it is removed when C5 adds `domainList` / `domainStartIndex` to `ReadsEquiv` as shared fields**.
* `decodeIrqControlInvocation`: the generic arm's `archCheckIrq` always fails on AArch64; the arch arms (trigger variant, SGI signal) read the
  IRQ's state (`isIrqActive`) and walk the destination CNode (`lookupTargetSlot`, `ensureEmpty`). The IRQ state of `irq` is equal when the subject
  reads the IRQ's label: premise **`hirq`**, **derived** at the top (`irqControl_read`: holding the `IRQControl` cap gives `control` over every IRQ label, `PolicyWf` clause 1 puts those labels in the subject's, which it reads).
  The CNode cap passed is a subject CNode (`hcps`).
* `decodeIrqHandlerInvocation`: reads nothing.

Premises: `hdl` [S], `hirq` (derived in `ConfDecodeTop`), the caps of the call are the subject's own. No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfDecodeBase

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

theorem decodeDomainSet_sim {s s' : State Unit} (args : List Data) (excs : List (Cap × CslotPtr)) :
    NdSimE (decodeDomainSet args excs : SEMonad Unit DomainInvocation) s s' := by
  unfold decodeDomainSet
  cases args <;> nd_pure

theorem decodeDomainScheduleSetStart_sim {s s' : State Unit} (hdl : s.domainList = s'.domainList) (args : List Data) :
    NdSimE (decodeDomainScheduleSetStart args : SEMonad Unit DomainInvocation) s s' := by
  unfold decodeDomainScheduleSetStart
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.liftE (NdSim.gets hdl)) (fun _ _ => ?_)
  nd_pure

theorem decodeDomainScheduleConfigure_sim {s s' : State Unit} (hdl : s.domainList = s'.domainList)
    (hst : s.domainStartIndex = s'.domainStartIndex) (args : List Data) :
    NdSimE (decodeDomainScheduleConfigure args : SEMonad Unit DomainInvocation) s s' := by
  unfold decodeDomainScheduleConfigure
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.liftE (NdSim.gets hdl)) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.liftE (NdSim.gets hst)) (fun _ _ => ?_)
  nd_pure

theorem decodeDomainInvocation_sim {s s' : State Unit} (hdl : s.domainList = s'.domainList)
    (hst : s.domainStartIndex = s'.domainStartIndex) (label : Data) (args : List Data) (excs : List (Cap × CslotPtr)) :
    NdSimE (decodeDomainInvocation label args excs : SEMonad Unit DomainInvocation) s s' := by
  unfold decodeDomainInvocation
  split
  · exact decodeDomainSet_sim args excs
  · exact decodeDomainScheduleConfigure_sim hdl hst args
  · exact decodeDomainScheduleSetStart_sim hdl args
  · exact NdSimE.throwError _ s s'

theorem decodeIrqHandlerInvocation_sim {s s' : State Unit} (label : Data) (irq : Irq) (cps : List (Cap × CslotPtr)) :
    NdSimE (decodeIrqHandlerInvocation label irq cps : SEMonad Unit IrqHandlerInvocation) s s' := by
  unfold decodeIrqHandlerInvocation
  nd_pure

theorem archCheckIrq_sim (w : Data) (s s' : State Unit) : NdSimE (archCheckIrq w : SEMonad Unit Unit) s s' := by
  unfold archCheckIrq; exact NdSimE.whenE fun _ => NdSimE.throwError _ s s'

/-- The IRQ's state is equal in two runs when the subject reads the IRQ's label. -/
theorem isIrqActive_sim (aag : PASA L) {s s' : State Unit} (hI : ReadsEquiv aag s s') {irq : Irq} (hirq : aag.canReadIrq irq) :
    NdSim (isIrqActive irq : SMonad Unit Bool) s s' := by
  unfold isIrqActive getIrqState
  exact NdSim.liftM _ (NdSim.gets ((hI.states _ hirq).irqStates irq rfl))

theorem archDecodeIrqControlInvocation_sim (aag : PASA L) (l : L) {s s' : State Unit} (hp : PasRefined aag s)
    (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') (hirq : ∀ irq, aag.canReadIrq irq) (label : Data) (args : List Data)
    (srcSlot : CslotPtr) {cps : List Cap} (hcps : ∀ c ∈ cps, ∀ o r g, c = .cnodeCap o r g → aag.objAbs o = aag.subject) :
    NdSimE (archDecodeIrqControlInvocation label args srcSlot cps : SEMonad Unit ArchIrqControlInvocation) s s' := by
  have own : ∀ {croot : Cap} {ptr : CapRef} {depth : Nat} {slot : CslotPtr},
      (∀ o r g, croot = .cnodeCap o r g → aag.objAbs o = aag.subject) →
      (Except.ok slot, s) ∈ ((lookupSlotForCnodeOp false croot ptr depth : SEMonad Unit CslotPtr) s).1 →
      aag.objAbs slot.1 = aag.subject := fun hc h => (lookupSlotForCnodeOp_owned' hp hc h).2
  have hc0 : ∀ hl : 1 ≤ cps.length, ∀ o r g, (the cps[0]? : Cap) = .cnodeCap o r g → aag.objAbs o = aag.subject := fun hl =>
    hcps _ (the_getElem_mem cps 0 hl)
  unfold archDecodeIrqControlInvocation
  refine NdSimE.ite (fun _ => NdSimE.ite (fun hbig => ?_) (fun _ => NdSimE.throwError _ s s')) (fun _ => NdSimE.ite
    (fun _ => NdSimE.ite (fun hbig => ?_) (fun _ => NdSimE.throwError _ s s')) (fun _ => NdSimE.throwError _ s s'))
  · refine NdSimE.bind (archCheckIrq_sim _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (isIrqActive_sim aag hI (hirq _))) (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA false (hc0 hbig.2) _ _) (fun dest hd => ?_)
    refine NdSimE.bind (ensureEmpty_sim aag l hI hA (own (hc0 hbig.2) hd)) (fun _ _ => ?_)
    exact NdSimE.returnOk _ s s'
  · refine NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA false (hc0 hbig.2) _ _) (fun dest hd => ?_)
    refine NdSimE.bind (ensureEmpty_sim aag l hI hA (own (hc0 hbig.2) hd)) (fun _ _ => ?_)
    exact NdSimE.returnOk _ s s'

theorem decodeIrqControlInvocation_sim (aag : PASA L) (l : L) {s s' : State Unit} (hp : PasRefined aag s)
    (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') (hirq : ∀ irq, aag.canReadIrq irq) (label : Data) (args : List Data)
    (srcSlot : CslotPtr) {cps : List Cap} (hcps : ∀ c ∈ cps, ∀ o r g, c = .cnodeCap o r g → aag.objAbs o = aag.subject) :
    NdSimE (decodeIrqControlInvocation label args srcSlot cps : SEMonad Unit IrqControlInvocation) s s' := by
  have own : ∀ {croot : Cap} {ptr : CapRef} {depth : Nat} {slot : CslotPtr},
      (∀ o r g, croot = .cnodeCap o r g → aag.objAbs o = aag.subject) →
      (Except.ok slot, s) ∈ ((lookupSlotForCnodeOp false croot ptr depth : SEMonad Unit CslotPtr) s).1 →
      aag.objAbs slot.1 = aag.subject := fun hc h => (lookupSlotForCnodeOp_owned' hp hc h).2
  unfold decodeIrqControlInvocation
  refine NdSimE.ite (fun _ => NdSimE.ite (fun hbig => ?_) (fun _ => NdSimE.throwError _ s s')) (fun _ => ?_)
  · refine NdSimE.bind (archCheckIrq_sim _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (isIrqActive_sim aag hI (hirq _))) (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    have hc0 : ∀ o r g, (the cps[0]? : Cap) = .cnodeCap o r g → aag.objAbs o = aag.subject := hcps _ (the_getElem_mem cps 0 hbig.2)
    refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA false hc0 _ _) (fun dest hd => ?_)
    refine NdSimE.bind (ensureEmpty_sim aag l hI hA (own hc0 hd)) (fun _ _ => ?_)
    exact NdSimE.returnOk _ s s'
  · exact NdSimE.bind (archDecodeIrqControlInvocation_sim aag l hp hI hA hirq label args srcSlot hcps) (fun _ _ => NdSimE.returnOk _ s s')

end

end Fl4ProofsA64.P4
