/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2e decode, IRQ and domain** (port of AArch64 `ConfDecodeIrqDom`).

The IRQ control / handler and domain decoders give the same result in two related states. Reads: the domain schedule
(`ReadsEquivX.domSched`), the IRQ states (`irqControl_read` for the holder of the IRQ control cap), the destination slot
(owned: looked up from an owned CNode cap), and on x86_64 the IOAPIC counts (`ReadsEquivX.x64NumIoapics` / `x64IoapicNirqs`).
The generic `irqIssueIRQHandler` arm always throws on x86_64 (`archCheckIrq`). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfDecodeBaseX
import Fl4Proofs.P4.AcCsDecodeInv

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem decodeDomainSet_sim {s s' : State DetExt} (args : List Data) (excs : List (Cap × CslotPtr)) :
    NdSimE (decodeDomainSet args excs : SEMonad DetExt DomainInvocation) s s' := by
  unfold decodeDomainSet
  cases args with
  | nil => exact NdSimE.bind (NdSimE.throwError _ s s') (fun _ _ => by
      xnd_when; split <;> xnd_fin)
  | cons x xs =>
    refine NdSimE.bind (NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s'))
      (fun _ _ => ?_)
    xnd_when
    split <;> xnd_fin

theorem decodeDomainScheduleSetStart_sim {s s' : State DetExt} (hdl : s.domainList = s'.domainList) (args : List Data) :
    NdSimE (decodeDomainScheduleSetStart args : SEMonad DetExt DomainInvocation) s s' := by
  unfold decodeDomainScheduleSetStart
  xnd_when
  xnd_ret
  refine NdSimE.bind (NdSimE.liftE (xdb_gets hdl)) (fun _ _ => ?_)
  repeat' (first | xnd_when | xnd_unless | xnd_ret | xnd_fin)

theorem decodeDomainScheduleConfigure_sim {s s' : State DetExt} (hdl : s.domainList = s'.domainList)
    (hst : s.domainStartIndex = s'.domainStartIndex) (args : List Data) :
    NdSimE (decodeDomainScheduleConfigure args : SEMonad DetExt DomainInvocation) s s' := by
  unfold decodeDomainScheduleConfigure
  repeat' (first
    | xnd_when | xnd_unless | xnd_ret | xnd_fin
    | refine NdSimE.bind (NdSimE.liftE (xdb_gets hdl)) (fun _ _ => ?_)
    | refine NdSimE.bind (NdSimE.liftE (xdb_gets hst)) (fun _ _ => ?_))

theorem decodeDomainInvocation_sim {s s' : State DetExt} (hdl : s.domainList = s'.domainList)
    (hst : s.domainStartIndex = s'.domainStartIndex) (label : Data) (args : List Data) (excs : List (Cap × CslotPtr)) :
    NdSimE (decodeDomainInvocation label args excs : SEMonad DetExt DomainInvocation) s s' := by
  unfold decodeDomainInvocation
  split
  · exact decodeDomainSet_sim args excs
  · exact decodeDomainScheduleConfigure_sim hdl hst args
  · exact decodeDomainScheduleSetStart_sim hdl args
  · exact NdSimE.throwError _ s s'

theorem decodeIrqHandlerInvocation_sim {s s' : State DetExt} (label : Data) (irq : Irq) (cps : List (Cap × CslotPtr)) :
    NdSimE (decodeIrqHandlerInvocation label irq cps : SEMonad DetExt IrqHandlerInvocation) s s' := by
  unfold decodeIrqHandlerInvocation
  refine NdSimE.ite (fun _ => NdSimE.returnOk _ s s') (fun _ => ?_)
  refine NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.ite (fun _ => NdSimE.returnOk _ s s') (fun _ => NdSimE.throwError _ s s'))
  refine NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throwError _ s s')
  exact NdSimE.ite (fun _ => NdSimE.returnOk _ s s') (fun _ => NdSimE.throwError _ s s')

theorem archCheckIrq_sim (w : Data) (s s' : State DetExt) : NdSimE (archCheckIrq w : SEMonad DetExt Unit) s s' :=
  NdSimE.throwError _ s s'

/-- The IRQ's state is equal in two runs when the subject reads the IRQ's label. -/
theorem isIrqActive_sim (aag : PASX L) {s s' : State DetExt} (hI : ReadsEquivX aag s s') {irq : Irq} (hirq : aag.canReadIrq irq) :
    NdSim (isIrqActive irq : SMonad DetExt Bool) s s' := by
  have e : s.interruptStates irq = s'.interruptStates irq := (hI.states _ hirq).irqStates irq rfl
  unfold isIrqActive getIrqState
  exact NdSim.bind (xdb_gets e) (fun _ _ => NdSim.pure _ s s')

/-- The common front of the three handler-issuing arms: the IRQ is inactive, the destination slot is empty. -/
theorem xdi_front (aag : PASX L) (l : L) {s s' : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s s')
    (hA : AffectsEquivX aag l s s') {irq : Irq} (hirq : aag.canReadIrq irq) {croot : Cap}
    (hc : ∀ o r g, croot = .cnodeCap o r g → aag.objAbs o = aag.subject) (ptr : CapRef) (depth : Nat) {β : Type}
    {k : CslotPtr → SEMonad DetExt β} (hk : ∀ d, NdSimE (k d) s s') :
    NdSimE (do
      let irqActive ← NonDetE.liftE <| isIrqActive irq
      NonDetE.whenE irqActive <| NonDetE.throwError .revokeFirst
      let destSlot ← lookupTargetSlot croot ptr depth
      ensureEmpty destSlot
      k destSlot : SEMonad DetExt β) s s' := by
  refine NdSimE.bind (NdSimE.liftE (isIrqActive_sim aag hI hirq)) (fun _ _ => ?_)
  xnd_when
  unfold lookupTargetSlot
  refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA false hc ptr depth) (fun dest hd => ?_)
  refine NdSimE.bind (ensureEmpty_sim aag l hI hA (lookupSlotForCnodeOp_owned' hp hc hd).2) (fun _ _ => ?_)
  exact hk dest

theorem archDecodeIrqControlInvocation_sim (aag : PASX L) (l : L) {s s' : State DetExt} (hp : PasRefined aag s)
    (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s') (hirq : ∀ irq, aag.canReadIrq irq) (label : Data) (args : List Data)
    (srcSlot : CslotPtr) {cps : List Cap} (hcps : ∀ c ∈ cps, ∀ o r g, c = .cnodeCap o r g → aag.objAbs o = aag.subject) :
    NdSimE (archDecodeIrqControlInvocation label args srcSlot cps : SEMonad DetExt ArchIrqControlInvocation) s s' := by
  have hc0 : ∀ hl : 1 ≤ cps.length, ∀ o r g, (the cps[0]? : Cap) = .cnodeCap o r g → aag.objAbs o = aag.subject := fun hl =>
    hcps _ (the_getElem_mem cps 0 hl)
  unfold archDecodeIrqControlInvocation
  refine NdSimE.ite (fun _ => NdSimE.ite (fun hbig => ?_) (fun _ => NdSimE.throwError _ s s')) (fun _ => NdSimE.ite
    (fun _ => NdSimE.ite (fun hbig => ?_) (fun _ => NdSimE.throwError _ s s')) (fun _ => NdSimE.throwError _ s s'))
  · xnd_when
    refine xdi_front aag l hp hI hA (hirq _) (hc0 hbig.2) _ _ (fun _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (xdb_gets hI.x64NumIoapics)) (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (xdb_gets hI.x64IoapicNirqs)) (fun _ _ => ?_)
    repeat' (first | xnd_when | xnd_fin)
  · xnd_when
    refine xdi_front aag l hp hI hA (hirq _) (hc0 hbig.2) _ _ (fun _ => ?_)
    repeat' (first | xnd_when | xnd_fin)

theorem decodeIrqControlInvocation_sim (aag : PASX L) (l : L) {s s' : State DetExt} (hp : PasRefined aag s)
    (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s') (hirq : ∀ irq, aag.canReadIrq irq) (label : Data) (args : List Data)
    (srcSlot : CslotPtr) {cps : List Cap} (hcps : ∀ c ∈ cps, ∀ o r g, c = .cnodeCap o r g → aag.objAbs o = aag.subject) :
    NdSimE (decodeIrqControlInvocation label args srcSlot cps : SEMonad DetExt IrqControlInvocation) s s' := by
  unfold decodeIrqControlInvocation
  refine NdSimE.ite (fun _ => NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throwError _ s s')) (fun _ => ?_)
  · exact NdSimE.bind (archCheckIrq_sim _ s s') (fun _ h => absurd (congrArg Prod.fst h) (by intro e; cases e))
  · unfold NonDetE.liftME
    exact NdSimE.bind (archDecodeIrqControlInvocation_sim aag l hp hI hA hirq label args srcSlot hcps)
      (fun _ _ => NdSimE.returnOk _ s s')

end

end Fl4Proofs.P4
