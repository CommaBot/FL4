/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, FL4's IRQControl decoder** (non-remapped labels), including `irqIssueIRQHandler`,
where FL4's `arch_check_irq` accepts the ISA IRQs on a machine without an IOAPIC (l4v's always refuses). The check reads only the
IOAPIC count, which `ReadsEquivX` fixes. **[S]** the premises of `decodeIrqControlInvocation_sim`. **Excluded**: the remapped IOAPIC
label (its machine operation is not covered by `X86HwP`). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfDecodeIrqDomX
import Fl4Spec.Ext.IrqControl

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xflx_checkIrq_sim {aag : PASX L} {s s' : State DetExt} (hI : ReadsEquivX aag s s') (w : Data) :
    NdSimE (fl4ArchCheckIrq w : SEMonad DetExt Unit) s s' := by
  unfold fl4ArchCheckIrq
  refine NdSimE.bind (NdSimE.liftE (xdb_gets hI.x64NumIoapics)) (fun _ _ => ?_)
  exact NdSimE.ite (fun _ => NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ => NdSimE.throwError _ s s')

/-- **`decode_irq_control_invocation_reads_respects`** for FL4's decoder, non-remapped labels. -/
theorem decodeFl4IrqControl_sim (aag : PASX L) (l : L) {s s' : State DetExt} (hp : PasRefined aag s)
    (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s') (hirq : ∀ irq, aag.canReadIrq irq) (label : Data) (args : List Data)
    (srcSlot : CslotPtr) {cps : List Cap} (hcps : ∀ c ∈ cps, ∀ o r g, c = .cnodeCap o r g → aag.objAbs o = aag.subject) :
    NdSimE (decodeFl4IrqControl false label args srcSlot cps : SEMonad DetExt Fl4IrqControlInvocation) s s' := by
  have hc0 : ∀ hl : 1 ≤ cps.length, ∀ o r g, (the cps[0]? : Cap) = .cnodeCap o r g → aag.objAbs o = aag.subject := fun hl =>
    hcps _ (the_getElem_mem cps 0 hl)
  unfold decodeFl4IrqControl
  rw [if_neg (by decide)]
  unfold NonDetE.liftME
  refine NdSimE.bind ?_ (fun _ _ => NdSimE.returnOk _ s s')
  unfold decodeIrqControlInvocationWith
  refine NdSimE.ite (fun _ => NdSimE.ite (fun hbig => ?_) (fun _ => NdSimE.throwError _ s s')) (fun _ => ?_)
  · refine NdSimE.bind (xflx_checkIrq_sim hI _) (fun _ _ => ?_)
    exact xdi_front aag l hp hI hA (hirq _) (hc0 hbig.2) _ _ (fun _ => NdSimE.returnOk _ s s')
  · unfold NonDetE.liftME
    exact NdSimE.bind (archDecodeIrqControlInvocation_sim aag l hp hI hA hirq label args srcSlot hcps)
      (fun _ _ => NdSimE.returnOk _ s s')

end

end Fl4Proofs.P4
