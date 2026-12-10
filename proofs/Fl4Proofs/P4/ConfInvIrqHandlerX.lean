/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, `invokeIrqHandler`** (l4v `invoke_irq_handler_reads_respects`): `ACKIrq`, `ClearIRQHandler`,
`SetIRQHandler`.

`ClearIRQHandler` is `deletingIrqHandler` (`deletingIrqHandler_rr`). `SetIRQHandler` deletes the old handler and then inserts the new cap
into the IRQ's slot (`capInsert_rr`); the CDT labelling it needs survives the deletion (`xih_del_lab`).

Premises (`XihDel`, all [S]): the IRQ is readable, `PasRefined` of the first state, `CdtLab` of both, `FinalAgree`, and `XffPre` of the cap
that is final in the IRQ's slot; for `SetIRQHandler` also a readable source slot with the IRQ's label. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfFinHelpX
import Fl4Proofs.P4.ConfCsInsX
import Fl4Proofs.P4.ConfIrqX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- Deleting an IRQ's handler keeps the CDT edges inside labels. -/
theorem xih_del_lab {aag : PASX L} {σ : State DetExt} (h : CdtLab aag σ) {irq : Irq} {y : Unit × State DetExt}
    (hy : y ∈ ((deletingIrqHandler irq : SMonad DetExt Unit) σ).1) : CdtLab aag y.2 := by
  unfold deletingIrqHandler getIrqSlot at hy
  obtain ⟨a, ha, h1⟩ := bind_mem hy
  have ea : a = ((σ.interruptIrqNode irq, []), σ) := ha
  rw [ea] at h1
  obtain ⟨cap, -, hc⟩ := capDeleteOne_decomp h1
  rcases hc with ⟨-, e⟩ | ⟨-, s4, h4, h5⟩
  · rw [e]; exact h
  have l4 : CdtLab aag s4 := cdtLab_of h (fastFinalise_keepCdt _ _ _ _ h4)
  obtain ⟨cap2, -, hc2⟩ := emptySlot_decomp h5
  rcases hc2 with ⟨-, e⟩ | ⟨-, s2, h6, h7⟩
  · rw [e]; exact l4
  have e7 : y = ((), s2) := pure_mem h7
  rw [e7]
  exact cdtLab_of (l4.emS _) (setCap_cdt' h6)

/-- What deleting the IRQ's handler asks of the two runs. -/
structure XihDel (aag : PASX L) (s t : State DetExt) (irq : Irq) : Prop where
  rd : SubjectReads aag.policy aag.subject (aag.irqAbs irq)
  refined : PasRefined aag s
  labS : CdtLab aag s
  labT : CdtLab aag t
  final : FinalAgree aag s t
  ff : ∀ cap, capsOfState s (s.interruptIrqNode irq, []) = some cap → isFinalCap' cap s → XffPre aag s cap ∧ XffPre aag t cap

/-- The premises of each arm. -/
def XihOk (aag : PASX L) (s t : State DetExt) : IrqHandlerInvocation → Prop
  | .aCKIrq _ => True
  | .clearIRQHandler irq => XihDel aag s t irq
  | .setIRQHandler irq _ slot => XihDel aag s t irq ∧ aag.canRead slot.1 ∧ aag.objAbs slot.1 = aag.irqAbs irq

/-- **`SetIRQHandler`**. -/
theorem xih_set_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {irq : Irq} (cap : Cap) {slot : CslotPtr} (h : XihDel aag s t irq) (hsr : aag.canRead slot.1)
    (hlab : aag.objAbs slot.1 = aag.irqAbs irq) :
    ERun aag l (invokeIrqHandler (.setIRQHandler irq cap slot) : SMonad DetExt Unit) s t := fun x hx y hy => by
  have e : s.interruptIrqNode irq = t.interruptIrqNode irq := (hI.states _ h.rd).irqNode irq rfl
  have hn : aag.objAbs (s.interruptIrqNode irq) = aag.irqAbs irq := h.refined.irqMap irq
  have hnr : aag.canRead (s.interruptIrqNode irq) := by
    show SubjectReads aag.policy aag.subject (aag.objAbs (s.interruptIrqNode irq))
    rw [hn]; exact h.rd
  unfold invokeIrqHandler getIrqSlot at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  have ea : a = ((s.interruptIrqNode irq, []), s) := ha
  have eb : b = ((t.interruptIrqNode irq, []), t) := hb
  rw [ea] at hx1
  rw [eb, ← e] at hy1
  obtain ⟨c, hc, hx2⟩ := bind_mem hx1
  obtain ⟨d, hd, hy2⟩ := bind_mem hy1
  have hc' : c ∈ ((deletingIrqHandler irq : SMonad DetExt Unit) s).1 :=
    ⟨((s.interruptIrqNode irq, []), s), rfl, hc⟩
  have hd' : d ∈ ((deletingIrqHandler irq : SMonad DetExt Unit) t).1 :=
    ⟨((t.interruptIrqNode irq, []), t), rfl, by rw [← e]; exact hd⟩
  obtain ⟨-, I1, A1⟩ := deletingIrqHandler_rr hI hA h.rd h.refined h.labS h.labT h.final h.ff c hc' d hd'
  have ls := xih_del_lab h.labS hc'
  have lt := xih_del_lab h.labT hd'
  exact capInsert_rr I1 A1 cap hsr hnr (hlab.trans hn.symm) (ls.parent _) (ls.parent _) (lt.parent _) (lt.parent _) hx2 hy2

/-- **`invoke_irq_handler_reads_respects`**. -/
theorem invokeIrqHandler_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (i : IrqHandlerInvocation) (h : XihOk aag s t i) : ERun aag l (invokeIrqHandler i : SMonad DetExt Unit) s t := by
  cases i with
  | aCKIrq irq => exact ackIrq_rr hI hA irq
  | clearIRQHandler irq =>
    exact deletingIrqHandler_rr hI hA h.rd h.refined h.labS h.labT h.final h.ff
  | setIRQHandler irq cap slot => exact xih_set_rr hI hA cap h.1 h.2.1 h.2.2

/-- The `invokeIRQHandler` arm of `performInvocation`. -/
theorem xih_perform_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (block call donate : Bool) (i : IrqHandlerInvocation) (h : XihOk aag s t i) :
    ERun aag l (performInvocation block call donate (.invokeIRQHandler i) : PMonad DetExt (List Data)) s t := by
  unfold performInvocation
  refine err_bind (liftE_rr (invokeIrqHandler_rr hI hA i h)) (fun _ s1 t1 _ _ I1 A1 => fun a ha b hb => ?_)
  change a ∈ ({(Except.ok [], s1)} : Set _) at ha
  change b ∈ ({(Except.ok [], t1)} : Set _) at hb
  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
  exact ⟨rfl, I1, A1⟩

end

end Fl4Proofs.P4
