/-
P4 (DESIGN.md §9), S3b, AArch64: **`invokeIRQControl` / `invokeIRQHandler`** keep `Integrity ∧ PasRefined` (l4v `invoke_irq_control_pas_refined` /
`invoke_irq_control_respects`). The invocation inserts an IRQ-handler (or SGI-signal) cap derived from the held IRQ-control
cap into a slot of the subject's objects and, for the handler, sets the IRQ's state / trigger:
* the held `irqControlCap` gives `(subject, control, irqAbs i)` for **every** IRQ (`StateIrqsToPolicy`), so by `PolicyWf.1`
  `irqAbs i = subject` and the IRQ-state write is an `IntegrityIrq` of the subject's IRQ;
* the interrupt state write touches no `PasRefined` input; the interrupt mask / trigger writes are machine ops that keep
  the integrity-visible machine state (`MKp`);
* the cap insertion is `capInsert_step` (S2a), its derivation premise being `AuthDerived _ irqControlCap`.
Premises (`IrqCtlAuth`): the control slot holds `irqControlCap` and both slots belong to the subject (decode:
`lookupSlotForCnodeOp_owned`, `P4/AcDecodeS2c`).
-/
import Fl4ProofsA64.P4.AcCsIns
import Fl4ProofsA64.P4.AcTcbInst
import Fl4ProofsA64.P4.AcTcbFpu
import Fl4ProofsA64.P4.AcUtIVE
import Fl4ProofsA64.P4.AcDecodeS2c

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem authDerived_irqHandler (i : Irq) : AuthDerived (.irqHandlerCap i) .irqControlCap := by
  refine { refs := ?_, auth := ?_, untyped := ?_, reply := ?_, asid := ?_, irq := ?_ }
  · intro o h; simp [objRefsAc, objRefs] at h
  · intro a h; simpa [capAuthConferred] using h
  · intro o h; simp [untypedRange] at h
  · intro r r' h; cases h
  · intro a asid h; cases h
  · intro i' _; simp [capIrqsControlled]

theorem authDerived_sgi (irq : SgiIrq) (target : SgiTarget) :
    AuthDerived (.archObjectCap (.sgiSignalCap irq target)) .irqControlCap := by
  refine { refs := ?_, auth := ?_, untyped := ?_, reply := ?_, asid := ?_, irq := ?_ }
  · intro o h; simp [objRefsAc, archObjRefsAc, objRefs, aobjRef] at h
  · intro a h; simpa [capAuthConferred, archCapAuthConferred] using h
  · intro o h; simp [untypedRange] at h
  · intro r r' h; cases h
  · intro a asid h ha
    cases h
    simp [acapAsid] at ha
  · intro i' h; simp [capIrqsControlled] at h

/-- A held IRQ-control cap of the subject's slot: the subject controls every IRQ. -/
theorem irqAbs_of_ctl {σ : State Z} (hp : PasRefined aag σ) {c : CslotPtr} (hs : aag.objAbs c.1 = aag.subject)
    (hc : capsOfState σ c = some .irqControlCap) (irq : Irq) : aag.irqAbs irq = aag.subject := by
  have := hp.irqs _ _ _ (StateIrqsToPolicy.controlled c .irqControlCap irq hc (by simp [capIrqsControlled]))
  rw [hs] at this
  exact (hp.wf.1 _ this).symm

/-- Writing the state of a subject-controlled IRQ is an `Integrity` step. -/
theorem Integrity.of_irqStateSet {σ : State Z} {irq : Irq} {st : IrqState} (hirq : aag.irqAbs irq = aag.subject) :
    Integrity aag σ { σ with interruptStates := Function.update σ.interruptStates irq st } :=
  { Integrity.of_frame (Frame.refl σ) with
    irq := fun i => by
      by_cases hi : i = irq
      · subst hi; exact Or.inr (by simp [hirq])
      · exact Or.inl (by simp [Function.update_of_ne hi]) }

/-- `setIrqState` for a subject-controlled IRQ, with the control slot's content as a side invariant. -/
theorem setIrqState_iv {c : CslotPtr} (st : IrqState) (irq : Irq) (hirq : aag.irqAbs irq = aag.subject) :
    IV aag (fun s : State Z => PasRefined aag s ∧ capsOfState s c = some .irqControlCap)
      (setIrqState st irq : SMonad Z Unit)
      (fun _ s => PasRefined aag s ∧ capsOfState s c = some .irqControlCap) := by
  unfold setIrqState
  have hk : MKp (maskInterrupt (decide (st = IrqState.irqInactive)) irq) := by
    unfold maskInterrupt; exact MKp.modify _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
  refine IV.bind (Q' := fun _ s => PasRefined aag s ∧ capsOfState s c = some .irqControlCap)
    (IV.modify _ (fun s _ => Integrity.of_irqStateSet hirq) fun s hs => ⟨hs.1.of_same rfl rfl rfl rfl, hs.2⟩)
    fun _ => IV.doMachineOp _ (fun ms a ms' h' => hk ms (a, ms') h') ?_
  intro a s ms' hs _
  exact ⟨hs.1.of_same rfl rfl rfl rfl, hs.2⟩

/-- `capInsert` of a cap derived from the held IRQ-control cap, between slots of the subject's objects. -/
theorem ctlInsert_iv {c : CslotPtr} (d : CslotPtr) (new : Cap) (hder : AuthDerived new .irqControlCap)
    (hs : aag.objAbs c.1 = aag.subject) (hd : aag.objAbs d.1 = aag.subject) :
    IV aag (fun s : State Z => PasRefined aag s ∧ capsOfState s c = some .irqControlCap)
      (capInsert new c d : SMonad Z Unit) (fun _ s => PasRefined aag s) := by
  intro s hs' x hx
  exact capInsert_step hs'.1 hs hd (fun srcCap h => by rw [hs'.2] at h; cases h; exact hder) hx

/-- The authority of an IRQ-control invocation: the control slot holds `irqControlCap`; both slots are the subject's. -/
def IrqCtlAuth (aag : PASA L) (σ : State Z) : IrqControlInvocation → Prop
  | .irqControl _ h c => capsOfState σ c = some .irqControlCap ∧ aag.objAbs c.1 = aag.subject ∧
      aag.objAbs h.1 = aag.subject
  | .archIRQControl (.armIRQControlInvocation _ h c _) => capsOfState σ c = some .irqControlCap ∧
      aag.objAbs c.1 = aag.subject ∧ aag.objAbs h.1 = aag.subject
  | .archIRQControl (.issueSGISignal _ _ c sgi) => capsOfState σ c = some .irqControlCap ∧
      aag.objAbs c.1 = aag.subject ∧ aag.objAbs sgi.1 = aag.subject

/-- **`invokeIRQControl` keeps `Integrity ∧ PasRefined`.** -/
theorem invokeIrqControl_step {σ : State Z} {ic : IrqControlInvocation} {y : Except Unit Unit × State Z}
    (hp : PasRefined aag σ) (ha : IrqCtlAuth aag σ ic) (h : y ∈ ((invokeIrqControl ic : PMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  cases ic with
  | irqControl irq hslot cslot =>
    obtain ⟨hc, hs, hd⟩ := ha
    unfold invokeIrqControl at h
    obtain ⟨a, s', hy, rfl⟩ := liftE_mem h
    have hirq := irqAbs_of_ctl hp hs hc irq
    exact (IV.bind (setIrqState_iv (c := cslot) .irqSignal irq hirq)
      (fun _ => ctlInsert_iv hslot _ (authDerived_irqHandler irq) hs hd) σ ⟨hp, hc⟩ (a, s') hy)
  | archIRQControl ai =>
    cases ai with
    | armIRQControlInvocation irq hslot cslot trig =>
      obtain ⟨hc, hs, hd⟩ := ha
      unfold invokeIrqControl archInvokeIrqControl withoutPreemption at h
      obtain ⟨a, s', hy, rfl⟩ := liftE_mem h
      have hirq := irqAbs_of_ctl hp hs hc irq
      exact (IV.bind (Q' := fun _ s => PasRefined aag s ∧ capsOfState s cslot = some .irqControlCap)
        (IV.doMachineOp (P := fun s : State Z => PasRefined aag s ∧ capsOfState s cslot = some .irqControlCap)
          (setIRQTrigger irq trig) (fun ms a ms' h' => MKp.machineOpLift _ ms (a, ms') h')
          (fun _ s _ hs' _ => ⟨hs'.1.of_same rfl rfl rfl rfl, hs'.2⟩))
        (fun _ => IV.bind (setIrqState_iv (c := cslot) .irqSignal irq hirq)
          (fun _ => ctlInsert_iv hslot _ (authDerived_irqHandler irq) hs hd)) σ ⟨hp, hc⟩ (a, s') hy)
    | issueSGISignal irq target cslot sgi =>
      obtain ⟨hc, hs, hd⟩ := ha
      unfold invokeIrqControl archInvokeIrqControl withoutPreemption at h
      obtain ⟨a, s', hy, rfl⟩ := liftE_mem h
      exact (ctlInsert_iv sgi _ (authDerived_sgi irq target) hs hd σ ⟨hp, hc⟩ (a, s') hy)

/-! ## `invokeIRQHandler` -/

theorem aCKIrq_keep (irq : Irq) : MKp (if config_ARM_GIC_V3 then deactivateInterrupt irq else maskInterrupt false irq) := by
  have hm : ∀ b i, MKp (maskInterrupt b i) := fun b i => by
    unfold maskInterrupt; exact MKp.modify _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
  refine MKp.ite _ ?_ (hm _ _)
  unfold deactivateInterrupt
  exact MKp.bind (MKp.assert _) fun _ => hm _ _

/-- The authority of an IRQ-handler invocation (the invoked `irqHandlerCap irq` is held in the subject's slot; for
`SetIRQHandler`, the notification cap comes from a slot of the subject's objects). -/
def IrqHdlAuth (aag : PASA L) (σ : State Z) : IrqHandlerInvocation → Prop
  | .aCKIrq _ => True
  | .setIRQHandler irq cap slot => HeldOwned aag σ (.irqHandlerCap irq) ∧ aag.objAbs slot.1 = aag.subject ∧
      capsOfState σ slot = some cap ∧ ∀ r r', cap ≠ .replyCap r r'
  | .clearIRQHandler irq => HeldOwned aag σ (.irqHandlerCap irq)

theorem irqAbs_of_handler {σ : State Z} (hp : PasRefined aag σ) {irq : Irq}
    (h : HeldOwned aag σ (.irqHandlerCap irq)) : aag.irqAbs irq = aag.subject := by
  obtain ⟨slot, hs, hc⟩ := h
  have := hp.irqs _ _ _ (StateIrqsToPolicy.controlled slot _ irq hc (by simp [capIrqsControlled]))
  rw [hs] at this
  exact (hp.wf.1 _ this).symm

/-- **`invokeIRQHandler` keeps `Integrity ∧ PasRefined`.** `hDel`: `capDeleteOne` of a slot of the subject's objects, from a
state with `G`. The insert's policy edges are those the cap had in its source slot (`capInsert_step_pol`), so nothing is
asked about that slot after the delete. -/
theorem invokeIrqHandler_step {σ : State Z} {ih : IrqHandlerInvocation} {y : Unit × State Z} (hp : PasRefined aag σ)
    (ha : IrqHdlAuth aag σ ih)
    {G : State Z → Prop} (hDel : ∀ slot : CslotPtr, aag.objAbs slot.1 = aag.subject → ∀ s : State Z, PasRefined aag s → G s →
      ∀ x ∈ ((capDeleteOne slot : SMonad Z Unit) s).1, Integrity aag s x.2 ∧ PasRefined aag x.2)
    (hG : G σ)
    (h : y ∈ ((invokeIrqHandler ih : SMonad Z Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  cases ih with
  | aCKIrq irq =>
    unfold invokeIrqHandler archInvokeIrqHandler at h
    exact PIV.doMachineOp (aCKIrq_keep irq) σ hp y h
  | clearIRQHandler irq =>
    unfold invokeIrqHandler at h
    have hirq := irqAbs_of_handler hp ha
    have key : IV aag (fun s : State Z => PasRefined aag s ∧ G s) (getIrqSlot irq >>= fun slot => capDeleteOne slot)
        (fun _ s => PasRefined aag s) :=
      IV.bind (Q' := fun slot s => (PasRefined aag s ∧ G s) ∧ aag.objAbs slot.1 = aag.subject)
        (IV.gets _ fun s hs => ⟨hs, by simp only; rw [hs.1.irqMap]; exact hirq⟩)
        (fun slot s hs x hx => hDel slot hs.2 s hs.1.1 hs.1.2 x hx)
    exact key σ ⟨hp, hG⟩ y h
  | setIRQHandler irq cap src =>
    obtain ⟨hh, hsrc, hcap, hnr⟩ := ha
    unfold invokeIrqHandler at h
    have hirq := irqAbs_of_handler hp hh
    have pol : ∀ slot : CslotPtr, aag.objAbs slot.1 = aag.subject → ∀ σ' : State Z, CapPolicyOk aag σ' slot.1 cap := by
      intro slot hd
      have e : aag.objAbs src.1 = aag.objAbs slot.1 := hsrc.trans hd.symm
      have P := (CapPolicyOk.of_slot hp hcap).stateFree hnr
      exact fun σ' => { objs := e ▸ (P σ').objs, untyped := e ▸ (P σ').untyped
                        reply := fun r r' _ _ _ c => absurd c (hnr r r'), replyLbl := fun r r' c => absurd c (hnr r r')
                        replyGrantOk := fun r r' c => absurd c (hnr r r'), asid := e ▸ (P σ').asid, irq := e ▸ (P σ').irq }
    have key : IV aag (fun s : State Z => PasRefined aag s ∧ G s)
        (getIrqSlot irq >>= fun irqSlot => capDeleteOne irqSlot >>= fun _ => capInsert cap src irqSlot)
        (fun _ s => PasRefined aag s) :=
      IV.bind (Q' := fun slot s => (PasRefined aag s ∧ G s) ∧ aag.objAbs slot.1 = aag.subject)
        (IV.gets _ fun s hs => ⟨hs, by simp only; rw [hs.1.irqMap]; exact hirq⟩)
        (fun slot => IV.bind (Q' := fun _ s => PasRefined aag s ∧ aag.objAbs slot.1 = aag.subject)
          (fun s hs x hx => ⟨(hDel slot hs.2 s hs.1.1 hs.1.2 x hx).1, (hDel slot hs.2 s hs.1.1 hs.1.2 x hx).2, hs.2⟩)
          (fun _ s hs x hx => capInsert_step_pol hs.1 hsrc hs.2 (pol slot hs.2) hx))
    exact key σ ⟨hp, hG⟩ y h

end

end Fl4ProofsA64.P4
