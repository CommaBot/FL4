import L4vRefX64.Equiv.Ipc
import L4vRefX64.Equiv.Hardware
import L4vRefX64.Spec.Interrupt_A

namespace L4vRefX64.Equiv.Interrupt

open L4vRefX64.Prim L4vRefX64.Spec L4vRefX64.Rel
open L4vRefX64.Equiv.Machine L4vRefX64.Equiv.KHeap L4vRefX64.Equiv.CSpaceAcc
open L4vRefX64.Equiv.Ipc L4vRefX64.Equiv.CSpace L4vRefX64.Equiv.Hardware
open Fl4Spec Classical

noncomputable section

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem ackInterrupt_equiv (irq : BitVec 8) :
    MRel (MachineStateRel RestRel) Eq (MachineOps.ackInterrupt irq) (Fl4Spec.ackInterrupt irq) :=
  mrel_return rfl

theorem ackDeadlineIRQ_equiv :
    MRel (MachineStateRel RestRel) Eq MachineOps.ackDeadlineIRQ Fl4Spec.ackDeadlineIRQ :=
  mrel_return rfl

theorem archMaskIrqSignal_equiv (irq : BitVec 8) :
    MRel SR Eq (ArchInterrupt_A.arch_mask_irq_signal irq) (Fl4Spec.archMaskIrqSignal irq) :=
  mrel_doMachineOp (maskInterrupt_equiv true irq)

theorem handleReservedIrq_equiv (irq : BitVec 8) :
    MRel SR Eq (ArchInterrupt_A.handle_reserved_irq irq) (Fl4Spec.handleReservedIrq irq) :=
  mrel_return rfl

theorem handleSpuriousIrq_equiv :
    MRel SR Eq ArchInterrupt_A.handle_spurious_irq Fl4Spec.handleSpuriousIrq :=
  mrel_return rfl

private theorem getIrqSlot_valid (irq : BitVec 8) :
    MRel SR (fun slH slL => slL = slH ∧ slH.2 = [])
      (KHeap_A.get_irq_slot irq) (Fl4Spec.getIrqSlot irq) := by
  unfold KHeap_A.get_irq_slot Fl4Spec.getIrqSlot
  exact mrel_gets fun _ _ hs => by simp [hs.interruptIrqNode_eq]

private theorem signalCap_condition (cH : Structures_A.cap) :
    holConj (Structures_A.is_ntfn_cap cH)
      (holMember CapRights_A.AllowSend (Structures_A.cap_rights cH)) = true ↔
      Fl4Spec.isNtfnCap (embCap cH) = true ∧ Fl4Spec.AllowSend ∈ Fl4Spec.capRights (embCap cH) := by
  cases cH with
  | NotificationCap _ _ rights =>
    simp only [holConj_eq_true, holMember_eq_true, Structures_A.is_ntfn_cap, Fl4Spec.isNtfnCap,
      embCap, Structures_A.cap_rights, Fl4Spec.capRights, CapRights_A.AllowSend, Fl4Spec.AllowSend,
      true_and]
    exact (embRightsSet_mem .AllowWrite rights).symm
  | _ => simp [holConj_eq_true, Structures_A.is_ntfn_cap, Fl4Spec.isNtfnCap, embCap]

theorem handleInterrupt_equiv (hop : OpaqueRel RestRel) (irq : BitVec 8) :
    MRel SR Eq (Interrupt_A.handle_interrupt irq) (Fl4Spec.handleInterrupt irq) := by
  unfold Interrupt_A.handle_interrupt Fl4Spec.handleInterrupt
  refine mrel_if (P := Fl4Spec.maxIRQ < irq) ?_ ?_ ?_
  · have hmax : Fl4Spec.maxIRQ = Platform.maxIRQ := rfl
    rw [hmax]
    exact holLt_eq_true _ _
  · intro _
    exact mrel_doMachineOp (mrel_kbind (maskInterrupt_equiv true irq) (ackInterrupt_equiv irq))
  · intro _
    refine mrel_bind (getIrqState_equiv irq) fun stH stL hst => ?_
    subst hst
    have hack : MRel SR Eq
        (Structures_A.do_machine_op (MachineOps.ackInterrupt irq))
        (Fl4Spec.doMachineOp (Fl4Spec.ackInterrupt irq)) :=
      mrel_doMachineOp (ackInterrupt_equiv irq)
    cases stH <;> simp only [Structures_A.case_irq_state, embIrqState]
    case IRQInactive => exact mrel_kbind (mrel_fail (Ra := Eq)) hack
    case IRQTimer =>
      rw [KHeap.holBind_assoc]
      refine mrel_bind (mrel_doMachineOp (ackDeadlineIRQ_equiv (RestRel := RestRel))) fun _ _ _ => ?_
      dsimp only [holKBind]
      exact mrel_kbind (mrel_modify fun _ _ h => { h with reprogramTimer_eq := rfl }) hack
    case IRQReserved => exact mrel_kbind (handleReservedIrq_equiv irq) hack
    case IRQSignal =>
      rw [KHeap.holBind_assoc]
      refine mrel_bind (getIrqSlot_valid irq) fun slH slL ⟨hslot, hindex⟩ => ?_
      subst slL
      rw [KHeap.holBind_assoc]
      have hbase : NonExtTcbSlot slH.2 := by
        rw [hindex]
        intro hempty
        cases hempty
      refine mrel_bind (getCap_equiv_nonExt slH hbase) fun cH cL hc => ?_
      subst hc
      rw [KHeap.holBind_assoc]
      refine mrel_bind (mrel_when (signalCap_condition cH) fun h => ?_) fun _ _ _ => ?_
      · cases cH with
        | NotificationCap ptr badge _ => exact sendSignal_equiv hop ptr badge
        | _ => simp [Fl4Spec.isNtfnCap, embCap] at h
      · dsimp only [holKBind]
        exact mrel_kbind (archMaskIrqSignal_equiv irq) hack

theorem maybeHandleInterrupt_equiv (hop : OpaqueRel RestRel) (inKernel : Bool) :
    MRel SR Eq (Interrupt_A.maybe_handle_interrupt inKernel) (Fl4Spec.maybeHandleInterrupt inKernel) := by
  unfold Interrupt_A.maybe_handle_interrupt Fl4Spec.maybeHandleInterrupt
  refine mrel_bind (mrel_doMachineOp (getActiveIRQ_equiv hop inKernel)) fun oH oL ho => ?_
  subst ho
  cases oH with
  | none => exact handleSpuriousIrq_equiv
  | some irq => exact handleInterrupt_equiv hop irq

/-- l4v: Interrupt_A.invoke_irq_handler with base-slot deletion and insertion. -/
def invoke_irq_handler_p : Invocations_A.irq_handler_invocation →
    HolNonDet (Structures_A.state ZH) Unit
  | .ACKIrq irq => ArchInterrupt_A.arch_invoke_irq_handler (.ACKIrq irq)
  | .SetIRQHandler irq cap slot =>
    holBind (KHeap_A.get_irq_slot irq) fun irqSlot =>
      holBind (cap_delete_one_p irqSlot) fun _ => cap_insert_p cap slot irqSlot
  | .ClearIRQHandler irq => holBind (KHeap_A.get_irq_slot irq) cap_delete_one_p

/-- [P] Setting an IRQ handler admits insertion after the actual slot lookup and deletion. -/
def InvokeIrqHandlerSafe (i : Invocations_A.irq_handler_invocation) (s : Structures_A.state ZH) : Prop :=
  match i with
  | .SetIRQHandler irq cap slot =>
    ∀ irqSlot t, (irqSlot, t) ∈ (KHeap_A.get_irq_slot irq s).1 →
      ∀ u, ((), u) ∈ (cap_delete_one_p irqSlot t).1 → CapInsertSafe cap slot irqSlot u
  | _ => True

theorem patched_invokeIrqHandler_equiv (hop : OpaqueRel RestRel)
    (i : Invocations_A.irq_handler_invocation) {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (hi : InvokeIrqHandlerSafe i sH) :
    MRelStep SR Eq (invoke_irq_handler_p i sH) (Fl4Spec.invokeIrqHandler (embIrqHandlerInv i) sL) := by
  cases i with
  | ACKIrq irq => exact mrel_doMachineOp (maskInterrupt_equiv false irq) sH sL hs
  | SetIRQHandler irq cap slot =>
    refine mrelStep_bind_mem (getIrqSlot_equiv irq sH sL hs) fun slotH slotL hslot tH tL ht hr => ?_
    subst hslot
    refine mrelStep_bind_mem (patched_capDeleteOne_equiv hop slotH tH tL ht) fun a _ _ uH uL hu hd => ?_
    cases a
    exact patched_capInsert_equiv cap slot slotH hu (hi slotH tH hr uH hd)
  | ClearIRQHandler irq =>
    refine mrelStep_bind_mem (getIrqSlot_equiv irq sH sL hs) fun slotH slotL hslot tH tL ht _ => ?_
    subst hslot
    exact patched_capDeleteOne_equiv hop slotH tH tL ht

private theorem updateIrqState_equiv (irq : Irq) (st : Arch_Structs_A.X64IRQState) :
    MRel SR Eq (Arch_A.update_irq_state irq st) (Fl4Spec.updateIrqState irq (embX64IrqState st)) := by
  unfold Arch_A.update_irq_state Fl4Spec.updateIrqState
  refine mrel_bind (Ra := fun f g => g = embX64IrqState ∘ f)
    (mrel_gets fun sH sL hs => congrArg ArchState.x64IrqState hs.archState_eq) fun f g hfg => ?_
  subst g
  apply mrel_modify
  intro sH sL hs
  have harch : ({sL.archState with x64IrqState := Function.update (embX64IrqState ∘ f) irq (embX64IrqState st)} : ArchState) =
      embArchState sL.archState.x64Plat
        (Arch_Structs_A.arch_state.x64_irq_state_update (fun _ => holFunUpd f irq st) sH.arch_state) := by
    conv => lhs; rw [hs.archState_eq]
    have hupdate : Function.update (embX64IrqState ∘ f) irq (embX64IrqState st) =
        embX64IrqState ∘ holFunUpd f irq st := by
      funext j
      by_cases he : j = irq <;> simp [Function.update, holFunUpd, he]
    rw [hupdate]
    rfl
  exact { hs with archState_eq := harch }

private def install_irq_handler_p (irq : Irq) (src dest : CslotPtr) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (KHeap_A.set_irq_state .IRQSignal irq) fun _ => cap_insert_p (.IRQHandlerCap irq) src dest

private def InstallIrqHandlerSafe (irq : Irq) (src dest : CslotPtr) (s : Structures_A.state ZH) : Prop :=
  ∀ t, ((), t) ∈ (KHeap_A.set_irq_state .IRQSignal irq s).1 →
    CapInsertSafe (.IRQHandlerCap irq) src dest t

private theorem installIrqHandler_equiv (irq : Irq) (src dest : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hi : InstallIrqHandlerSafe irq src dest sH) :
    MRelStep SR Eq (install_irq_handler_p irq src dest sH)
      ((do
        Fl4Spec.setIrqState .irqSignal irq
        Fl4Spec.capInsert (.irqHandlerCap irq) src dest) sL) := by
  unfold install_irq_handler_p
  refine mrelStep_bind_mem (setIrqState_equiv .IRQSignal irq sH sL hs) fun a _ _ tH tL ht hr => ?_
  cases a
  exact patched_capInsert_equiv (.IRQHandlerCap irq) src dest ht (hi tH hr)

private def ioapic_irq_state (apic pin level polarity : Word) : Arch_Structs_A.X64IRQState :=
  .IRQIOAPIC (apic &&& mask 5) (pin &&& mask 5) (level &&& 1) (polarity &&& 1) true

private def msi_irq_state (bus dev fn handle : Word) : Arch_Structs_A.X64IRQState :=
  .IRQMSI (bus &&& mask 8) (dev &&& mask 5) (fn &&& mask 3) (handle &&& mask 32)

private def arch_invoke_irq_control_p : ArchInvocation_A.arch_irq_control_invocation →
    HolNonDet (Structures_A.state ZH) (Sum Unit Unit)
  | .IssueIRQHandlerIOAPIC irq dest src apic pin level polarity vector =>
    holLiftE <| holBind (Structures_A.do_machine_op (MachineOps.ioapicMapPinToVector apic pin level polarity vector)) fun _ =>
      holBind (holReturn (ioapic_irq_state apic pin level polarity)) fun st =>
        holBind (Arch_A.update_irq_state irq st) fun _ => install_irq_handler_p irq src dest
  | .IssueIRQHandlerMSI irq dest src bus dev fn handle =>
    holLiftE <| holBind (holReturn (msi_irq_state bus dev fn handle)) fun st =>
      holBind (Arch_A.update_irq_state irq st) fun _ => install_irq_handler_p irq src dest

private def ArchInvokeIrqControlSafe (i : ArchInvocation_A.arch_irq_control_invocation)
    (s : Structures_A.state ZH) : Prop :=
  match i with
  | .IssueIRQHandlerIOAPIC irq dest src apic pin level polarity vector =>
    ∀ t, ((), t) ∈ (Structures_A.do_machine_op (MachineOps.ioapicMapPinToVector apic pin level polarity vector) s).1 →
      ∀ u, ((), u) ∈ (Arch_A.update_irq_state irq (ioapic_irq_state apic pin level polarity) t).1 →
        InstallIrqHandlerSafe irq src dest u
  | .IssueIRQHandlerMSI irq dest src bus dev fn handle =>
    ∀ u, ((), u) ∈ (Arch_A.update_irq_state irq (msi_irq_state bus dev fn handle) s).1 →
      InstallIrqHandlerSafe irq src dest u

private theorem patched_archInvokeIrqControl_equiv (hop : OpaqueRel RestRel)
    (i : ArchInvocation_A.arch_irq_control_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hi : ArchInvokeIrqControlSafe i sH) :
    MRelStep SR (SumExceptRel Eq Eq) (arch_invoke_irq_control_p i sH)
      ((Fl4Spec.archInvokeIrqControl (embArchIrqControlInv i)).run sL) := by
  cases i with
  | IssueIRQHandlerIOAPIC irq dest src apic pin level polarity vector =>
    unfold arch_invoke_irq_control_p Fl4Spec.archInvokeIrqControl embArchIrqControlInv Fl4Spec.withoutPreemption
    apply mrelStep_liftE
    refine mrelStep_bind_mem (mrel_doMachineOp (ioapicMapPinToVector_equiv hop apic pin level polarity vector) sH sL hs)
      fun a _ _ tH tL ht hm => ?_
    cases a
    refine mrelStep_bind_mem (mrel_return (Ra := FunRel embX64IrqState) (aH := ioapic_irq_state apic pin level polarity) rfl tH tL ht)
      fun stH stL hst uH uL hu hp => ?_
    subst hst
    have ⟨hstate, hsource⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hp)
    subst stH
    subst uH
    refine mrelStep_bind_mem (updateIrqState_equiv irq _ tH uL hu) fun b _ _ vH vL hv hr => ?_
    cases b
    exact installIrqHandler_equiv irq src dest hv (hi tH hm vH hr)
  | IssueIRQHandlerMSI irq dest src bus dev fn handle =>
    unfold arch_invoke_irq_control_p Fl4Spec.archInvokeIrqControl embArchIrqControlInv Fl4Spec.withoutPreemption
    apply mrelStep_liftE
    refine mrelStep_bind_mem (mrel_return (Ra := FunRel embX64IrqState) (aH := msi_irq_state bus dev fn handle) rfl sH sL hs)
      fun stH stL hst tH tL ht hp => ?_
    subst hst
    have ⟨hstate, hsource⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hp)
    subst stH
    subst tH
    refine mrelStep_bind_mem (updateIrqState_equiv irq _ sH tL ht) fun b _ _ vH vL hv hr => ?_
    cases b
    exact installIrqHandler_equiv irq src dest hv (hi vH hr)

/-- l4v: Interrupt_A.invoke_irq_control, including native IOAPIC and MSI routes. -/
def invoke_irq_control_p : Invocations_A.irq_control_invocation →
    HolNonDet (Structures_A.state ZH) (Sum Unit Unit)
  | .IRQControl irq dest src => holLiftE (install_irq_handler_p irq src dest)
  | .ArchIRQControl i => arch_invoke_irq_control_p i

/-- [P] Successful IRQ setup leaves a state admitting the handler-cap insertion. -/
def InvokeIrqControlSafe (i : Invocations_A.irq_control_invocation) (s : Structures_A.state ZH) : Prop :=
  match i with
  | .IRQControl irq dest src => InstallIrqHandlerSafe irq src dest s
  | .ArchIRQControl a => ArchInvokeIrqControlSafe a s

theorem patched_invokeIrqControl_equiv (hop : OpaqueRel RestRel)
    (i : Invocations_A.irq_control_invocation) {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (hi : InvokeIrqControlSafe i sH) :
    MRelStep SR (SumExceptRel Eq Eq) (invoke_irq_control_p i sH)
      ((Fl4Spec.invokeIrqControl (embIrqControlInv i)).run sL) := by
  cases i with
  | IRQControl irq dest src => exact mrelStep_liftE (installIrqHandler_equiv irq src dest hs hi)
  | ArchIRQControl a => exact patched_archInvokeIrqControl_equiv hop a hs hi

end

end L4vRefX64.Equiv.Interrupt
