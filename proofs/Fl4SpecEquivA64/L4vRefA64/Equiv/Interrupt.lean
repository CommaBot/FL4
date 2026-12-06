/-
Machine-checked equivalence between `L4vRefA64.Spec.ArchInterrupt_A` +
`L4vRefA64.Spec.Interrupt_A` and `Fl4SpecA64/Interrupt.lean`.

Covers all `ArchInterrupt_A` and `Interrupt_A` definitions:
- `wordCtz_eq` (`More_Word_Operations.word_ctz` ↔ `Fl4SpecA64.wordCtz`)
- `virqSetEOIIRQEN_eq`
- `patched_vgicMaintenance_equiv` (composing `handle_fault_p`)
- `patched_vppiEvent_equiv` (composing `handle_fault_p`)
- `patched_handleReservedIrq_equiv`
- `archInvokeIrqHandler_equiv` (unconditional under `ConfigRel`)
- `archMaskIrqSignal_equiv` (unconditional under `ConfigRel`)
- `handleSpuriousIrq_equiv` (unconditional)
- `patched_invokeIrqControl_equiv` (composing `cap_insert_p`, `arch_invoke_irq_control_p`)
- `patched_invokeIrqHandler_equiv` (composing `cap_delete_one_p`, `cap_insert_p`)
- `patched_handleInterrupt_equiv` (composing `get_cap_p`, `handle_reserved_irq_p`)
- `patched_maybeHandleInterrupt_equiv`
-/
import Fl4SpecA64.Interrupt
import L4vRefA64.Spec.More_Word_Operations
import L4vRefA64.Spec.ArchInterrupt_A
import L4vRefA64.Spec.Interrupt_A
import L4vRefA64.Equiv.Ipc
import L4vRefA64.Equiv.Arch

namespace L4vRefA64.Equiv.Interrupt

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Invocations
open L4vRefA64.Equiv.Deterministic
open L4vRefA64.Equiv.KHeap
open L4vRefA64.Equiv.CSpaceAcc
open L4vRefA64.Equiv.ArchVCPU
open L4vRefA64.Equiv.ArchVSpace
open L4vRefA64.Equiv.CSpace
open L4vRefA64.Equiv.SchedContext
open L4vRefA64.Equiv.Arch
open L4vRefA64.Equiv.Ipc
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## Pure helpers -/

theorem wordCtz_eq {w : Nat} (x : BitVec w) :
    Fl4SpecA64.wordCtz x = More_Word_Operations.word_ctz x := by
  unfold Fl4SpecA64.wordCtz More_Word_Operations.word_ctz
  simp only [holSize, holListTakeWhile, holListRev]
  have hbl : Fl4SpecA64.toBl x = holToBl x := by
    unfold Fl4SpecA64.toBl holToBl
    rfl
  rw [hbl]
  congr 1

theorem virqSetEOIIRQEN_eq (hc : ConfigRel) (virq v : Word) :
    Fl4SpecA64.virqSetEOIIRQEN virq v = ArchInterrupt_A.virqSetEOIIRQEN virq v := by
  unfold Fl4SpecA64.virqSetEOIIRQEN ArchInterrupt_A.virqSetEOIIRQEN
  rw [virqType_eq hc, eoiirqenShift_eq hc]
  by_cases h : VCPU_A.virq_type virq = 3
  · simp [h, holEq, HolNumeral.ofNatVal, holIf_true]
  · simp [h, holEq, HolNumeral.ofNatVal, holIf_false, holWordOr, holWordAnd, holWordNot,
      holWordShiftl, HolOne.oneVal]

section
variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel (ser.exstRel (RestRel := RestRel))

/-! ## Unconditional `ArchInterrupt_A` operations -/

theorem archInvokeIrqHandler_equiv (hc : ConfigRel)
    (iv : Invocations_A.irq_handler_invocation) :
    MRel SR Eq
      (ArchInterrupt_A.arch_invoke_irq_handler iv)
      (Fl4SpecA64.archInvokeIrqHandler (embIrqHandlerInv iv)) := by
  cases iv with
  | ACKIrq irq =>
    unfold ArchInterrupt_A.arch_invoke_irq_handler Fl4SpecA64.archInvokeIrqHandler embIrqHandlerInv
    rw [hc.configArmGicV3_eq]
    cases hgic : Kernel_Config.config_ARM_GIC_V3 with
    | true =>
      simp only [holIf_true, ↓reduceIte]
      exact mrel_doMachineOp (deactivateInterrupt_equiv hc irq)
    | false =>
      simp only [holIf_false, Bool.false_eq_true, ↓reduceIte]
      exact mrel_doMachineOp (maskInterrupt_equiv false irq)
  | SetIRQHandler _ _ _ => exact mrel_return rfl
  | ClearIRQHandler _ => exact mrel_return rfl

theorem archMaskIrqSignal_equiv (hc : ConfigRel) (irq : BitVec 9) :
    MRel SR Eq
      (ArchInterrupt_A.arch_mask_irq_signal irq)
      (Fl4SpecA64.archMaskIrqSignal (embIrq irq)) := by
  unfold ArchInterrupt_A.arch_mask_irq_signal Fl4SpecA64.archMaskIrqSignal
  refine mrel_when (by rw [hc.configArmGicV3_eq]; simp [holNot_eq_true]) fun _ => ?_
  exact mrel_doMachineOp (maskInterrupt_equiv true irq)

theorem handleSpuriousIrq_equiv :
    MRel SR Eq
      (ArchInterrupt_A.handle_spurious_irq (tv_z := ZH))
      (Fl4SpecA64.handleSpuriousIrq (Z := ZL)) :=
  mrel_return rfl

/-! ## Patched `ArchInterrupt_A` operations (composing `handle_fault_p`) -/

def vgic_maintenance_p : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holGets fun s => s.cur_thread) fun ct =>
    holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_domain ct) fun dom =>
      holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_priority ct) fun prio =>
        holBind (KHeap_A.get_tcb_queue dom prio) fun queue =>
          holBind (holGets (KHeap_A.schedulable ct)) fun ct_schedulable =>
            holWhen (holConj (holNot (holMember ct (holListSet queue))) ct_schedulable)
              (holBind (holGets (fun s => s.arch_state.arm_current_vcpu)) fun cur_vcpu =>
                match cur_vcpu with
                | some (vcpu_ptr, true) =>
                  holBind (Structures_A.do_machine_op MachineOps.get_gic_vcpu_ctrl_eisr0) fun eisr0 =>
                    holBind (Structures_A.do_machine_op MachineOps.get_gic_vcpu_ctrl_eisr1) fun eisr1 =>
                      holBind (Structures_A.do_machine_op MachineOps.get_gic_vcpu_ctrl_misr) fun flags =>
                        holBind (holReturn MachineTypes.vgicHCREN) fun vgic_misr_eoi =>
                          holBind (holReturn (if eisr0 ≠ 0 then More_Word_Operations.word_ctz eisr0
                              else More_Word_Operations.word_ctz eisr1 + 32)) fun irq_idx =>
                            holBind (holGets fun s => s.arch_state.arm_gicvcpu_numlistregs) fun nlr =>
                              holBind (if holWordAnd flags vgic_misr_eoi ≠ 0 then
                                  if (eisr0 = 0 ∧ eisr1 = 0) ∨ nlr ≤ irq_idx then
                                    holReturn (Machine_A.arch_fault.VGICMaintenance none)
                                  else
                                    holBind (Structures_A.do_machine_op (MachineOps.get_gic_vcpu_ctrl_lr (holOfNat irq_idx))) fun virq =>
                                      holBind (holReturn (ArchInterrupt_A.virqSetEOIIRQEN virq 0)) fun virqen =>
                                        holBind (Structures_A.do_machine_op (MachineOps.set_gic_vcpu_ctrl_lr (holOfNat irq_idx) virqen)) (holKBind
                                          (holBind (VCPUAcc_A.vgic_update_lr vcpu_ptr irq_idx virqen) (holKBind
                                            (holReturn (Machine_A.arch_fault.VGICMaintenance (some (holOfNat irq_idx)))))))
                                else holReturn (Machine_A.arch_fault.VGICMaintenance none)) fun fault =>
                                holBind (KHeap_A.get_thread_state ct) fun st =>
                                  holWhen (Structures_A.runnable st) (handle_fault_p ct (.ArchFault fault))
                | _ => holReturn ())

theorem patched_vgicMaintenance_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel) :
    MRel SR Eq
      (vgic_maintenance_p (ZH := ZH)) (Fl4SpecA64.vgicMaintenance (Z := ZL)) := by
  unfold vgic_maintenance_p Fl4SpecA64.vgicMaintenance
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun ctH ctL hct => ?_; subst hct
  refine mrel_bind (threadGet_equiv (fun _ => rfl) ctH) fun dH dL hd => ?_; subst hd
  refine mrel_bind (threadGet_equiv (fun _ => rfl) ctH) fun pH pL hp => ?_; subst hp
  refine mrel_bind (getTcbQueue_equiv dH pH) fun qH qL hq => ?_; subst hq
  refine mrel_bind (mrel_gets fun _ _ hs => (schedulable_eq hs ctH).symm) fun csH csL hcs => ?_; subst hcs
  refine mrel_when (by simp [holConj_eq_true, holNot_eq_true, holMember_eq_true, holListSet]) fun _ => ?_
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState]) fun cvH cvL hcv => ?_; subst hcv
  cases cvH with
  | none => exact mrel_return rfl
  | some p =>
    rcases p with ⟨vcpuPtr, active⟩
    cases active with
    | false => exact mrel_return rfl
    | true =>
      refine mrel_bind (mrel_doMachineOp (getGicVcpuCtrlEisr0_equiv hop)) fun e0H e0L he0 => ?_; subst he0
      refine mrel_bind (mrel_doMachineOp (getGicVcpuCtrlEisr1_equiv hop)) fun e1H e1L he1 => ?_; subst he1
      refine mrel_bind (mrel_doMachineOp (getGicVcpuCtrlMisr_equiv hop)) fun flH flL hfl => ?_; subst hfl
      refine mrel_bind (mrel_return (Ra := Eq) vgicHCREN_eq.symm) fun vmeH vmeL hvme => ?_; subst hvme
      refine mrel_bind (mrel_return (Ra := Eq) (by simp [wordCtz_eq])) fun idxH idxL hidx => ?_; subst hidx
      refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState]) fun nlrH nlrL hnlr => ?_; subst hnlr
      have htail : ∀ fH fL, FunRel embArchFault fH fL → MRel SR Eq
          (holBind (KHeap_A.get_thread_state ctH) fun st =>
            holWhen (Structures_A.runnable st) (handle_fault_p ctH (.ArchFault fH)))
          (do
            let st ← Fl4SpecA64.getThreadState ctH
            NonDet.when (Fl4SpecA64.runnable st) (Fl4SpecA64.handleFault ctH (.archFault fL))) := by
        intro fH fL hf; subst hf
        refine mrel_bind (getThreadState_equiv ctH) fun stH stL hst => ?_; subst hst
        exact mrel_when (by rw [runnable_eq]) fun _ => patched_handleFault_equiv hop ctH (.ArchFault fH)
      by_cases hflc : flH &&& vmeH ≠ 0
      · have hflcH : holWordAnd flH vmeH ≠ 0 := hflc
        rw [ite_eq_left hflcH, ite_eq_left hflc]
        by_cases hnone : (e0H = 0 ∧ e1H = 0) ∨ nlrH ≤ idxH
        · have hnoneL : (e0H = 0 ∧ e1H = 0) ∨ idxH ≥ nlrH := hnone
          rw [ite_eq_left hnone, ite_eq_left hnoneL]
          exact mrel_bind (mrel_return (Ra := FunRel embArchFault) rfl) htail
        · have hnoneL : ¬((e0H = 0 ∧ e1H = 0) ∨ idxH ≥ nlrH) := hnone
          rw [ite_eq_right hnone, ite_eq_right hnoneL]
          simp only [holOfNat]
          rw [KHeap.holBind_assoc]
          refine mrel_bind (mrel_doMachineOp (getGicVcpuCtrlLr_equiv hop (BitVec.ofNat 64 idxH)))
            fun vH vL hv => ?_; subst hv
          rw [KHeap.holBind_assoc]
          refine mrel_bind (mrel_return (Ra := Eq) (virqSetEOIIRQEN_eq hc vH 0).symm)
            fun veH veL hve => ?_; subst hve
          rw [KHeap.holBind_assoc]
          refine mrel_bind (mrel_doMachineOp (setGicVcpuCtrlLr_equiv hop (BitVec.ofNat 64 idxH) veH))
            fun _ _ _ => ?_; dsimp only [holKBind]
          rw [KHeap.holBind_assoc]
          refine mrel_bind (vgicUpdateLr_equiv vcpuPtr idxH veH)
            fun _ _ _ => ?_; dsimp only [holKBind]
          exact mrel_bind (mrel_return (Ra := FunRel embArchFault) rfl) htail
      · have hflcH : ¬(holWordAnd flH vmeH ≠ 0) := hflc
        rw [ite_eq_right hflcH, ite_eq_right hflc]
        exact mrel_bind (mrel_return (Ra := FunRel embArchFault) rfl) htail

def vppi_event_p (irq : BitVec 9) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holGets fun s => s.cur_thread) fun ct =>
    holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_domain ct) fun dom =>
      holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_priority ct) fun prio =>
        holBind (KHeap_A.get_tcb_queue dom prio) fun queue =>
          holBind (holGets (KHeap_A.schedulable ct)) fun ct_schedulable =>
            holWhen (holConj (holNot (holMember ct (holListSet queue))) ct_schedulable)
              (holBind (holGets fun s => s.arch_state.arm_current_vcpu) fun cur_vcpu =>
                match cur_vcpu with
                | some (vcpu_ptr, true) =>
                  holBind (Structures_A.do_machine_op (MachineOps.maskInterrupt true irq)) (holKBind
                    (holBind (holReturn (holTheOpt (VCPUAcc_A.irq_vppi_event_index irq))) fun vppi =>
                      holBind (VCPUAcc_A.vcpu_update vcpu_ptr fun vcpu =>
                          Arch_Structs_A.vcpu.vcpu_vppi_masked_update
                            (fun _ => holFunUpd (Arch_Structs_A.vcpu.vcpu_vppi_masked vcpu) vppi true) vcpu)
                        (holKBind (holBind (KHeap_A.get_thread_state ct) fun st =>
                          holWhen (Structures_A.runnable st) (handle_fault_p ct (.ArchFault (.VPPIEvent irq)))))))
                | _ => holReturn ())

theorem patched_vppiEvent_equiv (hop : OpaqueRel RestRel)
    (irq : BitVec 9)
    (_hidx : VCPUAcc_A.irq_vppi_event_index irq ≠ none) :
    MRel SR Eq
      (vppi_event_p irq) (Fl4SpecA64.vppiEvent (embIrq irq)) := by
  unfold vppi_event_p Fl4SpecA64.vppiEvent
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun ctH ctL hct => ?_; subst hct
  refine mrel_bind (threadGet_equiv (fun _ => rfl) ctH) fun dH dL hd => ?_; subst hd
  refine mrel_bind (threadGet_equiv (fun _ => rfl) ctH) fun pH pL hp => ?_; subst hp
  refine mrel_bind (getTcbQueue_equiv dH pH) fun qH qL hq => ?_; subst hq
  refine mrel_bind (mrel_gets fun _ _ hs => (schedulable_eq hs ctH).symm) fun csH csL hcs => ?_; subst hcs
  refine mrel_when (by simp [holConj_eq_true, holNot_eq_true, holMember_eq_true, holListSet]) fun _ => ?_
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp [hs.archState_eq, embArchState]) fun cvH cvL hcv => ?_; subst hcv
  cases cvH with
  | none => exact mrel_return rfl
  | some p =>
    rcases p with ⟨vcpuPtr, active⟩
    cases active with
    | false => exact mrel_return rfl
    | true =>
      refine mrel_kbind (mrel_doMachineOp (maskInterrupt_equiv true irq)) ?_
      have hvppi : the (Fl4SpecA64.irqVppiEventIndex (embIrq irq)) =
          embVPPIEventIRQ (holTheOpt (VCPUAcc_A.irq_vppi_event_index irq)) := by
        cases (the (Fl4SpecA64.irqVppiEventIndex (embIrq irq)))
        cases (holTheOpt (VCPUAcc_A.irq_vppi_event_index irq))
        rfl
      refine mrel_bind (mrel_return (Ra := FunRel embVPPIEventIRQ) hvppi) fun vH vL hv => ?_; subst hv
      refine mrel_kbind (vcpuUpdate_equiv (fun v => by
        simp only [embVcpu, Arch_Structs_A.vcpu.vcpu_vppi_masked_update]
        congr 1; funext i
        generalize hi : unembVPPIEventIRQ i = i'
        have hie : i = embVPPIEventIRQ i' := by rw [← hi, embVPPIEventIRQ_unemb]
        rw [hie]
        simp only [holFunUpd, Function.update]
        by_cases he : i' = vH
        · subst he; simp
        · have heL : embVPPIEventIRQ i' ≠ embVPPIEventIRQ vH := fun h => he (embVPPIEventIRQ_injective h)
          simp) vcpuPtr) ?_
      refine mrel_bind (getThreadState_equiv ctH) fun stH stL hst => ?_; subst hst
      exact mrel_when (by rw [runnable_eq]) fun _ => patched_handleFault_equiv hop ctH (.ArchFault (.VPPIEvent irq))

def handle_reserved_irq_p (irq : BitVec 9) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holWhen (holEq irq Platform.irqVGICMaintenance) vgic_maintenance_p) (holKBind
    (holWhen (holNot (holEq (VCPUAcc_A.irq_vppi_event_index irq) none)) (vppi_event_p irq)))

theorem patched_handleReservedIrq_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (irq : BitVec 9) :
    MRel SR Eq
      (handle_reserved_irq_p irq) (Fl4SpecA64.handleReservedIrq (embIrq irq)) := by
  unfold handle_reserved_irq_p Fl4SpecA64.handleReservedIrq
  refine mrel_kbind (mrel_when (by
      rw [irqVGICMaintenance_eq]
      simp only [holEq_eq_true]
      exact embIrq_injective.eq_iff.symm)
    fun _ => patched_vgicMaintenance_equiv hop hc) ?_
  refine mrel_when (by
      rw [irqVppiEventIndex_eq]
      cases VCPUAcc_A.irq_vppi_event_index irq <;> simp [holNot_eq_true, holEq_eq_true])
    fun h => patched_vppiEvent_equiv hop irq (by
      rw [irqVppiEventIndex_eq] at h
      cases hv : VCPUAcc_A.irq_vppi_event_index irq <;> simp [hv] at h ⊢)

/-! ## Patched `Interrupt_A` operations -/

def invoke_irq_control_p : Invocations_A.irq_control_invocation →
    HolNonDet (Structures_A.state ZH) (Sum Unit Unit)
  | .IRQControl irq handler_slot control_slot =>
    holLiftE (holBind (KHeap_A.set_irq_state .IRQSignal irq) (holKBind
      (cap_insert_p (.IRQHandlerCap irq) control_slot handler_slot)))
  | .ArchIRQControl invok => arch_invoke_irq_control_p invok

/-- State-indexed, run-guarded safety predicate for `invoke_irq_control_p`. -/
def InvokeIrqControlSafe (iv : Invocations_A.irq_control_invocation)
    (sH : Structures_A.state ZH) : Prop :=
  match iv with
  | .IRQControl irq handlerSlot controlSlot =>
    NonExtTcbSlot controlSlot.2 ∧ NonExtTcbSlot handlerSlot.2 ∧
    ∀ s1, ((), s1) ∈ (KHeap_A.set_irq_state .IRQSignal irq sH).1 →
      CapInsertSrcValid (.IRQHandlerCap irq) controlSlot s1
  | .ArchIRQControl aiv => ArchInvokeIrqControlSafe aiv sH

theorem patched_invokeIrqControl_equiv (hop : OpaqueRel RestRel)
    (iv : Invocations_A.irq_control_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : InvokeIrqControlSafe iv sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (invoke_irq_control_p iv sH) (Fl4SpecA64.invokeIrqControl (embIrqControlInv iv) sL) := by
  cases iv with
  | IRQControl irq handlerSlot controlSlot =>
    unfold invoke_irq_control_p Fl4SpecA64.invokeIrqControl embIrqControlInv
    refine withoutPreemption_step_equiv ?_
    refine mrelStep_bind_mem (setIrqState_equiv .IRQSignal irq sH sL hs)
      fun u1 _ _ s1H s1L hs1 hm1 => ?_
    cases u1
    exact patched_capInsert_equiv (.IRQHandlerCap irq) controlSlot handlerSlot hs1
      (hsafe.2.2 s1H hm1) (Or.inl hsafe.1) (Or.inl hsafe.2.1)
  | ArchIRQControl aiv =>
    unfold invoke_irq_control_p Fl4SpecA64.invokeIrqControl embIrqControlInv
    exact patched_archInvokeIrqControl_equiv hop aiv hs hsafe

def invoke_irq_handler_p : Invocations_A.irq_handler_invocation →
    HolNonDet (Structures_A.state ZH) Unit
  | .ACKIrq irq => ArchInterrupt_A.arch_invoke_irq_handler (.ACKIrq irq)
  | .SetIRQHandler irq cap slot =>
    holBind (KHeap_A.get_irq_slot irq) fun irq_slot =>
      holBind (cap_delete_one_p irq_slot) (holKBind (cap_insert_p cap slot irq_slot))
  | .ClearIRQHandler irq =>
    holBind (KHeap_A.get_irq_slot irq) cap_delete_one_p

/-- State-indexed, run-guarded safety predicate for `invoke_irq_handler_p`. -/
def InvokeIrqHandlerSafe (iv : Invocations_A.irq_handler_invocation)
    (sH : Structures_A.state ZH) : Prop :=
  match iv with
  | .ACKIrq _ => True
  | .ClearIRQHandler _ => True
  | .SetIRQHandler irq cap slot =>
    NonExtTcbSlot slot.2 ∧
    ∀ s2, ((), s2) ∈ (cap_delete_one_p (sH.interrupt_irq_node irq, []) sH).1 →
      CapInsertSrcValid cap slot s2

theorem patched_invokeIrqHandler_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (iv : Invocations_A.irq_handler_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : InvokeIrqHandlerSafe iv sH) :
    MRelStep SR Eq
      (invoke_irq_handler_p iv sH) (Fl4SpecA64.invokeIrqHandler (embIrqHandlerInv iv) sL) := by
  cases iv with
  | ACKIrq irq => exact archInvokeIrqHandler_equiv hc (.ACKIrq irq) sH sL hs
  | ClearIRQHandler irq =>
    unfold invoke_irq_handler_p Fl4SpecA64.invokeIrqHandler embIrqHandlerInv
    exact (mrel_bind (getIrqSlot_equiv irq) fun slH slL hsl => by subst hsl; exact patched_capDeleteOne_equiv hop slH) sH sL hs
  | SetIRQHandler irq cap slot =>
    unfold invoke_irq_handler_p Fl4SpecA64.invokeIrqHandler embIrqHandlerInv
    refine mrelStep_bind_mem (getIrqSlot_equiv irq sH sL hs) fun slH slL hsl s1H s1L hs1 hm1 => ?_
    subst hsl
    have ⟨hslEq, hs1Eq⟩ : slH = (sH.interrupt_irq_node irq, []) ∧ s1H = sH := by
      unfold KHeap_A.get_irq_slot at hm1
      simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hm1
      exact ⟨hm1.1, hm1.2⟩
    subst hslEq; subst s1H
    have hirqs : NonExtTcbSlot (sH.interrupt_irq_node irq, []).2 := by
      unfold NonExtTcbSlot; dsimp only; decide
    refine mrelStep_bind_mem (patched_capDeleteOne_equiv hop (sH.interrupt_irq_node irq, []) sH s1L hs1)
      fun u2 _ _ s2H s2L hs2 hm2 => ?_
    cases u2
    exact patched_capInsert_equiv cap slot (sH.interrupt_irq_node irq, []) hs2
      (hsafe.2 s2H hm2) (Or.inl hsafe.1) (Or.inl hirqs)

def handle_interrupt_p (irq : BitVec 9) : HolNonDet (Structures_A.state ZH) Unit :=
  if holLt (Platform.maxIRQ : BitVec 9) irq = true then
    Structures_A.do_machine_op (holBind (MachineOps.maskInterrupt true irq) (holKBind (MachineOps.ackInterrupt irq)))
  else
    holBind (KHeap_A.get_irq_state irq) fun st =>
      holBind (match st with
        | .IRQInactive => holFail
        | .IRQSignal =>
          holBind (KHeap_A.get_irq_slot irq) fun slot =>
            holBind (get_cap_p slot) fun cap =>
              holBind (holWhen (holConj (Structures_A.is_ntfn_cap cap) (holMember CapRights_A.AllowSend (Structures_A.cap_rights cap)))
                  (Ipc_A.send_signal (Structures_A.obj_ref_of cap) (Structures_A.cap_ep_badge cap))) (holKBind
                (ArchInterrupt_A.arch_mask_irq_signal irq))
        | .IRQTimer =>
          holBind (Structures_A.do_machine_op MachineOps.ackDeadlineIRQ) (holKBind
            (holModify (Structures_A.abstract_state.reprogram_timer_update (holK true))))
        | .IRQReserved => handle_reserved_irq_p irq) (holKBind
        (Structures_A.do_machine_op (MachineOps.ackInterrupt irq)))

theorem patched_handleInterrupt_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (irq : BitVec 9) :
    MRel SR Eq
      (handle_interrupt_p irq) (Fl4SpecA64.handleInterrupt (embIrq irq)) := by
  unfold handle_interrupt_p Fl4SpecA64.handleInterrupt
  have hgt : holLt (Platform.maxIRQ : BitVec 9) irq = true ↔ Fl4SpecA64.maxIRQ < embIrq irq := by
    have hmax : (Fl4SpecA64.maxIRQ : Irq) = embIrq (Platform.maxIRQ : BitVec 9) := maxIRQ_eq hc
    rw [hmax]
    simp only [holLt_eq_true, HolOrd.ltVal, BitVec.lt_def]
    have h1 : (embIrq (Platform.maxIRQ : BitVec 9)).toNat = (Platform.maxIRQ : BitVec 9).toNat :=
      (BitVec.toNat_setWidth 13 _).trans (Nat.mod_eq_of_lt (by have := (Platform.maxIRQ : BitVec 9).isLt; omega))
    have h2 : (embIrq irq).toNat = irq.toNat :=
      (BitVec.toNat_setWidth 13 _).trans (Nat.mod_eq_of_lt (by have := irq.isLt; omega))
    rw [h1, h2]
  by_cases hhi : holLt (Platform.maxIRQ : BitVec 9) irq = true
  · have hhiL : embIrq irq > (Fl4SpecA64.maxIRQ : Irq) := hgt.mp hhi
    rw [ite_eq_left hhi, ite_eq_left hhiL]
    exact mrel_doMachineOp (mrel_kbind (maskInterrupt_equiv true irq) (ackInterrupt_equiv irq))
  · have hhiL : ¬(embIrq irq > (Fl4SpecA64.maxIRQ : Irq)) := mt hgt.mpr hhi
    rw [ite_eq_right hhi, ite_eq_right hhiL]
    refine mrel_bind (getIrqState_equiv irq) fun stH stL hst => ?_; subst hst
    have hack : MRel SR Eq
        (Structures_A.do_machine_op (MachineOps.ackInterrupt irq))
        (Fl4SpecA64.doMachineOp (Fl4SpecA64.ackInterrupt (embIrq irq))) :=
      mrel_doMachineOp (ackInterrupt_equiv irq)
    cases stH with
    | IRQInactive =>
      exact mrel_kbind (Ra := Eq) (mrel_fail (αH := Unit) (αL := Unit) (Ra := Eq)) hack
    | IRQTimer =>
      rw [KHeap.holBind_assoc]
      refine mrel_bind (mrel_doMachineOp ackDeadlineIRQ_equiv) fun _ _ _ => ?_; dsimp only [holKBind]
      exact mrel_kbind (mrel_modify fun _ _ hs => { hs with reprogramTimer_eq := rfl }) hack
    | IRQReserved =>
      exact mrel_kbind (Ra := Eq) (patched_handleReservedIrq_equiv hop hc irq) hack
    | IRQSignal =>
      rw [KHeap.holBind_assoc]
      refine mrel_bind (getIrqSlot_equiv irq) fun slH slL hsl => ?_; subst hsl
      rw [KHeap.holBind_assoc]
      refine mrel_bind (patched_getCap_equiv slH) fun cH cL hc' => ?_; subst hc'
      rw [KHeap.holBind_assoc]
      have hntfn : (Structures_A.is_ntfn_cap cH = true ∧ CapRights_A.AllowSend ∈ Structures_A.cap_rights cH) ↔
          (Fl4SpecA64.isNtfnCap (embCap cH) = true ∧ Fl4SpecA64.AllowSend ∈ Fl4SpecA64.capRights (embCap cH)) := by
        cases cH with
        | NotificationCap _ _ R =>
          simp only [Structures_A.is_ntfn_cap, Fl4SpecA64.isNtfnCap, embCap,
            Structures_A.cap_rights, Fl4SpecA64.capRights, CapRights_A.AllowSend, Fl4SpecA64.AllowSend, true_and]
          exact (embRightsSet_mem .AllowWrite R).symm
        | _ =>
          simp [Structures_A.is_ntfn_cap, Fl4SpecA64.isNtfnCap, embCap]
      refine mrel_bind (mrel_when (by simp only [holConj_eq_true, holMember_eq_true]; exact hntfn) fun h => ?_)
        fun _ _ _ => ?_
      · have hnt : Structures_A.is_ntfn_cap cH = true := by rw [← isNtfnCap_eq]; exact h.1
        cases cH with
        | NotificationCap ptr badge _ => exact sendSignal_equiv hop ptr badge
        | _ => simp [Structures_A.is_ntfn_cap] at hnt
      · dsimp only [holKBind]
        exact mrel_kbind (archMaskIrqSignal_equiv hc irq) hack

def maybe_handle_interrupt_p (in_kernel : Bool) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (Structures_A.do_machine_op (MachineOps.getActiveIRQ in_kernel)) fun irq_opt =>
    match irq_opt with
    | none => ArchInterrupt_A.handle_spurious_irq
    | some irq => handle_interrupt_p irq

theorem patched_maybeHandleInterrupt_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (inKernel : Bool) :
    MRel SR Eq
      (maybe_handle_interrupt_p inKernel) (Fl4SpecA64.maybeHandleInterrupt inKernel) := by
  unfold maybe_handle_interrupt_p Fl4SpecA64.maybeHandleInterrupt
  refine mrel_bind (mrel_doMachineOp (getActiveIRQ_equiv hop inKernel)) fun oH oL ho => ?_
  cases oH <;> cases oL <;> simp only [OptRel, FunRel] at ho
  · exact handleSpuriousIrq_equiv
  · subst ho; exact patched_handleInterrupt_equiv hop hc _

end
end
end L4vRefA64.Equiv.Interrupt
