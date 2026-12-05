/-
Equivalence and explicit delta proofs for `Fl4SpecA64/Tcb.lean` against
`L4vRefA64.Spec.{ArchFault_A, Tcb_A}` and the patched CSpace/Yield overlay.

Includes:
- **Delta #3 (`makeArchFaultMsg_delta`) directly against unmodified
  `ArchFault_A.make_arch_fault_msg`**: every AArch64 MCS fault label in
  `Fl4SpecA64.makeArchFaultMsg` is `label_l4v + 1` (`VMFault 5→6`,
  `VGICMaintenance 6→7`, `VCPUFault 7→8`, `VPPIEvent 8→9`), with identical
  message payloads on all 4 constructors.
- Patched `make_arch_fault_msg_p` (exact MCS labels 6–9) + `patched_makeArchFaultMsg_equiv`.
- Direct unconditional equivalences for `handleArchFaultReply`, `getTcbCtablePtr`,
  `getTcbVtablePtr`, `getTcbFaultHandlerPtr`, `getTcbTimeoutHandlerPtr`,
  `loadWordOffs`, `loadWordOffsWord`, `optionUpdateThread`, `bindNotification`,
  `copyMrs`, `getMrs`, `restart`, `setDomain`, `invokeSetDomain`, `invokeDomain`.
- Patched equivalences for `activate_thread_p`, `check_cap_at_p`,
  `install_tcb_cap_p`, `install_tcb_frame_cap_p`, and `invoke_tcb_p`.
-/
import L4vRefA64.Equiv.Schedule

namespace L4vRefA64.Equiv.Tcb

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
open L4vRefA64.Equiv.Retype
open L4vRefA64.Equiv.ArchVSpace
open L4vRefA64.Equiv.TcbAcc
open L4vRefA64.Equiv.IpcCancel
open L4vRefA64.Equiv.SchedContext
open L4vRefA64.Equiv.CSpace
open L4vRefA64.Equiv.Arch
open L4vRefA64.Equiv.Schedule
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## Pure `Tcb_A` slot accessors -/

theorem getTcbCtablePtr_eq (r : ObjRef) :
    Fl4SpecA64.getTcbCtablePtr r = Tcb_A.get_tcb_ctable_ptr r := by
  unfold Fl4SpecA64.getTcbCtablePtr Tcb_A.get_tcb_ctable_ptr
  rw [tcbCnodeIndex_eq]; rfl

theorem getTcbVtablePtr_eq (r : ObjRef) :
    Fl4SpecA64.getTcbVtablePtr r = Tcb_A.get_tcb_vtable_ptr r := by
  unfold Fl4SpecA64.getTcbVtablePtr Tcb_A.get_tcb_vtable_ptr
  rw [tcbCnodeIndex_eq]; rfl

theorem getTcbFaultHandlerPtr_eq (r : ObjRef) :
    Fl4SpecA64.getTcbFaultHandlerPtr r = Tcb_A.get_tcb_fault_handler_ptr r := by
  unfold Fl4SpecA64.getTcbFaultHandlerPtr Tcb_A.get_tcb_fault_handler_ptr
  rw [tcbCnodeIndex_eq]; rfl

theorem getTcbTimeoutHandlerPtr_eq (r : ObjRef) :
    Fl4SpecA64.getTcbTimeoutHandlerPtr r = Tcb_A.get_tcb_timeout_handler_ptr r := by
  unfold Fl4SpecA64.getTcbTimeoutHandlerPtr Tcb_A.get_tcb_timeout_handler_ptr
  rw [tcbCnodeIndex_eq]; rfl

section TcbMonad
variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

/-! ## `ArchFault_A` + **Delta #3 (`makeArchFaultMsg_delta`)** -/

theorem handleArchFaultReply_equiv (af : Machine_A.arch_fault) (thread x : Word) (y : List Word) :
    MRel SR Eq
      (ArchFault_A.handle_arch_fault_reply af thread x y)
      (Fl4SpecA64.handleArchFaultReply (embArchFault af) thread x y) :=
  mrel_return rfl

/-- **Delta #3 (`PORTING.md`) directly against unmodified `ArchFault_A.make_arch_fault_msg`**:
On `l4v`'s AArch64 `rt` branch, `make_arch_fault_msg` still carries the non-MCS fault labels
(`VMFault 5`, `VGICMaintenance 6`, `VCPUFault 7`, `VPPIEvent 8`). With `CONFIG_KERNEL_MCS`,
`Fl4SpecA64.makeArchFaultMsg` shifts every AArch64 arch-fault label by `+ 1` (`6, 7, 8, 9`,
after `Timeout = 5`) while returning identical message payloads on all 4 constructors. -/
theorem makeArchFaultMsg_delta (af : Machine_A.arch_fault) (thread : ObjRef) :
    MRel SR (fun pH pL => pL.1 = pH.1 + 1 ∧ pL.2 = pH.2)
      (ArchFault_A.make_arch_fault_msg af thread)
      (Fl4SpecA64.makeArchFaultMsg (embArchFault af) thread) := by
  cases af with
  | VMFault vptr archData =>
    unfold ArchFault_A.make_arch_fault_msg Fl4SpecA64.makeArchFaultMsg embArchFault
    refine mrel_bind (asUser_equiv getRestartPC_equiv thread) fun pcH pcL hpc => ?_
    subst hpc
    exact mrel_return ⟨by change (6 : BitVec 64) = HolNumeral.ofNatVal 5 + 1; decide, rfl⟩
  | VCPUFault hsr =>
    unfold ArchFault_A.make_arch_fault_msg Fl4SpecA64.makeArchFaultMsg embArchFault
    exact mrel_return ⟨by change (8 : BitVec 64) = HolNumeral.ofNatVal 7 + 1; decide, rfl⟩
  | VPPIEvent irq =>
    unfold ArchFault_A.make_arch_fault_msg Fl4SpecA64.makeArchFaultMsg embArchFault
    have hirq : Fl4SpecA64.ucast 64 (embIrq irq) = holUcast (w := 64) irq := by
      apply BitVec.eq_of_toNat_eq
      change (BitVec.setWidth 64 (BitVec.setWidth 13 irq)).toNat = (BitVec.setWidth 64 irq).toNat
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      have h13 : irq.toNat < 2 ^ 13 := lt_trans irq.isLt (by decide)
      have h64 : irq.toNat < 2 ^ 64 := lt_trans irq.isLt (by decide)
      rw [Nat.mod_eq_of_lt h13, Nat.mod_eq_of_lt h64]
    exact mrel_return ⟨by change (9 : BitVec 64) = HolNumeral.ofNatVal 8 + 1; decide, by rw [hirq]⟩
  | VGICMaintenance archData =>
    unfold ArchFault_A.make_arch_fault_msg Fl4SpecA64.makeArchFaultMsg embArchFault
    have hmsg : (match archData with | none => [-1] | some idx => [idx]) =
        holCaseOption [HolNeg.negVal (HolOne.oneVal (α := BitVec 64))] (fun idx => [idx]) archData := by
      cases archData <;> rfl
    refine mrel_bind (mrel_return (Ra := Eq) hmsg.symm) fun mH mL hm => ?_
    subst hm
    exact mrel_return ⟨by change (7 : BitVec 64) = HolNumeral.ofNatVal 6 + 1; decide, rfl⟩

/-- Patched `make_arch_fault_msg` incorporating Delta #3 (MCS AArch64 fault labels 6–9). -/
def make_arch_fault_msg_p : Machine_A.arch_fault → ObjRef → HolNonDet (Structures_A.state ZH) (Word × List Word)
  | .VMFault vptr archData, thread =>
    holBind (KHeap_A.as_user thread MachineOps.getRestartPC) fun pc =>
      holReturn (6#64, pc :: vptr :: archData)
  | .VCPUFault hsr, _ => holReturn (8#64, [hsr])
  | .VPPIEvent irq, _ => holReturn (9#64, [holUcast (w := 64) irq])
  | .VGICMaintenance archData, _ =>
    holBind (holReturn (holCaseOption [HolNeg.negVal (HolOne.oneVal (α := BitVec 64))]
      (fun idx => [idx]) archData)) fun msg => holReturn (7#64, msg)

theorem patched_makeArchFaultMsg_equiv (af : Machine_A.arch_fault) (thread : ObjRef) :
    MRel SR Eq
      (make_arch_fault_msg_p af thread)
      (Fl4SpecA64.makeArchFaultMsg (embArchFault af) thread) := by
  cases af with
  | VMFault vptr archData =>
    unfold make_arch_fault_msg_p Fl4SpecA64.makeArchFaultMsg embArchFault
    refine mrel_bind (asUser_equiv getRestartPC_equiv thread) fun pcH pcL hpc => ?_
    subst hpc; exact mrel_return rfl
  | VCPUFault hsr => exact mrel_return rfl
  | VPPIEvent irq =>
    unfold make_arch_fault_msg_p Fl4SpecA64.makeArchFaultMsg embArchFault
    have hirq : Fl4SpecA64.ucast 64 (embIrq irq) = holUcast (w := 64) irq := by
      apply BitVec.eq_of_toNat_eq
      change (BitVec.setWidth 64 (BitVec.setWidth 13 irq)).toNat = (BitVec.setWidth 64 irq).toNat
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      have h13 : irq.toNat < 2 ^ 13 := lt_trans irq.isLt (by decide)
      have h64 : irq.toNat < 2 ^ 64 := lt_trans irq.isLt (by decide)
      rw [Nat.mod_eq_of_lt h13, Nat.mod_eq_of_lt h64]
    exact mrel_return (by rw [hirq]; rfl)
  | VGICMaintenance archData =>
    unfold make_arch_fault_msg_p Fl4SpecA64.makeArchFaultMsg embArchFault
    have hmsg : (match archData with | none => [-1] | some idx => [idx]) =
        holCaseOption [HolNeg.negVal (HolOne.oneVal (α := BitVec 64))] (fun idx => [idx]) archData := by
      cases archData <;> rfl
    refine mrel_bind (mrel_return (Ra := Eq) hmsg.symm) fun mH mL hm => ?_
    subst hm; exact mrel_return rfl

/-! ## Unconditional `Tcb_A` equivalences -/

theorem loadWordOffs_equiv (ptr : ObjRef) (offs : Nat) :
    MRel SR Eq
      (Tcb_A.load_word_offs ptr offs) (Fl4SpecA64.loadWordOffs ptr offs) := by
  unfold Tcb_A.load_word_offs Fl4SpecA64.loadWordOffs
  exact mrel_doMachineOp (loadWord_equiv _)

theorem loadWordOffsWord_equiv (ptr : ObjRef) (offs : Word) :
    MRel SR Eq
      (Tcb_A.load_word_offs_word ptr offs) (Fl4SpecA64.loadWordOffsWord ptr offs) := by
  unfold Tcb_A.load_word_offs_word Fl4SpecA64.loadWordOffsWord
  exact mrel_doMachineOp (loadWord_equiv _)

theorem optionUpdateThread_equiv {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    (thread : ObjRef)
    (fnH : αH → Structures_A.tcb → Structures_A.tcb) (fnL : αL → Tcb → Tcb)
    (hfn : ∀ aH aL, Ra aH aL → ∀ t, fnL aL (embTcb t) = embTcb (fnH aH t))
    (optH : Option αH) (optL : Option αL) (ho : OptRel Ra optH optL) :
    MRel SR Eq
      (Tcb_A.option_update_thread thread fnH optH)
      (Fl4SpecA64.optionUpdateThread thread fnL optL) := by
  cases optH <;> cases optL <;> simp [OptRel] at ho
  · exact mrel_return rfl
  · exact threadSet_equiv (hfn _ _ ho) thread

theorem bindNotification_equiv (tcbptr ntfnptr : ObjRef) :
    MRel SR Eq
      (Tcb_A.bind_notification tcbptr ntfnptr) (Fl4SpecA64.bindNotification tcbptr ntfnptr) := by
  unfold Tcb_A.bind_notification Fl4SpecA64.bindNotification
  exact mrel_kbind (setNtfnObjRef_equiv (fun _ _ => rfl) ntfnptr (some tcbptr))
    (threadSet_equiv (fun _ => rfl) tcbptr)

theorem setDomain_equiv (hop : OpaqueRel RestRel) (tptr : ObjRef) (newDom : Domain) :
    MRel SR Eq
      (Tcb_A.set_domain tptr newDom) (Fl4SpecA64.setDomain tptr newDom) := by
  unfold Tcb_A.set_domain Fl4SpecA64.setDomain
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun curH curL hcur => ?_; subst hcur
  refine mrel_kbind (tcbSchedAction_equiv tcbSchedDequeue_eq tptr) ?_
  refine mrel_kbind (threadSetDomain_equiv tptr newDom) ?_
  refine mrel_bind (mrel_gets fun _ _ hs => (schedulable_eq hs tptr).symm) fun schH schL hsch => ?_; subst hsch
  refine mrel_kbind (mrel_when Iff.rfl fun _ => tcbSchedAction_equiv tcbSchedEnqueue_eq tptr) ?_
  exact mrel_when (by simp [holEq_eq_true]) fun _ => rescheduleRequired_equiv hop

theorem invokeSetDomain_equiv (hop : OpaqueRel RestRel) (thread : ObjRef) (domain : Domain) :
    MRel SR Eq
      (Tcb_A.invoke_set_domain thread domain) (Fl4SpecA64.invokeSetDomain thread domain) := by
  unfold Tcb_A.invoke_set_domain Fl4SpecA64.invokeSetDomain
  exact mrel_kbind (archPrepareSetDomain_equiv hop thread domain) (setDomain_equiv hop thread domain)

theorem invokeDomain_equiv (hop : OpaqueRel RestRel) (iv : Invocations_A.domain_invocation) :
    MRel SR Eq
      (Tcb_A.invoke_domain iv) (Fl4SpecA64.invokeDomain (embDomainInv iv)) := by
  cases iv with
  | InvokeDomainSet thread domain => exact invokeSetDomain_equiv hop thread domain
  | InvokeDomainScheduleSetStart index => exact domainSetStart_equiv hop index
  | InvokeDomainScheduleConfigure index domain duration =>
    exact domainScheduleConfigure_equiv index domain duration

theorem restart_equiv (hop : OpaqueRel RestRel) (thread : ObjRef) :
    MRel SR Eq
      (Tcb_A.restart thread) (Fl4SpecA64.restart thread) := by
  unfold Tcb_A.restart Fl4SpecA64.restart
  refine mrel_bind (getThreadState_equiv thread) fun stH stL hst => ?_; subst hst
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) thread) fun scH scL hsc => ?_; subst hsc
  refine mrel_when (by
    simp only [holConj_eq_true, holNot_eq_true, runnable_eq, Fl4SpecA64.idle]
    exact and_congr_right fun _ => by cases stH <;> simp [embThreadState]) fun _ => ?_
  refine mrel_kbind (cancelIpc_equiv thread) ?_
  refine mrel_kbind (setThreadState_equiv thread .Restart) ?_
  refine mrel_kbind (ifSporadicCurScTestRefillUnblockCheck_equiv scH) ?_
  refine mrel_kbind (mrel_maybeM (Ra := Eq) (fun pH pL hp => by subst hp; exact schedContextResume_equiv hop pH)
    (by cases scH <;> simp [OptRel])) ?_
  exact testPossibleSwitchTo_equiv hop thread

private theorem listRel_length_eq {αH αL : Type} {R : αH → αL → Prop}
    {xs : List αH} {ys : List αL} (h : ListRel R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem listRel_take {αH αL : Type} {R : αH → αL → Prop} (n : Nat)
    {xs : List αH} {ys : List αL} (h : ListRel R xs ys) :
    ListRel R (xs.take n) (ys.take n) := by
  induction h generalizing n with
  | nil => simp [ListRel.nil]
  | cons h1 _ ih =>
    cases n with
    | zero => exact ListRel.nil
    | succ k => exact ListRel.cons h1 (ih k)

private theorem listRel_append {αH αL : Type} {R : αH → αL → Prop}
    {xs1 xs2 : List αH} {ys1 ys2 : List αL}
    (h1 : ListRel R xs1 ys1) (h2 : ListRel R xs2 ys2) :
    ListRel R (xs1 ++ xs2) (ys1 ++ ys2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact ListRel.cons ha ih

private theorem msg_registers_eq :
    Fl4SpecA64.msg_registers = Machine_A.msg_registers.map embRegister := msgRegisters_eq

private theorem frame_registers_eq :
    Fl4SpecA64.frame_registers = Machine_A.frame_registers.map embRegister := frameRegisters_eq

private theorem gp_registers_eq :
    Fl4SpecA64.gp_registers = Machine_A.gp_registers.map embRegister := gpRegisters_eq

theorem copyMrs_equiv (sender : ObjRef) (sbuf : Option ObjRef)
    (receiver : ObjRef) (rbuf : Option ObjRef) (n : LengthType) :
    MRel SR Eq
      (Tcb_A.copy_mrs sender sbuf receiver rbuf n)
      (Fl4SpecA64.copyMrs sender sbuf receiver rbuf n) := by
  unfold Tcb_A.copy_mrs Fl4SpecA64.copyMrs
  have hregs : ListRel (FunRel embRegister)
      (holListTake (holUnsigned n) Machine_A.msg_registers)
      (Fl4SpecA64.msg_registers.take (Fl4SpecA64.unat n)) := by
    have hm : ListRel (FunRel embRegister) Machine_A.msg_registers Fl4SpecA64.msg_registers := by
      rw [msg_registers_eq]
      induction Machine_A.msg_registers with
      | nil => exact ListRel.nil
      | cons r rs ih => exact ListRel.cons rfl ih
    exact listRel_take n.toNat hm
  refine mrel_bind (mrel_return (Ra := ListRel (FunRel embRegister)) hregs) fun hwH hwL hhw => ?_
  refine mrel_kbind (mrel_mapM (fun rH rL hr => by
    subst hr
    exact mrel_bind (asUser_equiv (getRegister_equiv rH) sender) fun vH vL hv => by
      subst hv; exact asUser_equiv (setRegister_equiv rH vH) receiver) hhw) ?_
  have hcont : ∀ (bmH bmL : List Unit), ListRel Eq bmH bmL → MRel SR Eq
      (holFunApp holReturn (holFunApp (holMin n) (holFunApp Machine_A.nat_to_len (HolAdd.addVal (holSize hwH) (holSize bmH)))))
      (pure (min n (Fl4SpecA64.natToLen (hwL.length + bmL.length)))) := fun bmH bmL hbm =>
    mrel_return (by
      have h1 := listRel_length_eq hhw
      have h2 := listRel_length_eq hbm
      have hnat : Machine_A.nat_to_len (HolAdd.addVal (holSize hwH) (holSize bmH)) =
          Fl4SpecA64.natToLen (hwL.length + bmL.length) := by
        rw [← natToLen_eq]; simp only [holSize, HolSize.sizeVal, HolAdd.addVal, h1, h2]; rfl
      simp only [holFunApp, hnat]
      by_cases h : n ≤ Fl4SpecA64.natToLen (hwL.length + bmL.length) <;>
        simp [holMin, HolOrd.leVal, Min.min, h])
  cases sbuf with
  | none =>
    simp only [holCaseProd, holCaseOption]
    exact mrel_bind (mrel_return ListRel.nil) hcont
  | some sb =>
    cases rbuf with
    | none =>
      simp only [holCaseProd, holCaseOption]
      exact mrel_bind (mrel_return ListRel.nil) hcont
    | some rb =>
      simp only [holCaseProd, holCaseOption]
      have hlen : Fl4SpecA64.msg_registers.length = Machine_A.msg_registers.length := by
        rw [msg_registers_eq, List.length_map]
      have hrange : holListUpt (HolAdd.addVal (holSize Machine_A.msg_registers) (HolOne.oneVal (α := Nat)))
          (Nat.succ (holUnsigned n)) =
          List.range' (Fl4SpecA64.msg_registers.length + 1) (Fl4SpecA64.unat n + 1 - (Fl4SpecA64.msg_registers.length + 1)) := by
        rw [hlen]; rfl
      refine mrel_bind (by
        rw [hrange]
        exact mrel_mapM (fun xH xL hx => by
          subst hx
          exact mrel_bind (loadWordOffs_equiv sb xH) fun vH vL hv => by
            subst hv; exact storeWordOffs_equiv rb xH vH) (listRel_eq _)) hcont

theorem getMrs_equiv (thread : ObjRef) (buf : Option ObjRef) (info : Structures_A.message_info) :
    MRel SR Eq
      (Tcb_A.get_mrs thread buf info)
      (Fl4SpecA64.getMrs thread buf (embMessageInfo info)) := by
  unfold Tcb_A.get_mrs Fl4SpecA64.getMrs
  refine mrel_bind (threadGet_equiv (Ra := fun fH fL => ∀ r, fL (embRegister r) = fH r)
    (fun t r => by
      simp [embTcb, embArchTcb, embUserContext, Fl4SpecA64.archTcbGetRegisters,
        Arch_Structs_A.arch_tcb_get_registers, holComp]; rfl) thread) fun ctxH ctxL hctx => ?_
  have hcpu : Fl4SpecA64.msg_registers.map ctxL = holListMap ctxH Machine_A.msg_registers := by
    rw [msg_registers_eq, List.map_map]
    unfold holListMap
    refine List.map_congr_left fun r _ => hctx r
  refine mrel_bind (mrel_return (Ra := Eq) hcpu.symm) fun cpuH cpuL hcpu' => ?_; subst hcpu'
  have hcont : ∀ (bmH bmL : List Word), ListRel Eq bmH bmL → MRel SR Eq
      (holReturn (holFunApp (holListTake (holUnsigned info.mi_length)) (holListAppend cpuH bmH)))
      (pure ((cpuH ++ bmL).take (Fl4SpecA64.unat (embMessageInfo info).miLength))) := fun bmH bmL hbm => by
    have hbm_eq : bmH = bmL := by
      induction hbm with
      | nil => rfl
      | cons h1 _ ih => subst h1; exact congrArg _ ih
    subst hbm_eq
    exact mrel_return (by
      cases info
      simp [embMessageInfo, holListTake, holListAppend, Fl4SpecA64.unat, holUnsigned]
      rfl)
  cases buf with
  | none =>
    simp only [holCaseOption]
    exact mrel_bind (mrel_return ListRel.nil) hcont
  | some pptr =>
    simp only [holCaseOption]
    have hlen : Fl4SpecA64.msg_registers.length = Machine_A.msg_registers.length := by
      rw [msg_registers_eq, List.length_map]
    have hml : Fl4SpecA64.msgMaxLength = Structures_A.msg_max_length := rfl
    have hrange : holListUpt (HolAdd.addVal (holSize Machine_A.msg_registers) (HolOne.oneVal (α := Nat)))
        (Nat.succ Structures_A.msg_max_length) =
        List.range' (Fl4SpecA64.msg_registers.length + 1) (Fl4SpecA64.msgMaxLength + 1 - (Fl4SpecA64.msg_registers.length + 1)) := by
      rw [hlen, hml]; rfl
    refine mrel_bind (by
      rw [hrange]
      exact mrel_mapM (fun xH xL hx => by subst hx; exact loadWordOffs_equiv pptr xH) (listRel_eq _)) hcont

/-! ## Patched `Tcb_A` operations (`activate_thread_p`, `check_cap_at_p`, `install_tcb_cap_p`, `invoke_tcb_p`) -/

def activate_thread_p : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holGets fun s => s.cur_thread) fun thread =>
    holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_yield_to thread) fun yt_opt =>
      holBind (holWhen (holNot (holEq yt_opt none)) (complete_yield_to_p thread)) (holKBind
        (holBind (KHeap_A.get_thread_state thread) fun state =>
          match state with
          | .Running => holReturn ()
          | .Restart =>
            holBind (KHeap_A.as_user thread MachineOps.getRestartPC) fun pc =>
              holBind (KHeap_A.as_user thread (MachineOps.setNextPC pc)) (holKBind
                (KHeap_A.set_thread_state thread .Running))
          | .IdleThreadState => Arch_A.arch_activate_idle_thread thread
          | _ => holFail))

theorem patched_activateThread_equiv (hop : OpaqueRel RestRel) :
    MRel SR Eq
      (activate_thread_p (ZH := ZH)) (Fl4SpecA64.activateThread (Z := ZL)) := by
  unfold activate_thread_p Fl4SpecA64.activateThread
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun thH thL hth => ?_; subst hth
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) thH) fun ytH ytL hyt => ?_; subst hyt
  refine mrel_kbind (mrel_when (by simp [holNot_eq_true, holEq_eq_true])
    fun _ => patched_completeYieldTo_equiv hop thH) ?_
  refine mrel_bind (getThreadState_equiv thH) fun stH stL hst => ?_; subst hst
  cases stH with
  | Running => exact mrel_return rfl
  | Restart =>
    refine mrel_bind (asUser_equiv getRestartPC_equiv thH) fun pcH pcL hpc => ?_; subst hpc
    exact mrel_kbind (asUser_equiv (setNextPC_equiv pcH) thH) (setThreadState_equiv thH .Running)
  | IdleThreadState => exact archActivateIdleThread_equiv thH
  | _ => exact mrel_fail

def check_cap_at_p (cap : Structures_A.cap) (slot : CslotPtr)
    (m : HolNonDet (Structures_A.state ZH) Unit) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (get_cap_p slot) fun cap' => holWhen (CSpace_A.same_object_as cap cap') m

theorem patched_checkCapAt_equiv (cap : Structures_A.cap) (slot : CslotPtr)
    {mH : HolNonDet (Structures_A.state ZH) Unit} {mL : SMonad ZL Unit}
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hm : ∀ cH s1H s1L, SR s1H s1L → (cH, s1H) ∈ (get_cap_p slot sH).1 →
      CSpace_A.same_object_as cap cH = true → MRelStep SR Eq (mH s1H) (mL s1L)) :
    MRelStep SR Eq (check_cap_at_p cap slot mH sH) (Fl4SpecA64.checkCapAt (embCap cap) slot mL sL) := by
  unfold check_cap_at_p Fl4SpecA64.checkCapAt
  refine mrelStep_bind_mem (patched_getCap_equiv slot sH sL hs) fun cH cL hc s1H s1L hs1 hm1 => ?_
  subst hc
  by_cases hso : CSpace_A.same_object_as cap cH = true
  · have hsoL : Fl4SpecA64.sameObjectAs (embCap cap) (embCap cH) := (sameObjectAs_iff cap cH).mp hso
    simp only [hso, holWhen, NonDet.when, hsoL, ↓reduceIte]
    exact hm cH s1H s1L hs1 hm1 hso
  · have hsoF : CSpace_A.same_object_as cap cH = false := Bool.eq_false_iff.mpr hso
    have hsoLF : ¬Fl4SpecA64.sameObjectAs (embCap cap) (embCap cH) := mt (sameObjectAs_iff cap cH).mpr hso
    simp only [hsoF, holWhen, NonDet.when, hsoLF, Bool.false_eq_true, ↓reduceIte]
    exact mrel_return rfl s1H s1L hs1

def install_tcb_cap_p (target : ObjRef) (slot : CslotPtr) (n : Nat)
    (slot_opt : Option (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  match slot_opt with
  | none => holReturnOk ()
  | some (new_cap, src_slot) =>
    holBindE (cap_delete_p (target, Structures_A.tcb_cnode_index n)) (holKBind
      (holUnlessE (holEq new_cap .NullCap)
        (holLiftE (check_cap_at_p new_cap src_slot
          (check_cap_at_p (.ThreadCap target) slot
            (cap_insert_p new_cap src_slot (target, Structures_A.tcb_cnode_index n)))))))

def install_tcb_frame_cap_p (target : ObjRef) (slot : CslotPtr)
    (buffer : Option (VSpaceRef × Option (Structures_A.cap × CslotPtr))) :
    HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  match buffer with
  | none => holReturnOk ()
  | some (ptr, frame) =>
    holBindE (cap_delete_p (target, Structures_A.tcb_cnode_index 2)) (holKBind
      (holBindE (holLiftE (KHeap_A.thread_set (fun t => Structures_A.tcb.tcb_ipc_buffer_update (fun _ => ptr) t) target)) (holKBind
        (holBindE (holLiftE (match frame with
          | none => holReturn ()
          | some (new_cap, src_slot) =>
            check_cap_at_p new_cap src_slot
              (check_cap_at_p (.ThreadCap target) slot
                (cap_insert_p new_cap src_slot (target, Structures_A.tcb_cnode_index 2))))) (holKBind
          (holBindE (holLiftE (holGets fun s => s.cur_thread)) fun cur =>
            holLiftE (holWhen (holEq target cur) KHeap_A.reschedule_required)))))))

def invoke_tcb_p : Invocations_A.tcb_invocation → HolNonDet (Structures_A.state ZH) (Sum Unit (List Word))
  | .Suspend thread => holLiftE (holBind (SchedContext_A.suspend thread) (holKBind (holReturn [])))
  | .Resume thread => holLiftE (holBind (Tcb_A.restart thread) (holKBind (holReturn [])))
  | .ThreadControlCaps target slot fh th croot vroot buf =>
    holBindE (install_tcb_cap_p target slot 3 fh) (holKBind
      (holBindE (install_tcb_cap_p target slot 4 th) (holKBind
        (holBindE (install_tcb_cap_p target slot 0 croot) (holKBind
          (holBindE (install_tcb_cap_p target slot 1 vroot) (holKBind
            (holBindE (install_tcb_frame_cap_p target slot buf) (holKBind (holReturnOk []))))))))))
  | .ThreadControlSched target slot fh mcp prio sc =>
    holBindE (install_tcb_cap_p target slot 3 fh) (holKBind
      (holBindE (holLiftE (holMaybeM (holCaseProd fun newmcp _ => KHeap_A.set_mcpriority target newmcp) mcp)) (holKBind
        (holBindE (holLiftE (holMaybeM (holCaseProd fun p _ => IpcCancel_A.set_priority target p) prio)) (holKBind
          (holBindE (holLiftE (holMaybeM (holCaseOption
            (holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context target) fun sc_ptr_opt =>
              holBind (holAssertOpt sc_ptr_opt) IpcCancel_A.sched_context_unbind_tcb)
            (fun sc_ptr => SchedContext_A.sched_context_bind_tcb sc_ptr target)) sc)) (holKBind (holReturnOk []))))))))
  | .CopyRegisters dest src ss rt tf ti ta => Tcb_A.invoke_tcb (.CopyRegisters dest src ss rt tf ti ta)
  | .ReadRegisters src ss n a => Tcb_A.invoke_tcb (.ReadRegisters src ss n a)
  | .WriteRegisters dest rt vals a => Tcb_A.invoke_tcb (.WriteRegisters dest rt vals a)
  | .NotificationControl tcb n => Tcb_A.invoke_tcb (.NotificationControl tcb n)
  | .SetTLSBase tcb tls => Tcb_A.invoke_tcb (.SetTLSBase tcb tls)
  | .SetFlags tcb cf sf => Tcb_A.invoke_tcb (.SetFlags tcb cf sf)

private theorem getCapP_state_eq {slot : CslotPtr} {s s1 : Structures_A.state ZH} {c : Structures_A.cap}
    (hm : (c, s1) ∈ (get_cap_p slot s).1) : s1 = s := by
  unfold get_cap_p KHeap_A.get_object at hm
  simp only [holBind, holFunApp, holGetsThe, Set.mem_ofPred_eq] at hm
  rcases hm with ⟨⟨obj, s0⟩, h0, ⟨caps, s0'⟩, h1, h2⟩
  have hs0 : s0 = s := by
    cases hro : KHeap_A.read_object slot.1 s with
    | none => simp [holAssertOpt, hro, holFail, Set.mem_empty_iff_false] at h0
    | some k => simp only [holAssertOpt, hro, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at h0; exact h0.2
  subst s0
  have hs0' : s0' = s := by
    cases obj with
    | CNode sz cnode =>
      simp only [holBind, holKBind, holAssert, holReturn, Set.mem_ofPred_eq] at h1
      rcases h1 with ⟨⟨_, sa⟩, ha, hb⟩
      by_cases hwf : Structures_A.well_formed_cnode_n sz cnode = true
      · simp only [hwf, Set.mem_singleton_iff, Prod.mk.injEq] at ha hb
        exact hb.2.trans ha.2.2
      · simp [hwf] at ha
    | TCB tcb =>
      simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at h1; exact h1.2
    | _ => simp [holFail, Set.mem_empty_iff_false] at h1
  subst s0'
  cases hcs : caps slot.2 with
  | none => simp [holAssertOpt, hcs, holFail, Set.mem_empty_iff_false] at h2
  | some cp => simp only [holAssertOpt, hcs, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at h2; exact h2.2

def InstallTcbCapSafe (target : ObjRef) (n : Nat)
    (slotOpt : Option (Structures_A.cap × CslotPtr)) (sH : Structures_A.state ZH) : Prop :=
  NonExtTcbSlot (Fl4SpecA64.tcbCnodeIndex n) ∧
  match slotOpt with
  | none => True
  | some (newCap, srcSlot) =>
      NonExtTcbSlot srcSlot.2 ∧
      RecDelDom (.CTEDeleteCall (target, Structures_A.tcb_cnode_index n) true) sH ∧
      ∀ s1, (Sum.inr (), s1) ∈ (cap_delete_p (target, Structures_A.tcb_cnode_index n) sH).1 →
        CapInsertSrcValid (ZH := ZH) newCap srcSlot s1

theorem patched_installTcbCap_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (target : ObjRef) (slot : CslotPtr) (n : Nat)
    (slotOpt : Option (Structures_A.cap × CslotPtr))
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : InstallTcbCapSafe target n slotOpt sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (install_tcb_cap_p target slot n slotOpt sH)
      (Fl4SpecA64.installTcbCap target slot n (slotOpt.map fun p => (embCap p.1, p.2)) sL) := by
  cases slotOpt with
  | none => exact mrele_returnOk rfl sH sL hs
  | some p =>
    rcases p with ⟨newCap, srcSlot⟩
    obtain ⟨hdest, hsrc, hdom, hins⟩ := hsafe
    unfold install_tcb_cap_p Fl4SpecA64.installTcbCap
    simp only [Option.map, tcbCnodeIndex_eq n]
    refine mrelEStep_bindE_mem (patched_capDelete_equiv_on_dom hop hc hs hdom)
      fun u1 _ _ s1H s1L hs1 hm1 => ?_
    cases u1
    by_cases hnull : newCap = .NullCap
    · subst hnull
      simp only [holUnlessE, NonDetE.unlessE, holEq, embCap, ↓reduceIte]
      exact mrele_returnOk rfl s1H s1L hs1
    · have hnullH : holEq newCap .NullCap = false := by
        cases h : holEq newCap .NullCap
        · rfl
        · rw [holEq_eq_true] at h; exact absurd h hnull
      have hnullL : embCap newCap ≠ .nullCap := by
        intro h; apply hnull; cases newCap <;> simp [embCap] at h; rfl
      simp only [holUnlessE, NonDetE.unlessE, hnullH, hnullL, Bool.false_eq_true, ↓reduceIte]
      refine withoutPreemption_step_equiv (patched_checkCapAt_equiv newCap srcSlot hs1
        fun _ s2H s2L hs2 hm2 _ =>
          patched_checkCapAt_equiv (.ThreadCap target) slot hs2
            fun _ s3H s3L hs3 hm3 _ => by
              have h31 : s3H = s1H := (getCapP_state_eq hm3).trans (getCapP_state_eq hm2)
              exact patched_capInsert_equiv newCap srcSlot (target, Structures_A.tcb_cnode_index n)
                hs3 (h31 ▸ hins s1H hm1) (Or.inl hsrc) (Or.inl (by rw [← tcbCnodeIndex_eq n]; exact hdest)))

def InstallTcbFrameCapSafe (target : ObjRef)
    (buf : Option (VSpaceRef × Option (Structures_A.cap × CslotPtr)))
    (sH : Structures_A.state ZH) : Prop :=
  match buf with
  | none => True
  | some (ptr, frame) =>
      RecDelDom (.CTEDeleteCall (target, Structures_A.tcb_cnode_index 2) true) sH ∧
      match frame with
      | none => True
      | some (newCap, srcSlot) =>
          NonExtTcbSlot srcSlot.2 ∧
          ∀ s1, (Sum.inr (), s1) ∈ (cap_delete_p (target, Structures_A.tcb_cnode_index 2) sH).1 →
            ∀ s2, ((), s2) ∈ (KHeap_A.thread_set (Structures_A.tcb.tcb_ipc_buffer_update fun _ => ptr) target s1).1 →
              CapInsertSrcValid (ZH := ZH) newCap srcSlot s2

theorem patched_installTcbFrameCap_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (target : ObjRef) (slot : CslotPtr)
    (buf : Option (VSpaceRef × Option (Structures_A.cap × CslotPtr)))
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : InstallTcbFrameCapSafe target buf sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (install_tcb_frame_cap_p target slot buf sH)
      (Fl4SpecA64.installTcbFrameCap target slot
        (buf.map fun p => (p.1, p.2.map fun q => (embCap q.1, q.2))) sL) := by
  cases buf with
  | none => exact mrele_returnOk rfl sH sL hs
  | some p =>
    rcases p with ⟨ptr, frame⟩
    obtain ⟨hdom, hfr⟩ := hsafe
    unfold install_tcb_frame_cap_p Fl4SpecA64.installTcbFrameCap
    have h2 : Fl4SpecA64.tcbCnodeIndex 2 = Structures_A.tcb_cnode_index 2 := tcbCnodeIndex_eq 2
    have h2ne : NonExtTcbSlot (Fl4SpecA64.tcbCnodeIndex 2) := ⟨by decide, by decide⟩
    simp only [Option.map, h2]
    refine mrelEStep_bindE_mem (patched_capDelete_equiv_on_dom hop hc hs hdom)
      fun u1 _ _ s1H s1L hs1 hm1 => ?_
    cases u1
    refine mrelEStep_bindE_mem (mrele_liftE (threadSet_equiv (fun _ => rfl) target) s1H s1L hs1)
      fun u2 _ _ s2H s2L hs2 hm2 => ?_
    cases u2
    have hm2' : ((), s2H) ∈ (KHeap_A.thread_set (Structures_A.tcb.tcb_ipc_buffer_update fun _ => ptr) target s1H).1 := by
      simp only [holLiftE, holLiftM, holBind, holReturn, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, Prod.mk.injEq] at hm2
      rcases hm2 with ⟨⟨r0, s0⟩, hm, _, hs0eq⟩
      cases r0; subst hs0eq; exact hm
    have hfrStep : MRelStep SR (SumExceptRel (εH := Unit) (εL := Unit) Eq Eq)
        (holLiftE (match frame with
          | none => holReturn ()
          | some (new_cap, src_slot) =>
            check_cap_at_p new_cap src_slot
              (check_cap_at_p (.ThreadCap target) slot
                (cap_insert_p new_cap src_slot (target, Structures_A.tcb_cnode_index 2)))) s2H)
        (NonDetE.liftE (match frame.map fun q => (embCap q.1, q.2) with
          | none => pure ()
          | some (newCap, srcSlot) =>
            Fl4SpecA64.checkCapAt newCap srcSlot
              (Fl4SpecA64.checkCapAt (.threadCap target) slot
                (Fl4SpecA64.capInsert newCap srcSlot (target, Structures_A.tcb_cnode_index 2)))) s2L) := by
      cases frame with
      | none => exact mrele_liftE (mrel_return rfl) s2H s2L hs2
      | some q =>
        rcases q with ⟨newCap, srcSlot⟩
        obtain ⟨hsrc, hins⟩ := hfr
        exact withoutPreemption_step_equiv (patched_checkCapAt_equiv newCap srcSlot hs2
          fun _ s3H s3L hs3 hm3 _ =>
            patched_checkCapAt_equiv (.ThreadCap target) slot hs3
              fun _ s4H s4L hs4 hm4 _ => by
                have h42 : s4H = s2H := (getCapP_state_eq hm4).trans (getCapP_state_eq hm3)
                exact patched_capInsert_equiv newCap srcSlot (target, Structures_A.tcb_cnode_index 2)
                  hs4 (h42 ▸ hins s1H hm1 s2H hm2') (Or.inl hsrc) (Or.inl (by rw [← h2]; exact h2ne)))
    refine mrelEStep_bindE_mem hfrStep fun _ _ _ s3H s3L hs3 _ => ?_
    refine mrelEStep_bindE_mem (mrele_liftE (mrel_gets fun _ _ h => h.curThread_eq.symm) s3H s3L hs3)
      fun curH curL hcur s4H s4L hs4 _ => ?_; subst hcur
    exact mrele_liftE (mrel_when (by simp [holEq_eq_true]) fun _ => rescheduleRequired_equiv hop) s4H s4L hs4

def InvokeTcbSafe (iv : Invocations_A.tcb_invocation) (sH : Structures_A.state ZH) : Prop :=
  match iv with
  | .ThreadControlCaps target slot fh th croot vroot buf =>
      InstallTcbCapSafe target 3 fh sH ∧
      (∀ s1, (Sum.inr (), s1) ∈ (install_tcb_cap_p target slot 3 fh sH).1 →
        InstallTcbCapSafe target 4 th s1 ∧
        ∀ s2, (Sum.inr (), s2) ∈ (install_tcb_cap_p target slot 4 th s1).1 →
          InstallTcbCapSafe target 0 croot s2 ∧
          ∀ s3, (Sum.inr (), s3) ∈ (install_tcb_cap_p target slot 0 croot s2).1 →
            InstallTcbCapSafe target 1 vroot s3 ∧
            ∀ s4, (Sum.inr (), s4) ∈ (install_tcb_cap_p target slot 1 vroot s3).1 →
              InstallTcbFrameCapSafe target buf s4)
  | .ThreadControlSched target _ fh _ _ _ => InstallTcbCapSafe target 3 fh sH
  | _ => True

theorem patched_invokeTcb_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (iv : Invocations_A.tcb_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : InvokeTcbSafe iv sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (invoke_tcb_p iv sH) (Fl4SpecA64.invokeTcb (embTcbInv iv) sL) := by
  cases iv with
  | Suspend thread =>
    exact mrele_liftE (mrel_kbind (suspend_equiv thread) (mrel_return rfl)) sH sL hs
  | Resume thread =>
    exact mrele_liftE (mrel_kbind (restart_equiv hop thread) (mrel_return rfl)) sH sL hs
  | ThreadControlCaps target slot fh th croot vroot buf =>
    unfold invoke_tcb_p Fl4SpecA64.invokeTcb embTcbInv
    refine mrelEStep_bindE_mem (patched_installTcbCap_equiv hop hc target slot 3 fh hs hsafe.1)
      fun _ _ _ s1H s1L hs1 hm1 => ?_
    have ⟨h4, hrest1⟩ := hsafe.2 s1H hm1
    refine mrelEStep_bindE_mem (patched_installTcbCap_equiv hop hc target slot 4 th hs1 h4)
      fun _ _ _ s2H s2L hs2 hm2 => ?_
    have ⟨h0, hrest2⟩ := hrest1 s2H hm2
    refine mrelEStep_bindE_mem (patched_installTcbCap_equiv hop hc target slot 0 croot hs2 h0)
      fun _ _ _ s3H s3L hs3 hm3 => ?_
    have ⟨h1, hrest3⟩ := hrest2 s3H hm3
    refine mrelEStep_bindE_mem (patched_installTcbCap_equiv hop hc target slot 1 vroot hs3 h1)
      fun _ _ _ s4H s4L hs4 hm4 => ?_
    refine mrelEStep_bindE_mem (patched_installTcbFrameCap_equiv hop hc target slot buf hs4 (hrest3 s4H hm4))
      fun _ _ _ s5H s5L hs5 _ => ?_
    exact mrele_returnOk rfl s5H s5L hs5
  | ThreadControlSched target slot fh mcp prio sc =>
    unfold invoke_tcb_p Fl4SpecA64.invokeTcb embTcbInv
    refine mrelEStep_bindE_mem (patched_installTcbCap_equiv hop hc target slot 3 fh hs hsafe)
      fun _ _ _ s1H s1L hs1 _ => ?_
    refine mrelEStep_bindE_mem (mrele_liftE (mrel_maybeM (Ra := Eq) (fun pH pL hp => by
      subst hp; rcases pH with ⟨nm, _⟩; exact setMcpriority_equiv target nm)
      (by cases mcp <;> simp [OptRel])) s1H s1L hs1) fun _ _ _ s2H s2L hs2 _ => ?_
    refine mrelEStep_bindE_mem (mrele_liftE (mrel_maybeM (Ra := Eq) (fun pH pL hp => by
      subst hp; rcases pH with ⟨pr, _⟩; exact setPriority_equiv hop target pr)
      (by cases prio <;> simp [OptRel])) s2H s2L hs2) fun _ _ _ s3H s3L hs3 _ => ?_
    refine mrelEStep_bindE_mem (mrele_liftE (mrel_maybeM (Rs := SR) (Ra := Eq) (fun oH oL ho => by
      subst ho
      cases oH with
      | none =>
        simp only [holCaseOption]
        refine mrel_bind (getTcbObjRef_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) (fun _ => rfl) target) fun scH scL hsc => ?_; subst hsc
        refine mrel_bind (mrel_assertOpt (Ra := Eq) (by cases scH <;> simp [OptRel])) fun pH pL hp => ?_; subst hp
        exact schedContextUnbindTcb_equiv hop pH
      | some scPtr =>
        simp only [holCaseOption]
        exact schedContextBindTcb_equiv hop scPtr target)
      (by cases sc <;> simp [OptRel])) s3H s3L hs3) fun _ _ _ s4H s4L hs4 _ => ?_
    exact mrele_returnOk rfl s4H s4L hs4
  | CopyRegisters dest src ss rt tf ti ta =>
    unfold invoke_tcb_p Tcb_A.invoke_tcb Fl4SpecA64.invokeTcb embTcbInv
    refine mrele_liftE ?_ sH sL hs
    refine mrel_kbind (mrel_when Iff.rfl fun _ => suspend_equiv src) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => restart_equiv hop dest) ?_
    refine mrel_bind (archGetSanitiseRegisterInfo_equiv dest) fun bH bL hb => ?_; subst hb
    have hfrList : ListRel (FunRel embRegister) Machine_A.frame_registers Fl4SpecA64.frame_registers := by
      rw [frame_registers_eq]
      induction Machine_A.frame_registers with
      | nil => exact ListRel.nil
      | cons r rs ih => exact ListRel.cons rfl ih
    have hgpList : ListRel (FunRel embRegister) MachineTypes.gpRegisters Fl4SpecA64.gpRegisters := by
      rw [gpRegisters_eq]
      induction MachineTypes.gpRegisters with
      | nil => exact ListRel.nil
      | cons r rs ih => exact ListRel.cons rfl ih
    refine mrel_kbind (mrel_when Iff.rfl fun _ =>
      mrel_kbind (mrel_mapMx (fun rH rL hr => by
        subst hr
        exact mrel_bind (asUser_equiv (getRegister_equiv rH) src) fun vH vL hv => by
          subst hv; rw [sanitiseRegister_eq]; exact asUser_equiv (setRegister_equiv rH _) dest) hfrList)
        (mrel_bind (asUser_equiv getRestartPC_equiv dest) fun pcH pcL hpc => by
          subst hpc; exact asUser_equiv (setNextPC_equiv pcH) dest)) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ =>
      mrel_mapMx (fun rH rL hr => by
        subst hr
        exact mrel_bind (asUser_equiv (getRegister_equiv rH) src) fun vH vL hv => by
          subst hv; rw [sanitiseRegister_eq]; exact asUser_equiv (setRegister_equiv rH _) dest) hgpList) ?_
    refine mrel_bind (mrel_gets fun _ _ h => h.curThread_eq.symm) fun curH curL hcur => ?_; subst hcur
    refine mrel_kbind (archPostModifyRegisters_equiv curH dest) ?_
    refine mrel_kbind (mrel_when (by simp [holEq_eq_true]) fun _ => rescheduleRequired_equiv hop) ?_
    exact mrel_return rfl
  | ReadRegisters src ss n a =>
    unfold invoke_tcb_p Tcb_A.invoke_tcb Fl4SpecA64.invokeTcb embTcbInv
    refine mrele_liftE ?_ sH sL hs
    refine mrel_kbind (mrel_when Iff.rfl fun _ => suspend_equiv src) ?_
    refine mrel_bind (mrel_gets fun _ _ h => h.curThread_eq.symm) fun _ _ _ => ?_
    have hall : ListRel (FunRel embRegister)
        (holListTake (holUnsigned n) (holListAppend Machine_A.frame_registers Machine_A.gp_registers))
        ((Fl4SpecA64.frame_registers ++ Fl4SpecA64.gp_registers).take (Fl4SpecA64.unat n)) := by
      have h1 : ListRel (FunRel embRegister) Machine_A.frame_registers Fl4SpecA64.frame_registers := by
        rw [frame_registers_eq]; induction Machine_A.frame_registers with | nil => exact ListRel.nil | cons _ _ ih => exact ListRel.cons rfl ih
      have h2 : ListRel (FunRel embRegister) Machine_A.gp_registers Fl4SpecA64.gp_registers := by
        rw [gp_registers_eq]; induction Machine_A.gp_registers with | nil => exact ListRel.nil | cons _ _ ih => exact ListRel.cons rfl ih
      exact listRel_take n.toNat (listRel_append h1 h2)
    refine mrel_bind (mrel_return (Ra := ListRel (FunRel embRegister)) hall) fun rsH rsL hrs => ?_
    have hm : MRel SR (ListRel Eq)
        (KHeap_A.as_user src (holMapM MachineOps.getRegister rsH))
        (Fl4SpecA64.asUser src (NonDet.mapM Fl4SpecA64.getRegister rsL)) :=
      asUser_equiv (mrel_mapM (fun rH rL hr => by subst hr; exact getRegister_equiv rH) hrs) src
    intro s1H s1L hs1
    have h := hm s1H s1L hs1
    have hlr : ∀ {xs ys : List Word}, ListRel Eq xs ys → xs = ys := by
      intro xs ys hl; induction hl with | nil => rfl | cons h1 _ ih => subst h1; exact congrArg _ ih
    exact ⟨h.1,
      fun aH sH' hm' => let ⟨aL, sL', hm'', ha, hs'⟩ := h.2.1 aH sH' hm'; ⟨aL, sL', hm'', hlr ha, hs'⟩,
      fun aL sL' hm' => let ⟨aH, sH', hm'', ha, hs'⟩ := h.2.2 aL sL' hm'; ⟨aH, sH', hm'', hlr ha, hs'⟩⟩
  | WriteRegisters dest rt vals a =>
    unfold invoke_tcb_p Tcb_A.invoke_tcb Fl4SpecA64.invokeTcb embTcbInv
    refine mrele_liftE ?_ sH sL hs
    refine mrel_bind (mrel_gets fun _ _ h => h.curThread_eq.symm) fun selfH selfL hself => ?_; subst hself
    refine mrel_bind (archGetSanitiseRegisterInfo_equiv dest) fun bH bL hb => ?_; subst hb
    have hall : ListRel (FunRel embRegister)
        (holListAppend MachineTypes.frameRegisters MachineTypes.gpRegisters)
        (Fl4SpecA64.frameRegisters ++ Fl4SpecA64.gpRegisters) := by
      have h1 : ListRel (FunRel embRegister) MachineTypes.frameRegisters Fl4SpecA64.frameRegisters := by
        rw [frameRegisters_eq]; induction MachineTypes.frameRegisters with | nil => exact ListRel.nil | cons _ _ ih => exact ListRel.cons rfl ih
      have h2 : ListRel (FunRel embRegister) MachineTypes.gpRegisters Fl4SpecA64.gpRegisters := by
        rw [gpRegisters_eq]; induction MachineTypes.gpRegisters with | nil => exact ListRel.nil | cons _ _ ih => exact ListRel.cons rfl ih
      exact listRel_append h1 h2
    refine mrel_kbind (asUser_equiv
      (mrel_kbind (mrel_zipWithM (fun rH rL hr vH vL hv => by
        subst hr; subst hv; rw [sanitiseRegister_eq]; exact setRegister_equiv rH _) hall (listRel_eq vals))
        (mrel_bind getRestartPC_equiv fun pcH pcL hpc => by subst hpc; exact setNextPC_equiv pcH)) dest) ?_
    refine mrel_kbind (archPostModifyRegisters_equiv selfH dest) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => restart_equiv hop dest) ?_
    refine mrel_kbind (mrel_when (by simp [holEq_eq_true]) fun _ => rescheduleRequired_equiv hop) ?_
    exact mrel_return rfl
  | NotificationControl tcb n =>
    cases n with
    | some ntfnptr => exact mrele_liftE (mrel_kbind (bindNotification_equiv tcb ntfnptr) (mrel_return rfl)) sH sL hs
    | none => exact mrele_liftE (mrel_kbind (unbindNotification_equiv tcb) (mrel_return rfl)) sH sL hs
  | SetTLSBase tcb tls =>
    unfold invoke_tcb_p Tcb_A.invoke_tcb Fl4SpecA64.invokeTcb embTcbInv
    refine mrele_liftE ?_ sH sL hs
    refine mrel_bind (archGetSanitiseRegisterInfo_equiv tcb) fun bH bL hb => ?_; subst hb
    refine mrel_kbind (asUser_equiv (by
      rw [tlsBaseRegister_eq, sanitiseRegister_eq]; exact setRegister_equiv MachineTypes.tlsBaseRegister _) tcb) ?_
    refine mrel_bind (mrel_gets fun _ _ h => h.curThread_eq.symm) fun curH curL hcur => ?_; subst hcur
    refine mrel_kbind (mrel_when (by simp [holEq_eq_true]) fun _ => rescheduleRequired_equiv hop) ?_
    exact mrel_return rfl
  | SetFlags tcb cf sf =>
    unfold invoke_tcb_p Tcb_A.invoke_tcb Fl4SpecA64.invokeTcb embTcbInv
    refine mrele_liftE ?_ sH sL hs
    refine mrel_bind (threadGet_equiv (Ra := FunRel embTcbFlags) (fun _ => rfl) tcb) fun flH flL hfl => ?_; subst hfl
    have hnf : embTcbFlags flH \ embTcbFlags cf ∪ embTcbFlags sf =
        embTcbFlags (HolCompleteLattice.holSup (HolSub.subVal flH cf) sf) := by
      ext x
      obtain ⟨f, rfl⟩ : ∃ f, x = embTcbFlag f := ⟨unembTcbFlag x, (embTcbFlag_unemb x).symm⟩
      simp only [Set.mem_union, Set.mem_sdiff, embTcbFlags_mem,
        HolCompleteLattice.holSup, HolSub.subVal]
    refine mrel_bind (mrel_return (Ra := FunRel embTcbFlags) hnf) fun nfH nfL hnf' => ?_; subst hnf'
    refine mrel_kbind (setFlags_equiv tcb nfH) ?_
    refine mrel_kbind (archPostSetFlags_equiv hop tcb nfH) ?_
    exact mrel_return (by rw [tcbFlagsToWord_eq])

end TcbMonad

end
end L4vRefA64.Equiv.Tcb
