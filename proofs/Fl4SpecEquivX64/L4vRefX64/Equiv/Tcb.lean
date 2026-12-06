import L4vRefX64.Equiv.ArchSwitch
import L4vRefX64.Equiv.SchedContext
import L4vRefX64.Equiv.Schedule
import L4vRefX64.Equiv.Ipc
import L4vRefX64.Equiv.Decode
import L4vRefX64.Spec.Tcb_A

namespace L4vRefX64.Equiv.Tcb

open L4vRefX64.Prim L4vRefX64.Spec L4vRefX64.Rel
open L4vRefX64.Equiv.Machine L4vRefX64.Equiv.KHeap L4vRefX64.Equiv.Structures
open L4vRefX64.Equiv.SchedContext L4vRefX64.Equiv.ArchSwitch
open L4vRefX64.Equiv.Schedule L4vRefX64.Equiv.Fpu L4vRefX64.Equiv.IpcCancel L4vRefX64.Equiv.CSpaceAcc
open L4vRefX64.Equiv.Ipc L4vRefX64.Equiv.CSpace L4vRefX64.Equiv.Deterministic
open Fl4Spec Classical

noncomputable section

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem archPrepareSetDomain_equiv (hop : OpaqueRel RestRel) (thread : ObjRef) (domain : Domain) :
    MRel SR Eq (ArchTcb_A.arch_prepare_set_domain thread domain)
      (Fl4Spec.archPrepareSetDomain thread domain) := by
  unfold ArchTcb_A.arch_prepare_set_domain Fl4Spec.archPrepareSetDomain
  refine mrel_bind (mrel_gets (Ra := Eq) (fun _ _ h => h.curDomain_eq.symm)) fun dH dL hd => ?_
  subst hd
  unfold holWhen NonDet.when
  simp only [holFunApp]
  have hguard : holNot (@holEq (BitVec 8) dH domain) = true ↔ @Ne Domain dH domain :=
    (holNot_eq_true _).trans (not_congr (@holEq_eq_true (BitVec 8) dH domain))
  by_cases hd : @Ne Domain dH domain
  · rw [ite_eq_left (hguard.mpr hd), ite_eq_left hd]
    exact fpuRelease_equiv hop thread
  · rw [ite_eq_right (mt hguard.mp hd), ite_eq_right hd]
    exact mrel_return rfl

theorem setDomain_equiv (hop : OpaqueRel RestRel) (tptr : ObjRef) (newDom : Domain) :
    MRel SR Eq
      (Tcb_A.set_domain tptr newDom) (Fl4Spec.setDomain tptr newDom) := by
  unfold Tcb_A.set_domain Fl4Spec.setDomain
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun curH curL hcur => ?_; subst hcur
  refine mrel_kbind (tcbSchedAction_equiv tcbSchedDequeue_eq tptr) ?_
  refine mrel_kbind (threadSetDomain_equiv tptr newDom) ?_
  refine mrel_bind (mrel_gets fun _ _ hs => (schedulable_eq hs tptr).symm) fun schH schL hsch => ?_; subst hsch
  refine mrel_kbind (mrel_when Iff.rfl fun _ => tcbSchedAction_equiv tcbSchedEnqueue_eq tptr) ?_
  exact mrel_when (by simp [holEq_eq_true]) fun _ => rescheduleRequired_equiv hop

theorem invokeSetDomain_equiv (hop : OpaqueRel RestRel) (thread : ObjRef) (domain : Domain) :
    MRel SR Eq
      (Tcb_A.invoke_set_domain thread domain) (Fl4Spec.invokeSetDomain thread domain) := by
  unfold Tcb_A.invoke_set_domain Fl4Spec.invokeSetDomain
  exact mrel_kbind (archPrepareSetDomain_equiv hop thread domain) (setDomain_equiv hop thread domain)

theorem invokeDomain_equiv (hop : OpaqueRel RestRel) (iv : Invocations_A.domain_invocation) :
    MRel SR Eq
      (Tcb_A.invoke_domain iv) (Fl4Spec.invokeDomain (embDomainInv iv)) := by
  cases iv with
  | InvokeDomainSet thread domain => exact invokeSetDomain_equiv hop thread domain
  | InvokeDomainScheduleSetStart index => exact domainSetStart_equiv hop index
  | InvokeDomainScheduleConfigure index domain duration =>
    exact domainScheduleConfigure_equiv index domain duration

theorem restart_equiv (hop : OpaqueRel RestRel) (thread : ObjRef) :
    MRel SR Eq
      (Tcb_A.restart thread) (Fl4Spec.restart thread) := by
  unfold Tcb_A.restart Fl4Spec.restart
  refine mrel_bind (getThreadState_equiv thread) fun stH stL hst => ?_; subst hst
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) thread) fun scH scL hsc => ?_; subst hsc
  refine mrel_when (by
    simp only [holConj_eq_true, holNot_eq_true, runnable_eq, Fl4Spec.idle]
    exact and_congr_right fun _ => by cases stH <;> simp [embThreadState]) fun _ => ?_
  refine mrel_kbind (cancelIpc_equiv thread) ?_
  refine mrel_kbind (setThreadState_equiv thread .Restart) ?_
  refine mrel_kbind (ifSporadicCurScTestRefillUnblockCheck_equiv scH) ?_
  refine mrel_kbind (mrel_maybeM (Ra := Eq) (fun pH pL hp => by subst hp; exact schedContextResume_equiv hop pH)
    (by cases scH <;> simp [OptRel])) ?_
  exact testPossibleSwitchTo_equiv hop thread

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
      (activate_thread_p (ZH := ZH)) (Fl4Spec.activateThread (Z := ZL)) := by
  unfold activate_thread_p Fl4Spec.activateThread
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
theorem bindNotification_equiv (tcbptr ntfnptr : ObjRef) :
    MRel SR Eq
      (Tcb_A.bind_notification tcbptr ntfnptr) (Fl4Spec.bindNotification tcbptr ntfnptr) := by
  unfold Tcb_A.bind_notification Fl4Spec.bindNotification
  exact mrel_kbind (setNtfnObjRef_equiv (fun _ _ => rfl) ntfnptr (some tcbptr))
    (threadSet_equiv (fun _ => rfl) tcbptr)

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


private theorem frameRegisters_eq :
    Fl4Spec.frameRegisters = MachineTypes.frameRegisters.map embRegister := by
  have hstart : holFromEnum MachineTypes.register.RAX = 0 := by
    simp [holFromEnum, HolEnum.enumList, MachineTypes.enum_register, holTheIndex]
  have hend : holFromEnum MachineTypes.register.R15 = 14 := by
    simp [holFromEnum, HolEnum.enumList, MachineTypes.enum_register, holTheIndex]
  rw [MachineTypes.frameRegisters, holUptoEnum, hstart, hend]
  rfl

private theorem frame_registers_eq :
    Fl4Spec.frame_registers = Machine_A.frame_registers.map embRegister :=
  frameRegisters_eq

private theorem gp_registers_eq :
    Fl4Spec.gp_registers = Machine_A.gp_registers.map embRegister := rfl

private theorem gpRegisters_eq :
    Fl4Spec.gpRegisters = MachineTypes.gpRegisters.map embRegister := rfl

private theorem tlsBaseRegister_eq :
    Fl4Spec.tlsBaseRegister = embRegister MachineTypes.tlsBaseRegister := rfl

private theorem archPostModifyRegisters_equiv (cur thread : ObjRef) :
    MRel SR Eq (ArchTcb_A.arch_post_modify_registers cur thread)
      (Fl4Spec.archPostModifyRegisters cur thread) := by
  unfold ArchTcb_A.arch_post_modify_registers Fl4Spec.archPostModifyRegisters
  refine mrel_when (by simp [holNot_eq_true, holEq_eq_true]) fun _ => ?_
  exact asUser_equiv (setRegister_equiv .ErrorRegister 0) thread

private theorem archPostSetFlags_equiv (hop : OpaqueRel RestRel) (thread : ObjRef)
    (flags : Set Structs_B.tcb_flag) :
    MRel SR Eq (ArchTcb_A.arch_post_set_flags thread flags)
      (Fl4Spec.archPostSetFlags thread (embTcbFlags flags)) := by
  unfold ArchTcb_A.arch_post_set_flags Fl4Spec.archPostSetFlags
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ h => h.curThread_eq.symm) fun curH curL hc => ?_
  subst hc
  refine mrel_if (by rw [holMember_eq_true]; exact (embTcbFlags_mem .FpuDisabled flags).symm)
    (fun _ => fpuRelease_equiv hop thread) fun _ => ?_
  exact mrel_when (by rw [holEq_eq_true]) fun _ => lazyFpuRestore_equiv hop thread

private theorem tcbFlagsToWord_eq (flags : Set Structs_B.tcb_flag) :
    Fl4Spec.tcbFlagsToWord (embTcbFlags flags) = Structures_A.tcb_flags_to_word flags := by
  unfold Fl4Spec.tcbFlagsToWord Structures_A.tcb_flags_to_word
  have hp : (fun w => Fl4Spec.wordToTcbFlags w = embTcbFlags flags ∧
      w &&& ~~~Fl4Spec.tcbFlagMask = 0) = (fun w =>
      holConj (holEq (Structures_A.word_to_tcb_flags w) flags)
        (holEq (holWordAnd w (holWordNot Structs_B.tcbFlagMask)) HolZero.zeroVal) = true) := by
    funext w
    rw [L4vRefX64.Equiv.Decode.wordToTcbFlags_eq]
    simp only [holConj_eq_true, holEq_eq_true, embTcbFlags_eq_iff]
    rfl
  rw [hp]
  rfl

private theorem withoutPreemption_step_equiv {αH αL : Type} [Nonempty αH]
    {Ra : αH → αL → Prop}
    {mH : HolNonDet (Structures_A.state ZH) αH} {mL : SMonad ZL αL}
    {sH : Structures_A.state ZH} {sL : State ZL} (hm : MRelStep SR Ra (mH sH) (mL sL)) :
    MRelStep SR (SumExceptRel Eq Ra)
      (Exceptions_A.without_preemption mH sH) ((Fl4Spec.withoutPreemption mL).run sL) :=
  mrelStep_liftE hm

def check_cap_at_p (cap : Structures_A.cap) (slot : CslotPtr)
    (m : HolNonDet (Structures_A.state ZH) Unit) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (get_cap_p slot) fun cap' => holWhen (CSpace_A.same_object_as cap cap') m

theorem patched_checkCapAt_equiv (cap : Structures_A.cap) (slot : CslotPtr)
    {mH : HolNonDet (Structures_A.state ZH) Unit} {mL : SMonad ZL Unit}
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hm : ∀ cH s1H s1L, SR s1H s1L → (cH, s1H) ∈ (get_cap_p slot sH).1 →
      CSpace_A.same_object_as cap cH = true → MRelStep SR Eq (mH s1H) (mL s1L)) :
    MRelStep SR Eq (check_cap_at_p cap slot mH sH) (Fl4Spec.checkCapAt (embCap cap) slot mL sL) := by
  unfold check_cap_at_p Fl4Spec.checkCapAt
  refine mrelStep_bind_mem (patched_getCap_equiv slot sH sL hs) fun cH cL hc s1H s1L hs1 hm1 => ?_
  subst hc
  by_cases hso : CSpace_A.same_object_as cap cH = true
  · have hsoL : Fl4Spec.sameObjectAs (embCap cap) (embCap cH) := (sameObjectAs_iff cap cH).mp hso
    simp only [hso, holWhen, NonDet.when, hsoL, ↓reduceIte]
    exact hm cH s1H s1L hs1 hm1 hso
  · have hsoF : CSpace_A.same_object_as cap cH = false := Bool.eq_false_iff.mpr hso
    have hsoLF : ¬Fl4Spec.sameObjectAs (embCap cap) (embCap cH) := mt (sameObjectAs_iff cap cH).mpr hso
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

private def TcbCapInsertSafe (target : ObjRef) (slot dest : CslotPtr) (newCap : Structures_A.cap)
    (src : CslotPtr) (s : Structures_A.state ZH) : Prop :=
  ∀ c1 t, (c1, t) ∈ (get_cap_p src s).1 → CSpace_A.same_object_as newCap c1 = true →
    ∀ c2 u, (c2, u) ∈ (get_cap_p slot t).1 → CSpace_A.same_object_as (.ThreadCap target) c2 = true →
      CapInsertSafe newCap src dest u

/-- [P] Deleting the previous capability terminates and both actual identity checks admit insertion. -/
def InstallTcbCapSafe (target : ObjRef) (slot : CslotPtr) (n : Nat)
    (slotOpt : Option (Structures_A.cap × CslotPtr)) (sH : Structures_A.state ZH) : Prop :=
  match slotOpt with
  | none => True
  | some (newCap, srcSlot) =>
    let dest := (target, Structures_A.tcb_cnode_index n)
    RecDelDom (.CTEDeleteCall dest true) sH ∧
      (newCap ≠ .NullCap → ∀ t, (Sum.inr (), t) ∈ (cap_delete_p dest sH).1 →
        TcbCapInsertSafe target slot dest newCap srcSlot t)

theorem patched_installTcbCap_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (target : ObjRef) (slot : CslotPtr) (n : Nat)
    (slotOpt : Option (Structures_A.cap × CslotPtr))
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : InstallTcbCapSafe target slot n slotOpt sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (install_tcb_cap_p target slot n slotOpt sH)
      (Fl4Spec.installTcbCap target slot n (slotOpt.map fun p => (embCap p.1, p.2)) sL) := by
  cases slotOpt with
  | none => exact mrele_returnOk rfl sH sL hs
  | some p =>
    rcases p with ⟨newCap, srcSlot⟩
    obtain ⟨hdom, hins⟩ := hsafe
    unfold install_tcb_cap_p Fl4Spec.installTcbCap
    simp only [Option.map, tcbCnodeIndex_eq n]
    refine mrelStep_bindE_mem (patched_capDelete_equiv_on_dom hop hc hs hdom)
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
        fun c1 s2H s2L hs2 hm2 hfirst =>
          patched_checkCapAt_equiv (.ThreadCap target) slot hs2
            fun c2 s3H s3L hs3 hm3 hsecond =>
              patched_capInsert_equiv newCap srcSlot (target, Structures_A.tcb_cnode_index n)
                hs3 (hins hnull s1H hm1 c1 s2H hm2 hfirst c2 s3H hm3 hsecond))

/-- [P] Frame-cap installation admits deletion and insertion at their reached states. -/
def InstallTcbFrameCapSafe (target : ObjRef) (slot : CslotPtr)
    (buf : Option (VSpaceRef × Option (Structures_A.cap × CslotPtr)))
    (sH : Structures_A.state ZH) : Prop :=
  match buf with
  | none => True
  | some (ptr, frame) =>
      RecDelDom (.CTEDeleteCall (target, Structures_A.tcb_cnode_index 2) true) sH ∧
      match frame with
      | none => True
      | some (newCap, srcSlot) =>
        ∀ s1, (Sum.inr (), s1) ∈ (cap_delete_p (target, Structures_A.tcb_cnode_index 2) sH).1 →
          ∀ s2, ((), s2) ∈ (KHeap_A.thread_set (Structures_A.tcb.tcb_ipc_buffer_update fun _ => ptr) target s1).1 →
            TcbCapInsertSafe target slot (target, Structures_A.tcb_cnode_index 2) newCap srcSlot s2

theorem patched_installTcbFrameCap_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (target : ObjRef) (slot : CslotPtr)
    (buf : Option (VSpaceRef × Option (Structures_A.cap × CslotPtr)))
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : InstallTcbFrameCapSafe target slot buf sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (install_tcb_frame_cap_p target slot buf sH)
      (Fl4Spec.installTcbFrameCap target slot
        (buf.map fun p => (p.1, p.2.map fun q => (embCap q.1, q.2))) sL) := by
  cases buf with
  | none => exact mrele_returnOk rfl sH sL hs
  | some p =>
    rcases p with ⟨ptr, frame⟩
    obtain ⟨hdom, hfr⟩ := hsafe
    unfold install_tcb_frame_cap_p Fl4Spec.installTcbFrameCap
    have h2 : Fl4Spec.tcbCnodeIndex 2 = Structures_A.tcb_cnode_index 2 := tcbCnodeIndex_eq 2
    simp only [Option.map, h2]
    refine mrelStep_bindE_mem (patched_capDelete_equiv_on_dom hop hc hs hdom)
      fun u1 _ _ s1H s1L hs1 hm1 => ?_
    cases u1
    refine mrelStep_bindE_mem (mrele_liftE (threadSet_equiv (fun _ => rfl) target) s1H s1L hs1)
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
            Fl4Spec.checkCapAt newCap srcSlot
              (Fl4Spec.checkCapAt (.threadCap target) slot
                (Fl4Spec.capInsert newCap srcSlot (target, Structures_A.tcb_cnode_index 2)))) s2L) := by
      cases frame with
      | none => exact mrele_liftE (mrel_return rfl) s2H s2L hs2
      | some q =>
        rcases q with ⟨newCap, srcSlot⟩
        exact withoutPreemption_step_equiv (patched_checkCapAt_equiv newCap srcSlot hs2
          fun c1 s3H s3L hs3 hm3 hfirst =>
            patched_checkCapAt_equiv (.ThreadCap target) slot hs3
              fun c2 s4H s4L hs4 hm4 hsecond =>
                patched_capInsert_equiv newCap srcSlot (target, Structures_A.tcb_cnode_index 2)
                  hs4 (hfr s1H hm1 s2H hm2' c1 s3H hm3 hfirst c2 s4H hm4 hsecond))
    refine mrelStep_bindE_mem hfrStep fun _ _ _ s3H s3L hs3 _ => ?_
    refine mrelStep_bindE_mem (mrele_liftE (mrel_gets fun _ _ h => h.curThread_eq.symm) s3H s3L hs3)
      fun curH curL hcur s4H s4L hs4 _ => ?_; subst hcur
    exact mrele_liftE (mrel_when (by simp [holEq_eq_true]) fun _ => rescheduleRequired_equiv hop) s4H s4L hs4

/-- [P] TCB configuration admits each of its reached capability installations. -/
def InvokeTcbSafe (iv : Invocations_A.tcb_invocation) (sH : Structures_A.state ZH) : Prop :=
  match iv with
  | .ThreadControlCaps target slot fh th croot vroot buf =>
      InstallTcbCapSafe target slot 3 fh sH ∧
      (∀ s1, (Sum.inr (), s1) ∈ (install_tcb_cap_p target slot 3 fh sH).1 →
        InstallTcbCapSafe target slot 4 th s1 ∧
        ∀ s2, (Sum.inr (), s2) ∈ (install_tcb_cap_p target slot 4 th s1).1 →
          InstallTcbCapSafe target slot 0 croot s2 ∧
          ∀ s3, (Sum.inr (), s3) ∈ (install_tcb_cap_p target slot 0 croot s2).1 →
            InstallTcbCapSafe target slot 1 vroot s3 ∧
            ∀ s4, (Sum.inr (), s4) ∈ (install_tcb_cap_p target slot 1 vroot s3).1 →
              InstallTcbFrameCapSafe target slot buf s4)
  | .ThreadControlSched target slot fh _ _ _ => InstallTcbCapSafe target slot 3 fh sH
  | _ => True

theorem patched_invokeTcb_equiv (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (iv : Invocations_A.tcb_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : InvokeTcbSafe iv sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (invoke_tcb_p iv sH) (Fl4Spec.invokeTcb (embTcbInv iv) sL) := by
  cases iv with
  | Suspend thread =>
    exact mrele_liftE (mrel_kbind (suspend_equiv thread) (mrel_return rfl)) sH sL hs
  | Resume thread =>
    exact mrele_liftE (mrel_kbind (restart_equiv hop thread) (mrel_return rfl)) sH sL hs
  | ThreadControlCaps target slot fh th croot vroot buf =>
    unfold invoke_tcb_p Fl4Spec.invokeTcb embTcbInv
    refine mrelStep_bindE_mem (patched_installTcbCap_equiv hop hc target slot 3 fh hs hsafe.1)
      fun _ _ _ s1H s1L hs1 hm1 => ?_
    have ⟨h4, hrest1⟩ := hsafe.2 s1H hm1
    refine mrelStep_bindE_mem (patched_installTcbCap_equiv hop hc target slot 4 th hs1 h4)
      fun _ _ _ s2H s2L hs2 hm2 => ?_
    have ⟨h0, hrest2⟩ := hrest1 s2H hm2
    refine mrelStep_bindE_mem (patched_installTcbCap_equiv hop hc target slot 0 croot hs2 h0)
      fun _ _ _ s3H s3L hs3 hm3 => ?_
    have ⟨h1, hrest3⟩ := hrest2 s3H hm3
    refine mrelStep_bindE_mem (patched_installTcbCap_equiv hop hc target slot 1 vroot hs3 h1)
      fun _ _ _ s4H s4L hs4 hm4 => ?_
    refine mrelStep_bindE_mem (patched_installTcbFrameCap_equiv hop hc target slot buf hs4 (hrest3 s4H hm4))
      fun _ _ _ s5H s5L hs5 _ => ?_
    exact mrele_returnOk rfl s5H s5L hs5
  | ThreadControlSched target slot fh mcp prio sc =>
    unfold invoke_tcb_p Fl4Spec.invokeTcb embTcbInv
    refine mrelStep_bindE_mem (patched_installTcbCap_equiv hop hc target slot 3 fh hs hsafe)
      fun _ _ _ s1H s1L hs1 _ => ?_
    refine mrelStep_bindE_mem (mrele_liftE (mrel_maybeM (Ra := Eq) (fun pH pL hp => by
      subst hp; rcases pH with ⟨nm, _⟩; exact setMcpriority_equiv target nm)
      (by cases mcp <;> simp [OptRel])) s1H s1L hs1) fun _ _ _ s2H s2L hs2 _ => ?_
    refine mrelStep_bindE_mem (mrele_liftE (mrel_maybeM (Ra := Eq) (fun pH pL hp => by
      subst hp; rcases pH with ⟨pr, _⟩; exact setPriority_equiv hop target pr)
      (by cases prio <;> simp [OptRel])) s2H s2L hs2) fun _ _ _ s3H s3L hs3 _ => ?_
    refine mrelStep_bindE_mem (mrele_liftE (mrel_maybeM (Rs := SR) (Ra := Eq) (fun oH oL ho => by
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
    unfold invoke_tcb_p Tcb_A.invoke_tcb Fl4Spec.invokeTcb embTcbInv
    refine mrele_liftE ?_ sH sL hs
    refine mrel_kbind (mrel_when Iff.rfl fun _ => suspend_equiv src) ?_
    refine mrel_kbind (mrel_when Iff.rfl fun _ => restart_equiv hop dest) ?_
    refine mrel_bind (archGetSanitiseRegisterInfo_equiv dest) fun bH bL hb => ?_; subst hb
    have hfrList : ListRel (FunRel embRegister) Machine_A.frame_registers Fl4Spec.frame_registers := by
      rw [frame_registers_eq]
      induction Machine_A.frame_registers with
      | nil => exact ListRel.nil
      | cons r rs ih => exact ListRel.cons rfl ih
    have hgpList : ListRel (FunRel embRegister) MachineTypes.gpRegisters Fl4Spec.gpRegisters := by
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
    unfold invoke_tcb_p Tcb_A.invoke_tcb Fl4Spec.invokeTcb embTcbInv
    refine mrele_liftE ?_ sH sL hs
    refine mrel_kbind (mrel_when Iff.rfl fun _ => suspend_equiv src) ?_
    refine mrel_bind (mrel_gets fun _ _ h => h.curThread_eq.symm) fun _ _ _ => ?_
    have hall : ListRel (FunRel embRegister)
        (holListTake (holUnsigned n) (holListAppend Machine_A.frame_registers Machine_A.gp_registers))
        ((Fl4Spec.frame_registers ++ Fl4Spec.gp_registers).take (Fl4Spec.unat n)) := by
      have h1 : ListRel (FunRel embRegister) Machine_A.frame_registers Fl4Spec.frame_registers := by
        rw [frame_registers_eq]; induction Machine_A.frame_registers with | nil => exact ListRel.nil | cons _ _ ih => exact ListRel.cons rfl ih
      have h2 : ListRel (FunRel embRegister) Machine_A.gp_registers Fl4Spec.gp_registers := by
        rw [gp_registers_eq]; induction Machine_A.gp_registers with | nil => exact ListRel.nil | cons _ _ ih => exact ListRel.cons rfl ih
      exact listRel_take n.toNat (listRel_append h1 h2)
    refine mrel_bind (mrel_return (Ra := ListRel (FunRel embRegister)) hall) fun rsH rsL hrs => ?_
    have hm : MRel SR (ListRel Eq)
        (KHeap_A.as_user src (holMapM MachineOps.getRegister rsH))
        (Fl4Spec.asUser src (NonDet.mapM Fl4Spec.getRegister rsL)) :=
      asUser_equiv (mrel_mapM (fun rH rL hr => by subst hr; exact getRegister_equiv rH) hrs) src
    intro s1H s1L hs1
    have h := hm s1H s1L hs1
    have hlr : ∀ {xs ys : List Word}, ListRel Eq xs ys → xs = ys := by
      intro xs ys hl; induction hl with | nil => rfl | cons h1 _ ih => subst h1; exact congrArg _ ih
    exact ⟨h.1,
      fun aH sH' hm' => let ⟨aL, sL', hm'', ha, hs'⟩ := h.2.1 aH sH' hm'; ⟨aL, sL', hm'', hlr ha, hs'⟩,
      fun aL sL' hm' => let ⟨aH, sH', hm'', ha, hs'⟩ := h.2.2 aL sL' hm'; ⟨aH, sH', hm'', hlr ha, hs'⟩⟩
  | WriteRegisters dest rt vals a =>
    unfold invoke_tcb_p Tcb_A.invoke_tcb Fl4Spec.invokeTcb embTcbInv
    refine mrele_liftE ?_ sH sL hs
    refine mrel_bind (mrel_gets fun _ _ h => h.curThread_eq.symm) fun selfH selfL hself => ?_; subst hself
    refine mrel_bind (archGetSanitiseRegisterInfo_equiv dest) fun bH bL hb => ?_; subst hb
    have hall : ListRel (FunRel embRegister)
        (holListAppend MachineTypes.frameRegisters MachineTypes.gpRegisters)
        (Fl4Spec.frameRegisters ++ Fl4Spec.gpRegisters) := by
      have h1 : ListRel (FunRel embRegister) MachineTypes.frameRegisters Fl4Spec.frameRegisters := by
        rw [frameRegisters_eq]; induction MachineTypes.frameRegisters with | nil => exact ListRel.nil | cons _ _ ih => exact ListRel.cons rfl ih
      have h2 : ListRel (FunRel embRegister) MachineTypes.gpRegisters Fl4Spec.gpRegisters := by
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
    unfold invoke_tcb_p Tcb_A.invoke_tcb Fl4Spec.invokeTcb embTcbInv
    refine mrele_liftE ?_ sH sL hs
    refine mrel_bind (archGetSanitiseRegisterInfo_equiv tcb) fun bH bL hb => ?_; subst hb
    refine mrel_kbind (asUser_equiv (by
      rw [tlsBaseRegister_eq, sanitiseRegister_eq]; exact setRegister_equiv MachineTypes.tlsBaseRegister _) tcb) ?_
    refine mrel_bind (mrel_gets fun _ _ h => h.curThread_eq.symm) fun curH curL hcur => ?_; subst hcur
    refine mrel_kbind (mrel_when (by simp [holEq_eq_true]) fun _ => rescheduleRequired_equiv hop) ?_
    exact mrel_return rfl
  | SetFlags tcb cf sf =>
    unfold invoke_tcb_p Tcb_A.invoke_tcb Fl4Spec.invokeTcb embTcbInv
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


end

end L4vRefX64.Equiv.Tcb
