import L4vRefX64.Equiv.InvocationDecode
import L4vRefX64.Equiv.ArchInvoke
import L4vRefX64.Equiv.Retype
import L4vRefX64.Equiv.Interrupt
import L4vRefX64.Equiv.CSpace
import L4vRefX64.Equiv.Tcb
import L4vRefX64.Equiv.Schedule
import L4vRefX64.Spec.Syscall_A

/-!
# X64 kernel-entry correspondence

* [P] `ConfigRel` and `OpaqueRel RestRel` relate the fixed PC99 configuration,
  time constants, oracles, and opaque machine operations.
* [P] `CallKernelSafe` admits the input carriers and guards reached event,
  preemption, and scheduling continuations.
* [P] `HandleEventSafe` selects the route-specific obligations.
  `EventBudgetSafe` guards budget handling after timestamp collection, and
  `SyscallDispatchSafe` guards dispatch after a successful budget restart.
* [P] `PreemptionSafe` guards the branch that charges time on the reached
  scheduling context.
-/

namespace L4vRefX64.Equiv.Syscall

open L4vRefX64.Prim L4vRefX64.Spec L4vRefX64.Rel
open L4vRefX64.Equiv.KHeap L4vRefX64.Equiv.Ipc L4vRefX64.Equiv.Interrupt
open L4vRefX64.Equiv.Schedule L4vRefX64.Equiv.Tcb
open L4vRefX64.Equiv.Machine L4vRefX64.Equiv.Deterministic L4vRefX64.Equiv.CSpace
open L4vRefX64.Equiv
open L4vRefX64.Equiv.InvocationDecode L4vRefX64.Equiv.ArchInvoke L4vRefX64.Equiv.Retype
open L4vRefX64.Equiv.CSpaceAcc L4vRefX64.Equiv.ArchVSpace L4vRefX64.Equiv.TcbAcc
open Fl4Spec

noncomputable section

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

private theorem withoutPreemption_step_equiv {αH αL : Type} [Nonempty αH]
    {Ra : αH → αL → Prop}
    {mH : HolNonDet (Structures_A.state ZH) αH} {mL : SMonad ZL αL}
    {sH : Structures_A.state ZH} {sL : State ZL} (hm : MRelStep SR Ra (mH sH) (mL sL)) :
    MRelStep SR (SumExceptRel Eq Ra)
      (Exceptions_A.without_preemption mH sH) ((Fl4Spec.withoutPreemption mL).run sL) :=
  mrelStep_liftE hm

private theorem holGets_mem {σ α : Type} (f : σ → α) (s s' : σ) (a : α)
    (h : (a, s') ∈ (holGets f s).1) : a = f s ∧ s' = s := by
  simpa only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] using h

/-! ## `Syscall_A`: `perform_invocation` -/

def perform_invocation_p (block call can_donate : Bool) :
    Invocations_A.invocation → HolNonDet (Structures_A.state ZH) (Sum Unit (List Data))
  | .InvokeUntyped i =>
    holBindE (invoke_untyped_p i) (holKBind (holReturnOk []))
  | .InvokeEndpoint ep badge can_grant can_grant_reply =>
    Exceptions_A.without_preemption
      (holBind (holGets Structures_A.abstract_state_ext.cur_thread) fun thread =>
        holBind (send_ipc_p block call badge can_grant can_grant_reply can_donate thread ep)
          (holKBind (holReturn [])))
  | .InvokeNotification ep badge =>
    holBindE (Exceptions_A.without_preemption (Ipc_A.send_signal ep badge))
      (holKBind (holReturnOk []))
  | .InvokeTCB i => invoke_tcb_p i
  | .InvokeDomain dom_inv =>
    holLiftE (holBind (Tcb_A.invoke_domain dom_inv) (holKBind (holReturn [])))
  | .InvokeReply reply grant =>
    holLiftE (holBind (holGets Structures_A.abstract_state_ext.cur_thread) fun sender =>
      holBind (do_reply_transfer_p sender reply grant) (holKBind (holReturn [])))
  | .InvokeCNode i =>
    holBindE (invoke_cnode_p i) (holKBind (holReturnOk []))
  | .InvokeIRQControl i =>
    holBindE (invoke_irq_control_p i) (holKBind (holReturnOk []))
  | .InvokeIRQHandler i =>
    holBindE (holLiftE (invoke_irq_handler_p i)) (holKBind (holReturnOk []))
  | .InvokeSchedContext i =>
    Exceptions_A.without_preemption (invoke_sched_context_p i)
  | .InvokeSchedControl i =>
    holBindE (holLiftE (Ipc_A.invoke_sched_control_configure_flags i))
      (holKBind (holReturnOk []))
  | .InvokeArchObject i => arch_perform_invocation_p i

/-- [P] The reached invocation and state satisfy the selected performer's capability,
carrier, or refill conditions. -/
def PerformInvSafe (i : Invocations_A.invocation) (sH : Structures_A.state ZH) : Prop :=
  match i with
  | .InvokeUntyped ui =>
    match ui with
    | .Retype src _ _ _ _ _ slots _ =>
      NonExtTcbSlot src.2 ∧ ∀ s ∈ slots, NonExtTcbSlot s.2
  | .InvokeEndpoint ep _ canGrant _ => SendIpcSafe canGrant sH.cur_thread ep sH
  | .InvokeNotification _ _ => True
  | .InvokeTCB ti => InvokeTcbSafe ti sH
  | .InvokeDomain _ => True
  | .InvokeReply reply grant => DoReplyTransferSafe sH.cur_thread reply grant sH
  | .InvokeCNode ci => InvokeCnodeSafe ci sH
  | .InvokeIRQControl ici => InvokeIrqControlSafe ici sH
  | .InvokeIRQHandler ihi => InvokeIrqHandlerSafe ihi sH
  | .InvokeSchedContext _ => True
  | .InvokeSchedControl sci => InvokeSchedControlSafe sci sH
  | .InvokeArchObject ai => ReferenceBaseCarriers sH ∧ ArchPerformSafe ai sH

theorem patched_performInvocation_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (block call canDonate : Bool) (i : Invocations_A.invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : PerformInvSafe i sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (perform_invocation_p block call canDonate i sH)
      (ExceptT.run (Fl4Spec.performInvocation block call canDonate (embInvocation i)) sL) := by
  cases i with
  | InvokeUntyped ui =>
    unfold perform_invocation_p Fl4Spec.performInvocation
    simp only [embInvocation]
    cases ui with
    | Retype src reset base rbase newTy objSz slots isDev =>
      rcases hsafe with ⟨hsrc, hslots⟩
      exact (mrele_kbindE (patched_invokeUntyped_equiv hop hc _ hsrc hslots) (mrele_returnOk rfl)) sH sL hs
  | InvokeEndpoint ep badge canGrant canGrantReply =>
    unfold perform_invocation_p Fl4Spec.performInvocation
    simp only [embInvocation]
    refine withoutPreemption_step_equiv ?_
    refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm) sH sL hs)
      fun tH tL ht s1H s1L hs1 hm1 => ?_
    subst ht
    obtain ⟨htEq, hs1eq⟩ := holGets_mem _ sH s1H tH hm1; subst htEq; subst s1H
    refine mrelStep_bind_mem (patched_sendIpc_equiv hop block call badge canGrant canGrantReply canDonate sH.cur_thread ep hs1 hsafe)
      fun _ _ _ s2H s2L hs2 _ => mrel_return rfl s2H s2L hs2
  | InvokeNotification ep badge =>
    unfold perform_invocation_p Fl4Spec.performInvocation
    simp only [embInvocation]
    exact (mrele_kbindE (withoutPreemption_equiv (sendSignal_equiv hop ep badge))
      (mrele_returnOk rfl)) sH sL hs
  | InvokeTCB ti =>
    unfold perform_invocation_p Fl4Spec.performInvocation
    simp only [embInvocation]
    exact patched_invokeTcb_equiv hop hc ti hs hsafe
  | InvokeDomain domInv =>
    unfold perform_invocation_p Fl4Spec.performInvocation
    simp only [embInvocation]
    exact (mrele_liftE (mrel_kbind (invokeDomain_equiv hop domInv) (mrel_return rfl))) sH sL hs
  | InvokeReply reply grant =>
    unfold perform_invocation_p Fl4Spec.performInvocation
    simp only [embInvocation]
    refine mrelStep_liftE ?_
    refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm) sH sL hs)
      fun tH tL ht s1H s1L hs1 hm1 => ?_
    subst ht
    obtain ⟨htEq, hs1eq⟩ := holGets_mem _ sH s1H tH hm1; subst htEq; subst s1H
    refine mrelStep_bind_mem (patched_doReplyTransfer_equiv hop sH.cur_thread reply grant hs1 hsafe)
      fun _ _ _ s2H s2L hs2 _ => mrel_return rfl s2H s2L hs2
  | InvokeCNode ci =>
    unfold perform_invocation_p Fl4Spec.performInvocation
    simp only [embInvocation]
    exact mrelStep_kbindE_mem (patched_invokeCnode_equiv hop hc ci hs hsafe)
      fun _ s1H s1L hs1 _ => mrele_returnOk rfl s1H s1L hs1
  | InvokeIRQControl ici =>
    unfold perform_invocation_p Fl4Spec.performInvocation
    simp only [embInvocation]
    exact mrelStep_kbindE_mem (patched_invokeIrqControl_equiv hop ici hs hsafe)
      fun _ s1H s1L hs1 _ => mrele_returnOk rfl s1H s1L hs1
  | InvokeIRQHandler ihi =>
    unfold perform_invocation_p Fl4Spec.performInvocation
    simp only [embInvocation]
    exact mrelStep_kbindE_mem (mrelStep_liftE (patched_invokeIrqHandler_equiv hop ihi hs hsafe))
      fun _ s1H s1L hs1 _ => mrele_returnOk rfl s1H s1L hs1
  | InvokeSchedContext sci =>
    unfold perform_invocation_p Fl4Spec.performInvocation
    simp only [embInvocation]
    exact (withoutPreemption_equiv (patched_invokeSchedContext_equiv hop sci)) sH sL hs
  | InvokeSchedControl sci =>
    unfold perform_invocation_p Fl4Spec.performInvocation
    simp only [embInvocation]
    exact mrelStep_kbindE_mem
      (mrelStep_liftE (invokeSchedControlConfigureFlags_equiv hop sci hs hsafe))
      fun _ s1H s1L hs1 _ => mrele_returnOk rfl s1H s1L hs1
  | InvokeArchObject ai =>
    unfold perform_invocation_p Fl4Spec.performInvocation
    simp only [embInvocation]
    exact patched_archPerformInvocation_equiv hop ai hs (hs.baseCarriers_iff.mpr hsafe.1) hsafe.2

private theorem leanLiftE_some_mem {σ ε α : Type} {m : NonDet σ α}
    {s s' : σ} {a : α} (h : (Except.ok a, s') ∈ ((NonDetE.liftE (ε := ε) m).run s).1) :
    (a, s') ∈ (m s).1 := by
  rcases h with ⟨⟨x, st⟩, hrun, hret⟩
  have heq := Prod.mk.inj (Set.mem_singleton_iff.mp hret)
  obtain ⟨ha, rfl⟩ := heq
  cases ha
  exact hrun

/-- The syscall combinator transfers only the continuations reached by a fault,
a successful lookup, a decode error, or a successful decode. -/
theorem syscall_step_equiv {αH αL βH βL γH γL : Type}
    [Nonempty αH] [Nonempty βH] [Nonempty γH]
    {Ra : αH → αL → Prop} {Rb : βH → βL → Prop} {Rc : γH → γL → Prop}
    {mFaultH : HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.fault αH)}
    {mFaultL : FMonad ZL αL}
    {hFaultH : ExceptionTypes_A.fault → HolNonDet (Structures_A.state ZH) γH}
    {hFaultL : Fault → SMonad ZL γL}
    {mErrorH : αH → HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error βH)}
    {mErrorL : αL → SEMonad ZL βL}
    {hErrorH : ExceptionTypes_A.syscall_error → HolNonDet (Structures_A.state ZH) γH}
    {hErrorL : SyscallError → SMonad ZL γL}
    {mFinaliseH : βH → HolNonDet (Structures_A.state ZH) (Sum Unit γH)}
    {mFinaliseL : βL → PMonad ZL γL}
    {sH : Structures_A.state ZH} {sL : State ZL}
    (hmFault : MRelStep SR (SumExceptRel (FunRel embFault) Ra) (mFaultH sH) (ExceptT.run mFaultL sL))
    (hhFault : ∀ fH s1H s1L, SR s1H s1L → (Sum.inl fH, s1H) ∈ (mFaultH sH).1 →
      MRelStep SR Rc (hFaultH fH s1H) (hFaultL (embFault fH) s1L))
    (hmError : ∀ aH aL s1H s1L, Ra aH aL → SR s1H s1L →
      (Sum.inr aH, s1H) ∈ (mFaultH sH).1 → (Except.ok aL, s1L) ∈ (mFaultL.run sL).1 →
      MRelStep SR (SumExceptRel (FunRel embSyscallError) Rb)
        (mErrorH aH s1H) (ExceptT.run (mErrorL aL) s1L))
    (hhError : ∀ aH eH s1H s2H s2L, SR s2H s2L →
      (Sum.inr aH, s1H) ∈ (mFaultH sH).1 → (Sum.inl eH, s2H) ∈ (mErrorH aH s1H).1 →
      MRelStep SR Rc (hErrorH eH s2H) (hErrorL (embSyscallError eH) s2L))
    (hmFinalise : ∀ aH bH bL s1H s2H s2L, Rb bH bL → SR s2H s2L →
      (Sum.inr aH, s1H) ∈ (mFaultH sH).1 → (Sum.inr bH, s2H) ∈ (mErrorH aH s1H).1 →
      MRelStep SR (SumExceptRel Eq Rc) (mFinaliseH bH s2H) (ExceptT.run (mFinaliseL bL) s2L)) :
    MRelStep SR (SumExceptRel Eq Rc)
      (Syscall_A.syscall mFaultH hFaultH mErrorH hErrorH mFinaliseH sH)
      (ExceptT.run (Fl4Spec.syscall mFaultL hFaultL mErrorL hErrorL mFinaliseL) sL) := by
  unfold Syscall_A.syscall Fl4Spec.syscall
  dsimp only [holFunApp]
  refine mrelStep_bindE_mem_both (withoutPreemption_step_equiv hmFault)
    fun rH rL hr s1H s1L hs1 hmem1 hmem1L => ?_
  have hmem1' : (rH, s1H) ∈ (mFaultH sH).1 := by
    simp only [Exceptions_A.without_preemption, holLiftE, holLiftM, holBind, holReturn,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hmem1
    rcases hmem1 with ⟨⟨r0, s0⟩, hm0, rfl, rfl⟩
    exact hm0
  cases rH with
  | inl fH =>
    cases rL with
    | error fL =>
      simp only [SumExceptRel] at hr
      subst hr
      simp only [holCaseSum]
      exact withoutPreemption_step_equiv (hhFault fH s1H s1L hs1 hmem1')
    | ok _ => simp only [SumExceptRel] at hr
  | inr aH =>
    cases rL with
    | error _ => simp only [SumExceptRel] at hr
    | ok aL =>
      simp only [SumExceptRel] at hr
      simp only [holCaseSum]
      refine mrelStep_bindE_mem (withoutPreemption_step_equiv (hmError aH aL s1H s1L hr hs1 hmem1' (leanLiftE_some_mem hmem1L)))
        fun eH eL he s2H s2L hs2 hmem2 => ?_
      have hmem2' : (eH, s2H) ∈ (mErrorH aH s1H).1 := by
        simp only [Exceptions_A.without_preemption, holLiftE, holLiftM, holBind, holReturn,
          Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hmem2
        rcases hmem2 with ⟨⟨r0, s0⟩, hm0, rfl, rfl⟩
        exact hm0
      cases eH with
      | inl errH =>
        cases eL with
        | error errL =>
          simp only [SumExceptRel] at he
          subst he
          exact withoutPreemption_step_equiv (hhError aH errH s1H s2H s2L hs2 hmem1' hmem2')
        | ok _ => simp only [SumExceptRel] at he
      | inr bH =>
        cases eL with
        | error _ => simp only [SumExceptRel] at he
        | ok bL =>
          simp only [SumExceptRel] at he
          exact hmFinalise aH bH bL s1H s2H s2L he hs2 hmem1' hmem2'

/-- The sufficient-budget interrupt branch uses the upstream event term verbatim.
The refill premise is checked at the state returned by timestamp collection. -/
theorem handleInterruptEvent_equiv_sufficient (hc : ConfigRel) (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hbudget : ∀ st, ((), st) ∈ (KHeap_A.update_time_stamp sH).1 →
      KHeap_A.read_sc_refill_sufficient st.cur_sc st.consumed_time st = some true) :
    MRelStep SR (SumExceptRel Eq Eq)
      (Syscall_A.handle_event .Interrupt sH) ((Fl4Spec.handleEvent .interrupt).run sL) := by
  change MRelStep SR (SumExceptRel Eq Eq)
    (holLiftE (holBind KHeap_A.update_time_stamp
      (holKBind (holBind Ipc_A.check_budget (holKBind (Interrupt_A.maybe_handle_interrupt false))))) sH)
    ((NonDetE.liftE (do
      Fl4Spec.updateTimeStamp
      let _ ← Fl4Spec.checkBudget
      Fl4Spec.maybeHandleInterrupt false)).run sL)
  apply mrelStep_liftE
  refine mrelStep_bind_mem (updateTimeStamp_equiv hc hop sH sL hs) fun _ _ _ stH stL ht hm => ?_
  have ⟨hh, hl⟩ := checkBudget_run_sufficient hc hop ht (hbudget stH hm)
  have hb : MRelStep SR Eq (Ipc_A.check_budget stH) (Fl4Spec.checkBudget stL) := by
    rw [hh, hl]
    exact mrel_return rfl stH stL ht
  exact mrelStep_bind_mem hb fun _ _ _ s1H s1L hs1 _ =>
    maybeHandleInterrupt_equiv hop false s1H s1L hs1

/-- Interrupt entry retains the upstream event and preemption-handling terms and
uses the FL4-compatible activation term. -/
def call_kernel_interrupt_p : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holHandleE (Syscall_A.handle_event .Interrupt)
    (fun _ => Exceptions_A.without_preemption Syscall_A.preemption_path))
    (holKBind (holBind Schedule_A.schedule (holKBind activate_thread_p)))

theorem patched_callKernel_interrupt_equiv_sufficient (hc : ConfigRel) (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hbudget : ∀ st, ((), st) ∈ (KHeap_A.update_time_stamp sH).1 →
      KHeap_A.read_sc_refill_sufficient st.cur_sc st.consumed_time st = some true)
    (hschedule : ∀ st, (Sum.inr (), st) ∈ (Syscall_A.handle_event .Interrupt sH).1 →
      ScheduleSafe st) :
    MRelStep SR Eq (call_kernel_interrupt_p sH) (Fl4Spec.callKernel .interrupt sL) := by
  have hevent := handleInterruptEvent_equiv_sufficient hc hop hs hbudget
  unfold call_kernel_interrupt_p Fl4Spec.callKernel
  refine mrelStep_bind_mem (mrelStep_handleE_mem (Re' := Eq) hevent ?_) ?_
  · intro eH _ _ stH _ _ hmem
    change (Sum.inl eH, stH) ∈ (holLiftE _ sH).1 at hmem
    simp [holLiftE, holLiftM, holBind, holReturn] at hmem
  · intro resultH _ _ stH stL hst hmem
    change _ ∈ (holHandleE _ _ sH).1 at hmem
    obtain ⟨⟨eventResult, eventState⟩, he, hcont⟩ := hmem
    cases eventResult with
    | inl _ =>
      change _ ∈ (holLiftE _ sH).1 at he
      simp [holLiftE, holLiftM, holBind, holReturn] at he
    | inr value =>
      cases value
      change _ ∈ (holReturnOk () eventState).1 at hcont
      simp only [holReturnOk, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hcont
      rcases hcont with ⟨_, rfl⟩
      exact mrelStep_bind_mem (schedule_equiv hc hop hst (hschedule stH he))
        fun _ _ _ s1H s1L hs1 _ => patched_activateThread_equiv hop s1H s1L hs1

theorem getCapReg_equiv (reg : MachineTypes.register) :
    MRel SR Eq (Syscall_A.get_cap_reg reg) (Fl4Spec.getCapReg (embRegister reg)) := by
  unfold Syscall_A.get_cap_reg Fl4Spec.getCapReg
  simp only [holFunApp]
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => hs.curThread_eq.symm) fun ctH ctL hct => ?_
  subst hct
  unfold holLiftM NonDet.liftM
  exact mrel_bind (asUser_equiv (getRegister_equiv reg) ctH) fun _ _ hd => by
    subst hd
    exact mrel_return rfl

abbrev InvocationLookupH := CslotPtr × Structures_A.cap × List (Structures_A.cap × CslotPtr) × Option ObjRef
abbrev InvocationLookupL := CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef

def invocation_lookup_p (thread : ObjRef) (cptr : CapRef) (info : Structures_A.message_info) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.fault InvocationLookupH) :=
  holBindE (Exceptions_A.cap_fault_on_failure (holOfBl (w := 64) cptr) false
    (lookup_cap_and_slot_p thread cptr)) fun (cap, slot) =>
      holBindE (holLiftE (Patched.lookupIpcBuffer false thread)) fun buffer =>
        holBindE (lookup_extra_caps_p thread buffer info) fun caps =>
          holReturnOk (slot, cap, caps, buffer)

def invocationLookup (thread : ObjRef) (cptr : CapRef) (info : MessageInfo) :
    FMonad ZL InvocationLookupL := do
  let (cap, slot) ← Fl4Spec.capFaultOnFailure (Fl4Spec.ofBl cptr) false
    (Fl4Spec.lookupCapAndSlot thread cptr)
  let buffer ← NonDetE.liftE (Fl4Spec.lookupIpcBuffer false thread)
  let caps ← Fl4Spec.lookupExtraCaps thread buffer info
  NonDetE.returnOk (slot, cap, caps, buffer)

def invocation_decode_p (huge firstPhase : Bool) (thread : ObjRef)
    (info : Structures_A.message_info) (input : InvocationLookupH) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.invocation) :=
  let (slot, cap, caps, buffer) := input
  holBindE (holLiftE (Tcb_A.get_mrs thread buffer info)) fun args =>
    decode_invocation_p huge firstPhase info.mi_label args slot cap caps

def handle_invocation_p (huge calling blocking canDonate firstPhase : Bool) (cptr : CapRef) :
    HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  holBindE (holLiftE (holGets fun s : Structures_A.state ZH => s.cur_thread)) fun thread =>
    holBindE (Exceptions_A.without_preemption (Ipc_A.get_message_info thread)) fun info =>
      Syscall_A.syscall
        (invocation_lookup_p thread cptr info)
        (fun fault => holWhen blocking (handle_fault_p thread fault))
        (invocation_decode_p huge firstPhase thread info)
        (fun err => holWhen calling (Patched.reply_from_kernel thread (ExceptionTypes_A.msg_from_syscall_error err)))
        (fun oper =>
          holBindE (Exceptions_A.without_preemption (KHeap_A.set_thread_state thread .Restart)) (holKBind
            (holBindE (perform_invocation_p blocking calling canDonate oper) fun reply =>
              Exceptions_A.without_preemption
                (holBind (KHeap_A.get_thread_state thread) fun state =>
                  match state with
                  | .Restart =>
                    holBind (holWhen calling (Patched.reply_from_kernel thread (0, reply))) (holKBind
                      (KHeap_A.set_thread_state thread .Running))
                  | _ => holReturn ()))))

/-- [P] Decode and perform guards apply after successful lookup, argument
collection, decode, and the transition to Restart. -/
def HandleInvSafe (huge firstPhase : Bool) (cptr : CapRef) (sH : Structures_A.state ZH) : Prop :=
  ∀ info s0, (info, s0) ∈ (Ipc_A.get_message_info sH.cur_thread sH).1 →
    ∀ input s1, (Sum.inr input, s1) ∈ (invocation_lookup_p sH.cur_thread cptr info s0).1 →
      (∀ args t, (args, t) ∈ (Tcb_A.get_mrs sH.cur_thread input.2.2.2 info s1).1 →
        ReferenceBaseCarriers t ∧ BaseDecodeInputs input.2.1 args input.2.2.1) ∧
      (∀ oper s2, (Sum.inr oper, s2) ∈ (invocation_decode_p huge firstPhase sH.cur_thread info input s1).1 →
        ∀ s3, ((), s3) ∈ (KHeap_A.set_thread_state sH.cur_thread .Restart s2).1 →
          PerformInvSafe oper s3)

/-- [P] Only reached FL4 decoder calls observe the supplied huge-page feature. -/
def InvocationPlatformSafe (huge : Bool) (cptr : CapRef) (sL : State ZL) : Prop :=
  ∀ info s0, (info, s0) ∈ (Fl4Spec.getMessageInfo sL.curThread sL).1 →
    ∀ input s1, (Except.ok input, s1) ∈ ((invocationLookup sL.curThread cptr info).run s0).1 →
      ∀ args t, (args, t) ∈ (Fl4Spec.getMrs sL.curThread input.2.2.2 info s1).1 →
        t.archState.x64Plat.hugePages = huge

theorem patched_handleInvocation_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (huge calling blocking canDonate firstPhase : Bool) (cptr : CapRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : HandleInvSafe huge firstPhase cptr sH)
    (hplatform : InvocationPlatformSafe huge cptr sL) :
    MRelStep SR (SumExceptRel Eq Eq)
      (handle_invocation_p huge calling blocking canDonate firstPhase cptr sH)
      ((Fl4Spec.handleInvocation calling blocking canDonate firstPhase cptr).run sL) := by
  unfold handle_invocation_p Fl4Spec.handleInvocation
  refine mrelStep_bindE_mem_both
    (mrelStep_liftE (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm) sH sL hs))
    fun tH tL ht s0H s0L hs0 hm0 hm0L => ?_
  subst ht
  have hstartH : (tH, s0H) ∈ (holGets (fun s : Structures_A.state ZH => s.cur_thread) sH).1 := by
    rcases hm0 with ⟨⟨a, t⟩, hread, hret⟩
    rcases Prod.mk.inj (Set.mem_singleton_iff.mp hret) with ⟨hr, rfl⟩
    cases hr
    exact hread
  obtain ⟨htread, hsread⟩ := holGets_mem _ _ _ _ hstartH
  subst tH s0H
  have hstartL := leanLiftE_some_mem hm0L
  have hstateL := (Prod.mk.inj (Set.mem_singleton_iff.mp hstartL)).2
  subst s0L
  refine mrelStep_bindE_mem_both
    (withoutPreemption_step_equiv (getMessageInfo_equiv sH.cur_thread sH sL hs0))
    fun infoH infoL hinfo s1H s1L hs1 hm1 hm1L => ?_
  subst hinfo
  have hm1' : (infoH, s1H) ∈ (Ipc_A.get_message_info sH.cur_thread sH).1 := by
    rcases hm1 with ⟨⟨a, t⟩, hread, hret⟩
    rcases Prod.mk.inj (Set.mem_singleton_iff.mp hret) with ⟨hr, rfl⟩
    cases hr
    exact hread
  have hm1L' := leanLiftE_some_mem hm1L
  let Rphase1 : InvocationLookupH → InvocationLookupL → Prop :=
    ProdRel Eq (ProdRel (FunRel embCap) (ProdRel (ListRel (ProdRel (FunRel embCap) Eq)) Eq))
  refine syscall_step_equiv (Ra := Rphase1) (Rb := FunRel embInvocation) (Rc := Eq) ?_ ?_ ?_ ?_ ?_
  · change MRelStep SR (SumExceptRel (FunRel embFault) Rphase1)
      (invocation_lookup_p sH.cur_thread cptr infoH s1H)
      ((invocationLookup sH.cur_thread cptr (embMessageInfo infoH)).run s1L)
    unfold invocation_lookup_p invocationLookup
    refine (mrele_bindE (capFaultOnFailure_equiv (holOfBl (w := 64) cptr) false
      (patched_lookupCapAndSlot_equiv sH.cur_thread cptr)) ?_) s1H s1L hs1
    rintro ⟨capH, slotH⟩ ⟨capL, slotL⟩ ⟨hcap, hslot⟩
    subst hcap
    subst hslot
    refine mrele_bindE (mrele_liftE (patched_lookupIpcBuffer_equiv false sH.cur_thread))
      fun bufH bufL hbuf => ?_
    subst hbuf
    refine mrele_bindE (patched_lookupExtraCaps_equiv sH.cur_thread bufH infoH)
      fun exH exL hex => ?_
    exact mrele_returnOk ⟨rfl, rfl, hex, rfl⟩
  · intro fH s2H s2L hs2 _
    exact (mrel_when Iff.rfl fun _ => patched_handleFault_equiv hop sH.cur_thread fH) s2H s2L hs2
  · rintro ⟨slot, cap, caps, buf⟩ ⟨slL, capL, capsL, bufL⟩ s2H s2L
      ⟨hsl, hcap, hcaps, hbuf⟩ hs2 hlookup hlookupL
    subst hsl
    subst hcap
    subst hbuf
    have hcapsEq : capsL = caps.map (fun p => (embCap p.1, p.2)) := by
      have aux : ∀ {cs : List (Structures_A.cap × CslotPtr)} {ds : List (Cap × CslotPtr)},
          ListRel (ProdRel (FunRel embCap) Eq) cs ds → ds = cs.map (fun p => (embCap p.1, p.2)) := by
        intro cs ds hr
        induction hr with
        | nil => rfl
        | cons hd _ ih =>
          rcases hd with ⟨h1, h2⟩
          exact congrArg₂ List.cons (Prod.ext h1 h2.symm) ih
      exact aux hcaps
    subst hcapsEq
    have hd := (hsafe infoH s1H hm1' (slot, cap, caps, buf) s2H hlookup).1
    have hp := hplatform (embMessageInfo infoH) s1L (hs.curThread_eq ▸ hm1L')
      (slot, embCap cap, caps.map (fun p => (embCap p.1, p.2)), buf) s2L (hs.curThread_eq ▸ hlookupL)
    refine mrelStep_bindE_mem_both (mrelStep_liftE (getMrs_equiv sH.cur_thread buf infoH s2H s2L hs2))
      fun argsH argsL hargs stH stL hst hargsH hargsL => ?_
    subst hargs
    obtain ⟨hb, hi⟩ := hd argsH stH (by
      rcases hargsH with ⟨⟨a, t⟩, hread, hret⟩
      rcases Prod.mk.inj (Set.mem_singleton_iff.mp hret) with ⟨hr, rfl⟩
      cases hr
      exact hread)
    have heq := hp argsH stL (hs.curThread_eq ▸ leanLiftE_some_mem hargsL)
    rw [← heq]
    exact patched_decodeInvocation_equiv hc hop firstPhase infoH.mi_label argsH cptr slot cap caps buf
      hst (hst.baseCarriers_iff.mpr hb) hi
  · intro _ err _ s3H s3L hs3 _ _
    exact (mrel_when Iff.rfl fun _ => by
      rw [msgFromSyscallError_eq]
      exact patched_replyFromKernel_equiv sH.cur_thread _) s3H s3L hs3
  · intro input opH opL s2H s3H s3L hopEq hs3 hlookup hdecode
    subst hopEq
    refine mrelStep_kbindE_mem
      (withoutPreemption_step_equiv (setThreadState_equiv sH.cur_thread .Restart s3H s3L hs3))
      fun result s4H s4L hs4 hm4 => ?_
    cases result
    have hm4' : ((), s4H) ∈ (KHeap_A.set_thread_state sH.cur_thread .Restart s3H).1 := by
      rcases hm4 with ⟨⟨a, t⟩, hrun, hret⟩
      rcases Prod.mk.inj (Set.mem_singleton_iff.mp hret) with ⟨hr, rfl⟩
      cases hr
      exact hrun
    have hperf := (hsafe infoH s1H hm1' input s2H hlookup).2 opH s3H hdecode s4H hm4'
    refine mrelStep_bindE_mem
      (patched_performInvocation_equiv hc hop blocking calling canDonate opH hs4 hperf)
      fun repH repL hrep s5H s5L hs5 _ => ?_
    subst hrep
    refine (withoutPreemption_equiv ?_) s5H s5L hs5
    refine mrel_bind (getThreadState_equiv sH.cur_thread) fun stH stL hst => ?_
    subst hst
    cases stH with
    | Restart =>
      refine mrel_kbind (mrel_when Iff.rfl fun _ =>
        patched_replyFromKernel_equiv sH.cur_thread (0, repH)) ?_
      exact setThreadState_equiv sH.cur_thread .Running
    | _ => exact mrel_return rfl

def lookup_reply_p : HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.fault Structures_A.cap) :=
  holBindE (holLiftE (Syscall_A.get_cap_reg MachineTypes.replyRegister)) fun cref =>
    holBindE (holLiftE (holGets Structures_A.abstract_state_ext.cur_thread)) fun ct =>
      holBindE (Exceptions_A.cap_fault_on_failure (holOfBl (w := 64) cref) true (lookup_cap_p ct cref)) fun cap =>
        if Structures_A.is_reply_cap cap = true then holReturnOk cap
        else holThrowError (.CapFault (holOfBl (w := 64) cref) true (.MissingCapability 0))

theorem patched_lookupReply_equiv :
    MRelE SR (FunRel embFault) (FunRel embCap)
      lookup_reply_p Fl4Spec.lookupReply := by
  unfold lookup_reply_p Fl4Spec.lookupReply
  refine mrele_bindE (mrele_liftE (getCapReg_equiv MachineTypes.replyRegister)) fun crH crL hcr => ?_
  subst hcr
  refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun _ _ hs => hs.curThread_eq.symm))
    fun ctH ctL hct => ?_
  subst hct
  refine mrele_bindE (capFaultOnFailure_equiv (holOfBl (w := 64) crH) true
    (patched_lookupCap_equiv ctH crH)) fun cH cL hc => ?_
  subst hc
  cases cH <;> first | exact mrele_returnOk rfl | exact mrele_throwError rfl


def receive_cptr (thread : ObjRef) : HolNonDet (Structures_A.state ZH) CapRef :=
  holLiftM Machine_A.data_to_cptr
    (KHeap_A.as_user thread (MachineOps.getRegister Machine_A.cap_register))

private def recvCptrL (thread : ObjRef) : SMonad ZL CapRef :=
  NonDet.liftM Fl4Spec.dataToCptr
    (Fl4Spec.asUser thread (Fl4Spec.getRegister Fl4Spec.cap_register))

private theorem recvCptr_equiv (thread : ObjRef) :
    MRel SR Eq (receive_cptr thread) (recvCptrL thread) := by
  unfold receive_cptr recvCptrL holLiftM NonDet.liftM
  exact mrel_bind (asUser_equiv (getRegister_equiv Machine_A.cap_register) thread) fun _ _ h => by
    subst h
    exact mrel_return rfl

def receive_lookup (thread : ObjRef) (cptr : CapRef) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.fault Structures_A.cap) :=
  Exceptions_A.cap_fault_on_failure (holOfBl (w := 64) cptr) true (lookup_cap_p thread cptr)


def receive_from_cap (blocking canReply : Bool) (thread : ObjRef) (cptr : CapRef)
    (cap : Structures_A.cap) : HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.fault Unit) :=
  let failCap : HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.fault Unit) :=
    holThrowError (.CapFault (holOfBl (w := 64) cptr) true (.MissingCapability 0))
  match cap with
  | .EndpointCap _ _ rights =>
    if holMember CapRights_A.AllowRecv rights = true then
      holBindE (if canReply then lookup_reply_p else holReturnOk .NullCap)
        (fun replyCap => holLiftE (receive_ipc_p thread cap blocking replyCap))
    else failCap
  | .NotificationCap ptr _ rights =>
    if holMember CapRights_A.AllowRecv rights = true then
      holBindE (holLiftE (KHeap_A.get_sk_obj_ref Structures_A.kernel_object.Notification
        Structures_A.notification_ext.ntfn_bound_tcb ptr)) fun bound =>
        if bound = some thread ∨ bound = none then
          holLiftE (Ipc_A.receive_signal thread cap blocking)
        else failCap
    else failCap
  | _ => failCap

/-- Receive through the adapted slot map, endpoint transfer and fault delivery. -/
def handle_recv_p (blocking canReply : Bool) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holGets fun s => s.cur_thread) fun thread =>
    holBind (receive_cptr thread) fun cptr =>
      holCatch
        (holBindE (receive_lookup thread cptr) (receive_from_cap blocking canReply thread cptr))
        (handle_fault_p thread)

/-- Every reached receive-capability lookup returns a notification with receive
rights. Every reached binding read permits the current thread. -/
def NotificationReceiveSafe (s : Structures_A.state ZH) : Prop :=
  ∀ cptr st, (cptr, st) ∈ (receive_cptr s.cur_thread s).1 →
    (∀ fault out, (Sum.inl fault, out) ∉ (receive_lookup s.cur_thread cptr st).1) ∧
    (∀ cap out, (Sum.inr cap, out) ∈ (receive_lookup s.cur_thread cptr st).1 →
      ∃ ptr badge rights, cap = .NotificationCap ptr badge rights ∧
        CapRights_A.AllowRecv ∈ rights ∧
        ∀ bound next,
          (bound, next) ∈ (KHeap_A.get_sk_obj_ref Structures_A.kernel_object.Notification
            Structures_A.notification_ext.ntfn_bound_tcb ptr out).1 →
          bound = some s.cur_thread ∨ bound = none)


theorem patched_handleRecv_equiv_notification (hop : OpaqueRel RestRel) (blocking canReply : Bool)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : NotificationReceiveSafe sH) :
    MRelStep SR Eq (handle_recv_p blocking canReply sH) (Fl4Spec.handleRecv blocking canReply sL) := by
  unfold handle_recv_p receive_from_cap Fl4Spec.handleRecv
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm) sH sL hs)
    fun tH tL ht s0H s0L hs0 hm0 => ?_
  subst ht
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hm0
  obtain ⟨hthread, hstate⟩ := hm0
  subst tH
  subst s0H
  refine mrelStep_bind_mem (recvCptr_equiv sH.cur_thread sH s0L hs0)
    fun cH cL hc s1H s1L hs1 hm1 => ?_
  subst hc
  obtain ⟨herrors, hsuccess⟩ := hsafe cH s1H hm1
  refine mrelStep_catch_mem (Re := FunRel embFault) ?_ ?_
  · refine mrelStep_bindE_mem
      (capFaultOnFailure_equiv (holOfBl (w := 64) cH) true
        (patched_lookupCap_equiv sH.cur_thread cH) s1H s1L hs1)
      fun capH capL hcap s2H s2L hs2 hm2 => ?_
    subst hcap
    obtain ⟨ptr, badge, rights, rfl, hrights, hallow⟩ := hsuccess capH s2H hm2
    have hrH := (holMember_eq_true _ _).mpr hrights
    have hrL : Fl4Spec.AllowRecv ∈ embRightsSet rights :=
      (embRightsSet_mem _ _).mpr hrights
    simp only [embCap, hrH, hrL, ↓reduceIte]
    refine mrelStep_bindE_mem (mrelStep_liftE (getNtfnObjRef_equiv
      (fH := Structures_A.notification_ext.ntfn_bound_tcb)
      (fL := Notification.ntfnBoundTcb) (fun _ => rfl) ptr s2H s2L hs2))
      fun bH bL hb s3H s3L hs3 hm3 => ?_
    subst hb
    have hm : (bH,s3H) ∈ (KHeap_A.get_sk_obj_ref Structures_A.kernel_object.Notification
        Structures_A.notification_ext.ntfn_bound_tcb ptr s2H).1 := by
      rcases hm3 with ⟨⟨v, st⟩, hrun, hret⟩
      simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hret
      rcases hret with ⟨rfl, rfl⟩
      exact hrun
    simp only [hallow bH s3H hm, ↓reduceIte]
    exact mrelStep_liftE
      (receiveSignal_equiv hop sH.cur_thread (.NotificationCap ptr badge rights) blocking s3H s3L hs3)
  · intro fH _ _ stH _ _ hm
    rcases hm with ⟨⟨capH, s2H⟩, hlookup, hcont⟩
    cases capH with
    | inl err => exact False.elim (herrors err s2H hlookup)
    | inr cap =>
      obtain ⟨ptr, badge, rights, rfl, hrights, hallow⟩ := hsuccess cap s2H hlookup
      have hrH := (holMember_eq_true _ _).mpr hrights
      simp only [hrH, ↓reduceIte] at hcont
      rcases hcont with ⟨⟨bound, s3H⟩, hbound, hbranch⟩
      cases bound with
      | inl err =>
        simp [holLiftE, holLiftM, holBind, holReturn] at hbound
      | inr value =>
        have hvalue : (value, s3H) ∈ (KHeap_A.get_sk_obj_ref Structures_A.kernel_object.Notification
            Structures_A.notification_ext.ntfn_bound_tcb ptr s2H).1 := by
          rcases hbound with ⟨⟨v, st⟩, hrun, hret⟩
          simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hret
          rcases hret with ⟨rfl, rfl⟩
          exact hrun
        simp only [hallow value s3H hvalue, ↓reduceIte] at hbranch
        simp [holLiftE, holLiftM, holBind, holReturn] at hbranch


/-- State-indexed, run-guarded safety predicate for `handle_recv_p`. -/
def HandleRecvSafe (isBlocking canReply : Bool) (sH : Structures_A.state ZH) : Prop :=
  ∀ epCptr s1, (epCptr, s1) ∈ (receive_cptr sH.cur_thread sH).1 →
    ∀ ref badge rights s2,
      (Sum.inr (.EndpointCap ref badge rights), s2) ∈
        (receive_lookup sH.cur_thread epCptr s1).1 →
      holMember CapRights_A.AllowRecv rights = true →
      if canReply then
        ∀ rc s3, (Sum.inr rc, s3) ∈ (lookup_reply_p s2).1 →
          ReceiveIpcSafe sH.cur_thread (.EndpointCap ref badge rights) isBlocking rc s3
      else
        ReceiveIpcSafe sH.cur_thread (.EndpointCap ref badge rights) isBlocking .NullCap s2

theorem patched_handleRecv_equiv (hop : OpaqueRel RestRel)
    (isBlocking canReply : Bool)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : HandleRecvSafe isBlocking canReply sH) :
    MRelStep SR Eq
      (handle_recv_p isBlocking canReply sH)
      (Fl4Spec.handleRecv isBlocking canReply sL) := by
  unfold handle_recv_p receive_from_cap Fl4Spec.handleRecv
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm) sH sL hs)
    fun tH tL ht s0H s0L hs0 hm0 => ?_; subst ht
  obtain ⟨htEq, hs0eq⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm0)
  subst tH s0H
  refine mrelStep_bind_mem (recvCptr_equiv sH.cur_thread sH s0L hs0)
    fun epH epL hep s1H s1L hs1 hm1 => ?_
  subst hep
  refine mrelStep_catch_mem (Re := FunRel embFault) ?_
    (fun fH fL hf sF1 sF2 hsF _ => by
      subst hf
      exact patched_handleFault_equiv hop sH.cur_thread fH sF1 sF2 hsF)
  refine mrelStep_bindE_mem (capFaultOnFailure_equiv (holOfBl (w := 64) epH) true
    (patched_lookupCap_equiv sH.cur_thread epH) s1H s1L hs1) fun capH capL hcap s2H s2L hs2 hm2 => ?_
  subst hcap
  cases capH with
  | EndpointCap ref badge rights =>
    dsimp only [embCap]
    have hrecv : holMember CapRights_A.AllowRecv rights = true ↔
        Fl4Spec.AllowRecv ∈ embRightsSet rights := by
      rw [holMember_eq_true]
      exact (embRightsSet_mem CapRights_A.AllowRecv rights).symm
    by_cases hR : holMember CapRights_A.AllowRecv rights = true
    · have hRL := hrecv.mp hR
      simp only [hR, hRL, ↓reduceIte]
      have hsr := hsafe epH s1H hm1 ref badge rights s2H hm2 hR
      cases canReply with
      | true =>
        simp only [ite_true] at hsr ⊢
        refine mrelStep_bindE_mem (patched_lookupReply_equiv s2H s2L hs2)
          fun rcH rcL hrc s3H s3L hs3 hm3 => ?_; subst hrc
        exact mrelStep_liftE (patched_receiveIpc_equiv hop sH.cur_thread (.EndpointCap ref badge rights) isBlocking rcH hs3 (hsr rcH s3H hm3))
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hsr ⊢
        refine mrelStep_bindE_mem (mrele_returnOk (Re := FunRel embFault) (Ra := FunRel embCap) rfl s2H s2L hs2)
          fun rcH rcL hrc s3H s3L hs3 hm3 => ?_; subst hrc
        simp only [holReturnOk, holReturn, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hm3
        obtain ⟨hrcEq, hs3eq⟩ := hm3; subst hrcEq; subst s3H
        exact mrelStep_liftE (patched_receiveIpc_equiv hop sH.cur_thread (.EndpointCap ref badge rights) isBlocking .NullCap hs3 hsr)
    · have hRF : holMember CapRights_A.AllowRecv rights = false := Bool.eq_false_iff.mpr hR
      have hRLF := mt hrecv.mpr hR
      simp only [hRF, hRLF, Bool.false_eq_true, ↓reduceIte]
      exact mrele_throwError (Re := FunRel embFault) rfl s2H s2L hs2
  | NotificationCap ref badge rights =>
    dsimp only [embCap]
    have hrecv : holMember CapRights_A.AllowRecv rights = true ↔
        Fl4Spec.AllowRecv ∈ embRightsSet rights := by
      rw [holMember_eq_true]
      exact (embRightsSet_mem CapRights_A.AllowRecv rights).symm
    by_cases hR : holMember CapRights_A.AllowRecv rights = true
    · have hRL := hrecv.mp hR
      simp only [hR, hRL, ↓reduceIte]
      refine mrelStep_bindE_mem
        (mrelStep_liftE (getNtfnObjRef_equiv (fH := Structures_A.notification_ext.ntfn_bound_tcb)
          (fL := Notification.ntfnBoundTcb) (fun _ => rfl) ref s2H s2L hs2))
        fun btH btL hbt s3H s3L hs3 _ => ?_
      subst hbt
      by_cases hbound : btH = some sH.cur_thread ∨ btH = none
      · simp only [hbound, ↓reduceIte]
        exact mrelStep_liftE (receiveSignal_equiv hop sH.cur_thread (.NotificationCap ref badge rights) isBlocking s3H s3L hs3)
      · simp only [hbound, ↓reduceIte]
        exact mrele_throwError (Re := FunRel embFault) rfl s3H s3L hs3
    · have hRF : holMember CapRights_A.AllowRecv rights = false := Bool.eq_false_iff.mpr hR
      have hRLF := mt hrecv.mpr hR
      simp only [hRF, hRLF, Bool.false_eq_true, ↓reduceIte]
      exact mrele_throwError (Re := FunRel embFault) rfl s2H s2L hs2
  | _ =>
    dsimp only [embCap]
    exact mrele_throwError (Re := FunRel embFault) rfl s2H s2L hs2

/-- The nonblocking wait route uses the FL4-compatible receive lookup. -/
def handle_nbwait_p : HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  holBindE (holLiftE KHeap_A.update_time_stamp) fun _ =>
    holBindE (holLiftE Ipc_A.check_budget_restart) fun restart =>
      holWhenE restart (holLiftE (handle_recv_p false false))

def NbWaitSafe (s : Structures_A.state ZH) : Prop :=
  ∀ st, ((), st) ∈ (KHeap_A.update_time_stamp s).1 →
    KHeap_A.read_sc_refill_sufficient st.cur_sc st.consumed_time st = some true ∧
    ∀ next, (true, next) ∈ (Ipc_A.check_budget_restart st).1 →
      NotificationReceiveSafe next

private theorem holLiftE_some_mem {σ ε α : Type} {m : HolNonDet σ α}
    {s s' : σ} {a : α} (h : (Sum.inr a, s') ∈ (holLiftE (ε := ε) m s).1) :
    (a, s') ∈ (m s).1 := by
  rcases h with ⟨⟨x, st⟩, hrun, hret⟩
  simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hret
  obtain ⟨rfl, rfl⟩ := hret
  exact hrun

private theorem holLiftE_no_error {σ ε α : Type} {m : HolNonDet σ α}
    {s s' : σ} {e : ε} (h : (Sum.inl e, s') ∈ (holLiftE m s).1) : False := by
  simp [holLiftE, holLiftM, holBind, holReturn] at h

theorem patched_handleNbWait_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hsafe : NbWaitSafe sH) :
    MRelStep SR (SumExceptRel Eq Eq) (handle_nbwait_p sH)
      ((Fl4Spec.handleEvent (.syscallEvent .sysNBWait)).run sL) := by
  unfold handle_nbwait_p
  change MRelStep SR (SumExceptRel Eq Eq)
    (holBindE (holLiftE KHeap_A.update_time_stamp) (fun _ =>
      holBindE (holLiftE Ipc_A.check_budget_restart) fun restart =>
        holWhenE restart (holLiftE (handle_recv_p false false))) sH)
    ((do
      NonDetE.liftE Fl4Spec.updateTimeStamp
      let restart ← NonDetE.liftE Fl4Spec.checkBudgetRestart
      NonDetE.whenE restart (NonDetE.liftE (Fl4Spec.handleRecv false false)) :
      PMonad ZL Unit).run sL)
  refine mrelStep_kbindE_mem (mrelStep_liftE (updateTimeStamp_equiv hc hop sH sL hs))
    fun _ s1H s1L hs1 hm1 => ?_
  obtain ⟨hbudget, hrecv⟩ := hsafe s1H (holLiftE_some_mem hm1)
  refine mrelStep_bindE_mem
    (mrelStep_liftE (checkBudgetRestart_equiv_sufficient hc hop hs1 hbudget))
    fun rH rL hr s2H s2L hs2 hm2 => ?_
  subst hr
  cases rH with
  | true =>
    exact mrelStep_liftE (patched_handleRecv_equiv_notification hop false false hs2
      (hrecv s2H (holLiftE_some_mem hm2)))
  | false => exact mrele_returnOk rfl s2H s2L hs2

private theorem nbWait_no_error {s s' : Structures_A.state ZH}
    (h : (Sum.inl (), s') ∈ (handle_nbwait_p s).1) : False := by
  rcases h with ⟨⟨timestamp, s1⟩, htime, hrest⟩
  cases timestamp with
  | inl err => exact holLiftE_no_error htime
  | inr _ =>
    rcases hrest with ⟨⟨budget, s2⟩, hbudget, hrecv⟩
    cases budget with
    | inl err => exact holLiftE_no_error hbudget
    | inr result =>
      cases result
      · simp [holWhenE, holReturnOk, holReturn] at hrecv
      · exact holLiftE_no_error hrecv

def call_kernel_nbwait_p : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holHandleE handle_nbwait_p (fun _ => Exceptions_A.without_preemption Syscall_A.preemption_path))
    (holKBind (holBind Schedule_A.schedule (holKBind activate_thread_p)))

theorem patched_callKernel_nbwait_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : NbWaitSafe sH)
    (hschedule : ∀ st, (Sum.inr (), st) ∈ (handle_nbwait_p sH).1 → ScheduleSafe st) :
    MRelStep SR Eq (call_kernel_nbwait_p sH) (Fl4Spec.callKernel (.syscallEvent .sysNBWait) sL) := by
  unfold call_kernel_nbwait_p Fl4Spec.callKernel
  refine mrelStep_bind_mem (mrelStep_handleE_mem (Re' := Eq)
    (patched_handleNbWait_equiv hc hop hs hsafe) ?_) ?_
  · intro eH _ _ s1H _ _ hm
    cases eH
    exact False.elim (nbWait_no_error hm)
  · intro resultH _ _ s2H s2L hs2 hm
    obtain ⟨⟨eventResult, eventState⟩, he, hcont⟩ := hm
    cases eventResult with
    | inl e =>
      cases e
      exact False.elim (nbWait_no_error he)
    | inr value =>
      cases value
      change _ ∈ (holReturnOk () eventState).1 at hcont
      simp only [holReturnOk, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hcont
      obtain ⟨_, rfl⟩ := hcont
      exact mrelStep_bind_mem (schedule_equiv hc hop hs2 (hschedule s2H he))
        fun _ _ _ s3H s3L hs3 _ => patched_activateThread_equiv hop s3H s3L hs3


def HandleYieldSafe (s : Structures_A.state ZH) : Prop :=
  ∀ ptr s1, (ptr, s1) ∈ (holGets Structures_A.abstract_state_ext.cur_sc s).1 →
    ∀ sc s2, (sc, s2) ∈ (KHeap_A.get_sched_context ptr s1).1 →
      ∀ used s3, (used, s3) ∈ (holGets Structures_A.abstract_state_ext.consumed_time s2).1 →
        ∀ head s4, (head, s4) ∈ (KHeap_A.get_refill_head ptr s3).1 →
          ChargeBudgetSafe head.r_amount s4

theorem handleYield_equiv (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : HandleYieldSafe sH) :
    MRelStep SR Eq (Syscall_A.handle_yield sH) (Fl4Spec.handleYield sL) := by
  unfold Syscall_A.handle_yield Fl4Spec.handleYield
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curSc_eq.symm) sH sL hs)
    fun pH pL hp s1H s1L hs1 hm1 => ?_
  subst hp
  refine mrelStep_bind_mem (getSchedContext_equiv pH s1H s1L hs1) fun scH scL hsc s2H s2L hs2 hm2 => ?_
  subst hsc
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.consumedTime_eq.symm) s2H s2L hs2)
    fun uH uL hu s3H s3L hs3 hm3 => ?_
  subst hu
  refine mrelStep_bind_mem (getRefillHead_equiv pH s3H s3L hs3) fun hdH hdL hhd s4H s4L hs4 hm4 => ?_
  subst hhd
  refine mrelStep_bind_mem (chargeBudget_equiv_without_timeout hop hdH.r_amount hs4
    (hsafe pH s1H hm1 scH s2H hm2 uH s3H hm3 hdH s4H hm4)) fun _ _ _ s5H s5L hs5 _ => ?_
  exact updateSchedContext_equiv (fun sc => by rfl) pH s5H s5L hs5


def preemption_path_p : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holGets Structures_A.abstract_state_ext.cur_thread) fun ct =>
    holBind (holGets (KHeap_A.schedulable ct)) fun sched =>
      holBind
        (if sched = true then holBind check_budget_p (holKBind (holReturn ()))
        else
          holBind (holGets Structures_A.abstract_state_ext.cur_sc) fun csc =>
            holBind (KHeap_A.get_sc_active csc) fun active =>
              if active = true then
                holBind (holGets Structures_A.abstract_state_ext.consumed_time) fun consumed =>
                  charge_budget_p consumed false
              else
                holModify (Structures_A.abstract_state.consumed_time_update (fun _ => 0)))
        (holKBind (Interrupt_A.maybe_handle_interrupt true))

/-- [P] Preemption charges only after the reached active-context read. -/
def PreemptionSafe (s : Structures_A.state ZH) : Prop :=
  if KHeap_A.schedulable s.cur_thread s = true then CheckBudgetSafe s
  else ∀ t, (true, t) ∈ (KHeap_A.get_sc_active s.cur_sc s).1 →
    ChargeBudgetSafe t.consumed_time t

theorem patched_preemptionPath_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : PreemptionSafe sH) :
    MRelStep SR Eq (preemption_path_p sH) (Fl4Spec.preemptionPath sL) := by
  unfold preemption_path_p Fl4Spec.preemptionPath
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm) sH sL hs)
    fun ctH ctL hct s1H s1L hs1 hm1 => ?_
  subst hct
  obtain ⟨hct', hs1eq⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm1)
  subst hct'; subst s1H
  refine mrelStep_bind_mem
    (mrel_gets (fH := KHeap_A.schedulable sH.cur_thread)
      (fL := Fl4Spec.schedulable sH.cur_thread) (Ra := Eq)
      (fun _ _ h => (schedulable_eq h sH.cur_thread).symm) sH s1L hs1)
    fun scH scL hsc s2H s2L hs2 hm2 => ?_
  subst hsc
  obtain ⟨hsc', hs2eq⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm2)
  subst hsc'; subst s2H
  cases hsched : KHeap_A.schedulable sH.cur_thread sH with
  | true =>
    simp only [ite_true]
    rw [KHeap.holBind_assoc]
    refine mrelStep_bind_mem (patched_checkBudget_equiv hc hop hs2 (by simpa [PreemptionSafe, hsched] using hsafe))
      fun _ _ _ s3H s3L hs3 _ => ?_
    simp only [holKBind]
    rw [KHeap.holBind_return_left]
    exact maybeHandleInterrupt_equiv hop true s3H s3L hs3
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [KHeap.holBind_assoc]
    refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curSc_eq.symm) sH s2L hs2)
      fun cscH cscL hcsc s3H s3L hs3 hm3 => ?_
    subst hcsc
    obtain ⟨hcsc', hs3eq⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm3)
    subst hcsc'; subst s3H
    rw [KHeap.holBind_assoc]
    refine mrelStep_bind_mem (getScActive_equiv sH.cur_sc sH s3L hs3)
      fun actH actL hact s4H s4L hs4 hm4 => ?_
    subst hact
    cases actH with
    | true =>
      simp only [ite_true]
      rw [KHeap.holBind_assoc]
      refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.consumedTime_eq.symm) s4H s4L hs4)
        fun conH conL hcon s5H s5L hs5 hm5 => ?_
      subst hcon
      obtain ⟨hcon', hs5eq⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm5)
      subst conH s5H
      have hcb : ChargeBudgetSafe s4H.consumed_time s4H := by
        have h := hsafe
        rw [PreemptionSafe, hsched] at h
        exact h s4H hm4
      exact mrelStep_bind_mem (patched_chargeBudget_equiv hop s4H.consumed_time false hs5 hcb)
        fun _ _ _ s6H s6L hs6 _ => maybeHandleInterrupt_equiv hop true s6H s6L hs6
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact mrelStep_bind_mem ((mrel_modify fun _ _ h => { h with consumedTime_eq := rfl }) s4H s4L hs4)
        fun _ _ _ s5H s5L hs5 _ => maybeHandleInterrupt_equiv hop true s5H s5L hs5


theorem handleVmFault_equiv (hop : OpaqueRel RestRel) (thread : ObjRef)
    (kind : MachineTypes.vmfault_type) :
    MRelE SR (FunRel embFault) Eq (ArchVSpace_A.handle_vm_fault thread kind)
      (Fl4Spec.handleVmFault thread (embVMFaultType kind)) := by
  unfold ArchVSpace_A.handle_vm_fault Fl4Spec.handleVmFault
  refine mrele_bindE (mrele_liftE (mrel_doMachineOp (Hardware.getFaultAddress_equiv hop)))
    fun addrH addrL ha => ?_
  subst ha
  refine mrele_bindE (mrele_liftE (asUser_equiv
    (getRegister_equiv MachineTypes.register.ErrorRegister) thread)) fun errH errL he => ?_
  subst he
  cases kind <;> exact mrele_throwError rfl

theorem handleHypervisorFault_equiv (thread : ObjRef) (fault : MachineTypes.hyp_fault_type) :
    MRel SR Eq (Hypervisor_A.handle_hypervisor_fault thread fault)
      (Fl4Spec.handleHypervisorFault thread (embHypFaultType fault)) := by
  cases fault
  exact mrel_return rfl

/-- [P] Budget charging is checked at the state reached by timestamp collection. -/
def EventBudgetSafe (s : Structures_A.state ZH) : Prop :=
  ∀ next, ((), next) ∈ (KHeap_A.update_time_stamp s).1 → CheckBudgetSafe next

def handle_interrupt_p : HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  Exceptions_A.without_preemption (holBind KHeap_A.update_time_stamp
    (holKBind (holBind check_budget_p (holKBind (Interrupt_A.maybe_handle_interrupt false)))))

theorem patched_handleInterrupt_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hsafe : EventBudgetSafe sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (handle_interrupt_p sH) ((Fl4Spec.handleEvent .interrupt).run sL) := by
  change MRelStep SR (SumExceptRel Eq Eq)
    (holLiftE (holBind KHeap_A.update_time_stamp
      (holKBind (holBind check_budget_p (holKBind (Interrupt_A.maybe_handle_interrupt false))))) sH)
    ((NonDetE.liftE (do
      Fl4Spec.updateTimeStamp
      let _ ← Fl4Spec.checkBudget
      Fl4Spec.maybeHandleInterrupt false)).run sL)
  apply mrelStep_liftE
  refine mrelStep_bind_mem (updateTimeStamp_equiv hc hop sH sL hs) fun _ _ _ stH stL ht hm => ?_
  exact mrelStep_bind_mem (patched_checkBudget_equiv hc hop ht (hsafe stH hm))
    fun _ _ _ s1H s1L hs1 _ => maybeHandleInterrupt_equiv hop false s1H s1L hs1

def handle_fault_event_p (handler : ObjRef → HolNonDet (Structures_A.state ZH) Unit) :
    HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  Exceptions_A.without_preemption (holBind KHeap_A.update_time_stamp (holKBind
    (holBind check_budget_restart_p fun restart =>
      holWhen restart (holBind (holGets fun s => s.cur_thread) handler))))

private theorem handleFaultEvent_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    {handlerH : ObjRef → HolNonDet (Structures_A.state ZH) Unit}
    {handlerL : ObjRef → SMonad ZL Unit} (hh : ∀ t, MRel SR Eq (handlerH t) (handlerL t))
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hsafe : EventBudgetSafe sH) :
    MRelStep SR (SumExceptRel Eq Eq) (handle_fault_event_p handlerH sH)
      ((Fl4Spec.withoutPreemption (do
        Fl4Spec.updateTimeStamp
        let restart ← Fl4Spec.checkBudgetRestart
        NonDet.when restart (do
          let t ← NonDet.gets fun s : State ZL => s.curThread
          handlerL t))).run sL) := by
  unfold handle_fault_event_p Exceptions_A.without_preemption Fl4Spec.withoutPreemption
  apply mrelStep_liftE
  refine mrelStep_bind_mem (updateTimeStamp_equiv hc hop sH sL hs)
    fun u _ _ s1H s1L hs1 hm1 => ?_
  cases u
  refine mrelStep_bind_mem (patched_checkBudgetRestart_equiv hc hop hs1 (hsafe s1H hm1))
    fun rH rL hr s2H s2L hs2 _ => ?_
  subst hr
  exact mrel_when Iff.rfl (fun _ =>
    mrel_bind (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm))
      fun tH tL ht => by subst ht; exact hh tH) s2H s2L hs2

def handle_non_syscall_p : Event_H.event → HolNonDet (Structures_A.state ZH) (Sum Unit Unit)
  | .UnknownSyscall n => handle_fault_event_p fun t =>
    handle_fault_p t (.UnknownSyscallException (holOfNat n))
  | .UserLevelFault w1 w2 => handle_fault_event_p fun t =>
    handle_fault_p t (.UserException (holWordAnd w1 (holWordMask 32)) (holWordAnd w2 (holWordMask 28)))
  | .VMFaultEvent kind => handle_fault_event_p fun t =>
    holCatch (ArchVSpace_A.handle_vm_fault t kind) (handle_fault_p t)
  | .HypervisorEvent fault => handle_fault_event_p fun t =>
    Hypervisor_A.handle_hypervisor_fault t fault
  | .Interrupt => handle_interrupt_p
  | .SyscallEvent call => Syscall_A.handle_event (.SyscallEvent call)

theorem patched_handleNonSyscall_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (ev : Event_H.event) (hevent : ∀ call, ev ≠ .SyscallEvent call)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hsafe : EventBudgetSafe sH) :
    MRelStep SR (SumExceptRel Eq Eq) (handle_non_syscall_p ev sH)
      ((Fl4Spec.handleEvent (embEvent ev)).run sL) := by
  cases ev with
  | Interrupt => exact patched_handleInterrupt_equiv hc hop hs hsafe
  | SyscallEvent call => exact False.elim (hevent call rfl)
  | UnknownSyscall n =>
    exact handleFaultEvent_equiv hc hop (fun t => patched_handleFault_equiv hop t
      (.UnknownSyscallException (holOfNat n))) hs hsafe
  | UserLevelFault w1 w2 =>
    exact handleFaultEvent_equiv hc hop (fun t => patched_handleFault_equiv hop t
      (.UserException (holWordAnd w1 (holWordMask 32)) (holWordAnd w2 (holWordMask 28)))) hs hsafe
  | VMFaultEvent kind =>
    exact handleFaultEvent_equiv hc hop (fun t => mrele_catch (handleVmFault_equiv hop t kind)
      fun fH fL hf => by subst hf; exact patched_handleFault_equiv hop t fH) hs hsafe
  | HypervisorEvent fault =>
    exact handleFaultEvent_equiv hc hop (fun t => handleHypervisorFault_equiv t fault) hs hsafe


private def event_with_preemption
    (event : HolNonDet (Structures_A.state ZH) (Sum Unit Unit)) :
    HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  holHandleE event (fun _ => Exceptions_A.without_preemption preemption_path_p)

private def kernel_after_event
    (event : HolNonDet (Structures_A.state ZH) (Sum Unit Unit)) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (event_with_preemption event)
    (holKBind (holBind Schedule_A.schedule (holKBind activate_thread_p)))

private theorem kernelAfterEvent_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (ev : Fl4Spec.Event)
    {event : HolNonDet (Structures_A.state ZH) (Sum Unit Unit)}
    {sH : Structures_A.state ZH} {sL : State ZL}
    (hevent : MRelStep SR (SumExceptRel Eq Eq) (event sH) ((Fl4Spec.handleEvent ev).run sL))
    (hpre : ∀ next, (Sum.inl (), next) ∈ (event sH).1 → PreemptionSafe next)
    (hsched : ∀ result next, (result, next) ∈ (event_with_preemption event sH).1 → ScheduleSafe next) :
    MRelStep SR Eq (kernel_after_event event sH) (Fl4Spec.callKernel ev sL) := by
  unfold kernel_after_event event_with_preemption Fl4Spec.callKernel
  refine mrelStep_bind_mem (mrelStep_handleE_mem (Re' := Eq) hevent ?_) ?_
  · intro eH eL _ nextH nextL hnext hm
    cases eH
    cases eL
    exact mrelStep_liftE (patched_preemptionPath_equiv hc hop hnext (hpre nextH hm))
  · intro result _ _ nextH nextL hnext hm
    exact mrelStep_bind_mem (schedule_equiv hc hop hnext (hsched result nextH hm))
      fun _ _ _ stH stL hst _ => patched_activateThread_equiv hop stH stL hst

/-- Patched kernel entry for interrupts and fault events. -/
def call_kernel_non_syscall_p (event : Event_H.event) : HolNonDet (Structures_A.state ZH) Unit :=
  kernel_after_event (handle_non_syscall_p event)

def NonSyscallKernelSafe (event : Event_H.event) (s : Structures_A.state ZH) : Prop :=
  EventBudgetSafe s ∧
  (∀ next, (Sum.inl (), next) ∈ (handle_non_syscall_p event s).1 → PreemptionSafe next) ∧
  (∀ result next, (result, next) ∈ (event_with_preemption (handle_non_syscall_p event) s).1 →
    ScheduleSafe next)

theorem patched_callKernelNonSyscall_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (event : Event_H.event) (hevent : ∀ call, event ≠ .SyscallEvent call)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : NonSyscallKernelSafe event sH) :
    MRelStep SR Eq (call_kernel_non_syscall_p event sH) (Fl4Spec.callKernel (embEvent event) sL) :=
  kernelAfterEvent_equiv hc hop (embEvent event)
    (patched_handleNonSyscall_equiv hc hop event hevent hs hsafe.1) hsafe.2.1 hsafe.2.2

def invocation_from_reg_p (huge calling blocking canDonate firstPhase : Bool)
    (reg : MachineTypes.register) : HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  holBindE (holLiftE (Syscall_A.get_cap_reg reg)) fun cptr =>
    handle_invocation_p huge calling blocking canDonate firstPhase cptr

/-- [P] The actual register reads reach states with the applicable invocation guards. -/
def InvocationFromRegSafe (huge firstPhase : Bool) (reg : MachineTypes.register)
    (sH : Structures_A.state ZH) (sL : State ZL) : Prop :=
  ∀ cptr tH tL, (cptr, tH) ∈ (Syscall_A.get_cap_reg reg sH).1 →
    (cptr, tL) ∈ (Fl4Spec.getCapReg (embRegister reg) sL).1 →
    HandleInvSafe huge firstPhase cptr tH ∧ InvocationPlatformSafe huge cptr tL

theorem patched_invocationFromReg_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (huge calling blocking canDonate firstPhase : Bool) (reg : MachineTypes.register)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : InvocationFromRegSafe huge firstPhase reg sH sL) :
    MRelStep SR (SumExceptRel Eq Eq)
      (invocation_from_reg_p huge calling blocking canDonate firstPhase reg sH)
      ((do
          let cptr ← NonDetE.liftE (Fl4Spec.getCapReg (embRegister reg))
          Fl4Spec.handleInvocation calling blocking canDonate firstPhase cptr : PMonad ZL Unit).run sL) := by
  unfold invocation_from_reg_p
  refine mrelStep_bindE_mem_both (mrelStep_liftE (getCapReg_equiv reg sH sL hs))
    fun cH cL hcptr tH tL ht hmH hmL => ?_
  subst hcptr
  obtain ⟨hi, hp⟩ := hsafe cH tH tL (holLiftE_some_mem hmH) (leanLiftE_some_mem hmL)
  exact patched_handleInvocation_equiv hc hop huge calling blocking canDonate firstPhase cH ht hi hp

def invoke_then_receive_p (huge canReply : Bool) (reg : MachineTypes.register) :
    HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  holBindE (invocation_from_reg_p huge false false true true reg) (holKBind
    (Exceptions_A.without_preemption (handle_recv_p true canReply)))

/-- [P] The receiving branch is guarded when the first invocation returns. -/
def InvokeThenReceiveSafe (huge canReply : Bool) (reg : MachineTypes.register)
    (sH : Structures_A.state ZH) (sL : State ZL) : Prop :=
  InvocationFromRegSafe huge true reg sH sL ∧
  ∀ t, (Sum.inr (), t) ∈ (invocation_from_reg_p huge false false true true reg sH).1 →
    HandleRecvSafe true canReply t

theorem patched_invokeThenReceive_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (huge canReply : Bool) (reg : MachineTypes.register)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : InvokeThenReceiveSafe huge canReply reg sH sL) :
    MRelStep SR (SumExceptRel Eq Eq)
      (invoke_then_receive_p huge canReply reg sH)
      ((do
          let cptr ← Fl4Spec.withoutPreemption (Fl4Spec.getCapReg (embRegister reg))
          Fl4Spec.handleInvocation false false true true cptr
          Fl4Spec.withoutPreemption (Fl4Spec.handleRecv true canReply) : PMonad ZL Unit).run sL) := by
  unfold invoke_then_receive_p invocation_from_reg_p
  rw [holBindE_assoc]
  refine mrelStep_bindE_mem_both
    (withoutPreemption_step_equiv (getCapReg_equiv reg sH sL hs))
    fun cH cL hcptr tH tL ht hregH hregL => ?_
  subst hcptr
  obtain ⟨hi, hp⟩ := hsafe.1 cH tH tL (holLiftE_some_mem hregH) (leanLiftE_some_mem hregL)
  refine mrelStep_kbindE_mem
    (patched_handleInvocation_equiv hc hop huge false false true true cH ht hi hp)
    fun result uH uL hu hret => ?_
  cases result
  have hfirst : (Sum.inr (), uH) ∈ (invocation_from_reg_p huge false false true true reg sH).1 :=
    ⟨⟨Sum.inr cH, tH⟩, hregH, hret⟩
  exact withoutPreemption_step_equiv
    (patched_handleRecv_equiv hop true canReply hu (hsafe.2 uH hfirst))

def syscall_dispatch_p (huge : Bool) :
    Event_H.syscall → HolNonDet (Structures_A.state ZH) (Sum Unit Unit)
  | .SysSend => invocation_from_reg_p huge false true false false Machine_A.cap_register
  | .SysNBSend => invocation_from_reg_p huge false false false false Machine_A.cap_register
  | .SysCall => invocation_from_reg_p huge true true true false Machine_A.cap_register
  | .SysReplyRecv => invoke_then_receive_p huge true MachineTypes.replyRegister
  | .SysNBSendRecv => invoke_then_receive_p huge true MachineTypes.nbsendRecvDest
  | .SysNBSendWait => invoke_then_receive_p huge false MachineTypes.replyRegister
  | .SysRecv => Exceptions_A.without_preemption (handle_recv_p true true)
  | .SysNBRecv => Exceptions_A.without_preemption (handle_recv_p false true)
  | .SysWait => Exceptions_A.without_preemption (handle_recv_p true false)
  | .SysNBWait => Exceptions_A.without_preemption (handle_recv_p false false)
  | .SysYield => Exceptions_A.without_preemption Syscall_A.handle_yield

private def syscallDispatch (call : Fl4Spec.Syscall) : PMonad ZL Unit :=
  match call with
  | .sysSend => Fl4Spec.handleSend true
  | .sysNBSend => Fl4Spec.handleSend false
  | .sysCall => Fl4Spec.handleCall
  | .sysRecv => Fl4Spec.withoutPreemption (Fl4Spec.handleRecv true true)
  | .sysYield => Fl4Spec.withoutPreemption Fl4Spec.handleYield
  | .sysReplyRecv => do
    let cptr ← Fl4Spec.withoutPreemption (Fl4Spec.getCapReg Fl4Spec.replyRegister)
    Fl4Spec.handleInvocation false false true true cptr
    Fl4Spec.withoutPreemption (Fl4Spec.handleRecv true true)
  | .sysNBSendRecv => do
    let cptr ← Fl4Spec.withoutPreemption (Fl4Spec.getCapReg Fl4Spec.nbsendRecvDest)
    Fl4Spec.handleInvocation false false true true cptr
    Fl4Spec.withoutPreemption (Fl4Spec.handleRecv true true)
  | .sysNBSendWait => do
    let cptr ← Fl4Spec.withoutPreemption (Fl4Spec.getCapReg Fl4Spec.replyRegister)
    Fl4Spec.handleInvocation false false true true cptr
    Fl4Spec.withoutPreemption (Fl4Spec.handleRecv true false)
  | .sysWait => Fl4Spec.withoutPreemption (Fl4Spec.handleRecv true false)
  | .sysNBWait => Fl4Spec.withoutPreemption (Fl4Spec.handleRecv false false)
  | .sysNBRecv => Fl4Spec.withoutPreemption (Fl4Spec.handleRecv false true)

/-- [P] Dispatch obligations for the reached syscall and input pair. -/
def SyscallDispatchSafe (huge : Bool) (call : Event_H.syscall)
    (sH : Structures_A.state ZH) (sL : State ZL) : Prop :=
  match call with
  | .SysSend | .SysNBSend | .SysCall => InvocationFromRegSafe huge false Machine_A.cap_register sH sL
  | .SysReplyRecv => InvokeThenReceiveSafe huge true MachineTypes.replyRegister sH sL
  | .SysNBSendRecv => InvokeThenReceiveSafe huge true MachineTypes.nbsendRecvDest sH sL
  | .SysNBSendWait => InvokeThenReceiveSafe huge false MachineTypes.replyRegister sH sL
  | .SysRecv => HandleRecvSafe true true sH
  | .SysNBRecv => HandleRecvSafe false true sH
  | .SysWait => HandleRecvSafe true false sH
  | .SysNBWait => HandleRecvSafe false false sH
  | .SysYield => HandleYieldSafe sH

private theorem patched_syscallDispatch_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (huge : Bool) (call : Event_H.syscall)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : SyscallDispatchSafe huge call sH sL) :
    MRelStep SR (SumExceptRel Eq Eq)
      (syscall_dispatch_p huge call sH) ((syscallDispatch (embSyscall call)).run sL) := by
  cases call with
  | SysSend => exact patched_invocationFromReg_equiv hc hop huge false true false false _ hs hsafe
  | SysNBSend => exact patched_invocationFromReg_equiv hc hop huge false false false false _ hs hsafe
  | SysCall => exact patched_invocationFromReg_equiv hc hop huge true true true false _ hs hsafe
  | SysReplyRecv => exact patched_invokeThenReceive_equiv hc hop huge true _ hs hsafe
  | SysNBSendRecv => exact patched_invokeThenReceive_equiv hc hop huge true _ hs hsafe
  | SysNBSendWait => exact patched_invokeThenReceive_equiv hc hop huge false _ hs hsafe
  | SysRecv => exact withoutPreemption_step_equiv (patched_handleRecv_equiv hop true true hs hsafe)
  | SysNBRecv => exact withoutPreemption_step_equiv (patched_handleRecv_equiv hop false true hs hsafe)
  | SysWait => exact withoutPreemption_step_equiv (patched_handleRecv_equiv hop true false hs hsafe)
  | SysNBWait => exact withoutPreemption_step_equiv (patched_handleRecv_equiv hop false false hs hsafe)
  | SysYield => exact withoutPreemption_step_equiv (handleYield_equiv hop hs hsafe)

def handle_syscall_p (huge : Bool) (call : Event_H.syscall) :
    HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  holBindE (holLiftE KHeap_A.update_time_stamp) (holKBind
    (holBindE (holLiftE check_budget_restart_p) fun restart =>
      holWhenE restart (syscall_dispatch_p huge call)))

/-- [P] Budget and dispatch guards use actual runs of the preceding operations. -/
def HandleSyscallSafe (huge : Bool) (call : Event_H.syscall)
    (sH : Structures_A.state ZH) (sL : State ZL) : Prop :=
  EventBudgetSafe sH ∧
  ∀ tH tL, ((), tH) ∈ (KHeap_A.update_time_stamp sH).1 →
    ((), tL) ∈ (Fl4Spec.updateTimeStamp sL).1 →
    ∀ uH uL, (true, uH) ∈ (check_budget_restart_p tH).1 →
      (true, uL) ∈ (Fl4Spec.checkBudgetRestart tL).1 →
      SyscallDispatchSafe huge call uH uL

theorem patched_handleSyscall_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (huge : Bool) (call : Event_H.syscall)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : HandleSyscallSafe huge call sH sL) :
    MRelStep SR (SumExceptRel Eq Eq) (handle_syscall_p huge call sH)
      ((Fl4Spec.handleEvent (.syscallEvent (embSyscall call))).run sL) := by
  change MRelStep SR (SumExceptRel Eq Eq)
    (holBindE (holLiftE KHeap_A.update_time_stamp) (fun _ =>
      holBindE (holLiftE check_budget_restart_p) fun restart =>
        holWhenE restart (syscall_dispatch_p huge call)) sH)
    ((do
      NonDetE.liftE Fl4Spec.updateTimeStamp
      let restart ← NonDetE.liftE Fl4Spec.checkBudgetRestart
      NonDetE.whenE restart (syscallDispatch (embSyscall call)) : PMonad ZL Unit).run sL)
  refine mrelStep_bindE_mem_both (mrelStep_liftE (updateTimeStamp_equiv hc hop sH sL hs))
    fun _ _ _ tH tL ht htimeH htimeL => ?_
  have htime := holLiftE_some_mem htimeH
  refine mrelStep_bindE_mem_both
    (mrelStep_liftE (patched_checkBudgetRestart_equiv hc hop ht (hsafe.1 tH htime)))
    fun bH bL hb uH uL hu hbudgetH hbudgetL => ?_
  subst hb
  cases bH
  · exact mrele_returnOk rfl uH uL hu
  · exact patched_syscallDispatch_equiv hc hop huge call hu
      (hsafe.2 tH tL htime (leanLiftE_some_mem htimeL) uH uL
        (holLiftE_some_mem hbudgetH) (leanLiftE_some_mem hbudgetL))

def handle_event_p (huge : Bool) (event : Event_H.event) :
    HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  match event with
  | .SyscallEvent call => handle_syscall_p huge call
  | _ => handle_non_syscall_p event

/-- [P] Dispatch or budget obligations for the selected event. -/
def HandleEventSafe (huge : Bool) (event : Event_H.event)
    (sH : Structures_A.state ZH) (sL : State ZL) : Prop :=
  match event with
  | .SyscallEvent call => HandleSyscallSafe huge call sH sL
  | _ => EventBudgetSafe sH

theorem patched_handleEvent_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (huge : Bool) (event : Event_H.event)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : HandleEventSafe huge event sH sL) :
    MRelStep SR (SumExceptRel Eq Eq) (handle_event_p huge event sH)
      ((Fl4Spec.handleEvent (embEvent event)).run sL) := by
  cases event with
  | SyscallEvent call => exact patched_handleSyscall_equiv hc hop huge call hs hsafe
  | _ => exact patched_handleNonSyscall_equiv hc hop _ (by intro _ h; cases h) hs hsafe

/-- Patched X64 Syscall_A.call_kernel. The platform feature is supplied to the architecture decoder. -/
def call_kernel_p (huge : Bool) (event : Event_H.event) : HolNonDet (Structures_A.state ZH) Unit :=
  kernel_after_event (handle_event_p huge event)

/-- [P] Base carriers and guards for the actual event, preemption, and schedule prefixes. -/
structure CallKernelSafe (huge : Bool) (event : Event_H.event)
    (sH : Structures_A.state ZH) (sL : State ZL) : Prop where
  carriers : ReferenceBaseCarriers sH
  eventSafe : HandleEventSafe huge event sH sL
  preemption : ∀ t, (Sum.inl (), t) ∈ (handle_event_p huge event sH).1 → PreemptionSafe t
  schedule : ∀ result t, (result, t) ∈ (event_with_preemption (handle_event_p huge event) sH).1 → ScheduleSafe t

theorem patched_callKernel_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (huge : Bool) (event : Event_H.event)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : CallKernelSafe huge event sH sL) :
    MRelStep SR Eq (call_kernel_p huge event sH) (Fl4Spec.callKernel (embEvent event) sL) :=
  kernelAfterEvent_equiv hc hop (embEvent event)
    (patched_handleEvent_equiv hc hop huge event hs hsafe.eventSafe) hsafe.preemption hsafe.schedule


end

end L4vRefX64.Equiv.Syscall
