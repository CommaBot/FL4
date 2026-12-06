/-
End-to-end equivalence proofs for `Hypervisor_A` and `Syscall_A`, culminating in
the top-level kernel entry point bisimulation `patched_callKernel_equiv`:
  `call_kernel_p ev` ↔ `Fl4SpecA64.callKernel (embEvent ev)`
under `StateRel` + `ConfigRel` + `OpaqueRel` + `CallKernelSafe`.

Zero new behavioral deltas appear in `Hypervisor_A` or `Syscall_A`: every
definition matches `l4v` 1-to-1 modulo the 6 documented `PORTING.md` deltas
isolated in `Patched` and upstream `Equiv.*` modules.
-/
import L4vRefA64.Equiv.Decode

namespace L4vRefA64.Equiv.Syscall

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Patched
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Invocations
open L4vRefA64.Equiv.Deterministic
open L4vRefA64.Equiv.KHeap
open L4vRefA64.Equiv.CSpaceAcc
open L4vRefA64.Equiv.Retype
open L4vRefA64.Equiv.ArchVSpace
open L4vRefA64.Equiv.TcbAcc
open L4vRefA64.Equiv.IpcCancel
open L4vRefA64.Equiv.SchedContext
open L4vRefA64.Equiv.CSpace
open L4vRefA64.Equiv.Arch
open L4vRefA64.Equiv.Schedule
open L4vRefA64.Equiv.Tcb
open L4vRefA64.Equiv.Ipc
open L4vRefA64.Equiv.Interrupt
open L4vRefA64.Equiv.Decode
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

section
variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

/-! ## Step-indexed `MRelStep` combinators for `NonDetE` -/

private theorem holGets_mem {σ α : Type} (f : σ → α) (s s' : σ) (a : α)
    (h : (a, s') ∈ (holGets f s).1) : a = f s ∧ s' = s := by
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at h
  exact h

private theorem mrelStep_bindE_mem {σH σL εH εL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    {fH : αH → HolNonDet σH (Sum εH βH)} {fL : αL → NonDetE σL εL βL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs (SumExceptRel Re Ra) (mH sH) (ExceptT.run mL sL))
    (hf : ∀ aH aL, Ra aH aL → ∀ s1H s1L, Rs s1H s1L → (Sum.inr aH, s1H) ∈ (mH sH).1 →
      MRelStep Rs (SumExceptRel Re Rb) (fH aH s1H) (ExceptT.run (fL aL) s1L)) :
    MRelStep Rs (SumExceptRel Re Rb)
      (holBindE mH fH sH) (ExceptT.run (mL >>= fL) sL) := by
  change MRelStep Rs (SumExceptRel Re Rb)
    (holBind mH (fun | .inl e => holThrowError e | .inr a => fH a) sH)
    (NonDet.bind (ExceptT.run mL) (ExceptT.bindCont (fun a => ExceptT.run (fL a))) sL)
  refine mrelStep_bind_mem hm fun xH xL hx s1H s1L hs1 hmem => ?_
  cases xH <;> cases xL <;> simp only [SumExceptRel] at hx
  · exact mrel_return (Ra := SumExceptRel Re Rb) (show SumExceptRel Re Rb (Sum.inl _) (Except.error _) from hx) s1H s1L hs1
  · exact hf _ _ hx s1H s1L hs1 hmem

private theorem mrelStep_kbindE_mem {σH σL εH εL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    {gH : HolNonDet σH (Sum εH βH)} {gL : NonDetE σL εL βL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs (SumExceptRel Re Ra) (mH sH) (ExceptT.run mL sL))
    (hg : ∀ aH s1H s1L, Rs s1H s1L → (Sum.inr aH, s1H) ∈ (mH sH).1 →
      MRelStep Rs (SumExceptRel Re Rb) (gH s1H) (ExceptT.run gL s1L)) :
    MRelStep Rs (SumExceptRel Re Rb)
      (holBindE mH (holKBind gH) sH) (ExceptT.run (mL >>= fun _ => gL) sL) :=
  mrelStep_bindE_mem hm fun aH _ _ s1H s1L hs1 hmem => hg aH s1H s1L hs1 hmem

private theorem mrelStep_liftE {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs Ra (mH sH) (mL sL)) :
    MRelStep Rs (SumExceptRel Re Ra)
      (holLiftE mH sH) (ExceptT.run (NonDetE.liftE mL) sL) := by
  change MRelStep Rs (SumExceptRel Re Ra)
    (holBind mH (fun a => holReturn (Sum.inr a)) sH)
    (NonDet.bind mL (fun a => NonDet.pure (Except.ok a)) sL)
  exact mrelStep_bind hm fun aH aL ha s1H s1L hs1 =>
    mrel_return (Ra := SumExceptRel Re Ra) (show SumExceptRel Re Ra (Sum.inr aH) (Except.ok aL) from ha) s1H s1L hs1

private theorem mrelStep_whenE {σH σL εH εL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop}
    {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P)
    {mH : HolNonDet σH (Sum εH Unit)} {mL : NonDetE σL εL Unit}
    {sH : σH} {sL : σL} (hs : Rs sH sL)
    (hm : P → MRelStep Rs (SumExceptRel Re Eq) (mH sH) (ExceptT.run mL sL)) :
    MRelStep Rs (SumExceptRel Re Eq)
      (holWhenE b mH sH) (ExceptT.run (NonDetE.whenE P mL) sL) := by
  unfold holWhenE NonDetE.whenE
  by_cases hp : P
  · have hb : b = true := h.mpr hp
    simp only [hp, hb, ite_true]
    exact hm hp
  · have hb : b ≠ true := fun h1 => hp (h.mp h1)
    simp only [hp, hb, ite_false]
    exact mrele_returnOk rfl sH sL hs

private theorem mrelStep_handleE_mem {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    {hH : εH → HolNonDet σH (Sum εH αH)} {hL : εL → NonDetE σL εL αL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs (SumExceptRel Re Ra) (mH sH) (ExceptT.run mL sL))
    (hh : ∀ eH eL, Re eH eL → ∀ s1H s1L, Rs s1H s1L → (Sum.inl eH, s1H) ∈ (mH sH).1 →
      MRelStep Rs (SumExceptRel Re Ra) (hH eH s1H) (ExceptT.run (hL eL) s1L)) :
    MRelStep Rs (SumExceptRel Re Ra)
      (holHandleE mH hH sH) (ExceptT.run (NonDetE.handleE mL hL) sL) := by
  unfold holHandleE holHandleE' NonDetE.handleE ExceptT.mk ExceptT.run
  refine mrelStep_bind_mem hm fun xH xL hx s1H s1L hs1 hmem => ?_
  cases xH <;> cases xL <;> simp only [SumExceptRel] at hx
  · exact hh _ _ hx s1H s1L hs1 hmem
  · exact mrel_return (Ra := SumExceptRel Re Ra) (show SumExceptRel Re Ra (Sum.inr _) (Except.ok _) from hx) s1H s1L hs1

private theorem mrelStep_catch {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    {hH : εH → HolNonDet σH αH} {hL : εL → NonDet σL αL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs (SumExceptRel Re Ra) (mH sH) (ExceptT.run mL sL))
    (hh : ∀ eH eL, Re eH eL → ∀ s1H s1L, Rs s1H s1L → MRelStep Rs Ra (hH eH s1H) (hL eL s1L)) :
    MRelStep Rs Ra (holCatch mH hH sH) (NonDetE.catch mL hL sL) := by
  unfold holCatch NonDetE.catch ExceptT.run
  refine mrelStep_bind hm fun xH xL hx s1H s1L hs1 => ?_
  cases xH <;> cases xL <;> simp only [SumExceptRel] at hx
  · exact hh _ _ hx s1H s1L hs1
  · exact mrel_return hx s1H s1L hs1

/-! ## `Hypervisor_A`: `handle_hypervisor_fault` -/

def handle_hypervisor_fault_p (thread : ObjRef) :
    MachineTypes.hyp_fault_type → HolNonDet (Structures_A.state ZH) Unit
  | .ARMVCPUFault hsr =>
    if holEq hsr (HolNumeral.ofNatVal (α := BitVec 32) 33554432) = true then
      holBind (Structures_A.do_machine_op MachineOps.getESR) fun esr =>
        handle_fault_p thread
          (.UserException (holWordAnd esr (holWordMask (w := 64) (HolNumeral.ofNatVal 32)))
            (HolZero.zeroVal (α := BitVec 64)))
    else handle_fault_p thread (.ArchFault (.VCPUFault (holUcast (w := 64) hsr)))

theorem patched_handleHypervisorFault_equiv (hop : OpaqueRel RestRel)
    (thread : ObjRef) (ht : MachineTypes.hyp_fault_type) :
    MRel SR Eq
      (handle_hypervisor_fault_p thread ht)
      (Fl4SpecA64.handleHypervisorFault thread (embHypFaultType ht)) := by
  cases ht with
  | ARMVCPUFault hsr =>
    unfold handle_hypervisor_fault_p Fl4SpecA64.handleHypervisorFault
    simp only [embHypFaultType]
    have hcond : holEq hsr (HolNumeral.ofNatVal (α := BitVec 32) 33554432) = true ↔
        hsr = (0x2000000 : BitVec 32) := by
      rw [holEq_eq_true]; rfl
    refine mrel_if hcond (fun _ => ?_) (fun _ => ?_)
    · refine mrel_bind (mrel_doMachineOp (getESR_equiv hop)) fun esrH esrL hesr => ?_
      subst hesr
      exact patched_handleFault_equiv hop thread _
    · exact patched_handleFault_equiv hop thread _

/-! ## `Syscall_A`: generic `syscall` combinator (unmodified) -/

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
    (hmError : ∀ aH aL s1H s1L, Ra aH aL → SR s1H s1L → (Sum.inr aH, s1H) ∈ (mFaultH sH).1 →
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
      (ExceptT.run (Fl4SpecA64.syscall mFaultL hFaultL mErrorL hErrorL mFinaliseL) sL) := by
  unfold Syscall_A.syscall Fl4SpecA64.syscall
  dsimp only [holFunApp]
  refine mrelStep_bindE_mem (withoutPreemption_step_equiv hmFault) fun rH rL hr s1H s1L hs1 hmem1 => ?_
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
      refine mrelStep_bindE_mem (withoutPreemption_step_equiv (hmError aH aL s1H s1L hr hs1 hmem1'))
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

theorem syscall_equiv {αH αL βH βL γH γL : Type}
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
    (hmFault : MRelE SR (FunRel embFault) Ra mFaultH mFaultL)
    (hhFault : ∀ fH, MRel SR Rc (hFaultH fH) (hFaultL (embFault fH)))
    (hmError : ∀ aH aL, Ra aH aL → MRelE SR (FunRel embSyscallError) Rb (mErrorH aH) (mErrorL aL))
    (hhError : ∀ eH, MRel SR Rc (hErrorH eH) (hErrorL (embSyscallError eH)))
    (hmFinalise : ∀ bH bL, Rb bH bL → MRelE SR Eq Rc (mFinaliseH bH) (mFinaliseL bL)) :
    MRelE SR Eq Rc
      (Syscall_A.syscall mFaultH hFaultH mErrorH hErrorH mFinaliseH)
      (Fl4SpecA64.syscall mFaultL hFaultL mErrorL hErrorL mFinaliseL) :=
  fun sH sL hs =>
    syscall_step_equiv
      (hmFault sH sL hs)
      (fun fH s1H s1L hs1 _ => hhFault fH s1H s1L hs1)
      (fun aH aL s1H s1L ha hs1 _ => hmError aH aL ha s1H s1L hs1)
      (fun _ eH _ s2H s2L hs2 _ _ => hhError eH s2H s2L hs2)
      (fun _ bH bL _ s2H s2L hb hs2 _ _ => hmFinalise bH bL hb s2H s2L hs2)

/-! ## `Syscall_A`: `perform_invocation` -/

def perform_invocation_p (block call can_donate : Bool) :
    Invocations_A.invocation → HolNonDet (Structures_A.state ZH) (Sum Unit (List Data))
  | .InvokeUntyped i =>
    holBindE (Patched.invoke_untyped i) (holKBind (holReturnOk []))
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

/-- Exact side-condition predicate under which `perform_invocation_p` bisimulates
`Fl4SpecA64.performInvocation` from state `sH`. Collects the per-invocation
well-formedness invariants of the 12 invocation performers (non-extension TCB
slots, cap-tree termination domains, non-empty refill lists, etc.). -/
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
  | .InvokeArchObject ai => ArchPerformSafe ai sH

theorem patched_performInvocation_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (block call canDonate : Bool) (i : Invocations_A.invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : PerformInvSafe i sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (perform_invocation_p block call canDonate i sH)
      (ExceptT.run (Fl4SpecA64.performInvocation block call canDonate (embInvocation i)) sL) := by
  cases i with
  | InvokeUntyped ui =>
    unfold perform_invocation_p Fl4SpecA64.performInvocation
    simp only [embInvocation]
    cases ui with
    | Retype src reset base rbase newTy objSz slots isDev =>
      rcases hsafe with ⟨hsrc, hslots⟩
      exact (mrele_kbindE (patched_invokeUntyped_equiv hop hc _ hsrc hslots) (mrele_returnOk rfl)) sH sL hs
  | InvokeEndpoint ep badge canGrant canGrantReply =>
    unfold perform_invocation_p Fl4SpecA64.performInvocation
    simp only [embInvocation]
    refine withoutPreemption_step_equiv ?_
    refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm) sH sL hs)
      fun tH tL ht s1H s1L hs1 hm1 => ?_; subst ht
    obtain ⟨htEq, hs1eq⟩ := holGets_mem _ sH s1H tH hm1; subst htEq; subst s1H
    refine mrelStep_bind (patched_sendIpc_equiv hop block call badge canGrant canGrantReply canDonate sH.cur_thread ep hs1 hsafe)
      fun _ _ _ s2H s2L hs2 => mrel_return rfl s2H s2L hs2
  | InvokeNotification ep badge =>
    unfold perform_invocation_p Fl4SpecA64.performInvocation
    simp only [embInvocation]
    exact (mrele_kbindE (withoutPreemption_equiv (sendSignal_equiv hop ep badge))
      (mrele_returnOk rfl)) sH sL hs
  | InvokeTCB ti =>
    unfold perform_invocation_p Fl4SpecA64.performInvocation
    simp only [embInvocation]
    exact patched_invokeTcb_equiv hop hc ti hs hsafe
  | InvokeDomain domInv =>
    unfold perform_invocation_p Fl4SpecA64.performInvocation
    simp only [embInvocation]
    exact (mrele_liftE (mrel_kbind (invokeDomain_equiv hop domInv) (mrel_return rfl))) sH sL hs
  | InvokeReply reply grant =>
    unfold perform_invocation_p Fl4SpecA64.performInvocation
    simp only [embInvocation]
    refine mrelStep_liftE ?_
    refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm) sH sL hs)
      fun tH tL ht s1H s1L hs1 hm1 => ?_; subst ht
    obtain ⟨htEq, hs1eq⟩ := holGets_mem _ sH s1H tH hm1; subst htEq; subst s1H
    refine mrelStep_bind (patched_doReplyTransfer_equiv hop sH.cur_thread reply grant hs1 hsafe)
      fun _ _ _ s2H s2L hs2 => mrel_return rfl s2H s2L hs2
  | InvokeCNode ci =>
    unfold perform_invocation_p Fl4SpecA64.performInvocation
    simp only [embInvocation]
    exact mrelStep_kbindE_mem (patched_invokeCnode_equiv hop hc ci hs hsafe)
      fun _ s1H s1L hs1 _ => mrele_returnOk rfl s1H s1L hs1
  | InvokeIRQControl ici =>
    unfold perform_invocation_p Fl4SpecA64.performInvocation
    simp only [embInvocation]
    exact mrelStep_kbindE_mem (patched_invokeIrqControl_equiv hop ici hs hsafe)
      fun _ s1H s1L hs1 _ => mrele_returnOk rfl s1H s1L hs1
  | InvokeIRQHandler ihi =>
    unfold perform_invocation_p Fl4SpecA64.performInvocation
    simp only [embInvocation]
    exact mrelStep_kbindE_mem (mrelStep_liftE (patched_invokeIrqHandler_equiv hop hc ihi hs hsafe))
      fun _ s1H s1L hs1 _ => mrele_returnOk rfl s1H s1L hs1
  | InvokeSchedContext sci =>
    unfold perform_invocation_p Fl4SpecA64.performInvocation
    simp only [embInvocation]
    exact (withoutPreemption_equiv (patched_invokeSchedContext_equiv hop sci)) sH sL hs
  | InvokeSchedControl sci =>
    unfold perform_invocation_p Fl4SpecA64.performInvocation
    simp only [embInvocation]
    exact mrelStep_kbindE_mem
      (mrelStep_liftE (invokeSchedControlConfigureFlags_equiv hop sci hs hsafe))
      fun _ s1H s1L hs1 _ => mrele_returnOk rfl s1H s1L hs1
  | InvokeArchObject ai =>
    unfold perform_invocation_p Fl4SpecA64.performInvocation
    simp only [embInvocation]
    exact patched_archPerformInvocation_equiv hc hop ai hs hsafe

/-! ## `Syscall_A`: `get_cap_reg`, `handle_invocation`, `handle_yield`, `handle_send`, `handle_call` -/

theorem getCapReg_equiv (reg : MachineTypes.register) :
    MRel SR Eq
      (Syscall_A.get_cap_reg reg)
      (Fl4SpecA64.getCapReg (embRegister reg)) := by
  unfold Syscall_A.get_cap_reg Fl4SpecA64.getCapReg
  dsimp only [holFunApp]
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => hs.curThread_eq.symm) fun ctH ctL hct => ?_
  subst hct
  unfold holLiftM NonDet.liftM
  exact mrel_bind (asUser_equiv (getRegister_equiv reg) ctH) fun dH dL hd => by
    subst hd; exact mrel_return rfl

def handle_invocation_p (calling blocking can_donate first_phase : Bool) (cptr : CapRef) :
    HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  holBindE (holLiftE (holGets Structures_A.abstract_state_ext.cur_thread)) fun thread =>
    holBindE (Exceptions_A.without_preemption (Ipc_A.get_message_info thread)) fun info =>
      Syscall_A.syscall
        (holBindE (Exceptions_A.cap_fault_on_failure (holOfBl (w := 64) cptr) false
            (lookup_cap_and_slot_p thread cptr)) fun (cap, slot) =>
          holBindE (holLiftE (Patched.lookup_ipc_buffer false thread)) fun buffer =>
            holBindE (lookup_extra_caps_p thread buffer info) fun extracaps =>
              holReturnOk (slot, cap, extracaps, buffer))
        (fun fault => holWhen blocking (handle_fault_p thread fault))
        (fun (slot, cap, extracaps, buffer) =>
          holBindE (holLiftE (Tcb_A.get_mrs thread buffer info)) fun args =>
            decode_invocation_p first_phase info.mi_label args cptr slot cap extracaps buffer)
        (fun err => holWhen calling (Patched.reply_from_kernel thread (ExceptionTypes_A.msg_from_syscall_error err)))
        (fun oper =>
          holBindE (Exceptions_A.without_preemption (KHeap_A.set_thread_state thread .Restart)) (holKBind
            (holBindE (perform_invocation_p blocking calling can_donate oper) fun reply =>
              Exceptions_A.without_preemption
                (holBind (KHeap_A.get_thread_state thread) fun state =>
                  match state with
                  | .Restart =>
                    holBind (holWhen calling (Patched.reply_from_kernel thread (0, reply))) (holKBind
                      (KHeap_A.set_thread_state thread .Running))
                  | _ => holReturn ()))))

/-- State-indexed, run-guarded safety predicate for `handle_invocation_p` from state `sH`. -/
def HandleInvSafe (firstPhase : Bool) (cptr : CapRef) (sH : Structures_A.state ZH) : Prop :=
  ∀ info s0, (info, s0) ∈ (Ipc_A.get_message_info sH.cur_thread sH).1 →
    ∀ slot cap excaps buf s1,
      (Sum.inr (slot, cap, excaps, buf), s1) ∈
        ((holBindE (Exceptions_A.cap_fault_on_failure (holOfBl (w := 64) cptr) false
            (lookup_cap_and_slot_p sH.cur_thread cptr)) fun (cap, slot) =>
          holBindE (holLiftE (Patched.lookup_ipc_buffer false sH.cur_thread)) fun buffer =>
            holBindE (lookup_extra_caps_p sH.cur_thread buffer info) fun extracaps =>
              holReturnOk (slot, cap, extracaps, buffer)) s0).1 →
      ∀ oper s2,
        (Sum.inr oper, s2) ∈
          ((holBindE (holLiftE (Tcb_A.get_mrs sH.cur_thread buf info)) fun args =>
            decode_invocation_p firstPhase info.mi_label args cptr slot cap excaps buf) s1).1 →
        ∀ s3, ((), s3) ∈ (KHeap_A.set_thread_state sH.cur_thread .Restart s2).1 →
          PerformInvSafe oper s3

theorem patched_handleInvocation_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (calling blocking canDonate firstPhase : Bool) (cptr : CapRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : HandleInvSafe firstPhase cptr sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (handle_invocation_p calling blocking canDonate firstPhase cptr sH)
      (ExceptT.run (Fl4SpecA64.handleInvocation calling blocking canDonate firstPhase cptr) sL) := by
  unfold handle_invocation_p Fl4SpecA64.handleInvocation
  refine mrelStep_bindE_mem
    (mrelStep_liftE (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm) sH sL hs))
    fun tH tL ht s0H s0L hs0 hm0 => ?_
  subst ht
  have htEq : tH = sH.cur_thread ∧ s0H = sH := by
    simp only [holLiftE, holLiftM, holGets, holBind, holReturn, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hm0
    rcases hm0 with ⟨⟨a, s'⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  rcases htEq with ⟨htEq, hs0eq⟩
  subst htEq; subst s0H
  refine mrelStep_bindE_mem
    (withoutPreemption_step_equiv (getMessageInfo_equiv sH.cur_thread sH s0L hs0))
    fun infoH infoL hinfo s1H s1L hs1 hm1 => ?_
  subst hinfo
  have hm1' : (infoH, s1H) ∈ (Ipc_A.get_message_info sH.cur_thread sH).1 := by
    simp only [Exceptions_A.without_preemption, holLiftE, holLiftM, holBind, holReturn,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hm1
    rcases hm1 with ⟨⟨r0, s0⟩, hm, rfl, rfl⟩
    exact hm
  let Rphase1 : (CslotPtr × Structures_A.cap × List (Structures_A.cap × CslotPtr) × Option ObjRef) →
      (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef) → Prop :=
    ProdRel Eq (ProdRel (FunRel embCap)
      (ProdRel (ListRel (ProdRel (FunRel embCap) Eq)) Eq))
  refine syscall_step_equiv (Ra := Rphase1) (Rb := FunRel embInvocation) (Rc := Eq) ?_ ?_ ?_ ?_ ?_
  · refine (mrele_bindE (capFaultOnFailure_equiv (holOfBl (w := 64) cptr) false
      (patched_lookupCapAndSlot_equiv sH.cur_thread cptr)) ?_) s1H s1L hs1
    rintro ⟨capH, slotH⟩ ⟨capL, slotL⟩ ⟨hcap, hslot⟩
    subst hcap; subst hslot
    refine mrele_bindE (mrele_liftE (patched_lookupIpcBuffer_equiv false sH.cur_thread))
      fun bufH bufL hbuf => ?_
    subst hbuf
    refine mrele_bindE (patched_lookupExtraCaps_equiv sH.cur_thread bufH infoH)
      fun exH exL hex => ?_
    exact mrele_returnOk ⟨rfl, rfl, hex, rfl⟩
  · intro fH s2H s2L hs2 _
    exact (mrel_when Iff.rfl fun _ => patched_handleFault_equiv hop sH.cur_thread fH) s2H s2L hs2
  · rintro ⟨slH, capH, exH, bufH⟩ ⟨slL, capL, exL, bufL⟩ s2H s2L ⟨hsl, hcap, hex, hbuf⟩ hs2 _
    subst hsl; subst hcap; subst hbuf
    have hexEq : exL = exH.map (fun p => (embCap p.1, p.2)) := by
      have aux : ∀ {lH : List (Structures_A.cap × CslotPtr)} {lL : List (Cap × CslotPtr)},
          ListRel (ProdRel (FunRel embCap) Eq) lH lL → lL = lH.map (fun p => (embCap p.1, p.2)) := by
        intro lH lL h
        induction h with
        | nil => rfl
        | cons hd _ ih =>
          rcases hd with ⟨h1, h2⟩
          exact congrArg₂ List.cons (Prod.ext h1 h2.symm) ih
      exact aux hex
    subst hexEq
    refine (mrele_bindE (mrele_liftE (getMrs_equiv sH.cur_thread bufH infoH))
      fun argsH argsL hargs => ?_) s2H s2L hs2
    subst hargs
    exact patched_decodeInvocation_equiv hc hop firstPhase infoH.mi_label argsH cptr slH capH exH bufH
  · intro _ eH _ s3H s3L hs3 _ _
    exact (mrel_when Iff.rfl fun _ => by
      rw [msgFromSyscallError_eq]
      exact patched_replyFromKernel_equiv sH.cur_thread _) s3H s3L hs3
  · rintro ⟨slH, capH, exH, bufH⟩ opH opL s2H s3H s3L hopEq hs3 hmP1 hmP2
    subst hopEq
    refine mrelStep_kbindE_mem
      (withoutPreemption_step_equiv (setThreadState_equiv sH.cur_thread .Restart s3H s3L hs3))
      fun _ s4H s4L hs4 hm4 => ?_
    have hm4' : ((), s4H) ∈ (KHeap_A.set_thread_state sH.cur_thread .Restart s3H).1 := by
      simp only [Exceptions_A.without_preemption, holLiftE, holLiftM, holBind, holReturn,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm4
      rcases hm4 with ⟨⟨r0, s0⟩, hm, _, hs0eq⟩
      cases r0; subst hs0eq
      exact hm
    have hperfSafe : PerformInvSafe opH s4H :=
      hsafe infoH s1H hm1' slH capH exH bufH s2H hmP1 opH s3H hmP2 s4H hm4'
    refine mrelStep_bindE_mem
      (patched_performInvocation_equiv hc hop blocking calling canDonate opH hs4 hperfSafe)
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

def handle_yield_p : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holGets Structures_A.abstract_state_ext.cur_sc) fun cur_sc =>
    holBind (KHeap_A.get_sched_context cur_sc) fun sc =>
      holBind (holGets Structures_A.abstract_state_ext.consumed_time) fun consumed =>
        holBind (KHeap_A.get_refill_head cur_sc) fun head =>
          holBind (charge_budget_p head.r_amount false) (holKBind
            (KHeap_A.update_sched_context cur_sc
              (Structures_A.sched_context.sc_consumed_update (fun _ => HolAdd.addVal sc.sc_consumed consumed))))

def HandleYieldSafe (sH : Structures_A.state ZH) : Prop :=
  ∀ head s1, (head, s1) ∈ (KHeap_A.get_refill_head sH.cur_sc sH).1 →
    ChargeBudgetSafe head.r_amount s1

theorem patched_handleYield_equiv (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : HandleYieldSafe sH) :
    MRelStep SR Eq (handle_yield_p sH) (Fl4SpecA64.handleYield sL) := by
  unfold handle_yield_p Fl4SpecA64.handleYield
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curSc_eq.symm) sH sL hs)
    fun scPtrH scPtrL hsp s1H s1L hs1 hm1 => ?_
  subst hsp
  obtain ⟨hsp', hs1eq⟩ := holGets_mem _ sH s1H scPtrH hm1
  subst hsp'; subst s1H
  refine mrelStep_bind_mem (getSchedContext_equiv sH.cur_sc sH s1L hs1)
    fun scH scL hsc s2H s2L hs2 hm2 => ?_
  subst hsc
  have hs2eq : s2H = sH := by
    unfold KHeap_A.get_sched_context KHeap_A.get_object at hm2
    simp only [holBind, holFunApp, holGetsThe, Set.mem_ofPred_eq] at hm2
    rcases hm2 with ⟨⟨ko, s'⟩, hget, hrest⟩
    cases hro : KHeap_A.read_object sH.cur_sc sH with
    | none => simp [holAssertOpt, hro, holFail, Set.mem_empty_iff_false] at hget
    | some k =>
      simp only [holAssertOpt, hro, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hget
      rcases hget with ⟨rfl, rfl⟩
      cases ko with
      | SchedContext sc n =>
        simp only [Structures_A.case_kernel_object, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hrest
        exact hrest.2
      | _ => simp [Structures_A.case_kernel_object, holFail, Set.mem_empty_iff_false] at hrest
  subst s2H
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.consumedTime_eq.symm) sH s2L hs2)
    fun cH cL hc s3H s3L hs3 hm3 => ?_
  subst hc
  obtain ⟨hc', hs3eq⟩ := holGets_mem _ sH s3H cH hm3
  subst hc'; subst s3H
  refine mrelStep_bind_mem (getRefillHead_equiv sH.cur_sc sH s3L hs3)
    fun hdH hdL hhd s4H s4L hs4 hm4 => ?_
  subst hhd
  refine mrelStep_bind (patched_chargeBudget_equiv hop hdH.r_amount false hs4 (hsafe hdH s4H hm4))
    fun _ _ _ s5H s5L hs5 => ?_
  have hupd : Fl4SpecA64.setScObjRef (Z := ZL) Fl4SpecA64.scConsumedUpdate sH.cur_sc
      ((embSchedContext scH).scConsumed + sH.consumed_time) =
      Fl4SpecA64.updateSchedContext (Z := ZL) sH.cur_sc
        (Fl4SpecA64.scConsumedUpdate (fun _ => (embSchedContext scH).scConsumed + sH.consumed_time)) := rfl
  rw [hupd]
  exact updateSchedContext_equiv (fun sc => by
    simp [Fl4SpecA64.scConsumedUpdate, Structures_A.sched_context.sc_consumed_update,
      embSchedContext, HolAdd.addVal]) sH.cur_sc s5H s5L hs5

def handle_send_p (bl : Bool) : HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  holBindE (holLiftE (Syscall_A.get_cap_reg Machine_A.cap_register)) fun cptr =>
    handle_invocation_p false bl false false cptr

def handle_call_p : HolNonDet (Structures_A.state ZH) (Sum Unit Unit) :=
  holBindE (holLiftE (Syscall_A.get_cap_reg Machine_A.cap_register)) fun cptr =>
    handle_invocation_p true true true false cptr

theorem patched_handleSend_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel) (bl : Bool)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : ∀ cptr s1, (cptr, s1) ∈ (Syscall_A.get_cap_reg Machine_A.cap_register sH).1 →
      HandleInvSafe false cptr s1) :
    MRelStep SR (SumExceptRel Eq Eq)
      (handle_send_p bl sH)
      (ExceptT.run (Fl4SpecA64.handleSend bl) sL) := by
  unfold handle_send_p Fl4SpecA64.handleSend
  rw [cap_register_eq]
  refine mrelStep_bindE_mem (mrelStep_liftE (getCapReg_equiv Machine_A.cap_register sH sL hs))
    fun cH cL hc' s1H s1L hs1 hm1 => ?_
  subst hc'
  have hm1' : (cH, s1H) ∈ (Syscall_A.get_cap_reg Machine_A.cap_register sH).1 := by
    simp only [holLiftE, holLiftM, holBind, holReturn, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hm1
    rcases hm1 with ⟨⟨r0, s0⟩, hm, rfl, rfl⟩
    exact hm
  exact patched_handleInvocation_equiv hc hop false bl false false cH hs1 (hsafe cH s1H hm1')

theorem patched_handleCall_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : ∀ cptr s1, (cptr, s1) ∈ (Syscall_A.get_cap_reg Machine_A.cap_register sH).1 →
      HandleInvSafe false cptr s1) :
    MRelStep SR (SumExceptRel Eq Eq)
      (handle_call_p sH)
      (ExceptT.run Fl4SpecA64.handleCall sL) := by
  unfold handle_call_p Fl4SpecA64.handleCall
  rw [cap_register_eq]
  refine mrelStep_bindE_mem (mrelStep_liftE (getCapReg_equiv Machine_A.cap_register sH sL hs))
    fun cH cL hc' s1H s1L hs1 hm1 => ?_
  subst hc'
  have hm1' : (cH, s1H) ∈ (Syscall_A.get_cap_reg Machine_A.cap_register sH).1 := by
    simp only [holLiftE, holLiftM, holBind, holReturn, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hm1
    rcases hm1 with ⟨⟨r0, s0⟩, hm, rfl, rfl⟩
    exact hm
  exact patched_handleInvocation_equiv hc hop true true true false cH hs1 (hsafe cH s1H hm1')

/-! ## `Syscall_A`: `lookup_reply` & `handle_recv` -/

def lookup_reply_p : HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.fault Structures_A.cap) :=
  holBindE (holLiftE (Syscall_A.get_cap_reg MachineTypes.replyRegister)) fun cref =>
    holBindE (holLiftE (holGets Structures_A.abstract_state_ext.cur_thread)) fun ct =>
      holBindE (Exceptions_A.cap_fault_on_failure (holOfBl (w := 64) cref) true (lookup_cap_p ct cref)) fun cap =>
        if Structures_A.is_reply_cap cap = true then holReturnOk cap
        else holThrowError (.CapFault (holOfBl (w := 64) cref) true (.MissingCapability 0))

theorem patched_lookupReply_equiv :
    MRelE SR (FunRel embFault) (FunRel embCap)
      lookup_reply_p Fl4SpecA64.lookupReply := by
  unfold lookup_reply_p Fl4SpecA64.lookupReply
  rw [replyRegister_eq]
  refine mrele_bindE (mrele_liftE (getCapReg_equiv MachineTypes.replyRegister)) fun crH crL hcr => ?_
  subst hcr
  refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun _ _ hs => hs.curThread_eq.symm))
    fun ctH ctL hct => ?_
  subst hct
  refine mrele_bindE (capFaultOnFailure_equiv (holOfBl (w := 64) crH) true
    (patched_lookupCap_equiv ctH crH)) fun cH cL hc => ?_
  subst hc
  exact mrele_if (by rw [isReplyCap_eq]) (fun _ => mrele_returnOk rfl) (fun _ => mrele_throwError rfl)

def handle_recv_p (is_blocking can_reply : Bool) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holGets Structures_A.abstract_state_ext.cur_thread) fun thread =>
    holBind (holLiftM Machine_A.data_to_cptr (KHeap_A.as_user thread (MachineOps.getRegister Machine_A.cap_register))) fun ep_cptr =>
      holCatch
        (holBindE (Exceptions_A.cap_fault_on_failure (holOfBl (w := 64) ep_cptr) true (lookup_cap_p thread ep_cptr)) fun ep_cap =>
          let flt : HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.fault Unit) :=
            holThrowError (.CapFault (holOfBl (w := 64) ep_cptr) true (.MissingCapability 0))
          match ep_cap with
          | .EndpointCap _ref _badge rights =>
            if holMember CapRights_A.AllowRecv rights = true then
              holBindE (if can_reply then lookup_reply_p else holReturnOk .NullCap) fun reply_cap =>
                holLiftE (receive_ipc_p thread ep_cap is_blocking reply_cap)
            else flt
          | .NotificationCap ref _badge rights =>
            if holMember CapRights_A.AllowRecv rights = true then
              holBindE (holLiftE (KHeap_A.get_sk_obj_ref Structures_A.kernel_object.Notification
                  Structures_A.notification_ext.ntfn_bound_tcb ref)) fun boundTCB =>
                if holDisj (holEq boundTCB (some thread)) (holEq boundTCB none) = true then
                  holLiftE (Ipc_A.receive_signal thread ep_cap is_blocking)
                else flt
            else flt
          | _ => flt)
        (handle_fault_p thread)

/-- State-indexed, run-guarded safety predicate for `handle_recv_p`. -/
def HandleRecvSafe (isBlocking canReply : Bool) (sH : Structures_A.state ZH) : Prop :=
  ∀ epCptr s1, (epCptr, s1) ∈ (holLiftM Machine_A.data_to_cptr
      (KHeap_A.as_user sH.cur_thread (MachineOps.getRegister Machine_A.cap_register)) sH).1 →
    ∀ ref badge rights s2,
      (Sum.inr (.EndpointCap ref badge rights), s2) ∈
        (Exceptions_A.cap_fault_on_failure (holOfBl (w := 64) epCptr) true
          (lookup_cap_p sH.cur_thread epCptr) s1).1 →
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
      (Fl4SpecA64.handleRecv isBlocking canReply sL) := by
  unfold handle_recv_p Fl4SpecA64.handleRecv
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm) sH sL hs)
    fun tH tL ht s0H s0L hs0 hm0 => ?_; subst ht
  obtain ⟨htEq, hs0eq⟩ := holGets_mem _ sH s0H tH hm0; subst htEq; subst s0H
  have hreg : MRel SR Eq
      (holLiftM Machine_A.data_to_cptr (KHeap_A.as_user sH.cur_thread (MachineOps.getRegister Machine_A.cap_register)))
      (NonDet.liftM Fl4SpecA64.dataToCptr (Fl4SpecA64.asUser sH.cur_thread (Fl4SpecA64.getRegister Fl4SpecA64.cap_register))) := by
    rw [cap_register_eq]
    unfold holLiftM NonDet.liftM
    exact mrel_bind (asUser_equiv (getRegister_equiv Machine_A.cap_register) sH.cur_thread) fun dH dL hd => by
      subst hd; exact mrel_return rfl
  refine mrelStep_bind_mem (hreg sH s0L hs0) fun epH epL hep s1H s1L hs1 hm1 => ?_; subst hep
  refine mrelStep_catch (Re := FunRel embFault) ?_
    (fun fH fL hf sF1 sF2 hsF => by subst hf; exact patched_handleFault_equiv hop sH.cur_thread fH sF1 sF2 hsF)
  refine mrelStep_bindE_mem (capFaultOnFailure_equiv (holOfBl (w := 64) epH) true
    (patched_lookupCap_equiv sH.cur_thread epH) s1H s1L hs1) fun capH capL hcap s2H s2L hs2 hm2 => ?_
  subst hcap
  cases capH with
  | EndpointCap ref badge rights =>
    dsimp only [embCap]
    have hrecv : holMember CapRights_A.AllowRecv rights = true ↔
        Fl4SpecA64.AllowRecv ∈ embRightsSet rights := by
      rw [holMember_eq_true, AllowRecv_eq, embRightsSet_mem]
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
        Fl4SpecA64.AllowRecv ∈ embRightsSet rights := by
      rw [holMember_eq_true, AllowRecv_eq, embRightsSet_mem]
    by_cases hR : holMember CapRights_A.AllowRecv rights = true
    · have hRL := hrecv.mp hR
      simp only [hR, hRL, ↓reduceIte]
      refine mrelStep_bindE_mem
        (mrelStep_liftE (getNtfnObjRef_equiv (fH := Structures_A.notification_ext.ntfn_bound_tcb)
          (fL := Notification.ntfnBoundTcb) (fun _ => rfl) ref s2H s2L hs2))
        fun btH btL hbt s3H s3L hs3 _ => ?_
      subst hbt
      by_cases hbtC : holDisj (holEq btH (some sH.cur_thread)) (holEq btH none) = true
      · have hbtL : btH = some sH.cur_thread ∨ btH = none := by
          simpa [holDisj_eq_true, holEq_eq_true] using hbtC
        simp only [hbtC, hbtL, ↓reduceIte]
        exact mrelStep_liftE (receiveSignal_equiv hop sH.cur_thread (.NotificationCap ref badge rights) isBlocking s3H s3L hs3)
      · have hbtF : holDisj (holEq btH (some sH.cur_thread)) (holEq btH none) = false :=
          Bool.eq_false_iff.mpr hbtC
        have hbtLF : ¬(btH = some sH.cur_thread ∨ btH = none) := by
          simpa [holDisj_eq_true, holEq_eq_true] using hbtC
        simp only [hbtF, hbtLF, Bool.false_eq_true, ↓reduceIte]
        exact mrele_throwError (Re := FunRel embFault) rfl s3H s3L hs3
    · have hRF : holMember CapRights_A.AllowRecv rights = false := Bool.eq_false_iff.mpr hR
      have hRLF := mt hrecv.mpr hR
      simp only [hRF, hRLF, Bool.false_eq_true, ↓reduceIte]
      exact mrele_throwError (Re := FunRel embFault) rfl s2H s2L hs2
  | _ =>
    dsimp only [embCap]
    exact mrele_throwError (Re := FunRel embFault) rfl s2H s2L hs2

/-! ## `Syscall_A`: `handle_event`, `preemption_path`, and `call_kernel` -/

def handle_event_p : Event_H.event → HolNonDet (Structures_A.state ZH) (Sum Unit Unit)
  | .SyscallEvent call =>
    holBindE (holLiftE KHeap_A.update_time_stamp) (holKBind
      (holBindE (holLiftE check_budget_restart_p) fun restart =>
        holWhenE restart
          (match call with
          | .SysCall => handle_call_p
          | .SysReplyRecv =>
            holBindE (Exceptions_A.without_preemption (Syscall_A.get_cap_reg MachineTypes.replyRegister)) fun reply_cptr =>
              holBindE (handle_invocation_p false false true true reply_cptr) (holKBind
                (Exceptions_A.without_preemption (handle_recv_p true true)))
          | .SysNBSendRecv =>
            holBindE (Exceptions_A.without_preemption (Syscall_A.get_cap_reg MachineTypes.nbsendRecvDest)) fun dest =>
              holBindE (handle_invocation_p false false true true dest) (holKBind
                (Exceptions_A.without_preemption (handle_recv_p true true)))
          | .SysNBSendWait =>
            holBindE (Exceptions_A.without_preemption (Syscall_A.get_cap_reg MachineTypes.replyRegister)) fun reply_cptr =>
              holBindE (handle_invocation_p false false true true reply_cptr) (holKBind
                (Exceptions_A.without_preemption (handle_recv_p true false)))
          | .SysSend => handle_send_p true
          | .SysNBSend => handle_send_p false
          | .SysRecv => Exceptions_A.without_preemption (handle_recv_p true true)
          | .SysYield => Exceptions_A.without_preemption handle_yield_p
          | .SysNBRecv => Exceptions_A.without_preemption (handle_recv_p false true)
          | .SysWait => Exceptions_A.without_preemption (handle_recv_p true false)
          | .SysNBWait => Exceptions_A.without_preemption (handle_recv_p false false))))
  | .UnknownSyscall n =>
    Exceptions_A.without_preemption
      (holBind KHeap_A.update_time_stamp (holKBind
        (holBind check_budget_restart_p fun restart =>
          holWhen restart
            (holBind (holGets Structures_A.abstract_state_ext.cur_thread) fun thread =>
              handle_fault_p thread (.UnknownSyscallException (holOfNat n))))))
  | .UserLevelFault w1 w2 =>
    Exceptions_A.without_preemption
      (holBind KHeap_A.update_time_stamp (holKBind
        (holBind check_budget_restart_p fun restart =>
          holWhen restart
            (holBind (holGets Structures_A.abstract_state_ext.cur_thread) fun thread =>
              handle_fault_p thread
                (.UserException (holWordAnd w1 (holWordMask (w := 64) 32))
                  (holWordAnd w2 (holWordMask (w := 64) 28)))))))
  | .Interrupt =>
    Exceptions_A.without_preemption
      (holBind KHeap_A.update_time_stamp (holKBind
        (holBind check_budget_p (holKBind (maybe_handle_interrupt_p false)))))
  | .VMFaultEvent fault_type =>
    Exceptions_A.without_preemption
      (holBind KHeap_A.update_time_stamp (holKBind
        (holBind check_budget_restart_p fun restart =>
          holWhen restart
            (holBind (holGets Structures_A.abstract_state_ext.cur_thread) fun thread =>
              holCatch (ArchVSpace_A.handle_vm_fault thread fault_type) (handle_fault_p thread)))))
  | .HypervisorEvent hypfault_type =>
    Exceptions_A.without_preemption
      (holBind KHeap_A.update_time_stamp (holKBind
        (holBind check_budget_restart_p fun restart =>
          holWhen restart
            (holBind (holGets Structures_A.abstract_state_ext.cur_thread) fun thread =>
              handle_hypervisor_fault_p thread hypfault_type))))

/-- State-indexed, run-guarded safety predicate for `handle_event_p` from state `sH`. -/
def HandleEventSafe (ev : Event_H.event) (sH : Structures_A.state ZH) : Prop :=
  (∀ s1, ((), s1) ∈ (KHeap_A.update_time_stamp sH).1 → ChargeBudgetSafe s1.consumed_time s1) ∧
  match ev with
  | .SyscallEvent call =>
    ∀ s1, ((), s1) ∈ (KHeap_A.update_time_stamp sH).1 →
      ∀ s2, (true, s2) ∈ (check_budget_restart_p s1).1 →
        match call with
        | .SysSend | .SysNBSend | .SysCall =>
          ∀ cptr s3, (cptr, s3) ∈ (Syscall_A.get_cap_reg Machine_A.cap_register s2).1 →
            HandleInvSafe false cptr s3
        | .SysReplyRecv =>
          ∀ cptr s3, (cptr, s3) ∈ (Syscall_A.get_cap_reg MachineTypes.replyRegister s2).1 →
            HandleInvSafe true cptr s3 ∧
            ∀ s4, (Sum.inr (), s4) ∈ (handle_invocation_p false false true true cptr s3).1 →
              HandleRecvSafe true true s4
        | .SysNBSendWait =>
          ∀ cptr s3, (cptr, s3) ∈ (Syscall_A.get_cap_reg MachineTypes.replyRegister s2).1 →
            HandleInvSafe true cptr s3 ∧
            ∀ s4, (Sum.inr (), s4) ∈ (handle_invocation_p false false true true cptr s3).1 →
              HandleRecvSafe true false s4
        | .SysNBSendRecv =>
          ∀ cptr s3, (cptr, s3) ∈ (Syscall_A.get_cap_reg MachineTypes.nbsendRecvDest s2).1 →
            HandleInvSafe true cptr s3 ∧
            ∀ s4, (Sum.inr (), s4) ∈ (handle_invocation_p false false true true cptr s3).1 →
              HandleRecvSafe true true s4
        | .SysYield => HandleYieldSafe s2
        | .SysRecv => HandleRecvSafe true true s2
        | .SysNBRecv => HandleRecvSafe false true s2
        | .SysWait => HandleRecvSafe true false s2
        | .SysNBWait => HandleRecvSafe false false s2
  | _ => True

theorem patched_handleEvent_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (ev : Event_H.event)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : HandleEventSafe ev sH) :
    MRelStep SR (SumExceptRel Eq Eq)
      (handle_event_p ev sH)
      (ExceptT.run (Fl4SpecA64.handleEvent (embEvent ev)) sL) := by
  rcases hsafe with ⟨hcbAll, hcallSafe⟩
  cases ev with
  | SyscallEvent call =>
    unfold handle_event_p Fl4SpecA64.handleEvent
    simp only [embEvent]
    refine mrelStep_kbindE_mem (mrelStep_liftE (updateTimeStamp_equiv hc hop sH sL hs))
      fun _ s1H s1L hs1 hm1 => ?_
    have hm1' : ((), s1H) ∈ (KHeap_A.update_time_stamp sH).1 := by
      simp only [holLiftE, holLiftM, holBind, holReturn, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, Prod.mk.injEq] at hm1
      rcases hm1 with ⟨⟨r0, s0⟩, hm, _, hs0eq⟩
      cases r0; subst hs0eq
      exact hm
    refine mrelStep_bindE_mem
      (mrelStep_liftE (patched_checkBudgetRestart_equiv hc hop hs1 (hcbAll s1H hm1')))
      fun rH rL hr s2H s2L hs2 hm2 => ?_
    subst hr
    refine mrelStep_whenE Iff.rfl hs2 fun hrTrue => ?_
    subst hrTrue
    have hm2' : (true, s2H) ∈ (check_budget_restart_p s1H).1 := by
      simp only [holLiftE, holLiftM, holBind, holReturn, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hm2
      rcases hm2 with ⟨⟨r0, s0⟩, hm, rfl, rfl⟩
      exact hm
    have hc2 := hcallSafe s1H hm1' s2H hm2'
    cases call with
    | SysSend =>
      simp only [embSyscall]
      exact patched_handleSend_equiv hc hop true hs2 hc2
    | SysNBSend =>
      simp only [embSyscall]
      exact patched_handleSend_equiv hc hop false hs2 hc2
    | SysCall =>
      simp only [embSyscall]
      exact patched_handleCall_equiv hc hop hs2 hc2
    | SysRecv =>
      simp only [embSyscall]
      exact withoutPreemption_step_equiv (patched_handleRecv_equiv hop true true hs2 hc2)
    | SysYield =>
      simp only [embSyscall]
      exact withoutPreemption_step_equiv (patched_handleYield_equiv hop hs2 hc2)
    | SysReplyRecv =>
      simp only [embSyscall]
      rw [replyRegister_eq]
      refine mrelStep_bindE_mem
        (withoutPreemption_step_equiv (getCapReg_equiv MachineTypes.replyRegister s2H s2L hs2))
        fun cH cL hc' s3H s3L hs3 hm3 => ?_
      subst hc'
      have hm3' : (cH, s3H) ∈ (Syscall_A.get_cap_reg MachineTypes.replyRegister s2H).1 := by
        simp only [Exceptions_A.without_preemption, holLiftE, holLiftM, holBind, holReturn,
          Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hm3
        rcases hm3 with ⟨⟨r0, s0⟩, hm, rfl, rfl⟩; exact hm
      obtain ⟨hinv, hrecv⟩ := hc2 cH s3H hm3'
      refine mrelStep_kbindE_mem
        (patched_handleInvocation_equiv hc hop false false true true cH hs3 hinv)
        fun _ s4H s4L hs4 hm4 => ?_
      exact withoutPreemption_step_equiv (patched_handleRecv_equiv hop true true hs4 (hrecv s4H hm4))
    | SysNBSendRecv =>
      simp only [embSyscall]
      rw [nbsendRecvDest_eq]
      refine mrelStep_bindE_mem
        (withoutPreemption_step_equiv (getCapReg_equiv MachineTypes.nbsendRecvDest s2H s2L hs2))
        fun cH cL hc' s3H s3L hs3 hm3 => ?_
      subst hc'
      have hm3' : (cH, s3H) ∈ (Syscall_A.get_cap_reg MachineTypes.nbsendRecvDest s2H).1 := by
        simp only [Exceptions_A.without_preemption, holLiftE, holLiftM, holBind, holReturn,
          Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hm3
        rcases hm3 with ⟨⟨r0, s0⟩, hm, rfl, rfl⟩; exact hm
      obtain ⟨hinv, hrecv⟩ := hc2 cH s3H hm3'
      refine mrelStep_kbindE_mem
        (patched_handleInvocation_equiv hc hop false false true true cH hs3 hinv)
        fun _ s4H s4L hs4 hm4 => ?_
      exact withoutPreemption_step_equiv (patched_handleRecv_equiv hop true true hs4 (hrecv s4H hm4))
    | SysNBSendWait =>
      simp only [embSyscall]
      rw [replyRegister_eq]
      refine mrelStep_bindE_mem
        (withoutPreemption_step_equiv (getCapReg_equiv MachineTypes.replyRegister s2H s2L hs2))
        fun cH cL hc' s3H s3L hs3 hm3 => ?_
      subst hc'
      have hm3' : (cH, s3H) ∈ (Syscall_A.get_cap_reg MachineTypes.replyRegister s2H).1 := by
        simp only [Exceptions_A.without_preemption, holLiftE, holLiftM, holBind, holReturn,
          Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq] at hm3
        rcases hm3 with ⟨⟨r0, s0⟩, hm, rfl, rfl⟩; exact hm
      obtain ⟨hinv, hrecv⟩ := hc2 cH s3H hm3'
      refine mrelStep_kbindE_mem
        (patched_handleInvocation_equiv hc hop false false true true cH hs3 hinv)
        fun _ s4H s4L hs4 hm4 => ?_
      exact withoutPreemption_step_equiv (patched_handleRecv_equiv hop true false hs4 (hrecv s4H hm4))
    | SysWait =>
      simp only [embSyscall]
      exact withoutPreemption_step_equiv (patched_handleRecv_equiv hop true false hs2 hc2)
    | SysNBWait =>
      simp only [embSyscall]
      exact withoutPreemption_step_equiv (patched_handleRecv_equiv hop false false hs2 hc2)
    | SysNBRecv =>
      simp only [embSyscall]
      exact withoutPreemption_step_equiv (patched_handleRecv_equiv hop false true hs2 hc2)
  | UnknownSyscall n =>
    unfold handle_event_p Fl4SpecA64.handleEvent
    simp only [embEvent]
    refine withoutPreemption_step_equiv ?_
    refine mrelStep_bind_mem (updateTimeStamp_equiv hc hop sH sL hs) fun _ _ _ s1H s1L hs1 hm1 => ?_
    refine mrelStep_bind (patched_checkBudgetRestart_equiv hc hop hs1 (hcbAll s1H hm1))
      fun rH rL hr s2H s2L hs2 => ?_
    subst hr
    refine mrelStep_when Iff.rfl hs2 fun _ => ?_
    exact (mrel_bind (mrel_gets (Ra := Eq) fun _ _ h => h.curThread_eq.symm) fun tH tL ht => by
      subst ht; exact patched_handleFault_equiv hop tH (.UnknownSyscallException (holOfNat n))) s2H s2L hs2
  | UserLevelFault w1 w2 =>
    unfold handle_event_p Fl4SpecA64.handleEvent
    simp only [embEvent]
    refine withoutPreemption_step_equiv ?_
    refine mrelStep_bind_mem (updateTimeStamp_equiv hc hop sH sL hs) fun _ _ _ s1H s1L hs1 hm1 => ?_
    refine mrelStep_bind (patched_checkBudgetRestart_equiv hc hop hs1 (hcbAll s1H hm1))
      fun rH rL hr s2H s2L hs2 => ?_
    subst hr
    refine mrelStep_when Iff.rfl hs2 fun _ => ?_
    exact (mrel_bind (mrel_gets (Ra := Eq) fun _ _ h => h.curThread_eq.symm) fun tH tL ht => by
      subst ht; exact patched_handleFault_equiv hop tH _) s2H s2L hs2
  | Interrupt =>
    unfold handle_event_p Fl4SpecA64.handleEvent
    simp only [embEvent]
    refine withoutPreemption_step_equiv ?_
    refine mrelStep_bind_mem (updateTimeStamp_equiv hc hop sH sL hs) fun _ _ _ s1H s1L hs1 hm1 => ?_
    refine mrelStep_bind (patched_checkBudget_equiv hc hop hs1 (hcbAll s1H hm1))
      fun _ _ _ s2H s2L hs2 => ?_
    exact patched_maybeHandleInterrupt_equiv hop hc false s2H s2L hs2
  | VMFaultEvent ft =>
    unfold handle_event_p Fl4SpecA64.handleEvent
    simp only [embEvent]
    refine withoutPreemption_step_equiv ?_
    refine mrelStep_bind_mem (updateTimeStamp_equiv hc hop sH sL hs) fun _ _ _ s1H s1L hs1 hm1 => ?_
    refine mrelStep_bind (patched_checkBudgetRestart_equiv hc hop hs1 (hcbAll s1H hm1))
      fun rH rL hr s2H s2L hs2 => ?_
    subst hr
    refine mrelStep_when Iff.rfl hs2 fun _ => ?_
    refine (mrel_bind (mrel_gets (Ra := Eq) fun _ _ h => h.curThread_eq.symm) fun tH tL ht => ?_) s2H s2L hs2
    subst ht
    exact mrele_catch (handleVmFault_equiv hop tH ft) fun fH fL hf => by
      subst hf; exact patched_handleFault_equiv hop tH fH
  | HypervisorEvent hft =>
    unfold handle_event_p Fl4SpecA64.handleEvent
    simp only [embEvent]
    refine withoutPreemption_step_equiv ?_
    refine mrelStep_bind_mem (updateTimeStamp_equiv hc hop sH sL hs) fun _ _ _ s1H s1L hs1 hm1 => ?_
    refine mrelStep_bind (patched_checkBudgetRestart_equiv hc hop hs1 (hcbAll s1H hm1))
      fun rH rL hr s2H s2L hs2 => ?_
    subst hr
    refine mrelStep_when Iff.rfl hs2 fun _ => ?_
    exact (mrel_bind (mrel_gets (Ra := Eq) fun _ _ h => h.curThread_eq.symm) fun tH tL ht => by
      subst ht; exact patched_handleHypervisorFault_equiv hop tH hft) s2H s2L hs2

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
        (holKBind (maybe_handle_interrupt_p true))

private theorem holBind_return {σ α β : Type} (x : α) (f : α → HolNonDet σ β) (s : σ) :
    holBind (holReturn x) f s = f x s := by
  apply Prod.ext
  · ext p
    simp only [holBind, holReturn, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, s'⟩, h, hp⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact hp
    · intro hp
      exact ⟨(x, s), rfl, hp⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [holBind, holReturn, Set.mem_singleton_iff, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨⟨a, s'⟩, heq, hf⟩)
      · cases h
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hf
    · intro hf
      exact Or.inr ⟨(x, s), rfl, hf⟩

private theorem holBind_assoc {σ α β γ : Type} (m : HolNonDet σ α) (f : α → HolNonDet σ β)
    (g : β → HolNonDet σ γ) (s : σ) :
    holBind (holBind m f) g s = holBind m (fun a => holBind (f a) g) s := by
  apply Prod.ext
  · ext p
    simp only [holBind, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨b, s2⟩, ⟨⟨a, s1⟩, hm, hf⟩, hg⟩
      exact ⟨(a, s1), hm, (b, s2), hf, hg⟩
    · rintro ⟨⟨a, s1⟩, hm, ⟨b, s2⟩, hf, hg⟩
      exact ⟨(b, s2), ⟨(a, s1), hm, hf⟩, hg⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [holBind, Set.mem_ofPred_eq, decide_eq_true_eq]
    constructor
    · rintro ((hm | ⟨⟨a, s1⟩, hm, hf⟩) | ⟨⟨b, s2⟩, ⟨⟨a, s1⟩, hm, hf⟩, hg⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨(a, s1), hm, Or.inl hf⟩
      · exact Or.inr ⟨(a, s1), hm, Or.inr ⟨(b, s2), hf, hg⟩⟩
    · rintro (hm | ⟨⟨a, s1⟩, hm, hf | ⟨⟨b, s2⟩, hf, hg⟩⟩)
      · exact Or.inl (Or.inl hm)
      · exact Or.inl (Or.inr ⟨(a, s1), hm, hf⟩)
      · exact Or.inr ⟨(b, s2), ⟨(a, s1), hm, hf⟩, hg⟩

theorem patched_preemptionPath_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hcb : ChargeBudgetSafe sH.consumed_time sH) :
    MRelStep SR Eq (preemption_path_p sH) (Fl4SpecA64.preemptionPath sL) := by
  unfold preemption_path_p Fl4SpecA64.preemptionPath
  refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curThread_eq.symm) sH sL hs)
    fun ctH ctL hct s1H s1L hs1 hm1 => ?_
  subst hct
  obtain ⟨hct', hs1eq⟩ := holGets_mem _ sH s1H ctH hm1
  subst hct'; subst s1H
  refine mrelStep_bind_mem
    (mrel_gets (fH := KHeap_A.schedulable sH.cur_thread)
      (fL := Fl4SpecA64.schedulable sH.cur_thread) (Ra := Eq)
      (fun _ _ h => (schedulable_eq h sH.cur_thread).symm) sH s1L hs1)
    fun scH scL hsc s2H s2L hs2 hm2 => ?_
  subst hsc
  obtain ⟨hsc', hs2eq⟩ := holGets_mem _ sH s2H scH hm2
  subst hsc'; subst s2H
  cases hsched : KHeap_A.schedulable sH.cur_thread sH with
  | true =>
    simp only [ite_true]
    rw [holBind_assoc]
    refine mrelStep_bind (patched_checkBudget_equiv hc hop hs2 hcb)
      fun _ _ _ s3H s3L hs3 => ?_
    simp only [holKBind]
    rw [holBind_return]
    exact patched_maybeHandleInterrupt_equiv hop hc true s3H s3L hs3
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [holBind_assoc]
    refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.curSc_eq.symm) sH s2L hs2)
      fun cscH cscL hcsc s3H s3L hs3 hm3 => ?_
    subst hcsc
    obtain ⟨hcsc', hs3eq⟩ := holGets_mem _ sH s3H cscH hm3
    subst hcsc'; subst s3H
    rw [holBind_assoc]
    refine mrelStep_bind_mem (getScActive_equiv sH.cur_sc sH s3L hs3)
      fun actH actL hact s4H s4L hs4 hm4 => ?_
    subst hact
    have hs4eq : s4H = sH := by
      unfold KHeap_A.get_sc_active at hm4
      simp only [holGetsThe] at hm4
      cases hra : KHeap_A.read_sc_active sH.cur_sc sH with
      | none => simp [holAssertOpt, hra, holFail, Set.mem_empty_iff_false] at hm4
      | some b =>
        simp only [holAssertOpt, hra, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm4
        exact hm4.2
    subst s4H
    cases actH with
    | true =>
      simp only [ite_true]
      rw [holBind_assoc]
      refine mrelStep_bind_mem (mrel_gets (Ra := Eq) (fun _ _ h => h.consumedTime_eq.symm) sH s4L hs4)
        fun conH conL hcon s5H s5L hs5 hm5 => ?_
      subst hcon
      obtain ⟨hcon', hs5eq⟩ := holGets_mem _ sH s5H conH hm5
      subst hcon'; subst s5H
      exact mrelStep_bind (patched_chargeBudget_equiv hop sH.consumed_time false hs5 hcb)
        fun _ _ _ s6H s6L hs6 => patched_maybeHandleInterrupt_equiv hop hc true s6H s6L hs6
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact mrelStep_bind ((mrel_modify fun _ _ h => { h with consumedTime_eq := rfl }) sH s4L hs4)
        fun _ _ _ s5H s5L hs5 => patched_maybeHandleInterrupt_equiv hop hc true s5H s5L hs5

/-- End-to-end patched `call_kernel` (composing the 6 documented `PORTING.md`
deltas isolated in `Patched` and upstream `Equiv.*` modules). -/
def call_kernel_p (ev : Event_H.event) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind
    (holHandleE (handle_event_p ev) (fun _ => Exceptions_A.without_preemption preemption_path_p))
    (holKBind (holBind Schedule_A.schedule (holKBind activate_thread_p)))

/-- Complete end-to-end side-condition predicate for `call_kernel_p ev` from
state `sH` (every intermediate state is strictly run-guarded):
1. `HandleEventSafe ev sH` (`ChargeBudgetSafe` after `update_time_stamp`, and
   `HandleInvSafe`/`HandleRecvSafe`/`HandleYieldSafe` for syscalls);
2. `ChargeBudgetSafe s1.consumed_time s1` on any preempted intermediate state `s1`;
3. `ScheduleSafe s2` on any post-event/post-preemption state `s2` entering `schedule`. -/
def CallKernelSafe (ev : Event_H.event) (sH : Structures_A.state ZH) : Prop :=
  HandleEventSafe ev sH ∧
  (∀ s1, (Sum.inl (), s1) ∈ (handle_event_p ev sH).1 → ChargeBudgetSafe s1.consumed_time s1) ∧
  (∀ r s2,
    (r, s2) ∈ (holHandleE (handle_event_p ev)
      (fun _ => Exceptions_A.without_preemption preemption_path_p) sH).1 →
    ScheduleSafe s2)

/-- **Top-level AArch64 MCS kernel entry-point equivalence**:
Under `ConfigRel`, `OpaqueRel RestRel`, `StateRel RestRel ser.exstRel`, and the
explicit well-formedness side conditions `CallKernelSafe ev sH`, patched l4v
`call_kernel_p ev` and `Fl4SpecA64.callKernel (embEvent ev)` are bisimilar
step-for-step (both reachable states and failure flags). -/
theorem patched_callKernel_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (ev : Event_H.event)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : CallKernelSafe ev sH) :
    MRelStep SR Eq
      (call_kernel_p ev sH)
      (Fl4SpecA64.callKernel (embEvent ev) sL) := by
  rcases hsafe with ⟨hevSafe, hpreSafe, hschedSafe⟩
  unfold call_kernel_p Fl4SpecA64.callKernel
  refine mrelStep_bind_mem
    (mrelStep_handleE_mem
      (patched_handleEvent_equiv hc hop ev hs hevSafe)
      fun _ _ _ s1H s1L hs1 hm1 =>
        withoutPreemption_step_equiv
          (patched_preemptionPath_equiv hc hop hs1 (hpreSafe s1H hm1)))
    fun rH rL _ s2H s2L hs2 hm2 => ?_
  refine mrelStep_bind
    (schedule_equiv hc hop hs2 (hschedSafe rH s2H hm2))
    fun _ _ _ s3H s3L hs3 =>
      patched_activateThread_equiv hop s3H s3L hs3

end
end
end L4vRefA64.Equiv.Syscall
