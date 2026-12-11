/-
FL4 difference (Fl4SpecA64/PORTING.md, "P3x"): **P3x Tier A, perform, untyped and the guest, budget and entry hooks**
(the x86 twin: `fl4PerformInvocationV_base`, `vmCheck_not_runningVM`, `vcpuDetach_noVirt`).

* **Perform** (`fl4PerformInvocation_spec`): the endpoint, notification, domain, scheduling-context and
  arch (l4v's) invocations are performed by the ported `perform_invocation`. The substituted ones
  (`PerformSubst`: untyped, TCB, CNode, Reply, IRQ, SchedControl, FL4's arch invocations) differ by
  B2 / B6 / B7 and the open kernel-level part (R7: `rec_del`'s fixed point).
* **Untyped** (`fl4InvokeUntypedA64_eq`): off a retype to `ArmVcpu`, `vcpu::init` does nothing.
* **Guest hooks**: `fl4VcpuCheck_noExt` (a thread not `runningVM`), `fl4BoundSchedGuard_noExt`,
  `fl4VgicMaint_noExt` and `fl4VppiEvent_noExt` (no bound VCPU: the interrupt entries of the guest do
  nothing, as l4v's with no current VCPU), `fl4ActivateState_eq` (the `runningVM` arm of the activation).

The ported modules are not changed.
-/
import Fl4SpecA64.Ext.P3xDecode
import Fl4SpecA64.Ext.Entry
import Fl4SpecA64.Ext.GuestTrap

namespace Fl4SpecA64

open scoped P3xLaws

open Fl4Spec

noncomputable section
open Classical

section
variable {Z : Type} [StateExt Z]

/-! ### Perform -/

/-- l4v's invocation as FL4's dispatcher has it (the IRQControl case, whose invocation type differs, is
`default`: Tier B6). -/
def Invocation.toFl4 : Invocation → Fl4Invocation
  | .invokeUntyped i => .invokeUntyped i
  | .invokeEndpoint ep b g gr => .invokeEndpoint ep b g gr
  | .invokeNotification n b => .invokeNotification n b
  | .invokeReply r g => .invokeReply r g
  | .invokeTCB i => .invokeTCB i
  | .invokeDomain i => .invokeDomain i
  | .invokeSchedContext i => .invokeSchedContext i
  | .invokeSchedControl i => .invokeSchedControl i
  | .invokeCNode i => .invokeCNode i
  | .invokeIRQControl _ => default
  | .invokeIRQHandler i => .invokeIRQHandler i
  | .invokeArchObject i => .invokeArchObject (.spec i)

/-- The invocations FL4's dispatcher performs with a substituted operation (module docstring). -/
def PerformSubst : Invocation → Prop
  | .invokeUntyped _ => True
  | .invokeReply _ _ => True
  | .invokeTCB _ => True
  | .invokeSchedControl _ => True
  | .invokeCNode _ => True
  | .invokeIRQControl _ => True
  | .invokeIRQHandler _ => True
  | _ => False

/-- **P3x, perform**: every invocation outside `PerformSubst` is performed by the ported code. -/
theorem fl4PerformInvocation_spec (block call canDonate : Bool) (i : Invocation) (h : ¬ PerformSubst i) :
    fl4PerformInvocation (Z := Z) block call canDonate i.toFl4 = performInvocation block call canDonate i := by
  cases i with
  | invokeUntyped _ => exact absurd trivial h
  | invokeReply _ _ => exact absurd trivial h
  | invokeTCB _ => exact absurd trivial h
  | invokeSchedControl _ => exact absurd trivial h
  | invokeCNode _ => exact absurd trivial h
  | invokeIRQControl _ => exact absurd trivial h
  | invokeIRQHandler _ => exact absurd trivial h
  | _ => rfl

/-! ### Untyped -/

/-- **P3x, retype**: off a retype to `ArmVcpu`, `vcpu::init` does nothing. -/
theorem fl4InvokeUntypedA64_eq (ui : UntypedInvocation)
    (h : ∀ srcSlot reset base retypeBase objSz slots isDevice,
      ui = .retype srcSlot reset base retypeBase (.archObject .vcpuObj) objSz slots isDevice → False) :
    fl4InvokeUntypedA64 (Z := Z) ui = fl4InvokeUntyped ui := by
  unfold fl4InvokeUntypedA64
  cases ui with
  | retype srcSlot reset base retypeBase newType objSz slots isDevice =>
    have hn : newType ≠ .archObject .vcpuObj := fun e => h _ _ _ _ _ _ _ (by rw [e])
    have hw : ∀ m : SMonad Z Unit, NonDet.when (newType = .archObject .vcpuObj) m = NonDet.pure () :=
      fun m => by unfold NonDet.when; exact if_neg hn
    simp only [hw]
    have hl : (NonDetE.liftE (NonDet.pure ()) : PMonad Z Unit) = pure () := by
      show (ExceptT.lift (pure () : NonDet (State Z) Unit) : PMonad Z Unit) = pure ()
      first | simp | (simp [ExceptT.lift]) | rfl
    simp only [NonDetE.liftE, ExceptT.lift] at hl ⊢
    first | (rw [hl]; first | simp | exact bind_pure_unit) | simp | exact bind_pure_unit

/-! ### Guest hooks -/

variable {σ : State Z}

/-- **`vcpu::check` of a thread that is not `runningVM`** does nothing (x86: `vmCheck_not_runningVM`). -/
theorem fl4VcpuCheck_not_runningVM {t : ObjRef} {tcb : Tcb} (hk : σ.kheap t = some (.tcb tcb))
    (hs : tcb.tcbState ≠ .ext .runningVM) : fl4VcpuCheck (Z := Z) t σ = ({((), σ)}, False) := by
  unfold fl4VcpuCheck
  rw [nd_bind_det (getThreadState t) _ σ tcb.tcbState (threadGet_det _ hk)]
  unfold NonDet.when
  rw [if_neg hs]
  rfl

/-- `get_tcb_queue` is a read. -/
theorem getTcbQueue_det (d : Domain) (p : Priority) :
    getTcbQueue (Z := Z) d p σ = ({(σ.readyQueues d p, σ)}, False) := by
  unfold getTcbQueue
  rw [nd_bind_det (NonDet.gets fun s : State Z => s.readyQueues) _ σ σ.readyQueues rfl]
  rfl

/-- Without a VCPU bound to the thread, the guards of FL4's interrupt entries fail. -/
theorem fl4BoundSchedGuard_noExt (hn : NoExtObjects σ) {ct : ObjRef} {tcb : Tcb}
    (hk : σ.kheap ct = some (.tcb tcb)) :
    fl4BoundSchedGuard (Z := Z) ct σ = ({((none, false), σ)}, False) := by
  unfold fl4BoundSchedGuard
  rw [nd_bind_det (archThreadGet ArchTcb.tcbVcpu ct) _ σ none (by
    rw [archThreadGet_det _ hk, hn.tcbNoVcpu ct tcb hk])]
  rw [nd_bind_det (threadGet Tcb.tcbDomain ct) _ σ tcb.tcbDomain (threadGet_det _ hk)]
  rw [nd_bind_det (threadGet Tcb.tcbPriority ct) _ σ tcb.tcbPriority (threadGet_det _ hk)]
  rw [nd_bind_det (getTcbQueue tcb.tcbDomain tcb.tcbPriority) _ σ
    (σ.readyQueues tcb.tcbDomain tcb.tcbPriority) (getTcbQueue_det _ _)]
  rw [nd_bind_det (NonDet.gets (schedulable ct)) _ σ (schedulable ct σ) rfl]
  simp [pure, NonDet.pure]

/-- **`vcpu::handle_vgic_maintenance` without a bound VCPU** does nothing. -/
theorem fl4VgicMaint_noExt (hn : NoExtObjects σ) (eisr : Word) (hct : ∃ tcb, σ.kheap σ.curThread = some (.tcb tcb)) :
    fl4VgicMaint (Z := Z) eisr σ = ({((), σ)}, False) := by
  obtain ⟨tcb, hk⟩ := hct
  unfold fl4VgicMaint
  rw [nd_bind_det (NonDet.gets fun s : State Z => s.curThread) _ σ σ.curThread rfl]
  rw [nd_bind_det _ _ σ _ (fl4BoundSchedGuard_noExt hn hk)]
  rfl

/-- **`vcpu::handle_vppi_event` without a bound VCPU** does nothing. -/
theorem fl4VppiEvent_noExt (hn : NoExtObjects σ) (irq : Word) (hct : ∃ tcb, σ.kheap σ.curThread = some (.tcb tcb)) :
    fl4VppiEvent (Z := Z) irq σ = ({((), σ)}, False) := by
  obtain ⟨tcb, hk⟩ := hct
  unfold fl4VppiEvent
  rw [nd_bind_det (NonDet.gets fun s : State Z => s.curThread) _ σ σ.curThread rfl]
  rw [nd_bind_det _ _ σ _ (fl4BoundSchedGuard_noExt hn hk)]
  rfl

/-- **The activation's `runningVM` arm**: on a thread that is not `runningVM`, FL4's dispatch on the thread
state is l4v's (`activate_thread` after its YieldTo completion). -/
theorem fl4ActivateState_eq {t : ObjRef} {tcb : Tcb} (hk : σ.kheap t = some (.tcb tcb))
    (hs : tcb.tcbState ≠ .ext .runningVM) :
    fl4ActivateState (Z := Z) t σ =
      (do let state ← getThreadState t
          match state with
          | .running => return ()
          | .restart => do
            let pc ← asUser t getRestartPC
            asUser t <| setNextPC pc
            setThreadState t .running
          | .idleThreadState => archActivateIdleThread t
          | _ => NonDet.fail : SMonad Z Unit) σ := by
  unfold fl4ActivateState
  rw [nd_bind_det (getThreadState t) _ σ tcb.tcbState (threadGet_det _ hk)]
  rw [nd_bind_det (getThreadState t) _ σ tcb.tcbState (threadGet_det _ hk)]
  cases hst : tcb.tcbState with
  | ext e => cases e; exact absurd hst hs
  | _ => rfl

end

end

end Fl4SpecA64
