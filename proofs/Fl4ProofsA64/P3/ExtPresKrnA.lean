/-
P3x (aarch64, W10-S5 V2, stage S4): **`NE` across the kernel entry** (the closing step of V2).

* `CapInsertOk` (S1's one instance hypothesis) is discharged from S2's `epc_capInsert`.
* The event arms that need no invocation: `handleRecv`, the user-fault, unknown-syscall, VM-fault, hypervisor and
  interrupt events, the budget-fault and preemption paths, `fl4Finish`.

Named premises: none beyond `NE σ`. No [J] / [P] / [W]. New module.
-/
import Fl4ProofsA64.P3.ExtPresVmA
import Fl4ProofsA64.P3.ExtPresCapA
import Fl4ProofsA64.P3.ExtPresTcbA
import Fl4ProofsA64.P3.ExtPresWit2A
import Fl4ProofsA64.P3.ExtPresRtA
import Fl4ProofsA64.P3.ExtPresArchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

instance epk_capInsertOk : CapInsertOk :=
  ⟨fun c s d h => haveI : NotExtC c := ⟨h⟩; epc_capInsert c s d⟩

/-! ## Receive, faults, preemption, finish -/

instance epk_receiveSignalBlocked (t n : ObjRef) (b : Bool) : PI NeR (receiveSignalBlocked (Z := Unit) t n b) :=
  ⟨by unfold receiveSignalBlocked; pi⟩
instance epk_receiveSignal (t : ObjRef) (c : Cap) (b : Bool) : PI NeR (receiveSignal (Z := Unit) t c b) :=
  ⟨by unfold receiveSignal; pi⟩

instance epk_handleRecv (b c : Bool) : PI NeR (handleRecv (Z := Unit) b c) :=
  ⟨by unfold handleRecv; epie⟩

instance epk_fl4SyscallFaultIP (t : ObjRef) : PI NeR (fl4SyscallFaultIP (Z := Unit) t) :=
  ⟨by unfold fl4SyscallFaultIP; pi⟩
instance epk_fl4BudgetFault (f : Fault) : PI NeR (fl4BudgetFault (Z := Unit) f) :=
  ⟨by unfold fl4BudgetFault; pi⟩
instance epk_fl4AcceptedIrqBody (s : SMonad Unit Unit) [PI NeR s] : PI NeR (fl4AcceptedIrqBody (Z := Unit) s) :=
  ⟨by unfold fl4AcceptedIrqBody; pi⟩
instance epk_fl4PreemptionPathIrq : PI NeR (fl4PreemptionPathIrq (Z := Unit)) :=
  ⟨by unfold fl4PreemptionPathIrq; pi⟩
instance epk_fl4PreemptionPath (s : SMonad Unit Unit) [PI NeR s] : PI NeR (fl4PreemptionPath (Z := Unit) s) :=
  ⟨by unfold fl4PreemptionPath; pi⟩
instance epk_fl4Finish (limit : Nat) (timer : State Unit → Fl4TimerView) : PI NeR (fl4Finish (Z := Unit) limit timer) :=
  ⟨by unfold fl4Finish; pi⟩

/-! ## The events that carry no invocation -/

set_option maxHeartbeats 4000000 in
instance epk_handleVmFault (t : ObjRef) (f : VMFaultType) : PIE NeR (handleVmFault (Z := Unit) t f) :=
  ⟨by cases f <;> unfold handleVmFault <;> epie⟩
instance epk_handleHypervisorFault (t : Word) (f : HypFaultType) : PI NeR (handleHypervisorFault (Z := Unit) t f) :=
  ⟨by cases f <;> unfold handleHypervisorFault <;> pi⟩

/-- The events other than a syscall (user fault, unknown syscall, interrupt, VM fault, hypervisor event). -/
theorem epk_event_other (rep : Bool) (ev : Event) (h : ∀ c, ev ≠ .syscallEvent c) :
    PresE NeR (fl4HandleEvent (Z := Unit) rep ev) := by
  cases ev with
  | syscallEvent c => exact absurd rfl (h c)
  | unknownSyscall n => unfold fl4HandleEvent; epie
  | userLevelFault a b => unfold fl4HandleEvent; epie
  | interrupt => unfold fl4HandleEvent; epie
  | vmFaultEvent f => unfold fl4HandleEvent; epie
  | hypervisorEvent f => unfold fl4HandleEvent; epie

/-- `fl4CallKernel` on an event that is not a syscall: the handler (with its preemption tail), the scheduler and the
activation each keep `NE`. -/
theorem epk_callKernel_other (limit : Nat) (timer : State Unit → Fl4TimerView) (rep : Bool) (ev : Event)
    (h : ∀ c, ev ≠ .syscallEvent c) : PresR NeR (fl4CallKernel (Z := Unit) limit timer rep ev) := by
  unfold fl4CallKernel
  refine PresR.bind (epv_PresE_handleE (epk_event_other rep ev h) (fun _ => PresE.lift PI.pres)) (fun _ => ?_)
  pi

/-- **No thread of an `NE` state runs a guest**: a guest exit (`fl4CallKernelRunExit`) cannot occur. -/
theorem epk_runExit_vac {σ : State Unit} (hN : NE σ)
    (hrun : ∃ tcb, σ.kheap σ.curThread = some (.tcb tcb) ∧ tcb.tcbState = .ext .runningVM) : False := by
  obtain ⟨tcb, h1, h2⟩ := hrun
  exact ((hN.1 _ _ h1).2.2.2 tcb rfl).2.2 h2

/-- The kernel-entry bodies other than a syscall and a guest exit. -/
theorem epk_kOp_other (ev : KEventA) (h1 : ∀ n r c, ev ≠ .syscall n r c) (h2 : ∀ e op, ev ≠ .guest e op)
    (hs : ∀ irq s, ev = .interrupt irq s → PresR NeR s) : PresR NeR (kOpA ev) := by
  cases ev with
  | syscall n r c => exact absurd rfl (h1 n r c)
  | userException n c => unfold kOpA; pi
  | vmFault a e => unfold kOpA; pi
  | interrupt irq s =>
    haveI : PI NeR s := ⟨hs irq s rfl⟩
    unfold kOpA; pi
  | guest e op => exact absurd rfl (h2 e op)
  | unknownSyscall n f => unfold kOpA; pi

/-! ## FL4's own invocations -/

instance epk_notExt_frame (r : ObjRef) (R : CapRights) (sz : VMPageSize) (d : Bool) (m : Option (Asid × VSpaceRef)) :
    NotExtC (.archObjectCap (.frameCap r R sz d m)) := ⟨fun h => h⟩

theorem epk_invokeFl4Tcb (i : Fl4TcbInvocation) : PresE NeR (invokeFl4Tcb (Z := Unit) i) := by
  cases i <;> unfold invokeFl4Tcb <;> epie

theorem epk_invokeFl4IrqControl (i : Fl4IrqControlInvocation) : PresE NeR (invokeFl4IrqControl (Z := Unit) i) := by
  cases i with
  | spec i => exact epc_invokeIrqControl i
  | triggerCore irq d s tr cpu => unfold invokeFl4IrqControl; epie
  | msi irq d s dev ev cpu => unfold invokeFl4IrqControl; epie

theorem epk_performDeriveSubframe (iv : Fl4SubframeInvocation) : PresR NeR (performDeriveSubframe (Z := Unit) iv) := by
  unfold performDeriveSubframe; pi

/-! ## The budget prefix keeps the current thread's TCB (the retype gate carries from the entry to the decode) -/

/-- The heap and the current thread are kept. -/
def KhCt (σ σ' : State Unit) : Prop := σ'.kheap = σ.kheap ∧ σ'.curThread = σ.curThread

instance : PreO KhCt := ⟨fun _ => ⟨rfl, rfl⟩, fun h1 h2 => ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩⟩

theorem epk_ts_keep : PresR KhCt (fl4UpdateTimestamp (Z := Unit)) := by
  unfold fl4UpdateTimestamp
  refine PresR.bind ?_ (fun _ => ?_)
  · unfold doMachineOp
    exact PresR.bind (PresR.gets _) (fun _ => PresR.bind (PresR.selectF _)
      (fun _ => PresR.bind (PresR.modify _ (fun _ => ⟨rfl, rfl⟩)) (fun _ => PresR.pure _)))
  · exact PresR.modify _ (fun _ => ⟨rfl, rfl⟩)

theorem epk_getsThe_mem {α : Type} {f : State Unit → Option α} {σ : State Unit} {y : α × State Unit}
    (h : y ∈ ((NonDet.getsThe f : SMonad Unit α) σ).1) : y.2 = σ := by
  change y ∈ (NonDet.assertOpt (f σ) σ).1 at h
  cases hf : f σ with
  | none => rw [hf] at h; exact absurd h (Set.notMem_empty _)
  | some a => rw [hf] at h; exact (congrArg Prod.snd (show y = (a, σ) from h))

theorem epk_cb_true {σ : State Unit} {x : Bool × State Unit} (hx : x ∈ (fl4CheckBudget (Z := Unit) σ).1)
    (ht : x.1 = true) : x.2 = σ := by
  unfold fl4CheckBudget at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  have e1 : y1 = (σ.curSc, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, hx⟩ := hx
  have e2 : y2 = (σ.consumedTime, σ) := hy2
  subst e2
  obtain ⟨y3, hy3, hx⟩ := hx
  have e3 := epk_getsThe_mem hy3
  dsimp only at hx
  by_cases hs : y3.1 = true
  · rw [if_pos hs] at hx
    obtain ⟨y4, hy4, hx⟩ := hx
    have e4 : y4 = (isCurDomainExpired y3.2, y3.2) := hy4
    subst e4
    have e5 : x = (!isCurDomainExpired y3.2, y3.2) := hx
    rw [e5]
    exact e3
  · rw [if_neg hs] at hx
    obtain ⟨y4, hy4, hx⟩ := hx
    obtain ⟨y5, hy5, hx⟩ := hx
    have e5 : x = (false, y5.2) := hx
    rw [e5] at ht
    simp at ht

theorem epk_getThreadState_keep {t : ObjRef} {σ : State Unit} {y : ThreadState × State Unit}
    (h : y ∈ (getThreadState (Z := Unit) t σ).1) : y.2 = σ := by
  unfold getThreadState threadGet at h
  obtain ⟨z, hz, h⟩ := h
  have e := epk_getsThe_mem hz
  have e' : y = (z.1.tcbState, z.2) := h
  rw [e', e]

theorem epk_cbr_true {σ : State Unit} {x : Bool × State Unit} (hx : x ∈ (fl4CheckBudgetRestart (Z := Unit) σ).1)
    (ht : x.1 = true) : x.2 = σ := by
  unfold fl4CheckBudgetRestart at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  dsimp only at hx
  obtain ⟨y2, hy2, hx⟩ := hx
  have e2 : y2 = (y1.2.curThread, y1.2) := hy2
  subst e2
  obtain ⟨y3, hy3, hx⟩ := hx
  have e3 := epk_getThreadState_keep hy3
  obtain ⟨y4, hy4, hx⟩ := hx
  have e : x = (y1.1, y4.2) := hx
  have hres : y1.1 = true := by rw [e] at ht; exact ht
  have e1 := epk_cb_true hy1 hres
  unfold NonDet.when at hy4
  rw [if_neg (fun h => h.1 hres)] at hy4
  have e4 : y4 = ((), y3.2) := hy4
  rw [e, e4]
  simp only []
  rw [e3, e1]

theorem epk_budgetOk_true {σ σ1 : State Unit} (h : (true, σ1) ∈ (fl4BudgetOk (Z := Unit) σ).1) :
    σ1.kheap = σ.kheap ∧ σ1.curThread = σ.curThread := by
  unfold fl4BudgetOk at h
  obtain ⟨y, hy, h2⟩ := h
  have hk := epk_ts_keep σ y hy
  have e : σ1 = y.2 := epk_cbr_true h2 rfl
  rw [e]
  exact hk

/-! ## `fl4PerformInvocation` -/

instance epk_fl4FinishTcbReply (c : Bool) (w : List Data) : PI NeR (fl4FinishTcbReply (Z := Unit) c w) :=
  ⟨by unfold fl4FinishTcbReply; pi⟩

/-- The arch arm of the perform half: no VCPU or extension-VSpace invocation. -/
def epk_ArchOk : Fl4ArchInvocation → Prop
  | .extVSpace _ => False
  | .vcpu _ => False
  | _ => True

/-- **[S] scope of the perform half**: the invocations a decode from an `NE` state can produce (the decode carry,
`ExtPresDecA`, shows they are). -/
def epk_PerfOk : Fl4Invocation → Prop
  | .invokeUntyped i => epr_OffInv i
  | .invokeTCB i => ept_TcbOk i
  | .invokeSetHighVSpace _ => False
  | .invokeCNode i => epc_CnodeOk i
  | .invokeIRQHandler i => epc_IrqHandlerOk i
  | .invokeArchObject i => epk_ArchOk i
  | _ => True

/-- `fl4PerformInvocation` keeps `NE` on a performable invocation; the arch arm is the hypothesis `hA`. -/
theorem epk_perform_ne (block call canDonate : Bool) (inv : Fl4Invocation) (h : epk_PerfOk inv)
    (hA : ∀ i, inv = .invokeArchObject i → PresE NeR (fl4ArchPerformInvocation (Z := Unit) i)) :
    PresE NeR (fl4PerformInvocation (Z := Unit) block call canDonate inv) := by
  cases inv with
  | invokeUntyped i =>
    unfold fl4PerformInvocation
    exact PresE.bind (epr_fl4InvokeUntypedA64_ne i h) (fun _ => PresE.pure _)
  | invokeEndpoint ep b cg cgr => unfold fl4PerformInvocation; epie
  | invokeNotification n b => unfold fl4PerformInvocation; epie
  | invokeReply r g => unfold fl4PerformInvocation; epie
  | invokeTCB i =>
    have h' := ept_fl4InvokeTcb i h
    cases i with
    | readRegisters s sp n a =>
      unfold fl4PerformInvocation
      exact PresE.bind h' (fun _ => PresE.bind (PresE.lift PI.pres) (fun _ => PresE.pure _))
    | _ => unfold fl4PerformInvocation; exact h'
  | invokeFl4TCB i =>
    have h' := epk_invokeFl4Tcb i
    cases i with
    | setFlags t c s =>
      unfold fl4PerformInvocation
      exact PresE.bind h' (fun _ => PresE.bind (PresE.lift PI.pres) (fun _ => PresE.pure _))
    | _ => unfold fl4PerformInvocation; exact h'
  | invokeSetHighVSpace i => exact absurd h id
  | invokeDomain d =>
    unfold fl4PerformInvocation
    exact PresE.lift (PresR.bind (epc_invokeDomain d) (fun _ => PresR.pure _))
  | invokeSchedContext i =>
    unfold fl4PerformInvocation
    exact PresE.lift (ept_invokeSchedContext i)
  | invokeSchedControl i =>
    unfold fl4PerformInvocation
    exact PresE.bind (PresE.lift (by unfold invokeFl4SchedControlConfigureFlags; cases i; pi)) (fun _ => PresE.pure _)
  | invokeCNode i =>
    unfold fl4PerformInvocation
    exact PresE.bind (epc_fl4InvokeCnode i h) (fun _ => PresE.pure _)
  | invokeIRQControl i =>
    unfold fl4PerformInvocation
    exact PresE.bind (epk_invokeFl4IrqControl i) (fun _ => PresE.pure _)
  | invokeIRQHandler i =>
    unfold fl4PerformInvocation
    refine PresE.bind (PresE.lift ?_) (fun _ => PresE.pure _)
    cases i with
    | aCKIrq irq => unfold fl4InvokeIrqHandler; pi
    | setIRQHandler irq c s => unfold fl4InvokeIrqHandler; exact epc_invokeIrqHandler _ h
    | clearIRQHandler irq => unfold fl4InvokeIrqHandler; exact epc_invokeIrqHandler _ trivial
  | invokeArchObject i =>
    unfold fl4PerformInvocation
    exact hA i rfl

/-! ## The three phases of `syscall` -/

theorem epk_liftE_bind_mem {ε α β : Type} {m : SMonad Unit α} {k : α → NonDetE (State Unit) ε β} {σ : State Unit}
    {x : Except ε β × State Unit} (h : x ∈ (ExceptT.run (NonDetE.liftE m >>= k) σ).1) :
    ∃ y ∈ (m σ).1, x ∈ (ExceptT.run (k y.1) y.2).1 := by
  obtain ⟨⟨r, s⟩, hy, hx⟩ := h
  obtain ⟨z, hz, hy2⟩ := hy
  have e : (r, s) = (Except.ok z.1, z.2) := hy2
  injection e with e1 e2
  subst e1 e2
  exact ⟨z, hz, hx⟩

theorem epk_liftE_mem {ε α : Type} {m : SMonad Unit α} {σ : State Unit} {x : Except ε α × State Unit}
    (h : x ∈ (ExceptT.run (NonDetE.liftE m : NonDetE (State Unit) ε α) σ).1) : ∃ y ∈ (m σ).1, x = (Except.ok y.1, y.2) := by
  obtain ⟨z, hz, hy2⟩ := h
  exact ⟨z, hz, hy2⟩

/-- **`syscall` keeps `NE`**: the lookup phase returns a value of `Pa`; the decode phase, from a state satisfying `G`
(a fact about the lookup phase's outcome states), returns a value of `Pb`; the finalise phase keeps `NE` on `Pb`. -/
theorem epk_syscall {α β γ : Type} (G : State Unit → Prop) (Pa : α → Prop) (Pb : β → Prop)
    (mF : FMonad Unit α) (hF : Fault → SMonad Unit γ) (mE : α → SEMonad Unit β) (hE : SyscallError → SMonad Unit γ)
    (mFin : β → PMonad Unit γ) (h1 : HE Pa mF) (h2 : ∀ f, PresR NeR (hF f))
    (h3 : ∀ a, Pa a → ∀ σ, NE σ → G σ → ∀ x ∈ (ExceptT.run (mE a) σ).1, NE x.2 ∧ ∀ b, x.1 = Except.ok b → Pb b)
    (h4 : ∀ e, PresR NeR (hE e)) (h5 : ∀ b, Pb b → PresE NeR (mFin b)) {σ : State Unit} (hN : NE σ)
    (hG : ∀ x ∈ (ExceptT.run mF σ).1, ∀ a, x.1 = Except.ok a → G x.2)
    {x : Except Unit γ × State Unit} (hx : x ∈ (ExceptT.run (syscall mF hF mE hE mFin) σ).1) : NE x.2 := by
  unfold syscall at hx
  obtain ⟨y1, hy1, hx⟩ := epk_liftE_bind_mem hx
  obtain ⟨hN1, hv1⟩ := h1 σ hN y1 hy1
  obtain ⟨r1, s1⟩ := y1
  cases r1 with
  | error f =>
    obtain ⟨y, hy, e⟩ := epk_liftE_mem hx
    rw [e]
    exact h2 f s1 y hy hN1
  | ok a =>
    obtain ⟨y2, hy2, hx⟩ := epk_liftE_bind_mem hx
    obtain ⟨hN2, hv2⟩ := h3 a (hv1 a rfl) s1 hN1 (hG _ hy1 a rfl) y2 hy2
    obtain ⟨r2, s2⟩ := y2
    cases r2 with
    | error e =>
      obtain ⟨y, hy, e'⟩ := epk_liftE_mem hx
      rw [e']
      exact h4 e s2 y hy hN2
    | ok b => exact h5 b (hv2 b rfl) s2 _ hx hN2

end

end Fl4ProofsA64.P3.Sched
