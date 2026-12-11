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

/-- **[S] scope of the perform half**: the invocations a decode from an `NE` state can produce (the decode carry,
`ExtPresDecA`, shows they are). -/
def epk_PerfOk : Fl4Invocation → Prop
  | .invokeUntyped i => epr_OffInv i
  | .invokeTCB i => ept_TcbOk i
  | .invokeSetHighVSpace i => ¬ IsExtCap i.newCap
  | .invokeCNode i => epc_CnodeOk i
  | .invokeIRQHandler i => epc_IrqHandlerOk i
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
  | invokeSetHighVSpace i =>
    unfold fl4PerformInvocation invokeSetHighVSpace
    exact PresE.bind (ept_install i.target i.slot tcbHighVSpaceSlot (some (i.newCap, i.srcSlot)) (fun x hx => by cases hx; exact h)) (fun _ => PresE.pure _)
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

/-- The scope of the perform half at the perform state: the state-free part, and the arch invocation's state-scoped
`epa_Fl4ArchOk` (S3). -/
def epk_PerfOkAt (σ : State Unit) (inv : Fl4Invocation) : Prop :=
  epk_PerfOk inv ∧ ∀ i, inv = .invokeArchObject i → epa_Fl4ArchOk σ i

theorem epk_perform_ne_at (block call canDonate : Bool) (inv : Fl4Invocation) (σ : State Unit) (hN : NE σ)
    (h : epk_PerfOkAt σ inv) : ∀ y ∈ (ExceptT.run (fl4PerformInvocation (Z := Unit) block call canDonate inv) σ).1, NE y.2 := by
  by_cases ha : ∃ i, inv = .invokeArchObject i
  · obtain ⟨i, rfl⟩ := ha
    unfold fl4PerformInvocation
    exact epa_fl4ArchPerform_ne σ hN i (h.2 i rfl)
  · have hp := epk_perform_ne block call canDonate inv h.1 (fun i hi => absurd ⟨i, hi⟩ ha)
    exact fun y hy => hp σ y hy hN

/-- The arch scope survives a scheduler-frame step (e.g. `setThreadState`): cap slots are kept. -/
theorem epk_archOk_frame {σ σ' : State Unit} (hf : SpecSchedA σ σ') {i : Fl4ArchInvocation}
    (h : epa_Fl4ArchOk σ i) : epa_Fl4ArchOk σ' i := by
  have key : ∀ (sl : CslotPtr) (cap : ArchCap), (∃ o, σ.kheap sl.1 = some o ∧ capOf o sl.2 = some (.archObjectCap cap)) →
      ∃ o, σ'.kheap sl.1 = some o ∧ capOf o sl.2 = some (.archObjectCap cap) := by
    rintro sl cap ⟨o, ho, hc⟩
    rcases hf.kh sl.1 with e | ⟨x, x', a, b, k⟩ | ⟨o1, o2, a, b, f⟩
    · exact ⟨o, by rw [e]; exact ho, hc⟩
    · rw [a] at ho
      obtain rfl := Option.some.inj ho
      exact ⟨.tcb x', b, by change tcbCnodeMap x' sl.2 = _; rw [k.1]; exact hc⟩
    · rw [a] at ho
      obtain rfl := Option.some.inj ho
      exfalso
      rcases f with ⟨y, n, y', n', rfl, -⟩ | ⟨a1, b1, rfl, -⟩ | ⟨a1, b1, rfl, -⟩ | ⟨a1, b1, rfl, -⟩ <;>
        simp [capOf] at hc
  cases i with
  | spec a =>
    cases a with
    | invokePageTable p =>
      cases p with
      | pageTableUnmap cap sl => exact key sl cap h
      | _ => exact h
    | invokePage p =>
      cases p with
      | pageUnmap cap sl => exact key sl cap h
      | _ => exact h
    | _ => exact h
  | _ => exact h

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

theorem epk_bindE_mem {ε α β : Type} {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β}
    {σ : State Unit} {x : Except ε β × State Unit} (h : x ∈ (ExceptT.run (m >>= f) σ).1) :
    ∃ y ∈ (ExceptT.run m σ).1, (∃ e, y.1 = Except.error e ∧ x = (Except.error e, y.2)) ∨
      ∃ a, y.1 = Except.ok a ∧ x ∈ (ExceptT.run (f a) y.2).1 := by
  obtain ⟨⟨r, s⟩, hy, hx⟩ := h
  refine ⟨(r, s), hy, ?_⟩
  cases r with
  | error e => exact Or.inl ⟨e, rfl, hx⟩
  | ok a => exact Or.inr ⟨a, rfl, hx⟩

/-- **`syscall` keeps `NE`**: the lookup phase returns a value of `Pa`; the decode phase, from a state satisfying `G`
(a fact about the lookup phase's outcome states), returns a value of `Pb`; the finalise phase keeps `NE` on `Pb`. -/
theorem epk_syscall {α β γ : Type} (G : State Unit → Prop) (Pa : State Unit → α → Prop) (Pb : State Unit → β → Prop)
    (mF : FMonad Unit α) (hF : Fault → SMonad Unit γ) (mE : α → SEMonad Unit β) (hE : SyscallError → SMonad Unit γ)
    (mFin : β → PMonad Unit γ)
    (h1 : ∀ σ, NE σ → ∀ x ∈ (ExceptT.run mF σ).1, NE x.2 ∧ ∀ a, x.1 = Except.ok a → Pa x.2 a)
    (h2 : ∀ f, PresR NeR (hF f))
    (h3 : ∀ a σ, NE σ → Pa σ a → G σ → ∀ x ∈ (ExceptT.run (mE a) σ).1, NE x.2 ∧ ∀ b, x.1 = Except.ok b → Pb x.2 b)
    (h4 : ∀ e, PresR NeR (hE e))
    (h5 : ∀ σ b, NE σ → Pb σ b → ∀ x ∈ (ExceptT.run (mFin b) σ).1, NE x.2) {σ : State Unit} (hN : NE σ)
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
    obtain ⟨hN2, hv2⟩ := h3 a s1 hN1 (hv1 a rfl) (hG _ hy1 a rfl) y2 hy2
    obtain ⟨r2, s2⟩ := y2
    cases r2 with
    | error e =>
      obtain ⟨y, hy, e'⟩ := epk_liftE_mem hx
      rw [e']
      exact h4 e s2 y hy hN2
    | ok b => exact h5 s2 b hN2 (hv2 b rfl) _ hx

/-! ## `fl4HandleInvocationR` -/

/-- **[S] `OffExtRetypeAt`** (state level): the first message register (`x2`, the `args[0]` that the untyped decode reads
as the new object type) of the current thread is not an `Untyped` / VCPU / `ext` type (`0`, `12`, `13`, `14`). -/
def epk_Gate (σ : State Unit) : Prop :=
  ∀ tcb, σ.kheap σ.curThread = some (.tcb tcb) →
    dataToNat (tcb.tcbArch.tcbContext.userRegs (msgRegisters.getD 0 .x0)) ∉ ({0, 12, 13, 14} : Set Nat)

/-- **The decode carry** (`ExtPresDecA`): from an `NE` state, with the invoked cap and the extra caps not extension
caps and the retype type word off the gate, every successful decode is a performable invocation. -/
def epk_DecCarry : Prop :=
  ∀ (calling firstPhase : Bool) (label : Data) (args : List Data) (cptr : CapRef) (slot : CslotPtr) (cap : Cap)
    (extracaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (σ : State Unit), NE σ →
    (∀ a, args[0]? = some a → dataToNat a ∉ ({0, 12, 13, 14} : Set Nat)) → ¬ IsExtCap cap →
    (∀ c ∈ extracaps, ¬ IsExtCap c.1) →
    (∃ o, σ.kheap slot.1 = some o ∧ capOf o slot.2 = some cap) →
    ∀ x ∈ (ExceptT.run (fl4DecodeInvocation (Z := Unit) calling firstPhase label args cptr slot cap extracaps buffer) σ).1,
      NE x.2 ∧ ∀ inv, x.1 = Except.ok inv → epk_PerfOkAt x.2 inv

abbrev EpkLook := CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef

/-- The lookup phase of `fl4HandleInvocationR`. -/
def epk_lookupPhase (thread : ObjRef) (cptr : CapRef) (info : MessageInfo) : FMonad Unit EpkLook := do
  let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot thread cptr
  let buffer ← NonDetE.liftE <| lookupIpcBuffer false thread
  let extracaps ← lookupExtraCaps thread buffer info
  NonDetE.returnOk (slot, cap, extracaps, buffer)

/-- The decode phase of `fl4HandleInvocationR`. -/
def epk_decodePhase (calling firstPhase : Bool) (thread : ObjRef) (cptr : CapRef) (info : MessageInfo) :
    EpkLook → SEMonad Unit Fl4Invocation
  | (slot, cap, extracaps, buffer) => do
    let args ← NonDetE.liftE <| getMrs thread buffer info
    fl4DecodeInvocation calling firstPhase info.miLabel args cptr slot cap extracaps buffer

/-- The tail of the finalise phase. -/
def epk_tail (calling : Bool) (thread : ObjRef) (reply : List Data) : SMonad Unit Unit := do
  let state ← getThreadState thread
  match state with
  | .restart => do
    NonDet.when calling <| replyFromKernel thread (0, reply)
    setThreadState thread .running
  | _ => return ()

instance epk_tail_pi (c : Bool) (t : ObjRef) (r : List Data) [CapInsertOk] : PI NeR (epk_tail c t r) :=
  ⟨by unfold epk_tail; pi⟩

/-- The finalise phase of `fl4HandleInvocationR`. -/
def epk_finalPhase (blocking calling canDonate : Bool) (thread : ObjRef) (oper : Fl4Invocation) : PMonad Unit Unit := do
  withoutPreemption <| setThreadState thread .restart
  let reply ← fl4PerformInvocation blocking calling canDonate oper
  withoutPreemption <| epk_tail calling thread reply

theorem epk_hir_eq (reportError calling blocking canDonate firstPhase : Bool) (cptr : CapRef) :
    fl4HandleInvocationR (Z := Unit) reportError calling blocking canDonate firstPhase cptr = (do
      let thread ← NonDetE.liftE <| NonDet.gets fun s : State Unit => s.curThread
      let info ← withoutPreemption <| getMessageInfo thread
      syscall (epk_lookupPhase thread cptr info) (fun fault => NonDet.when blocking <| handleFault thread fault)
        (epk_decodePhase calling firstPhase thread cptr info)
        (fun err => NonDet.when calling <| fl4ReplyFromKernelError reportError thread <| msgFromSyscallError err)
        (epk_finalPhase blocking calling canDonate thread)) := rfl

theorem epk_lookupPhase_he (thread : ObjRef) (cptr : CapRef) (info : MessageInfo) :
    HE (fun r : EpkLook => ¬ IsExtCap r.2.1 ∧ ∀ c ∈ r.2.2.1, ¬ IsExtCap c.1) (epk_lookupPhase thread cptr info) := by
  unfold epk_lookupPhase
  refine HE.bind (epv_HE_handleE (epv_lookupCapAndSlot thread cptr) (fun _ => HE.throw _)) (fun r hr => ?_)
  obtain ⟨cap, slot⟩ := r
  refine HE.bind (HE.lift (PresV.of_R PI.pres)) (fun buffer _ => ?_)
  exact HE.bind (epv_lookupExtraCaps thread buffer info) (fun ex hex => HE.pure ⟨hr, hex⟩)

/-- **`fl4HandleInvocationR` keeps `NE`** from a state with the retype gate off. The hypotheses are the decode carry
(`hD`, `ExtPresDecA`), S3's arch perform (`hA`) and four facts about read-only prefixes that keep the gate register
and the current thread (`hMI` the message-info read, `hL` the lookup phase, `hMr` the decode's `args[0]`). -/
theorem epk_handleInvocationR_ne (reportError calling blocking canDonate firstPhase : Bool) (cptr : CapRef)
    (hD : epk_DecCarry)
    (hMI : ∀ thread σ, NE σ → epk_Gate σ → thread = σ.curThread →
      ∀ y ∈ (getMessageInfo (Z := Unit) thread σ).1, epk_Gate y.2 ∧ y.2.curThread = σ.curThread)
    (hL : ∀ thread info σ, NE σ → epk_Gate σ → thread = σ.curThread →
      ∀ x ∈ (ExceptT.run (epk_lookupPhase thread cptr info) σ).1, ∀ a, x.1 = Except.ok a →
        epk_Gate x.2 ∧ x.2.curThread = σ.curThread)
    (hMr : ∀ thread buf info σ, epk_Gate σ → thread = σ.curThread →
      ∀ y ∈ (getMrs (Z := Unit) thread buf info σ).1, ∀ a, y.1[0]? = some a →
        dataToNat a ∉ ({0, 12, 13, 14} : Set Nat))
    (hSl : ∀ thread info σ, ∀ x ∈ (ExceptT.run (epk_lookupPhase thread cptr info) σ).1, ∀ a, x.1 = Except.ok a →
      ∃ o, x.2.kheap a.1.1 = some o ∧ capOf o a.1.2 = some a.2.1)
    (hMk : ∀ thread buf info σ, ∀ y ∈ (getMrs (Z := Unit) thread buf info σ).1, y.2.kheap = σ.kheap)
    {σ : State Unit} (hN : NE σ) (hG : epk_Gate σ) {x : Except Unit Unit × State Unit}
    (hx : x ∈ (ExceptT.run (fl4HandleInvocationR (Z := Unit) reportError calling blocking canDonate firstPhase cptr) σ).1) :
    NE x.2 := by
  rw [epk_hir_eq] at hx
  obtain ⟨y1, hy1, hx⟩ := epk_liftE_bind_mem hx
  have e1 : y1 = (σ.curThread, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, hx⟩ := epk_liftE_bind_mem hx
  have hN2 : NE y2.2 := (PI.pres : PresR NeR (getMessageInfo (Z := Unit) σ.curThread)) σ y2 hy2 hN
  obtain ⟨hG2, hc2⟩ := hMI σ.curThread σ hN hG rfl y2 hy2
  refine epk_syscall (fun s => epk_Gate s ∧ s.curThread = σ.curThread)
    (fun s (r : EpkLook) => (¬ IsExtCap r.2.1 ∧ ∀ c ∈ r.2.2.1, ¬ IsExtCap c.1) ∧
      ∃ o, s.kheap r.1.1 = some o ∧ capOf o r.1.2 = some r.2.1) epk_PerfOkAt
    (epk_lookupPhase σ.curThread cptr y2.1) (fun fault => NonDet.when blocking <| handleFault σ.curThread fault)
    (epk_decodePhase calling firstPhase σ.curThread cptr y2.1)
    (fun err => NonDet.when calling <| fl4ReplyFromKernelError reportError σ.curThread <| msgFromSyscallError err)
    (epk_finalPhase blocking calling canDonate σ.curThread)
    (fun σ' hN' x' hx' => ⟨((epk_lookupPhase_he _ _ _) σ' hN' x' hx').1, fun a ha =>
      ⟨((epk_lookupPhase_he _ _ _) σ' hN' x' hx').2 a ha, hSl σ.curThread y2.1 σ' x' hx' a ha⟩⟩) (fun f => by pi) ?_
    (fun e => by pi) ?_ hN2 ?_ hx
  · intro a σ' hN' ha hG' x' hx'
    obtain ⟨slot, cap, ex, buf⟩ := a
    unfold epk_decodePhase at hx'
    obtain ⟨y, hy, hx'⟩ := epk_liftE_bind_mem hx'
    have hNy : NE y.2 := (PI.pres : PresR NeR (getMrs (Z := Unit) σ.curThread buf y2.1)) σ' y hy hN'
    have gate := hMr σ.curThread buf y2.1 σ' hG'.1 hG'.2.symm y hy
    obtain ⟨o, ho, hco⟩ := ha.2
    exact hD calling firstPhase y2.1.miLabel y.1 cptr slot cap ex buf y.2 hNy gate ha.1.1 ha.1.2
      ⟨o, by rw [hMk _ _ _ _ y hy]; exact ho, hco⟩ x' hx'
  · intro σ' b hN' hb x hx
    unfold epk_finalPhase at hx
    obtain ⟨z, hz, hx⟩ := epk_liftE_bind_mem hx
    have hNz : NE z.2 := (PI.pres : PresR NeR (setThreadState (Z := Unit) σ.curThread .restart)) σ' z hz hN'
    have hf : SpecSchedA σ' z.2 :=
      ((inferInstance : SPresInst (setThreadState (Z := Unit) σ.curThread .restart)).pres σ' z hz).1
    have hb' : epk_PerfOkAt z.2 b := ⟨hb.1, fun i hi => epk_archOk_frame hf (hb.2 i hi)⟩
    obtain ⟨y, hy, h1 | ⟨reply, hr, hx⟩⟩ := epk_bindE_mem hx
    · obtain ⟨e, -, rfl⟩ := h1
      exact epk_perform_ne_at blocking calling canDonate b z.2 hNz hb' y hy
    · have hNy := epk_perform_ne_at blocking calling canDonate b z.2 hNz hb' y hy
      obtain ⟨w, hw, e⟩ := epk_liftE_mem hx
      rw [e]
      exact (PI.pres : PresR NeR (epk_tail calling σ.curThread reply)) y.2 w hw hNy
  · intro x' hx' a ha
    have := hL σ.curThread y2.1 y2.2 hN2 hG2 hc2.symm x' hx' a ha
    exact ⟨this.1, this.2.trans hc2⟩

/-! ## The syscall event and the entry -/

/-- `NE` is kept from states with the retype gate off. -/
def PEg {ε α : Type} (m : NonDetE (State Unit) ε α) : Prop :=
  ∀ σ, NE σ → epk_Gate σ → ∀ x ∈ (ExceptT.run m σ).1, NE x.2

theorem epk_PEg_of_pres {ε α : Type} {m : NonDetE (State Unit) ε α} (h : PresE NeR m) : PEg m :=
  fun σ hN _ x hx => h σ x hx hN

/-- A stateless tail after a gated head. -/
theorem epk_PEg_bind1 {ε α β : Type} {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β}
    (hm : PEg m) (hf : ∀ a, PresE NeR (f a)) : PEg (m >>= f) := by
  intro σ hN hG x hx
  obtain ⟨y, hy, h | ⟨a, ha, hx⟩⟩ := epk_bindE_mem hx
  · obtain ⟨e, -, rfl⟩ := h; exact hm σ hN hG y hy
  · exact hf a y.2 x hx (hm σ hN hG y hy)

/-- A head that keeps the gate. -/
theorem epk_PEg_bind2 {ε α β : Type} {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β}
    (hm : ∀ σ, NE σ → epk_Gate σ → ∀ x ∈ (ExceptT.run m σ).1, NE x.2 ∧ ∀ a, x.1 = Except.ok a → epk_Gate x.2)
    (hf : ∀ a, PEg (f a)) : PEg (m >>= f) := by
  intro σ hN hG x hx
  obtain ⟨y, hy, h | ⟨a, ha, hx⟩⟩ := epk_bindE_mem hx
  · obtain ⟨e, -, rfl⟩ := h; exact (hm σ hN hG y hy).1
  · obtain ⟨hN', hG'⟩ := hm σ hN hG y hy
    exact hf a y.2 hN' (hG' a ha) x hx

theorem epk_liftE_keep {ε α : Type} {m : SMonad Unit α} (hN : PresR NeR m)
    (hG : ∀ σ, NE σ → epk_Gate σ → ∀ y ∈ (m σ).1, epk_Gate y.2) :
    ∀ σ, NE σ → epk_Gate σ → ∀ x ∈ (ExceptT.run (NonDetE.liftE m : NonDetE (State Unit) ε α) σ).1,
      NE x.2 ∧ ∀ a, x.1 = Except.ok a → epk_Gate x.2 := by
  intro σ hN' hG' x hx
  obtain ⟨y, hy, rfl⟩ := epk_liftE_mem hx
  exact ⟨hN σ y hy hN', fun a _ => hG σ hN' hG' y hy⟩

instance epk_getCapReg (r : Register) : PI NeR (getCapReg (Z := Unit) r) := ⟨by unfold getCapReg; pi⟩

/-- **The syscall dispatcher keeps `NE`** from a state with the gate off. -/
theorem epk_syscall_ne (rep : Bool) (call : Syscall)
    (hInv : ∀ a b c d (p : CapRef), PEg (fl4HandleInvocationR (Z := Unit) rep a b c d p))
    (hCR : ∀ (r : Register) σ, NE σ → epk_Gate σ → ∀ y ∈ (getCapReg (Z := Unit) r σ).1, epk_Gate y.2) :
    PEg (fl4HandleSyscall (Z := Unit) rep call) := by
  cases call <;> unfold fl4HandleSyscall fl4HandleSyscallWith <;>
  first
    | exact epk_PEg_of_pres (PresE.lift PI.pres)
    | (refine epk_PEg_bind2 (epk_liftE_keep PI.pres (hCR _)) (fun p => ?_)
       first | exact hInv _ _ _ _ p | exact epk_PEg_bind1 (hInv _ _ _ _ p) (fun _ => PresE.lift PI.pres))

/-- The syscall event: the budget check, then the dispatcher. -/
theorem epk_event_syscall (rep : Bool) (call : Syscall) (h : PEg (fl4HandleSyscall (Z := Unit) rep call)) :
    PEg (fl4HandleEvent (Z := Unit) rep (.syscallEvent call)) := by
  intro σ hN hG x hx
  unfold fl4HandleEvent at hx
  obtain ⟨y, hy, h1 | ⟨a, ha, hx⟩⟩ := epk_bindE_mem hx
  · obtain ⟨e, -, rfl⟩ := h1
    obtain ⟨z, hz, e⟩ := epk_liftE_mem hy
    rw [e]; exact (PI.pres : PresR NeR (fl4BudgetOk (Z := Unit))) σ z hz hN
  · obtain ⟨z, hz, e⟩ := epk_liftE_mem hy
    have hNz : NE z.2 := (PI.pres : PresR NeR (fl4BudgetOk (Z := Unit))) σ z hz hN
    rw [e] at ha
    have ha' : z.1 = a := Except.ok.inj ha
    subst ha'
    have hy2 : y.2 = z.2 := by rw [e]
    rw [hy2] at hx
    try dsimp only at hx
    unfold NonDetE.whenE at hx
    by_cases hb : z.1 = true
    · rw [if_pos hb] at hx
      have hz' : (true, z.2) ∈ (fl4BudgetOk σ).1 := by
        have : z = (true, z.2) := Prod.ext hb rfl
        rw [← this]; exact hz
      obtain ⟨hk1, hk2⟩ := epk_budgetOk_true hz'
      have hG' : epk_Gate z.2 := fun tcb h' => hG tcb (by rw [hk1, hk2] at h'; exact h')
      exact h z.2 hNz hG' x hx
    · rw [if_neg hb] at hx
      have e2 : x = (Except.ok (), z.2) := hx
      rw [e2]; exact hNz

theorem epk_handleE_ne (ev : PMonad Unit Unit) (h : PEg ev) {σ : State Unit} (hN : NE σ) (hG : epk_Gate σ)
    {y : Except Unit Unit × State Unit}
    (hy : y ∈ (ExceptT.run (NonDetE.handleE ev (fun _ => withoutPreemption fl4PreemptionPathIrq)) σ).1) : NE y.2 := by
  obtain ⟨⟨r, s⟩, hz, hy'⟩ := hy
  have hNz := h σ hN hG (r, s) hz
  cases r with
  | ok a => have e : y = (Except.ok a, s) := hy'; rw [e]; exact hNz
  | error e =>
    obtain ⟨w, hw, e'⟩ := epk_liftE_mem hy'
    rw [e']; exact (PI.pres : PresR NeR (fl4PreemptionPathIrq (Z := Unit))) s w hw hNz

/-- `fl4CallKernel` on a syscall event keeps `NE`. -/
theorem epk_callKernel_syscall (limit : Nat) (timer : State Unit → Fl4TimerView) (rep : Bool) (call : Syscall)
    (h : PEg (fl4HandleEvent (Z := Unit) rep (.syscallEvent call))) {σ : State Unit} (hN : NE σ) (hG : epk_Gate σ)
    {x : Unit × State Unit} (hx : x ∈ (fl4CallKernel (Z := Unit) limit timer rep (.syscallEvent call) σ).1) : NE x.2 := by
  unfold fl4CallKernel at hx
  obtain ⟨y, hy, hx⟩ := hx
  have hr : PresR NeR (fl4Schedule (Z := Unit) limit timer >>= fun _ => fl4FinishAfterSchedule (Z := Unit)) :=
    PresR.bind PI.pres (fun _ => PI.pres)
  exact hr y.2 x hx (epk_handleE_ne _ h hN hG hy)

/-- **The entry theorem (W-b's operation)**: the spec entry of a syscall keeps `NE`. -/
theorem epk_entry_ne (n : I64) (rep : Bool) (call : Syscall) (limit : Nat) (view : State Unit → Fl4TimerView)
    (hFIP : ∀ t σ, NE σ → epk_Gate σ → ∀ y ∈ (fl4SyscallFaultIP (Z := Unit) t σ).1, epk_Gate y.2)
    (h : PEg (fl4HandleEvent (Z := Unit) rep (.syscallEvent call))) {σ : State Unit} (hN : NE σ) (hG : epk_Gate σ)
    {x : Unit × State Unit}
    (hx : x ∈ ((kOpA (.syscall n rep call) >>= fun _ => fl4Finish (Z := Unit) limit view) σ).1) : NE x.2 := by
  obtain ⟨y, hy, hx⟩ := hx
  have hNy : NE y.2 := by
    unfold kOpA at hy
    obtain ⟨y1, hy1, hy⟩ := hy
    have e1 : y1 = (σ.curThread, σ) := hy1
    subst e1
    obtain ⟨y2, hy2, hy⟩ := hy
    have hN2 := (PI.pres : PresR NeR (fl4SyscallFaultIP (Z := Unit) σ.curThread)) σ y2 hy2 hN
    have hG2 := hFIP _ σ hN hG y2 hy2
    obtain ⟨y3, hy3, hy⟩ := hy
    have hN3 := epk_handleE_ne _ h hN2 hG2 hy3
    have e : y = ((), y3.2) := hy
    rw [e]; exact hN3
  exact (PI.pres : PresR NeR (fl4Finish (Z := Unit) limit view)) y.2 x hx hNy

end

end Fl4ProofsA64.P3.Sched
