/-
P4 (DESIGN.md §9), S1, AArch64: **integrity of the interrupt entry** (`interrupt_integrityA`): the timestamp, the budget
check, the dispatch of the accepted line, then `fl4Finish` (TCB timers, schedule, activate, VCPU check).
Premises: `SigInv aag S σ` (`PasRefined`; [J-pending] `NtfnQueueBlockedA S`, discharged by `P4/AcIrqBridge`); `FinVm` after the body (discharged by `P4/AcIrqBridge`);
`NodesIn S σ` (holds by the choice of `S`); `BudP aag σ` (the current thread is the subject's, its timeout facts; the exhausted-budget
branch is handled by `P4/AcIrqBudSg`, so no [S] sufficient-refill premise); [S] `NoVirtNext` after the budget step (the S1 non-virtualisation
IRQ scope, retired in S4: the entry glue hands no VGIC maintenance or virtual-timer line to this path: `EntryIrqAgreeA`); the policy flags.
-/
import Fl4ProofsA64.P4.AcIrqSignal
import Fl4ProofsA64.P4.AcIrqBudSg
import Fl4ProofsA64.P4.AcTimer
import Fl4ProofsA64.P4.AcVcpuFinish6

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L} {S : Set ObjRef}

theorem IV.assoc {α β γ : Type} {P : State Z → Prop} {Q : γ → State Z → Prop} {a : SMonad Z α}
    {b : α → SMonad Z β} {f : β → SMonad Z γ} (h : IV aag P (a >>= fun u => b u >>= f) Q) :
    IV aag P ((a >>= b) >>= f) Q := by
  intro σ hs x hx
  obtain ⟨z, ⟨y, hy, hz⟩, hx'⟩ := hx
  exact h σ hs x ⟨y, hy, z, hz, hx'⟩

theorem getActiveIRQ_keep (k : Bool) : KeepOp (getActiveIRQ k) := by
  unfold getActiveIRQ
  refine KeepOp.bind (fun ms a ms' h => ?_) fun masked => ?_
  · have e : (a, ms') = (ms.irqMasks, ms) := h
    cases e; exact MachineKeep.refl _
  refine KeepOp.bind (fun ms a ms' h => ?_) fun _ => ?_
  · have e : (a, ms') = ((), { ms with irqState := ms.irqState + 1 }) := h
    cases e; exact ⟨rfl, rfl, rfl, rfl⟩
  refine KeepOp.bind (fun ms a ms' h => ?_) fun irq => ?_
  · have e : (a, ms') = ((irqOracle ∘ MachineState.irqState) ms, ms) := h
    cases e; exact MachineKeep.refl _
  intro ms a ms' h
  split at h <;>
    · have e : (a, ms') = (_, ms) := h
      cases e; exact MachineKeep.refl _

theorem fl4UpdateTimestamp_keep (Φ : State Z → Prop)
    (hΦ : ∀ s s' : State Z, Φ s → s'.kheap = s.kheap → s'.cdt = s.cdt → s'.interruptIrqNode = s.interruptIrqNode →
      s'.archState = s.archState → Φ s') :
    IV aag Φ (fl4UpdateTimestamp : SMonad Z Unit) (fun _ s => Φ s) := by
  unfold fl4UpdateTimestamp
  refine IV.bind (Q' := fun _ s => Φ s) ?_ fun now => ?_
  · refine IV.doMachineOp _ (fun ms a ms' h => fl4ReadRawCounter_keep ms h) ?_
    intro a s ms' hs _
    exact hΦ s _ hs rfl rfl rfl rfl
  · exact IV.modify_frame _ (fun s _ => fl4TimestampState_frame now s) fun s hs => hΦ s _ hs rfl rfl rfl rfl

/-- **[J]** `PostSchedVm` at every state the schedule reaches from `σ` (not yet proved: AcVcpuFinish's line). -/
def FinVm (limit : Nat) (view : State Unit → Fl4TimerView) (σ : State Unit) : Prop :=
  ∀ y ∈ ((fl4Schedule limit view : SMonad Unit Unit) σ).1, PostSchedVm y.2

/-- The finish: TCB timers, the schedule, the activation. -/
theorem fl4Finish_sig (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (limit : Nat) (view : State Unit → Fl4TimerView) :
    IV aag (fun s => SigInv aag S s ∧ FinVm limit view s) (fl4Finish limit view : SMonad Unit Unit)
      (fun _ s => PasRefined aag s) := by
  have hrest : IV aag (fun s => SigInv aag S s) (fl4ScheduleRest limit view : SMonad Unit Unit) (fun _ s => SigInv aag S s) :=
    fun σ hs x hx =>
      have hf : FrameC σ x.2 := (inferInstance : IsFC (fl4ScheduleRest (Z := Unit) limit view)).fc σ x hx
      ⟨Integrity.of_frameC hf hm, hs.of_frameC hf⟩
  intro σ hs x hx
  unfold fl4Finish at hx
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  have h1 := (IV.bind (fl4Awaken_iv hm hfire) fun _ => hrest) σ hs.1 y (by
    have h := hy
    unfold fl4Schedule at h
    unfold fl4ScheduleRest
    exact h)
  have h2 := fl4FinishAfterSchedule_vm_iv hm hact y.2 ⟨h1.2.pas, hs.2 y hy⟩ x hx'
  exact ⟨h1.1.trans h2.1, h2.2⟩

/-- The interrupt dispatch, given the reserved-IRQ branch. -/
theorem fl4HandleInterrupt_sig (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs) (irq : Irq)
    (R : State Z → Prop) (hnode : ∀ s, R s → IrqNtfnIn S irq s)
    (hres : IV aag (fun s => (SigInv aag S s ∧ R s) ∧ ¬ irq > maxIRQ ∧ s.interruptStates irq = .irqReserved)
      (fl4HandleInterrupt irq : SMonad Z Unit) (fun _ s => SigInv aag S s)) :
    IV aag (fun s => SigInv aag S s ∧ R s) (fl4HandleInterrupt irq : SMonad Z Unit) (fun _ s => SigInv aag S s) := by
  intro σ hs x hx
  have hns : (irq > maxIRQ ∨ σ.interruptStates irq = .irqTimer) → Integrity aag σ x.2 ∧ SigInv aag S x.2 :=
    fun h => fl4HandleInterrupt_nonSignal_iv irq (fun s => SigInv aag S s)
      (fun s s' h hk hc hi ha => h.keep hk hc hi ha) σ ⟨hs.1, h⟩ x hx
  by_cases hmax : irq > maxIRQ
  · exact hns (Or.inl hmax)
  cases hst : σ.interruptStates irq with
  | irqTimer => exact hns (Or.inr hst)
  | irqSignal => exact fl4HandleInterrupt_signal_iv hm hsend irq σ ⟨hs.1, hmax, hst, hnode σ hs.2⟩ x hx
  | irqReserved => exact hres σ ⟨hs, hmax, hst⟩ x hx
  | irqInactive =>
    exfalso
    unfold fl4HandleInterrupt at hx
    rw [if_neg hmax] at hx
    obtain ⟨⟨st, s1⟩, h1, h2⟩ := hx
    have e : (st, s1) = (σ.interruptStates irq, σ) := h1
    cases e
    simp only [hst] at h2
    obtain ⟨y, hy, _⟩ := h2
    simp [NonDet.fail] at hy

/-- Every notification an in-range IRQ node's cap names is in `S`. -/
def NodesIn (S : Set ObjRef) (σ : State Z) : Prop := ∀ irq, ¬ irq > maxIRQ → IrqNtfnIn S irq σ

theorem NodesIn.of_sgKeep {a b : ObjRef} {σ σ' : State Z} (h : NodesIn S σ) (k : SgKeep a b σ σ') : NodesIn S σ' := by
  intro irq hi
  have := h irq hi
  unfold IrqNtfnIn at this ⊢
  rw [k.caps, k.irqNode]
  exact this

/-- **`fl4CheckBudget`** keeps `SigInv` and `NodesIn`, with S4d's `Integrity`, from `BudP`. -/
theorem fl4CheckBudget_sig (hm : aag.mayEditReadyQueues) {s : State Unit} (hI : SigInv aag S s) (hn : NodesIn S s)
    (hB : BudP aag s) {x : Bool × State Unit} (hx : x ∈ ((fl4CheckBudget : SMonad Unit Bool) s).1) :
    Integrity aag s x.2 ∧ SigInv aag S x.2 ∧ NodesIn S x.2 := by
  obtain ⟨I, hp⟩ := fl4CheckBudget_iv hm s hB x hx
  rcases fl4CheckBudget_sg hB hx with F | ⟨a, b, k, fr⟩
  · exact ⟨I, hI.of_frameC F, hn.of_sgKeep (a := 0) (b := 0) (SgKeep.of_frameC F)⟩
  · exact ⟨I, hI.of_sgKeep fr k hp, hn.of_sgKeep k⟩

/-- The timestamp is a frame that keeps the current thread. -/
theorem tsFrame {σ : State Unit} {x : Unit × State Unit} (h : x ∈ ((fl4UpdateTimestamp : SMonad Unit Unit) σ).1) :
    FrameC σ x.2 ∧ x.2.curThread = σ.curThread := by
  unfold fl4UpdateTimestamp at h
  obtain ⟨⟨now, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨ms, e1, hm⟩ := doMachineOp_mem h1
  have e2 : x = ((), fl4TimestampState now s1) := h2
  have es : s1 = { σ with machineState := ms } := e1
  rw [e2, es]
  exact ⟨⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, fl4ReadRawCounter_keep _ hm, rfl⟩, rfl⟩

/-- The line is neither VGIC maintenance nor a virtual PPI. -/
def NoVirt (irq : Irq) : Prop := irq ≠ irqVGICMaintenance ∧ irqVppiEventIndex irq = none

/-- [S] (the S1 non-virtualisation IRQ scope, retired in S4) The next accepted line, if in range, is not a virtualisation
line. -/
def NoVirtNext (σ : State Z) : Prop :=
  ¬ irqOracle (σ.machineState.irqState + 1) > maxIRQ → NoVirt (irqOracle (σ.machineState.irqState + 1))

theorem fl4HandleInterrupt_reserved_iv (irq : Irq) (hv : NoVirt irq) :
    IV aag (fun s => SigInv aag S s ∧ ¬ irq > maxIRQ ∧ s.interruptStates irq = .irqReserved)
      (fl4HandleInterrupt irq : SMonad Z Unit) (fun _ s => SigInv aag S s) := by
  unfold fl4HandleInterrupt
  refine IV.ite (irq > maxIRQ) (fun hc => fun σ hs => absurd hc hs.2.1) (fun _ => ?_)
  refine IV.bind (Q' := fun st s => SigInv aag S s ∧ st = .irqReserved)
    (IV.gets _ fun s hs => ⟨hs.1, hs.2.2⟩) fun st => ?_
  by_cases h : st = .irqReserved
  swap
  · exact fun σ hs => absurd hs.2 h
  subst h
  have e : handleReservedIrq irq = (Pure.pure () >>= fun _ => Pure.pure () : SMonad Z Unit) := by
    unfold handleReservedIrq NonDet.when
    rw [if_neg hv.1, if_neg (by simp [hv.2])]
    try rfl
  show IV aag _ (handleReservedIrq irq >>= fun _ => doMachineOp (ackInterrupt irq)) _
  rw [e]
  refine IV.bind (Q' := fun _ s => SigInv aag S s)
    (IV.bind (Q' := fun _ s => SigInv aag S s) (IV.pure () fun s hs => hs.1) fun _ => IV.pure () fun s hs => hs)
    fun _ => ?_
  exact IV.doMachineOp' _ (KeepOp.ack irq) fun a s ms' hs _ => hs.keep rfl rfl rfl rfl

theorem getActiveIRQ_some {ms ms' : MachineState} {i : Irq} (h : (some i, ms') ∈ (getActiveIRQ false ms).1) :
    i = irqOracle (ms.irqState + 1) := by
  unfold getActiveIRQ at h
  obtain ⟨⟨masked, s1⟩, h1, h2⟩ := h
  have e1 : (masked, s1) = (ms.irqMasks, ms) := h1
  cases e1
  obtain ⟨⟨u, s2⟩, h3, h4⟩ := h2
  have e3 : (u, s2) = ((), { ms with irqState := ms.irqState + 1 }) := h3
  cases e3
  obtain ⟨⟨irq, s3⟩, h5, h6⟩ := h4
  have e5 : (irq, s3) = (irqOracle (ms.irqState + 1), { ms with irqState := ms.irqState + 1 }) := h5
  cases e5
  dsimp only at h6
  split at h6
  · have e : (some i, ms') = (none, _) := h6
    cases e
  · have e : (some i, ms') = (some (irqOracle (ms.irqState + 1)), _) := h6
    cases e; rfl

theorem fl4MaybeHandleInterrupt_sig (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs) :
    IV aag (fun s => (SigInv aag S s ∧ NodesIn S s) ∧ NoVirtNext s)
      (fl4MaybeHandleInterrupt false : SMonad Z Unit) (fun _ s => SigInv aag S s) := by
  unfold fl4MaybeHandleInterrupt
  refine IV.bind (Q' := fun o s => (SigInv aag S s ∧ NodesIn S s) ∧ ∀ i, o = some i → ¬ i > maxIRQ → NoVirt i)
    ?_ fun o => ?_
  · intro σ hs x hx
    have key := IV.doMachineOp (aag := aag) (P := fun s => s = σ)
      (Q := fun a s => ∃ ms', (a, ms') ∈ (getActiveIRQ false σ.machineState).1 ∧ s = { σ with machineState := ms' })
      (getActiveIRQ false) (fun ms a ms' h => getActiveIRQ_keep false ms a ms' h)
      (fun a s ms' e h => by subst e; exact ⟨ms', h, rfl⟩) σ rfl x hx
    obtain ⟨hi, ms', hmem, e⟩ := key
    refine ⟨hi, ?_⟩
    rw [e]
    refine ⟨⟨hs.1.1.keep rfl rfl rfl rfl, hs.1.2⟩, fun i hi' => ?_⟩
    rw [hi'] at hmem
    rw [getActiveIRQ_some hmem]
    exact hs.2
  cases o with
  | none =>
    exact IV.pure () fun s hs => hs.1.1
  | some irq =>
    intro σ hs x hx
    by_cases hmax : irq > maxIRQ
    · exact fl4HandleInterrupt_nonSignal_iv irq (fun s => SigInv aag S s)
        (fun s s' h hk hc hi ha => h.keep hk hc hi ha) σ ⟨hs.1.1, Or.inl hmax⟩ x hx
    refine fl4HandleInterrupt_sig hm hsend irq (fun s => IrqNtfnIn S irq s ∧ NoVirt irq) (fun s h => h.1)
      (fun σ' hs' x' hx' => fl4HandleInterrupt_reserved_iv irq hs'.1.2.2 σ' ⟨hs'.1.1, hs'.2⟩ x' hx')
      σ ⟨hs.1.1, hs.1.2 irq hmax, hs.2 irq rfl hmax⟩ x hx

/-- The body of the interrupt entry. -/
theorem interrupt_body_sig (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs) :
    IV aag (fun σ => (SigInv aag S σ ∧ NodesIn S σ) ∧ BudP aag σ ∧
        ∀ x ∈ (fl4UpdateTimestamp σ).1, ∀ y ∈ ((fl4CheckBudget : SMonad Unit Bool) x.2).1, NoVirtNext y.2)
      (fl4AcceptedIrqBody (fl4MaybeHandleInterrupt false) : SMonad Unit Unit) (fun _ s => SigInv aag S s) := by
  unfold fl4AcceptedIrqBody
  refine IV.bind (Q' := fun _ s => (SigInv aag S s ∧ NodesIn S s) ∧ BudP aag s ∧
    ∀ y ∈ ((fl4CheckBudget : SMonad Unit Bool) s).1, NoVirtNext y.2) ?_ fun _ => ?_
  · intro σ hs x hx
    obtain ⟨hi, hq⟩ := fl4UpdateTimestamp_keep (aag := aag) (fun s => SigInv aag S s ∧ NodesIn S s)
      (fun s s' h hk hc hn ha => ⟨h.1.keep hk hc hn ha, by
        unfold NodesIn IrqNtfnIn capsOfState; rw [hk, hn]; exact h.2⟩) σ hs.1 x hx
    obtain ⟨F, c⟩ := tsFrame hx
    exact ⟨hi, hq, hs.2.1.fck F c, hs.2.2 x hx⟩
  refine IV.bind (Q' := fun _ s => (SigInv aag S s ∧ NodesIn S s) ∧ NoVirtNext s) ?_ fun _ => ?_
  · intro s hs x hx
    obtain ⟨I, hI, hn⟩ := fl4CheckBudget_sig hm hs.1.1 hs.1.2 hs.2.1 hx
    exact ⟨I, ⟨hI, hn⟩, hs.2.2 x hx⟩
  exact fl4MaybeHandleInterrupt_sig hm hsend

/-- **Integrity of the interrupt entry.** -/
theorem interrupt_integrityA (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hsend : aag.maySendIrqs) (limit : Nat) (view : State Unit → Fl4TimerView) :
    IV aag (fun σ => (SigInv aag S σ ∧ NodesIn S σ) ∧ BudP aag σ ∧
        (∀ x ∈ (fl4UpdateTimestamp σ).1, ∀ y ∈ ((fl4CheckBudget : SMonad Unit Bool) x.2).1, NoVirtNext y.2) ∧
        ∀ x ∈ ((fl4AcceptedIrqBody (fl4MaybeHandleInterrupt false) : SMonad Unit Unit) σ).1, FinVm limit view x.2)
      (fl4AcceptedIrqBody (fl4MaybeHandleInterrupt false) >>= fun _ => fl4Finish limit view : SMonad Unit Unit)
      (fun _ s => PasRefined aag s) := by
  intro σ hs x hx
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  have h1 := interrupt_body_sig hm hsend σ ⟨hs.1, hs.2.1, hs.2.2.1⟩ y hy
  have h2 := fl4Finish_sig hm hact hfire limit view y.2 ⟨h1.2, hs.2.2.2 y hy⟩ x hx'
  exact ⟨h1.1.trans h2.1, h2.2⟩

end

end Fl4ProofsA64.P4
