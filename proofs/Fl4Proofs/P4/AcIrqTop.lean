/-
P4 (DESIGN.md §9), X2 slice, x86: **integrity of the interrupt entry** on the plain spec: `fl4CallKernel rep .interrupt`
(`handleE` of the interrupt event, then `fl4Awaken`, `schedule`, `activateThread`).

The event body is `withoutPreemption (updateTimeStamp; checkBudget; maybeHandleInterrupt false)`: it cannot throw, so the
preemption handler is not reached (`handleE_liftE_mem`). The body keeps `SigInv` (`maybeHandleInterrupt_sig`); the TCB timers
(`fl4Awaken_iv`, `P4/AcTimer`), then `schedule_piv` (`P4/AcSwitch`) and `activateThread_ivI` (`P4/AcFinishY`) need only `PasRefined`.

Premises: `SigInv aag S σ` (`PasRefined`; [J-pending] `NtfnQueueBlockedA S` etc., from the P3 notification relation) and
`NodesIn S σ` (every in-range IRQ node's notification is in `S`); [S] `BudgetSuff` (the current SC's refill is sufficient after
the timestamp); [S] `FinYt` (no TCB has a pending yield-to at the states `activateThread` runs on); `[X86HwP]` (via `schedule_piv`);
the policy flags `mayEditReadyQueues`, `mayActivate`, `mayFireTimers`, `maySendIrqs`.
-/
import Fl4Proofs.P4.AcIrqSignal
import Fl4Proofs.P4.AcTimer
import Fl4Proofs.P4.AcFinishY
import Fl4Proofs.P4.AcSwitch
import Fl4Proofs.P4.AcIrqBranches
import Fl4Proofs.P4.AcX86Hw

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L} {S : Set ObjRef}

/-- Every notification an in-range IRQ node's cap names is in `S`. -/
def NodesIn (S : Set ObjRef) (σ : State Z) : Prop := ∀ irq, ¬ irq > maxIRQ → IrqNtfnIn S irq σ

/-- `handleE` of a lifted state computation never reaches its handler. -/
theorem handleE_liftE_mem {α ε ε' : Type} {m : SMonad Z α} {h : ε → NonDetE (State Z) ε' α} {σ : State Z}
    {y : Except ε' α × State Z} (hy : y ∈ ((NonDetE.handleE (NonDetE.liftE m : NonDetE (State Z) ε α) h :
      NonDetE (State Z) ε' α) σ).1) : ∃ a s', (a, s') ∈ (m σ).1 ∧ y = (Except.ok a, s') := by
  unfold NonDetE.handleE at hy
  obtain ⟨⟨r, s0⟩, hr, h2⟩ := bind_mem hy
  obtain ⟨a, s', ha, e⟩ := liftE_mem hr
  have e' : (r, s0) = (Except.ok a, s') := e
  simp only [Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  exact ⟨a, s0, ha, h2⟩

theorem updateTimeStamp_keep (Φ : State Z → Prop)
    (hΦ : ∀ s s' : State Z, Φ s → s'.kheap = s.kheap → s'.cdt = s.cdt → s'.interruptIrqNode = s.interruptIrqNode →
      s'.archState = s.archState → Φ s') :
    IV aag Φ (updateTimeStamp : SMonad Z Unit) (fun _ s => Φ s) := by
  unfold updateTimeStamp
  refine IV.bind (Q' := fun _ s => Φ s) (IV.gets _ fun s hs => hs) fun _ => ?_
  refine IV.bind (Q' := fun _ s => Φ s)
    (IV.doMachineOp' _ (fun ms a ms' h => getCurrentTime_mkp ms (a, ms') h) fun a s ms' hs _ => hΦ s _ hs rfl rfl rfl rfl)
    fun _ => ?_
  refine IV.bind (Q' := fun _ s => Φ s) (IV.pure _ fun s hs => hs) fun _ => ?_
  refine IV.bind (Q' := fun _ s => Φ s) (IV.modify_frame _
    (fun s _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩) fun s hs => hΦ s _ hs rfl rfl rfl rfl)
    fun _ => ?_
  refine IV.bind (Q' := fun _ s => Φ s) (IV.modify_frame _
    (fun s _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩) fun s hs => hΦ s _ hs rfl rfl rfl rfl)
    fun _ => ?_
  refine IV.bind (Q' := fun _ s => Φ s) (IV.gets _ fun s hs => hs) fun _ => ?_
  refine IV.when _ (fun _ => IV.ite _ (fun _ => ?_) fun _ => ?_) fun s hs _ => hs
  · exact IV.modify_frame _ (fun s _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩)
      fun s hs => hΦ s _ hs rfl rfl rfl rfl
  · exact IV.modify_frame _ (fun s _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩)
      fun s hs => hΦ s _ hs rfl rfl rfl rfl

theorem handleInterrupt_reserved_iv (irq : Irq) :
    IV aag (fun s => SigInv aag S s ∧ ¬ irq > maxIRQ ∧ s.interruptStates irq = .irqReserved)
      (handleInterrupt irq : SMonad Z Unit) (fun _ s => SigInv aag S s) := by
  unfold handleInterrupt
  refine IV.ite (irq > maxIRQ) (fun hc => fun σ hs => absurd hc hs.2.1) (fun _ => ?_)
  refine IV.bind (Q' := fun st s => SigInv aag S s ∧ st = .irqReserved)
    (IV.gets _ fun s hs => ⟨hs.1, hs.2.2⟩) fun st => ?_
  by_cases h : st = .irqReserved
  swap
  · exact fun σ hs => absurd hs.2 h
  subst h
  show IV aag _ (handleReservedIrq irq >>= fun _ => doMachineOp (ackInterrupt irq)) _
  have e : handleReservedIrq irq = (Pure.pure () : SMonad Z Unit) := rfl
  rw [e]
  exact IV.bind (Q' := fun _ s => SigInv aag S s) (IV.pure () fun s hs => hs.1) fun _ =>
    IV.doMachineOp' _ (KeepOp.ack irq) fun a s ms' hs _ => hs.keep rfl rfl rfl rfl

theorem handleInterrupt_sig (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs) (irq : Irq) :
    IV aag (fun s => SigInv aag S s ∧ IrqNtfnIn S irq s) (handleInterrupt irq : SMonad Z Unit)
      (fun _ s => SigInv aag S s) := by
  intro σ hs x hx
  have hns : (irq > maxIRQ ∨ σ.interruptStates irq = .irqTimer) → Integrity aag σ x.2 ∧ SigInv aag S x.2 :=
    fun h => fl4HandleInterrupt_nonSignal_iv irq (fun s => SigInv aag S s)
      (fun s s' h hk hc hi ha => h.keep hk hc hi ha) σ ⟨hs.1, h⟩ x hx
  by_cases hmax : irq > maxIRQ
  · exact hns (Or.inl hmax)
  cases hst : σ.interruptStates irq with
  | irqTimer => exact hns (Or.inr hst)
  | irqSignal => exact fl4HandleInterrupt_signal_iv hm hsend irq σ ⟨hs.1, hmax, hst, hs.2⟩ x hx
  | irqReserved => exact handleInterrupt_reserved_iv irq σ ⟨hs.1, hmax, hst⟩ x hx
  | irqInactive =>
    exfalso
    unfold handleInterrupt at hx
    rw [if_neg hmax] at hx
    obtain ⟨⟨st, s1⟩, h1, h2⟩ := hx
    have e : (st, s1) = (σ.interruptStates irq, σ) := h1
    cases e
    simp only [hst] at h2
    obtain ⟨y, hy, _⟩ := h2
    simp [NonDet.fail] at hy

theorem maybeHandleInterrupt_sig (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs) :
    IV aag (fun s => SigInv aag S s ∧ NodesIn S s) (maybeHandleInterrupt false : SMonad Z Unit)
      (fun _ s => SigInv aag S s) := by
  unfold maybeHandleInterrupt
  refine IV.bind (Q' := fun _ s => SigInv aag S s ∧ NodesIn S s) ?_ fun o => ?_
  · exact IV.doMachineOp' _ (fun ms a ms' h => getActiveIRQ_keepU false ms (a, ms') h)
      fun a s ms' hs _ => ⟨hs.1.keep rfl rfl rfl rfl, hs.2⟩
  cases o with
  | none =>
    show IV aag _ (handleSpuriousIrq : SMonad Z Unit) _
    exact IV.pure () fun s hs => hs.1
  | some irq =>
    intro σ hs x hx
    by_cases hmax : irq > maxIRQ
    · exact fl4HandleInterrupt_nonSignal_iv irq (fun s => SigInv aag S s)
        (fun s s' h hk hc hi ha => h.keep hk hc hi ha) σ ⟨hs.1, Or.inl hmax⟩ x hx
    exact handleInterrupt_sig hm hsend irq σ ⟨hs.1, hs.2 irq hmax⟩ x hx

/-- The body of the interrupt event. -/
def irqBody : SMonad Z Unit := do
  updateTimeStamp
  let _ ← checkBudget
  maybeHandleInterrupt false

theorem irqBody_sig (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs) :
    IV aag (fun σ => (SigInv aag S σ ∧ NodesIn S σ) ∧ ∀ x ∈ (updateTimeStamp σ).1, BudgetSuff x.2)
      (irqBody : SMonad Z Unit) (fun _ s => SigInv aag S s) := by
  unfold irqBody
  refine IV.bind (Q' := fun _ s => (SigInv aag S s ∧ NodesIn S s) ∧ BudgetSuff s) ?_ fun _ => ?_
  · intro σ hs x hx
    obtain ⟨hi, hq⟩ := updateTimeStamp_keep (aag := aag) (fun s => SigInv aag S s ∧ NodesIn S s)
      (fun s s' h hk hc hn ha => ⟨h.1.keep hk hc hn ha, by
        unfold NodesIn IrqNtfnIn capsOfState; rw [hk, hn]; exact h.2⟩) σ hs.1 x hx
    exact ⟨hi, hq, hs.2 x hx⟩
  refine IV.bind (Q' := fun _ s => SigInv aag S s ∧ NodesIn S s) ?_ fun _ => ?_
  · exact IV.conseq (fl4CheckBudget_suff_iv (fun s => SigInv aag S s ∧ NodesIn S s)) (fun s hs => hs) fun _ _ h => h
  exact maybeHandleInterrupt_sig hm hsend

/-- [S] No TCB has a pending yield-to. -/
def NoYt (σ : State Z) : Prop := ∀ p (t : Tcb), σ.kheap p = some (.tcb t) → t.tcbYieldTo = none

theorem NoYt.of_frameC {σ σ' : State Z} (h : NoYt σ) (f : FrameC σ σ') : NoYt σ' := by
  intro p t hk
  rcases f.kheap p with e | ⟨sc, n, sc', a, b, c⟩
  · rw [e] at hk; exact h p t hk
  · rw [b] at hk; cases hk

theorem NoYt.same {σ : State Z} (h : NoYt σ) (p : ObjRef) (ko : KernelObject) (hk : σ.kheap p = some ko) :
    NoYt { σ with kheap := Function.update σ.kheap p (some ko) } := by
  intro q t hq
  by_cases hqp : q = p
  · subst hqp
    simp only [Function.update_self, Option.some.injEq] at hq
    subst hq
    exact h q t hk
  · simp only [Function.update_of_ne hqp] at hq
    exact h q t hq

theorem NoYt.up {σ : State Z} (h : NoYt σ) (p : ObjRef) (t0 t' : Tcb) (hk : σ.kheap p = some (.tcb t0))
    (ht : t' = { t0 with tcbState := t'.tcbState, tcbArch := t'.tcbArch }) :
    NoYt { σ with kheap := Function.update σ.kheap p (some (.tcb t')) } := by
  intro q t hq
  by_cases hqp : q = p
  · subst hqp
    simp only [Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hq
    subst hq
    rw [ht]
    exact h q t0 hk
  · simp only [Function.update_of_ne hqp] at hq
    exact h q t hq

/-- **Integrity of the interrupt entry** (module docstring). -/
theorem callKernel_interrupt_integrity [X86HwP] (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate)
    (hfire : aag.mayFireTimers) (hsend : aag.maySendIrqs) (rep : Bool) :
    IV aag (fun σ => ((SigInv aag S σ ∧ NodesIn S σ) ∧ ∀ x ∈ (updateTimeStamp σ).1, BudgetSuff x.2) ∧
        ∀ y ∈ ((irqBody >>= fun _ => fl4Awaken >>= fun _ => schedule : SMonad Z Unit) σ).1, NoYt y.2)
      (fl4CallKernel rep .interrupt : SMonad Z Unit) (fun _ s => PasRefined aag s) := by
  intro σ hs x hx
  unfold fl4CallKernel at hx
  obtain ⟨⟨r1, s1⟩, h1, h2⟩ := bind_mem hx
  have h1' : (r1, s1) ∈ ((NonDetE.handleE (NonDetE.liftE (irqBody : SMonad Z Unit) : NonDetE (State Z) Unit Unit)
      (fun _ => withoutPreemption preemptionPath) : NonDetE (State Z) Unit Unit) σ).1 := h1
  obtain ⟨a, s1', hb, e⟩ := handleE_liftE_mem h1'
  have es : s1 = s1' := (Prod.mk.inj e).2
  subst es
  have B := irqBody_sig hm hsend σ hs.1 (a, s1) hb
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
  have A2 := fl4Awaken_iv hm hfire s1 B.2 (u2, s2) h3
  obtain ⟨⟨u3, s3⟩, h5, h6⟩ := bind_mem h4
  have Sch := schedule_piv hm s2 A2.2.pas (u3, s3) h5
  have Nyt : NoYt s3 := hs.2 (u3, s3) ⟨(a, s1), hb, (u2, s2), h3, h5⟩
  have Act := activateThread_ivI hm hact (I := NoYt) (fun σ σ' h f => h.of_frameC f) (fun σ p ko h hk => h.same p ko hk)
    (fun σ p t0 t' h hk _ _ ht => h.up p t0 t' hk ht) (fun σ h => h) s3 ⟨Sch.2, Nyt⟩ x h6
  exact ⟨B.1.trans (A2.1.trans (Sch.1.trans Act.1)), Act.2.1⟩

end

end Fl4Proofs.P4
