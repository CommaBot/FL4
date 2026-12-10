/-
P4 (DESIGN.md §9), X2 W4, x86: **the fault entries' event bodies** (`handleEvent` of `userLevelFault`, `unknownSyscall`, `vmFaultEvent`, `Fl4Spec/Syscall.lean`):
`updateTimeStamp`, the budget gate `checkBudgetRestart`, and on `true` a fault delivered to the current thread (`handleFault`, or the VM-fault
catch). `gatedEvent_integrity`: that shape keeps `Integrity` and `PasRefined` given the body does at the post-gate state, which is the
post-timestamp state (the gate is the identity on `true`: `checkBudgetRestart_spec`). `curFault_body` / `curVmFault_body`: the bodies, from
`IpcInvA`, `VfhSpecA` and the current thread being the subject's (`handleFault_cur`, `vmFault_cur`).
Premises: policy flag `mayEditReadyQueues`; [S] `BudgetSuff` and "current thread is the subject's" at the post-timestamp state; the IPC
facts `IpcInvA`, `VfhSpecA` at the post-gate state (W8: from the P3 relation).
-/
import Fl4Proofs.P4.AcBudgetRestart
import Fl4Proofs.P4.AcKernelExit
import Fl4Proofs.P4.AcIpcEntry
import Fl4Proofs.P4.AcUtIVE

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

theorem gatedEvent_integrity (hm : aag.mayEditReadyQueues) {σ : State Unit} (body : SMonad Unit Unit)
    (hp : PasRefined aag σ)
    (hS : ∀ x ∈ ((updateTimeStamp : SMonad Unit Unit) σ).1, BudgetSuff x.2 ∧ aag.objAbs x.2.curThread = aag.subject)
    (hbody : ∀ τ, ((), τ) ∈ ((updateTimeStamp : SMonad Unit Unit) σ).1 → PasRefined aag τ →
      ∀ y ∈ (body τ).1, Integrity aag τ y.2 ∧ PasRefined aag y.2) :
    ∀ x ∈ ((do updateTimeStamp; let r ← checkBudgetRestart; NonDet.when r body : SMonad Unit Unit) σ).1,
      Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  intro x hx
  obtain ⟨⟨u0, τ0⟩, h0, h1⟩ := bind_mem hx
  have P0 := updateTimeStamp_piv (aag := aag) σ hp (u0, τ0) h0
  have h0' : ((), τ0) ∈ ((updateTimeStamp : SMonad Unit Unit) σ).1 := by cases u0; exact h0
  obtain ⟨⟨r, τ1⟩, h2, h3⟩ := bind_mem h1
  have Hs := hS (u0, τ0) h0
  have R := checkBudgetRestart_spec hm P0.2 Hs.1 Hs.2 (r, τ1) h2
  unfold NonDet.when at h3
  split at h3
  · rename_i hr
    have e1 : τ1 = τ0 := R.2.2 hr
    rw [e1] at h3
    have B := hbody τ0 h0' P0.2 x h3
    exact ⟨P0.1.trans B.1, B.2⟩
  · have e : x = ((), τ1) := h3
    rw [e]
    exact ⟨P0.1.trans R.1, R.2.1⟩

theorem curFault_body (hm : aag.mayEditReadyQueues) {τ : State Unit} (hp : PasRefined aag τ) (I : IpcInvA τ)
    (hv : VfhSpecA τ) (hown : aag.objAbs τ.curThread = aag.subject) (ex : Fault) :
    ∀ y ∈ ((do let thread ← NonDet.gets fun s : State Unit => s.curThread; handleFault thread ex : SMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 := by
  intro y hy
  obtain ⟨⟨t, s1⟩, h1, h2⟩ := bind_mem hy
  have e1 : (t, s1) = (τ.curThread, τ) := h1
  obtain ⟨et, es⟩ := Prod.mk.inj e1
  rw [et, es] at h2
  exact handleFault_cur hm hp I hv hown h2

theorem curVmFault_body (hm : aag.mayEditReadyQueues) {τ : State Unit} (hp : PasRefined aag τ) (I : IpcInvA τ)
    (hv : VfhSpecA τ) (hown : aag.objAbs τ.curThread = aag.subject) (ft : VMFaultType) :
    ∀ y ∈ ((do let thread ← NonDet.gets fun s : State Unit => s.curThread
               NonDetE.catch (handleVmFault thread ft) (handleFault thread) : SMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 := by
  intro y hy
  obtain ⟨⟨t, s1⟩, h1, h2⟩ := bind_mem hy
  have e1 : (t, s1) = (τ.curThread, τ) := h1
  obtain ⟨et, es⟩ := Prod.mk.inj e1
  rw [et, es] at h2
  exact vmFault_cur hm hp I hv hown h2

end

end Fl4Proofs.P4
