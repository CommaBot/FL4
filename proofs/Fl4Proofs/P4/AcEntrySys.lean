/-
P4 (DESIGN.md §9), X2 W4, x86: **the syscall entries' common half** (`callKernel_event_integrity`): `fl4CallKernel` of an event whose handler is
a `PMonad` (it may be preempted). `handleE_preempt_sig`: every outcome of `handleE m (preemption path)` is an outcome of `m` or `m`'s
preempted state followed by the preemption path (`preemptionPath_sig`). Hypothesis on `m` (per entry, W8): each outcome keeps
`Integrity` and `SigInv`, and a preempted outcome also gives `NodesIn` and the budget fact the path asks (`schedulable → BudgetSuff`).
No other premise; `[X86HwP]`.
-/
import Fl4Proofs.P4.AcKernelExit
import Fl4Proofs.P4.AcPreemptPath
import Fl4Proofs.P4.AcCsLookup
import Fl4Proofs.P4.AcBudgetRestart
import Fl4Proofs.P4.AcUtIVE

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {Sg : Set ObjRef}

/-- A preemptible handler's outcomes, with the preemption path run on the preempted ones. -/
theorem handleE_preempt_sig [X86HwP] (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs) {m : PMonad Unit Unit}
    {σ : State Unit}
    (h : ∀ y ∈ (m σ).1, Integrity aag σ y.2 ∧ SigInv aag Sg y.2 ∧
      (∀ e, y.1 = Except.error e → NodesIn Sg y.2 ∧ (schedulable y.2.curThread y.2 = true → BudgetSuff y.2))) :
    ∀ x ∈ ((ExceptT.run (NonDetE.handleE m (fun _ => withoutPreemption preemptionPath) : PMonad Unit Unit) : SMonad Unit
      (Except Unit Unit)) σ).1, Integrity aag σ x.2 ∧ SigInv aag Sg x.2 := by
  intro x hx
  unfold NonDetE.handleE at hx
  rw [ExceptT.run_mk] at hx
  obtain ⟨⟨r, s1⟩, hr, h2⟩ := bind_mem hx
  obtain ⟨I1, S1, hq⟩ := h (r, s1) hr
  cases r with
  | ok a =>
    have e : x = (Except.ok a, s1) := pure_mem h2
    rw [e]; exact ⟨I1, S1⟩
  | error e0 =>
    obtain ⟨hN, hB⟩ := hq e0 rfl
    have h2' : x ∈ ((withoutPreemption preemptionPath : PMonad Unit Unit) s1).1 := h2
    obtain ⟨a, s', hp, ex⟩ := liftE_mem h2'
    have P := preemptionPath_sig (S := Sg) (aag := aag) hm hsend s1 ⟨⟨S1, hN⟩, hB⟩ (a, s') hp
    rw [ex]
    exact ⟨Integrity.trans I1 P.1, P.2⟩

/-- **A preemptible event through `callKernel`**. -/
theorem callKernel_event_integrity [X86HwP] (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate)
    (hfire : aag.mayFireTimers) (hsend : aag.maySendIrqs) (rep : Bool) (ev : Event) (P : State Unit → Prop)
    (h : ∀ σ, P σ → ∀ y ∈ ((fl4HandleEvent (Z := Unit) rep ev : PMonad Unit Unit) σ).1, Integrity aag σ y.2 ∧
      SigInv aag Sg y.2 ∧ (∀ e, y.1 = Except.error e → NodesIn Sg y.2 ∧
        (schedulable y.2.curThread y.2 = true → BudgetSuff y.2))) :
    IV aag P (fl4CallKernel rep ev : SMonad Unit Unit) (fun _ s => PasRefined aag s) :=
  callKernel_integrity_of_event (S := Sg) hm hact hfire rep ev P fun σ hσ =>
    handleE_preempt_sig hm hsend (h σ hσ)

/-- The gated shape of a syscall event (`fl4HandleEvent rep (.syscallEvent c)`): timestamp, budget gate, then `body` if no restart. -/
def gatedP (body : PMonad Unit Unit) : PMonad Unit Unit := do
  NonDetE.liftE updateTimeStamp
  let restart ← NonDetE.liftE checkBudgetRestart
  NonDetE.whenE restart body

theorem gatedP_integrity (hm : aag.mayEditReadyQueues) {σ : State Unit} (body : PMonad Unit Unit)
    (hp : PasRefined aag σ)
    (hS : ∀ x ∈ ((updateTimeStamp : SMonad Unit Unit) σ).1, BudgetSuff x.2 ∧ aag.objAbs x.2.curThread = aag.subject)
    (hbody : ∀ τ, ((), τ) ∈ ((updateTimeStamp : SMonad Unit Unit) σ).1 → PasRefined aag τ →
      ∀ y ∈ (body τ).1, Integrity aag τ y.2 ∧ PasRefined aag y.2) :
    ∀ y ∈ ((gatedP body) σ).1, Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  intro y hy
  unfold gatedP at hy
  rcases bindE_mem hy with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, -⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1; simp at e'
  obtain ⟨a', s1', g1, e1⟩ := liftE_mem h1
  have es1 : s1 = s1' := (Prod.mk.inj e1).2
  rw [es1] at h2
  cases a'
  have P0 := updateTimeStamp_piv (aag := aag) σ hp ((), s1') g1
  have Hs := hS ((), s1') g1
  rcases bindE_mem h2 with ⟨r, s2, h3, h4⟩ | ⟨e, s2, h3, -⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h3; simp at e'
  obtain ⟨r', s2', g2, e2⟩ := liftE_mem h3
  have er : r = r' := by simpa using (Prod.mk.inj e2).1
  have es2 : s2 = s2' := (Prod.mk.inj e2).2
  subst er
  rw [es2] at h4
  have R := checkBudgetRestart_spec hm P0.2 Hs.1 Hs.2 (r, s2') g2
  unfold NonDetE.whenE at h4
  by_cases hr : r = true
  · rw [if_pos hr] at h4
    have e1' : s2' = s1' := R.2.2 hr
    rw [e1'] at h4
    have B := hbody s1' g1 P0.2 y h4
    exact ⟨P0.1.trans B.1, B.2⟩
  · rw [if_neg hr] at h4
    have ey : y = (Except.ok (), s2') := returnOkE_mem h4
    rw [ey]
    exact ⟨P0.1.trans R.1, R.2.1⟩

/-- **A syscall event through `callKernel`**: the gated body keeps `Integrity ∧ PasRefined` (`hbody`, at the post-timestamp states), and its
outcomes keep `SigInv` (`hSig`, [J-bridge]) with the preemption facts on preempted ones. -/
theorem callKernel_syscall_integrity [X86HwP] (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate)
    (hfire : aag.mayFireTimers) (hsend : aag.maySendIrqs) (rep : Bool) (c : Syscall) (P : State Unit → Prop)
    (hP : ∀ σ, P σ → PasRefined aag σ)
    (hS : ∀ σ, P σ → ∀ x ∈ ((updateTimeStamp : SMonad Unit Unit) σ).1,
      BudgetSuff x.2 ∧ aag.objAbs x.2.curThread = aag.subject)
    (hbody : ∀ σ, P σ → ∀ τ, ((), τ) ∈ ((updateTimeStamp : SMonad Unit Unit) σ).1 → PasRefined aag τ →
      ∀ y ∈ ((fl4HandleSyscall (Z := Unit) rep c : PMonad Unit Unit) τ).1, Integrity aag τ y.2 ∧ PasRefined aag y.2)
    (hSig : ∀ σ, P σ → ∀ y ∈ ((gatedP (fl4HandleSyscall (Z := Unit) rep c)) σ).1, SigInv aag Sg y.2 ∧
      (∀ e, y.1 = Except.error e → NodesIn Sg y.2 ∧ (schedulable y.2.curThread y.2 = true → BudgetSuff y.2))) :
    IV aag P (fl4CallKernel rep (.syscallEvent c) : SMonad Unit Unit) (fun _ s => PasRefined aag s) := by
  refine callKernel_event_integrity (Sg := Sg) hm hact hfire hsend rep (.syscallEvent c) P fun σ hσ y hy => ?_
  have hy' : y ∈ ((gatedP (fl4HandleSyscall (Z := Unit) rep c)) σ).1 := hy
  have G := gatedP_integrity hm _ (hP σ hσ) (hS σ hσ) (hbody σ hσ) y hy'
  have Q := hSig σ hσ y hy'
  exact ⟨G.1, Q.1, Q.2⟩

end

end Fl4Proofs.P4
