/-
P4 (DESIGN.md §9), S3b, AArch64: **the preemption path** from a preempted invocation's state (`preemption_kept`):
the budget step (S4d's `fl4CheckBudget_iv` / `fl4ChargeBudget_iv`) and the in-kernel interrupt (S1's signal path).

**Carried:** `hMid`, the signal facts at the state between the budget step and the interrupt (`SigInv`, `NodesIn`,
`NoVirtNext` [S]), guarded by the run of the budget step. P3 has the record at that point inside `afterPreemptA`
(`P3/Stage3AfterPreemptA`) but does not export it; `SigInv` also has S1's [S] facts. New module.
-/
import Fl4ProofsA64.P4.AcVcpuBudget
import Fl4ProofsA64.P4.AcIrqTop
import Fl4ProofsA64.P3.Stage3SysSendA

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {S : Set ObjRef} {σ : State Unit}

theorem getActiveIRQ_some_true {ms ms' : MachineState} {i : Irq} (h : (some i, ms') ∈ (getActiveIRQ true ms).1) :
    i = irqOracle (ms.irqState + 1) ∧ NoVirt i := by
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
  · rename_i hc
    have e : (some i, ms') = (some (irqOracle (ms.irqState + 1)), _) := h6
    cases e
    have hn : ¬ (irqOracle (ms.irqState + 1) = irqVGICMaintenance ∨ irqOracle (ms.irqState + 1) = irqVTimerEvent) :=
      fun h => hc (Or.inr ⟨rfl, by simpa [nonKernelIRQs] using h⟩)
    exact ⟨rfl, fun h => hn (Or.inl h), by unfold irqVppiEventIndex; exact if_neg fun h => hn (Or.inr h)⟩

/-- **The in-kernel interrupt** (`fl4MaybeHandleInterrupt_sig` for `inKernel = true`): **no `NoVirtNext`** (the in-kernel\npoll never accepts a VGIC / virtual-timer line, `nonKernelIRQs`). -/
theorem fl4MaybeHandleInterrupt_sig_true' (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs) :
    IV aag (fun s : State Unit => SigInv aag S s ∧ NodesIn S s)
      (fl4MaybeHandleInterrupt true : SMonad Unit Unit) (fun _ s => SigInv aag S s) := by
  unfold fl4MaybeHandleInterrupt
  refine IV.bind (Q' := fun o s => (SigInv aag S s ∧ NodesIn S s) ∧ ∀ i, o = some i → ¬ i > maxIRQ → NoVirt i)
    ?_ fun o => ?_
  · intro σ hs x hx
    have key := IV.doMachineOp (aag := aag) (P := fun s : State Unit => s = σ)
      (Q := fun a s => ∃ ms', (a, ms') ∈ (getActiveIRQ true σ.machineState).1 ∧ s = { σ with machineState := ms' })
      (getActiveIRQ true) (fun ms a ms' h => getActiveIRQ_keep true ms a ms' h)
      (fun a s ms' e h => by subst e; exact ⟨ms', h, rfl⟩) σ rfl x hx
    obtain ⟨hi, ms', hmem, e⟩ := key
    refine ⟨hi, ?_⟩
    rw [e]
    refine ⟨⟨hs.1.keep rfl rfl rfl rfl, hs.2⟩, fun i hi' => ?_⟩
    rw [hi'] at hmem
    obtain ⟨hio, hnv⟩ := getActiveIRQ_some_true hmem
    subst hio
    exact fun _ => hnv
  cases o with
  | none => exact IV.pure () fun s hs => hs.1.1
  | some irq =>
    intro σ hs x hx
    by_cases hmax : irq > maxIRQ
    · exact fl4HandleInterrupt_nonSignal_iv irq (fun s => SigInv aag S s)
        (fun s s' h hk hc hi ha => h.keep hk hc hi ha) σ ⟨hs.1.1, Or.inl hmax⟩ x hx
    refine fl4HandleInterrupt_sig hm hsend irq (fun s => IrqNtfnIn S irq s ∧ NoVirt irq) (fun s h => h.1)
      (fun σ' hs' x' hx' => fl4HandleInterrupt_reserved_iv irq hs'.1.2.2 σ' ⟨hs'.1.1, hs'.2⟩ x' hx')
      σ ⟨hs.1.1, hs.1.2 irq hmax, hs.2 irq rfl hmax⟩ x hx

/-- **The in-kernel interrupt** with the `NoVirtNext` precondition (kept for callers; implied by the version without it). -/
theorem fl4MaybeHandleInterrupt_sig_true (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs) :
    IV aag (fun s : State Unit => (SigInv aag S s ∧ NodesIn S s) ∧ NoVirtNext s)
      (fl4MaybeHandleInterrupt true : SMonad Unit Unit) (fun _ s => SigInv aag S s) :=
  IV.conseq (fl4MaybeHandleInterrupt_sig_true' hm hsend) (fun s hs => hs.1) (fun _ _ h => h)

/-- The budget step of the preemption path. -/
def preemptBudget : SMonad Unit Unit := do
  let ct ← NonDet.gets fun s : State Unit => s.curThread
  let sched ← NonDet.gets (schedulable ct)
  if sched then do
    let _ ← fl4CheckBudget
    pure ()
  else do
    let csc ← NonDet.gets fun s : State Unit => s.curSc
    let active ← getScActive csc
    if active then do
      let consumed ← NonDet.gets fun s : State Unit => s.consumedTime
      fl4ChargeBudget consumed false
    else NonDet.modify fun s : State Unit => { s with consumedTime := 0 }

theorem preemptBudget_kept (hm : aag.mayEditReadyQueues) (B : BudP aag σ) {x : Unit × State Unit}
    (h : x ∈ (preemptBudget σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold preemptBudget at h
  obtain ⟨⟨ct, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : (ct, s1) = (σ.curThread, σ) := h1
  rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2] at h2
  obtain ⟨⟨sched, s2⟩, h3, h4⟩ := bind_mem h2
  have e3 : (sched, s2) = (schedulable σ.curThread σ, σ) := h3
  rw [(Prod.mk.inj e3).2] at h4
  split at h4
  · obtain ⟨⟨b, s3⟩, g1, g2⟩ := bind_mem h4
    have R := fl4CheckBudget_iv hm σ B _ g1
    have ex : x.2 = s3 := by
      have : x = ((), s3) := g2
      rw [this]
    rw [ex]; exact R
  · obtain ⟨⟨csc, s3⟩, g1, g2⟩ := bind_mem h4
    have e5 : (csc, s3) = (σ.curSc, σ) := g1
    rw [(Prod.mk.inj e5).1, (Prod.mk.inj e5).2] at g2
    obtain ⟨⟨active, s4⟩, g3, g4⟩ := bind_mem g2
    have roA : IsRO (getScActive σ.curSc : SMonad Unit Bool) := by unfold getScActive; infer_instance
    have e6 : s4 = σ := roA.ro σ _ g3
    rw [e6] at g4
    split at g4
    · obtain ⟨⟨c, s5⟩, k1, k2⟩ := bind_mem g4
      have e7 : (c, s5) = (σ.consumedTime, σ) := k1
      rw [(Prod.mk.inj e7).2] at k2
      exact fl4ChargeBudget_iv hm _ false σ B _ k2
    · have ex : x = ((), { σ with consumedTime := 0 }) := g4
      rw [ex]
      have F : Frame σ { σ with consumedTime := 0 } := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩
      exact ⟨Integrity.of_frame F, PasRefined.of_frame B.1 rfl rfl rfl rfl⟩

theorem preemptionPath_split (pending : SMonad Unit Unit) {x : Unit × State Unit}
    (h : x ∈ (fl4PreemptionPath pending σ).1) : ∃ y ∈ (preemptBudget σ).1, x ∈ (pending y.2).1 := by
  unfold fl4PreemptionPath at h
  obtain ⟨⟨ct, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨⟨sched, s2⟩, h3, h4⟩ := bind_mem h2
  dsimp only at h4
  unfold preemptBudget
  split at h4
  · rename_i hs
    obtain ⟨⟨b, s3⟩, g1, g2⟩ := bind_mem h4
    refine ⟨((), s3), ⟨(ct, s1), h1, (sched, s2), h3, ?_⟩, g2⟩
    dsimp only
    rw [if_pos hs]
    exact ⟨(b, s3), g1, Set.mem_singleton _⟩
  · rename_i hs
    obtain ⟨⟨csc, s3⟩, g1, g2⟩ := bind_mem h4
    obtain ⟨⟨active, s4⟩, g3, g4⟩ := bind_mem g2
    dsimp only at g4
    split at g4
    · rename_i ha
      obtain ⟨⟨c, s5⟩, k1, k2⟩ := bind_mem g4
      obtain ⟨⟨u, s6⟩, k3, k4⟩ := bind_mem k2
      refine ⟨((), s6), ⟨(ct, s1), h1, (sched, s2), h3, ?_⟩, k4⟩
      dsimp only
      rw [if_neg hs]
      refine ⟨(csc, s3), g1, (active, s4), g3, ?_⟩
      dsimp only
      rw [if_pos ha]
      exact ⟨(c, s5), k1, k3⟩
    · rename_i ha
      obtain ⟨⟨u, s5⟩, k1, k2⟩ := bind_mem g4
      refine ⟨((), s5), ⟨(ct, s1), h1, (sched, s2), h3, ?_⟩, k2⟩
      dsimp only
      rw [if_neg hs]
      refine ⟨(csc, s3), g1, (active, s4), g3, ?_⟩
      dsimp only
      rw [if_neg ha]
      exact k1

/-- **The preemption path**, without `NoVirtNext`. -/
theorem preemption_kept' (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs)
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME) (hag : fl4MinBudget = MIN_BUDGET)
    (hmax : maxTicksToUs = Aeneas.Std.core.num.U64.MAX.bv) (hconv : Fl4TicksToUsLegacyAgree)
    (v2 : config_ARM_GIC_V3 = false) (B : BudP aag σ)
    (hMid : ∀ y ∈ (preemptBudget σ).1, PasRefined aag y.2 → SigInv aag S y.2 ∧ NodesIn S y.2)
    {x : Unit × State Unit} (h : x ∈ ((fl4PreemptionPathIrq : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  rw [← Fl4ProofsA64.P3.preemptionPath_agreeA hlimit hag hmax hconv v2,
    ← fl4MaybeHandleInterrupt_eq_l4v v2] at h
  obtain ⟨y, hy, hx⟩ := preemptionPath_split _ h
  have K1 := preemptBudget_kept hm B hy
  have K2 := fl4MaybeHandleInterrupt_sig_true' hm hsend y.2 (hMid y hy K1.2) _ hx
  exact ⟨Integrity.trans K1.1 K2.1, K2.2.pas⟩


/-- **The preemption path** (with the `NoVirtNext` part of `hMid`, kept for callers). -/
theorem preemption_kept (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs)
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME) (hag : fl4MinBudget = MIN_BUDGET)
    (hmax : maxTicksToUs = Aeneas.Std.core.num.U64.MAX.bv) (hconv : Fl4TicksToUsLegacyAgree)
    (v2 : config_ARM_GIC_V3 = false) (B : BudP aag σ)
    (hMid : ∀ y ∈ (preemptBudget σ).1, PasRefined aag y.2 → (SigInv aag S y.2 ∧ NodesIn S y.2) ∧ NoVirtNext y.2)
    {x : Unit × State Unit} (h : x ∈ ((fl4PreemptionPathIrq : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 :=
  preemption_kept' hm hsend hlimit hag hmax hconv v2 B (fun y hy hp => (hMid y hy hp).1) h

end

end Fl4ProofsA64.P4
