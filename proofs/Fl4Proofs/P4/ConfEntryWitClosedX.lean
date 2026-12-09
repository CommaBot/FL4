/-
P4 (DESIGN.md §9), x86_64 confidentiality **W11 S4: the interrupt entry in lockstep** (`ConfEntryWitClosedX`, over `ConfEntryWitIrqX2`).

The scheduling-context and refill functions of the kernel specification (`refillBudgetCheck`, `commitTime`, `scheduleUsed`, ...) are `Rlt`: lockstep on every
`R`-related pair of states, by unfolding down to the leaves of `ConfEntryWitIrqX2` (`rlt`). No refill value is computed.
Named premises: none. No [J]/[W].
-/
import Fl4Proofs.P4.ConfEntryWitIrqX3

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ
open Classical

noncomputable section

attribute [local irreducible] getSchedContext updateSchedContext

section
variable {Z : Type} [StateExt Z]

theorem cewxc_Rinv_hins (p : ObjRef) : Rinv (refillHeadInsufficient p : RMonad Z Bool) := by unfold refillHeadInsufficient; rinv
theorem cewxc_Rinv_over (p : ObjRef) (u : Ticks) : Rinv (headRefillOverrun p u : RMonad Z Bool) := by unfold headRefillOverrun; rinv
theorem cewxc_Rinv_overlap (p : ObjRef) : Rinv (refillHeadOverlapping p : RMonad Z Bool) := by unfold refillHeadOverlapping; rinv
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact cewxc_Rinv_hins _)
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact cewxc_Rinv_over _ _)
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact cewxc_Rinv_overlap _)

theorem cewxc_isRR (p : ObjRef) : Rlt (isRoundRobin p : SMonad Z Bool) := by unfold isRoundRobin; rlt
theorem cewxc_popHead (p : ObjRef) : Rlt (refillPopHead p : SMonad Z Refill) := by unfold refillPopHead; rlt
theorem cewxc_updHd (p : ObjRef) (f : Refill → Refill) : Rlt (updateRefillHd p f : SMonad Z Unit) := by unfold updateRefillHd; rlt
theorem cewxc_updTl (p : ObjRef) (f : Refill → Refill) : Rlt (updateRefillTl p f : SMonad Z Unit) := by unfold updateRefillTl; rlt
theorem cewxc_addTail (p : ObjRef) (r : Refill) : Rlt (refillAddTail p r : SMonad Z Unit) := by unfold refillAddTail; rlt
attribute [local irreducible] isRoundRobin refillPopHead updateRefillHd updateRefillTl refillAddTail
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_isRR _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_popHead _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_updHd _ _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_updTl _ _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_addTail _ _)

theorem cewxc_merge (p : ObjRef) : Rlt (mergeNonoverlappingHeadRefill p : SMonad Z Unit) := by unfold mergeNonoverlappingHeadRefill; rlt
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_merge _)
theorem cewxc_hiLoop (p : ObjRef) : Rlt (headInsufficientLoop p : SMonad Z Unit) := by
  unfold headInsufficientLoop
  refine Rlt.while' (C := fun _ s => the (refillHeadInsufficient p s) = true) ?_ (fun _ => cewxc_merge p)
  intro s t hR _
  rw [cewxc_Rinv_hins p s t hR]
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_hiLoop _)


attribute [local irreducible] mergeNonoverlappingHeadRefill headInsufficientLoop
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_hiLoop _)

theorem cewxc_mergeOv (p : ObjRef) : Rlt (mergeOverlappingRefills p : SMonad Z Unit) := by unfold mergeOverlappingRefills; rlt
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_mergeOv _)
theorem cewxc_ovLoop (p : ObjRef) : Rlt (refillHeadOverlappingLoop p : SMonad Z Unit) := by
  unfold refillHeadOverlappingLoop
  refine Rlt.while' (C := fun _ s => the (refillHeadOverlapping p s) = true) ?_ (fun _ => cewxc_mergeOv p)
  intro s t hR _
  rw [cewxc_Rinv_overlap p s t hR]
attribute [local irreducible] mergeOverlappingRefills refillHeadOverlappingLoop
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_ovLoop _)

theorem cewxc_unblock (p : ObjRef) : Rlt (refillUnblockCheck p : SMonad Z Unit) := by unfold refillUnblockCheck; rlt
attribute [local irreducible] refillUnblockCheck
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_unblock _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| (refine Rlt.maybeM (fun _ => ?_) _))
theorem cewxc_ifCond (o : Option ObjRef) (a b : Option Bool) : Rlt (ifCondRefillUnblockCheck o a b : SMonad Z Unit) := by
  unfold ifCondRefillUnblockCheck; rlt
attribute [local irreducible] ifCondRefillUnblockCheck
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_ifCond _ _ _)

theorem cewxc_refills (p : ObjRef) : Rlt (getRefills p : SMonad Z (List Refill)) := by unfold getRefills; rlt
theorem cewxc_size (p : ObjRef) : Rlt (refillSize p : SMonad Z Nat) := by unfold refillSize; rlt
theorem cewxc_single (p : ObjRef) : Rlt (refillSingle p : SMonad Z Bool) := by unfold refillSingle; rlt
theorem cewxc_full (p : ObjRef) : Rlt (refillFull p : SMonad Z Bool) := by unfold refillFull; rlt
attribute [local irreducible] getRefills refillSize refillSingle refillFull
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_refills _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_size _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_single _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_full _)

theorem cewxc_used (p : ObjRef) (r : Refill) : Rlt (scheduleUsed p r : SMonad Z Unit) := by unfold scheduleUsed; rlt
attribute [local irreducible] scheduleUsed
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_used _ _)
theorem cewxc_chargeEntire (p : ObjRef) (u : Ticks) : Rlt (chargeEntireHeadRefill p u : SMonad Z Ticks) := by
  unfold chargeEntireHeadRefill; rlt
attribute [local irreducible] chargeEntireHeadRefill
theorem cewxc_overrun (p : ObjRef) (u : Ticks) : Rlt (handleOverrun p u : SMonad Z Ticks) := by
  unfold handleOverrun
  refine Rlt.while' (C := fun usage s => the (headRefillOverrun p usage s) = true) ?_ (fun u => cewxc_chargeEntire p u)
  intro s t hR a
  rw [cewxc_Rinv_over p a s t hR]
attribute [local irreducible] handleOverrun
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_overrun _ _)
theorem cewxc_budgetCheck (u : Ticks) : Rlt (refillBudgetCheck u : SMonad Z Unit) := by unfold refillBudgetCheck; rlt
theorem cewxc_budgetRR (u : Ticks) : Rlt (refillBudgetCheckRoundRobin u : SMonad Z Unit) := by
  unfold refillBudgetCheckRoundRobin; rlt
attribute [local irreducible] refillBudgetCheck refillBudgetCheckRoundRobin
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_budgetCheck _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_budgetRR _)
/-! ## Machine operations and the remaining leaves -/

theorem cewxc_assertOpt {α : Type} (o : Option α) : Rlt (NonDet.assertOpt o : SMonad Z α) := by
  cases o with
  | none => exact Rlt.fail'
  | some a => exact Rlt.pure' a
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_assertOpt _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact Rlt.threadGet _ (fun _ _ => rfl) _)

theorem cewxc_time_out {ms : MachineState} {x : Word64 × MachineState} (hx : x ∈ (getCurrentTime ms).1) :
    x = (BitVec.ofNat 64 (min (unat (-(getCurrentTimeBuffer + 1))) (unat ms.lastMachineTime + timeOracle (ms.timeState + 1))),
      { ms with timeState := ms.timeState + 1, lastMachineTime := BitVec.ofNat 64 (min (unat (-(getCurrentTimeBuffer + 1)))
        (unat ms.lastMachineTime + timeOracle (ms.timeState + 1))) }) := by
  simpa [getCurrentTime, Bind.bind, NonDet.bind, NonDet.modify, NonDet.gets, Pure.pure, NonDet.pure, Function.comp] using hx

theorem cewxc_dmo_time : Rlt (doMachineOp getCurrentTime : SMonad Z Word64) :=
  Rlt.dmo _ fun ms r x hx y hy => by
    rw [cewxc_time_out hx, cewxc_time_out hy]
    exact ⟨rfl, r, rfl⟩

/-- The accepted-line test of `getActiveIRQ`. -/
abbrev cewxc_masked (b : Bool) (ms : MachineState) : Prop :=
  ms.irqMasks (irqOracle (ms.irqState + 1)) = true ∨ irqOracle (ms.irqState + 1) = 0xFF ∨
    (b = true ∧ irqOracle (ms.irqState + 1) ∈ nonKernelIRQs)

theorem cewxc_irq_out {ms : MachineState} {b : Bool} {x : Option Irq × MachineState} (hx : x ∈ (getActiveIRQ b ms).1) :
    (cewxc_masked b ms ∧ x = (none, { ms with irqState := ms.irqState + 1 })) ∨
    (¬ cewxc_masked b ms ∧ x = (some (irqOracle (ms.irqState + 1)), { ms with irqState := ms.irqState + 1 })) := by
  simp [getActiveIRQ, Bind.bind, NonDet.bind, NonDet.modify, NonDet.gets, Pure.pure, NonDet.pure, Function.comp] at hx
  split at hx
  · rename_i h
    left; refine ⟨by simpa [cewxc_masked] using h, ?_⟩
    simpa [NonDet.pure] using hx
  · rename_i h
    right; refine ⟨by simpa [cewxc_masked] using h, ?_⟩
    simpa [NonDet.pure] using hx

theorem cewxc_dmo_irq (b : Bool) : Rlt (doMachineOp (getActiveIRQ b) : SMonad Z (Option Irq)) :=
  Rlt.dmo _ fun ms r x hx y hy => by
    rcases cewxc_irq_out hx with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> rcases cewxc_irq_out hy with ⟨hc', rfl⟩ | ⟨hc', rfl⟩
    · exact ⟨rfl, r, rfl⟩
    · exact (hc' hc).elim
    · exact (hc hc').elim
    · exact ⟨rfl, r, rfl⟩


macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_dmo_time)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_dmo_irq _)

theorem cewxc_setDl_rest (d : Word64) :
    ∀ ms (x : Unit × MachineState), x ∈ (setDeadline d ms).1 → ∃ r, x.2 = { ms with machineStateRest := r } := by
  intro ms x hx
  unfold setDeadline machineOpLift machineRestLift at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy1
  obtain ⟨⟨⟨r, mr'⟩, s2⟩, hy2, hx⟩ := hx
  obtain ⟨-, rfl⟩ := hy2
  obtain ⟨y3, hy3, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy3
  obtain rfl := Set.mem_singleton_iff.1 hx
  exact ⟨mr', rfl⟩

theorem cewxc_ack_rest (irq : Irq) :
    ∀ ms (x : Unit × MachineState), x ∈ (ackInterrupt irq ms).1 → ∃ r, x.2 = { ms with machineStateRest := r } := by
  intro ms x hx
  obtain rfl := Set.mem_singleton_iff.1 hx
  exact ⟨ms.machineStateRest, rfl⟩

macro_rules | `(tactic| rlt_leaf) => `(tactic| exact Rlt.dmoRest _ (cewxc_setDl_rest _))
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact Rlt.dmoRest _ (cewxc_ack_rest _))
theorem cewxc_ackDl : Rlt (doMachineOp ackDeadlineIRQ : SMonad Z Unit) := Rlt.dmoRest _ (cewxc_ack_rest _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_ackDl)

theorem cewxc_commit : Rlt (commitTime : SMonad Z Unit) := by unfold commitTime; rlt
attribute [local irreducible] commitTime
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_commit)
theorem cewxc_setNext : Rlt (setNextInterrupt : SMonad Z Unit) := by unfold setNextInterrupt; rlt
attribute [local irreducible] setNextInterrupt
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_setNext)
theorem cewxc_switch : Rlt (switchSchedContext : SMonad Z Unit) := by unfold switchSchedContext; rlt
attribute [local irreducible] switchSchedContext
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact cewxc_switch)
theorem cewxc_scAndTimer : Rlt (scAndTimer : SMonad Z Unit) := by unfold scAndTimer; rlt
theorem cewxc_updateTimeStamp : Rlt (updateTimeStamp : SMonad Z Unit) := by unfold updateTimeStamp; rlt

end

/-! ## `R` implies the policy equivalences at the witness policy -/

theorem cewxc_kh_ne {s t : State Unit} (h : cewx2_R s t) {p : ObjRef} (hp : p ≠ idT.bv) : t.kheap p = s.kheap p := by
  obtain ⟨a, r, rfl⟩ := h
  show cewx2_arch a s.kheap p = s.kheap p
  by_cases hT : ∃ tc, s.kheap idT.bv = some (.tcb tc)
  · obtain ⟨tc, h1⟩ := hT
    rw [cewx2_arch_tcb h1, Function.update_of_ne hp]
  · rw [cewx2_arch_id (fun tc h => hT ⟨tc, h⟩)]

theorem cewxc_kh_cases {s t : State Unit} (h : cewx2_R s t) (p : ObjRef) :
    t.kheap p = s.kheap p ∨ ∃ tc tc', s.kheap p = some (.tcb tc) ∧ t.kheap p = some (.tcb tc') := by
  by_cases hs : ∃ tc, s.kheap p = some (.tcb tc)
  · obtain ⟨tc, hs⟩ := hs
    obtain ⟨tc', ht, -⟩ := cewx2_kh_tcb h hs
    exact Or.inr ⟨tc, tc', hs, ht⟩
  · exact Or.inl (cewx2_kh_ntcb h (fun tc h' => hs ⟨tc, h'⟩))

theorem cewxc_pool {s t : State Unit} (h : cewx2_R s t) (x : DetExt) (p : ObjRef) :
    asidPoolOfX (liftX s x) p = asidPoolOfX (liftX t x) p := by
  unfold asidPoolOfX
  show (match s.kheap p with | some (.archObj (.asidPool pool)) => some pool | _ => none) =
    (match t.kheap p with | some (.archObj (.asidPool pool)) => some pool | _ => none)
  rcases cewxc_kh_cases h p with ht | ⟨tc, tc', hs, ht⟩
  · rw [ht]
  · rw [hs, ht]

theorem cewxc_states {s t : State Unit} (h : cewx2_R s t) (x : DetExt) (hf : s.archState.x64CurrentFpuOwner = none) (P : ExL → Prop)
    (hP : ∀ l, P l → l = ExL.lo ∨ l = ExL.mid) : StatesEquivForLabelsX aagWX P (liftX s x) (liftX t x) := by
  have ne : ∀ p, P (aagWX.objAbs p) → p ≠ idT.bv := fun p hp e => by
    subst e
    rw [cewx_idle_hi] at hp
    rcases hP _ hp with e | e <;> cases e
  obtain ⟨a, r, rfl⟩ := h
  exact
    { kheap := fun p hp => (cewxc_kh_ne ⟨a, r, rfl⟩ (ne p hp)).symm
      machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      cdt := fun _ _ => rfl
      cdtList := fun _ _ => rfl
      isOriginal := fun _ _ => rfl
      irqStates := fun _ _ => rfl
      irqNode := fun _ _ => rfl
      x64Irq := fun _ _ => rfl
      irqMasks := rfl
      ioPorts := fun _ _ => rfl
      readyQueues := fun _ _ => rfl
      asids := fun a' _ _ => ⟨rfl, fun p _ => ⟨by rw [cewxc_pool ⟨a, r, rfl⟩ x p], fun q q' h1 h2 => by
        rw [cewxc_pool ⟨a, r, rfl⟩ x p, h2] at h1; exact (congrArg (fun q => q (asidLowBitsOf a')) (Option.some.inj h1)).symm⟩⟩
      releaseQueue := rfl
      fpu := fun u _ => by simp [hwFpuOfX, liftX, cewx2_Ψ, hf] }

/-- **`R` is `ReadsEquivX` and `AffectsEquivX` of the `DetExt` lifts** (the policy `aagWX`; no FPU owner). -/
theorem cewxc_reads {s t : State Unit} (h : cewx2_R s t) (x : DetExt) (hf : s.archState.x64CurrentFpuOwner = none) :
    ReadsEquivX aagWX (liftX s x) (liftX t x) := by
  obtain ⟨a, r, rfl⟩ := h
  exact
    { states := fun d hd => cewxc_states ⟨a, r, rfl⟩ x hf _ (fun l e => by subst e; exact cewx_reads hd)
      curThread := rfl
      curDomain := rfl
      schedulerAction := rfl
      irqState := rfl
      curTime := rfl
      consumedTime := rfl
      domainTime := rfl
      domSched := rfl
      curSc := fun _ => rfl
      workUnits := rfl
      timeState := rfl
      lastMachineTime := rfl
      releaseQueue := rfl
      idleSc := rfl
      x64Plat := rfl
      x64NumIoapics := rfl
      x64IoapicNirqs := rfl }

theorem cewxc_affects {s t : State Unit} (h : cewx2_R s t) (x : DetExt) (hf : s.archState.x64CurrentFpuOwner = none) :
    AffectsEquivX aagWX ExL.lo (liftX s x) (liftX t x) :=
  fun _ => cewxc_states h x hf _ (fun _ e => cewx_reads e)

section
variable {Z : Type} [StateExt Z]
end

end

end Fl4Proofs.P4
