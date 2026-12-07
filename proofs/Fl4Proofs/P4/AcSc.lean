/-
P4 (DESIGN.md §9), S2c, AArch64: **`invokeSchedControlConfigureFlags` keeps `Integrity` and `PasRefined`** (row c9;
l4v `SchedControl_AC` `invoke_sched_control_configure_flags`).  FL4's `decodeFl4SchedControlInvocation` yields the
same `SchedControlInvocation`, so this covers both.

Premise: the configured scheduling context is subject-owned, `aag.objAbs scPtr = aag.subject` (l4v
`is_subject aag sc_ptr`; from the `SchedContextCap` in the invoked SchedControl decode's extra cap and `PolicyWf.1`,
discharged at the S3b entry layer), and `hmq : aag.mayEditReadyQueues` (S0 flag) for the queue edits and the
refill charge of `commitTime` (S0 clause `scCharge`).  Refill / consumed / `refillMax` updates of any scheduling
context are allowed under `hmq` (`PIV.updateSc_charge`), period / budget / badge / sporadic updates need ownership.
-/
import Fl4Proofs.P4.AcScBase
import Fl4Proofs.P4.AcTcbSched

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- The scheduling context may have its refills edited: owned, or any under `hmq`. -/
abbrev ScW (aag : PASX L) (p : ObjRef) : Prop := aag.objAbs p = aag.subject ∨ aag.mayEditReadyQueues

theorem PIV.updateSc_w {p : ObjRef} (hw : ScW aag p) {f : SchedContext → SchedContext}
    (hf : ∀ s, ∃ r c m, f s = { s with scRefills := r, scConsumed := c, scRefillMax := m }) :
    PIV aag (updateSchedContext p f : SMonad Z Unit) := by
  rcases hw with h | h
  · exact PIV.updateSc_owned h (fun s => Or.inl (by obtain ⟨r, c, m, e⟩ := hf s; rw [e])) (fun s => (by obtain ⟨r, c, m, e⟩ := hf s; rw [e]))
      (fun s => Or.inl (by obtain ⟨r, c, m, e⟩ := hf s; rw [e]))
  · exact PIV.updateSc_charge h hf

theorem PIV.mapM {α β : Type} {f : α → SMonad Z β} (h : ∀ a, PIV aag (f a)) :
    ∀ l : List α, PIV aag (NonDet.mapM f l : SMonad Z (List β))
  | [] => by unfold NonDet.mapM; exact PIV.pure _
  | a :: l => by
    unfold NonDet.mapM
    exact PIV.bind (h a) fun _ => PIV.bind (PIV.mapM h l) fun _ => PIV.pure _

theorem PIV.reprogram : PIV aag (NonDet.modify (fun s : State Z => { s with reprogramTimer := true }) : SMonad Z Unit) :=
  PIV.modify _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩

/-! ### Refill primitives (refills only) -/

theorem updateRefillHd_piv {p : ObjRef} (hw : ScW aag p) (f : Refill → Refill) :
    PIV aag (updateRefillHd p f : SMonad Z Unit) := by
  unfold updateRefillHd
  exact PIV.updateSc_w hw fun s => ⟨_, s.scConsumed, s.scRefillMax, rfl⟩

theorem updateRefillTl_piv {p : ObjRef} (hw : ScW aag p) (f : Refill → Refill) :
    PIV aag (updateRefillTl p f : SMonad Z Unit) := by
  unfold updateRefillTl
  exact PIV.updateSc_w hw fun s => ⟨_, s.scConsumed, s.scRefillMax, rfl⟩

theorem refillAddTail_piv {p : ObjRef} (hw : ScW aag p) (r : Refill) : PIV aag (refillAddTail p r : SMonad Z Unit) := by
  unfold refillAddTail
  exact PIV.updateSc_w hw fun s => ⟨_, s.scConsumed, s.scRefillMax, rfl⟩

theorem isRoundRobin_piv (p : ObjRef) : PIV aag (isRoundRobin p : SMonad Z Bool) := by
  unfold isRoundRobin
  exact PIV.bind (PIV.getSchedContext p) fun _ => PIV.pure _

theorem refillPopHead_piv {p : ObjRef} (hw : ScW aag p) : PIV aag (refillPopHead p : SMonad Z Refill) := by
  unfold refillPopHead
  refine PIV.bind (PIV.getsThe _) fun _ => PIV.bind ?_ fun _ => PIV.pure _
  exact PIV.updateSc_w hw fun s => ⟨_, s.scConsumed, s.scRefillMax, rfl⟩

theorem maybeAddEmptyTail_piv {p : ObjRef} (hw : ScW aag p) : PIV aag (maybeAddEmptyTail p : SMonad Z Unit) := by
  unfold maybeAddEmptyTail
  refine PIV.bind (isRoundRobin_piv p) fun robin => PIV.when _ fun _ => ?_
  exact PIV.bind (PIV.getsThe _) fun _ => PIV.bind (PIV.pure _) fun _ => refillAddTail_piv hw _

theorem mergeNonoverlappingHeadRefill_piv {p : ObjRef} (hw : ScW aag p) :
    PIV aag (mergeNonoverlappingHeadRefill p : SMonad Z Unit) := by
  unfold mergeNonoverlappingHeadRefill
  exact PIV.bind (refillPopHead_piv hw) fun _ => PIV.bind (updateRefillHd_piv hw _) fun _ => updateRefillHd_piv hw _

theorem headInsufficientLoop_piv {p : ObjRef} (hw : ScW aag p) : PIV aag (headInsufficientLoop p : SMonad Z Unit) := by
  unfold headInsufficientLoop
  exact IV.whileLoop (fun _ => mergeNonoverlappingHeadRefill_piv hw) ()

theorem scheduleUsed_piv {p : ObjRef} (hw : ScW aag p) (n : Refill) : PIV aag (scheduleUsed p n : SMonad Z Unit) := by
  unfold scheduleUsed
  refine PIV.bind (PIV.bind (PIV.getSchedContext p) fun _ => PIV.pure _) fun _ => PIV.bind (PIV.assert _) fun _ => ?_
  refine PIV.bind (PIV.getsThe _) fun tail => ?_
  refine PIV.ite _ (fun _ => updateRefillTl_piv hw _) fun _ => ?_
  refine PIV.bind (PIV.bind (PIV.getSchedContext p) fun _ => PIV.pure _) fun full => ?_
  refine PIV.ite _ (fun _ => refillAddTail_piv hw _) fun _ => ?_
  exact PIV.bind (updateRefillTl_piv hw _) fun _ => updateRefillTl_piv hw _

theorem getRefills_piv (p : ObjRef) : PIV aag (getRefills p : SMonad Z (List Refill)) := by
  unfold getRefills
  exact PIV.bind (PIV.getSchedContext p) fun _ => PIV.pure _

theorem refillSingle_piv (p : ObjRef) : PIV aag (refillSingle p : SMonad Z Bool) := by
  unfold refillSingle refillSize
  exact PIV.bind (PIV.bind (getRefills_piv p) fun _ => PIV.pure _) fun _ => PIV.pure _

theorem chargeEntireHeadRefill_piv {p : ObjRef} (hw : ScW aag p) (u : Ticks) :
    PIV aag (chargeEntireHeadRefill p u : SMonad Z Ticks) := by
  unfold chargeEntireHeadRefill
  refine PIV.bind (PIV.getsThe _) fun _ => PIV.bind (PIV.getSchedContext p) fun _ => ?_
  refine PIV.bind (refillSingle_piv p) fun single => ?_
  dsimp only
  refine PIV.ite _ (fun _ => PIV.bind (updateRefillHd_piv hw _) fun _ => PIV.pure _) fun _ => ?_
  exact PIV.bind (refillPopHead_piv hw) fun _ => PIV.bind (scheduleUsed_piv hw _) fun _ => PIV.pure _

theorem handleOverrun_piv {p : ObjRef} (hw : ScW aag p) (u : Ticks) : PIV aag (handleOverrun p u : SMonad Z Ticks) := by
  unfold handleOverrun
  exact IV.whileLoop (fun usage => chargeEntireHeadRefill_piv hw usage) u

/-! ### `commitTime` (charge of the current scheduling context, under `hmq`) -/

theorem refillBudgetCheckRoundRobin_piv (hmq : aag.mayEditReadyQueues) (u : Ticks) :
    PIV aag (refillBudgetCheckRoundRobin u : SMonad Z Unit) := by
  unfold refillBudgetCheckRoundRobin
  exact PIV.bind (PIV.gets _) fun p => PIV.bind (updateRefillHd_piv (Or.inr hmq) _) fun _ =>
    updateRefillTl_piv (Or.inr hmq) _

theorem refillBudgetCheck_piv (hmq : aag.mayEditReadyQueues) (u : Ticks) :
    PIV aag (refillBudgetCheck u : SMonad Z Unit) := by
  unfold refillBudgetCheck
  have hw : ∀ p, ScW aag p := fun _ => Or.inr hmq
  refine PIV.bind (PIV.gets _) fun p => PIV.bind (isRoundRobin_piv p) fun robin => PIV.bind (PIV.assert _) fun _ => ?_
  refine PIV.bind (handleOverrun_piv (hw p) u) fun u' => PIV.bind (PIV.getsThe _) fun head => ?_
  refine PIV.bind (PIV.when _ fun _ => ?_) fun _ => headInsufficientLoop_piv (hw p)
  exact PIV.bind (PIV.getSchedContext p) fun _ => PIV.bind (PIV.pure _) fun _ =>
    PIV.bind (updateRefillHd_piv (hw p) _) fun _ => PIV.bind (updateRefillHd_piv (hw p) _) fun _ =>
      scheduleUsed_piv (hw p) _

theorem commitTime_piv (hmq : aag.mayEditReadyQueues) : PIV aag (commitTime : SMonad Z Unit) := by
  unfold commitTime
  refine PIV.bind (PIV.gets _) fun csc => PIV.bind (PIV.getsThe _) fun active => PIV.bind (PIV.gets _) fun _ => ?_
  refine PIV.bind (PIV.when _ fun _ => ?_) fun _ => PIV.modify _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩
  refine PIV.bind (PIV.gets _) fun consumed => PIV.bind (PIV.when _ fun _ => ?_) fun _ => ?_
  · refine PIV.bind (isRoundRobin_piv csc) fun robin => PIV.ite _ (fun _ => refillBudgetCheckRoundRobin_piv hmq _)
      fun _ => refillBudgetCheck_piv hmq _
  · exact PIV.updateSc_charge hmq fun s => ⟨s.scRefills, _, s.scRefillMax, rfl⟩

/-! ### `refillNew`, `refillUpdate` (owned scheduling context) -/

theorem refillNew_piv {p : ObjRef} (hown : aag.objAbs p = aag.subject) (m : Nat) (b per : Ticks) :
    PIV aag (refillNew p m b per : SMonad Z Unit) := by
  unfold refillNew
  have o : ∀ f : SchedContext → SchedContext, (∀ s, (f s).scTcb = s.scTcb) → (∀ s, (f s).scReplies = s.scReplies) → (∀ s, (f s).scYieldFrom = s.scYieldFrom) →
      PIV aag (updateSchedContext p f : SMonad Z Unit) :=
    fun f hf hr hy => PIV.updateSc_owned hown (fun s => Or.inl (hf s)) hr (fun s => Or.inl (hy s))
  refine PIV.bind (PIV.gets _) fun _ => PIV.bind (o _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ => PIV.bind (o _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ =>
    PIV.bind (o _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ => PIV.bind (PIV.pure _) fun _ => PIV.bind (o _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ => ?_
  exact maybeAddEmptyTail_piv (Or.inl hown)

theorem refillUpdate_piv {p : ObjRef} (hown : aag.objAbs p = aag.subject) (per b : Ticks) (m : Nat) :
    PIV aag (refillUpdate p per b m : SMonad Z Unit) := by
  unfold refillUpdate
  have hw : ScW aag p := Or.inl hown
  have o : ∀ f : SchedContext → SchedContext, (∀ s, (f s).scTcb = s.scTcb) → (∀ s, (f s).scReplies = s.scReplies) → (∀ s, (f s).scYieldFrom = s.scYieldFrom) →
      PIV aag (updateSchedContext p f : SMonad Z Unit) :=
    fun f hf hr hy => PIV.updateSc_owned hown (fun s => Or.inl (hf s)) hr (fun s => Or.inl (hy s))
  refine PIV.bind (o _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ => PIV.bind (o _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ => PIV.bind (o _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ =>
    PIV.bind (o _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ => PIV.bind (PIV.getsThe _) fun _ => ?_
  refine PIV.bind (PIV.when _ fun _ => ?_) fun _ => PIV.bind (PIV.getsThe _) fun head => ?_
  · exact PIV.bind (PIV.gets _) fun _ => updateRefillHd_piv hw _
  refine PIV.ite _ (fun _ => PIV.bind (updateRefillHd_piv hw _) fun _ => maybeAddEmptyTail_piv hw) fun _ => ?_
  exact PIV.bind (PIV.pure _) fun _ => PIV.bind (PIV.pure _) fun _ => refillAddTail_piv hw _

/-! ### `schedContextResume` -/

theorem tcbReleaseEnqueue_piv (hmq : aag.mayEditReadyQueues) (t : ObjRef) :
    PIV aag (tcbReleaseEnqueue t : SMonad Z Unit) := by
  unfold tcbReleaseEnqueue readyTimesAppend orderedInsert
  refine PIV.bind (PIV.gets _) fun q => PIV.bind ?_ fun q' => PIV.bind ?_ fun _ => PIV.when _ fun _ => PIV.reprogram
  · exact PIV.bind (PIV.getsThe _) fun _ => PIV.bind (PIV.mapM (fun _ => PIV.getsThe _) _) fun _ =>
      PIV.bind (PIV.pure _) fun _ => PIV.bind (PIV.pure _) fun _ => PIV.pure _
  · exact PIV.modifyQ hmq _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩

theorem postpone_piv (hmq : aag.mayEditReadyQueues) (p : ObjRef) : PIV aag (postpone p : SMonad Z Unit) := by
  unfold postpone
  refine PIV.bind (PIV.bind (PIV.getSchedContext p) fun _ => PIV.pure _) fun o => PIV.bind (PIV.assertOpt _) fun t => ?_
  exact PIV.bind (tcbSchedAction_piv hmq _ t) fun _ => PIV.bind (tcbReleaseEnqueue_piv hmq t) fun _ => PIV.reprogram

theorem schedContextResume_piv (hmq : aag.mayEditReadyQueues) (p : ObjRef) :
    PIV aag (schedContextResume p : SMonad Z Unit) := by
  unfold schedContextResume
  refine PIV.bind (PIV.getSchedContext p) fun sc => PIV.bind (PIV.assertOpt _) fun t => PIV.bind (PIV.gets _) fun sched => ?_
  refine PIV.when _ fun _ => PIV.bind (PIV.threadGet _ _) fun ts => PIV.bind (PIV.getsThe _) fun _ =>
    PIV.bind (PIV.getsThe _) fun _ => PIV.when _ fun _ => ?_
  refine PIV.bind (PIV.threadGet _ _) fun _ => PIV.bind (PIV.threadGet _ _) fun _ => PIV.bind ?_ fun q =>
    PIV.bind (PIV.assert _) fun _ => postpone_piv hmq p
  unfold getTcbQueue
  exact PIV.bind (PIV.gets _) fun _ => PIV.pure _

/-! ### The invocation -/

/-- The continuation of `invokeSchedControlConfigureFlags` after the refills are set (`do`-notation copies it into
each branch of the `if`). -/
def scConfigTail (p : ObjRef) (sc : SchedContext) (badge : Badge) (flag : Data) : SMonad Z Unit := do
  NonDet.when (sc.scTcb ≠ none) <| do
    schedContextResume p
    let tcbPtr ← NonDet.assertOpt sc.scTcb
    let st ← getThreadState tcbPtr
    let ct ← NonDet.gets fun s : State Z => s.curThread
    if tcbPtr = ct then rescheduleRequired
    else NonDet.when (runnable st) <| possibleSwitchTo tcbPtr
  setScObjRef scBadgeUpdate p badge
  setScObjRef scSporadicUpdate p (testBit flag scSporadicFlag)

theorem scConfigTail_piv (hmq : aag.mayEditReadyQueues) {p : ObjRef} (hown : aag.objAbs p = aag.subject)
    (sc : SchedContext) (badge : Badge) (flag : Data) : PIV aag (scConfigTail p sc badge flag : SMonad Z Unit) := by
  unfold scConfigTail
  refine PIV.bind (PIV.when _ fun _ => ?_) fun _ => PIV.bind (PIV.updateSc_owned hown (fun s => Or.inl rfl) (fun s => rfl)) fun _ =>
    PIV.updateSc_owned hown (fun s => Or.inl rfl) (fun s => rfl)
  exact PIV.bind (schedContextResume_piv hmq p) fun _ => PIV.bind (PIV.assertOpt _) fun t =>
    PIV.bind (PIV.threadGet _ _) fun st => PIV.bind (PIV.gets _) fun ct =>
      PIV.ite _ (fun _ => rescheduleRequired_piv hmq) fun _ => PIV.when _ fun _ => possibleSwitchTo_piv hmq t

/-- **`invokeSchedControlConfigureFlags` keeps `Integrity ∧ PasRefined`** for a subject-owned scheduling context. -/
theorem invokeSchedControlConfigureFlags_piv (hmq : aag.mayEditReadyQueues) {p : ObjRef}
    (hown : aag.objAbs p = aag.subject) (budget period : Ticks) (mrefills : Nat) (badge : Badge) (flag : Data) :
    PIV aag (invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags p budget period mrefills badge flag) :
      SMonad Z Unit) := by
  simp only [invokeSchedControlConfigureFlags]
  refine PIV.bind (PIV.getSchedContext p) fun sc => ?_
  have hT := scConfigTail_piv (Z := Z) hmq hown sc badge flag
  refine PIV.bind (PIV.when _ fun _ => ?_) fun _ => ?_
  · refine PIV.bind (PIV.assertOpt _) fun t => PIV.bind (tcbReleaseRemove_piv hmq t) fun _ =>
      PIV.bind (tcbSchedAction_piv hmq _ t) fun _ => PIV.bind (PIV.gets _) fun _ => PIV.when _ fun _ => commitTime_piv hmq
  refine PIV.ite _ (fun _ => PIV.bind (refillNew_piv hown _ _ _) fun _ => hT) fun _ => ?_
  refine PIV.bind (PIV.getsThe _) fun active => PIV.ite _ (fun _ => ?_) fun _ =>
    PIV.bind (refillNew_piv hown _ _ _) fun _ => hT
  refine PIV.bind (PIV.assertOpt _) fun t => PIV.bind (PIV.threadGet _ _) fun st => PIV.ite _ (fun _ => ?_) fun _ => ?_
  · exact PIV.bind (refillUpdate_piv hown _ _ _) fun _ => hT
  · exact PIV.bind (refillNew_piv hown _ _ _) fun _ => hT

end

end Fl4Proofs.P4
