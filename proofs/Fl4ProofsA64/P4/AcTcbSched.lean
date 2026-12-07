/-
P4 (DESIGN.md §9), S2c, AArch64: **scheduler primitives keep `Integrity` and `PasRefined`** under S0's
`pasMayEditReadyQueues` flag (`hmq`, the flag `call_kernel_integrity` assumes; l4v `integrity_ready_queues`):
`setTcbQueue`, `tcbSchedAction`, `rescheduleRequired`, `tcbReleaseRemove`, `possibleSwitchTo`, and the pure reads and
asserts they use.

`FrameQT` is S1's `Frame` without the two queue fields: with `hmq` those clauses are `Or.inl`. A scheduler action is not
read by `IntegritySubjects`, so `setSchedulerAction` is a `Frame`.

Named premise: `hmq : aag.mayEditReadyQueues` (S0 flag; every theorem here that edits a queue takes it). No other premise.
New module; no existing statement changed.
-/
import Fl4ProofsA64.P4.AcTcbNtfn

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- `Frame` without the ready / release queues. -/
structure FrameQT (σ σ' : State Z) : Prop where
  kheap : σ'.kheap = σ.kheap
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap
  irqNode : σ'.interruptIrqNode = σ.interruptIrqNode
  irqState : σ'.interruptStates = σ.interruptStates
  machine : MachineKeep σ.machineState σ'.machineState
  arch : σ'.archState = σ.archState

theorem Integrity.of_frameQT {σ σ' : State Z} (hmq : aag.mayEditReadyQueues) (h : FrameQT σ σ') : Integrity aag σ σ' where
  obj x := by rw [h.kheap] <;> exact IntegrityObj.refl _ _
  cdt q := Or.inl (by simp [cdtView, h.cdt, h.orig])
  irq i := by rw [h.irqNode, h.irqState] <;> exact IntegrityIrq.refl _ _ _ _
  rq d p := Or.inl hmq
  relq := Or.inl hmq
  mem x := .orefl (by rw [h.machine.mem])
  dev x := .orefl (by rw [h.machine.dev])
  asids x a := IntegrityAsids.of_eq h.kheap h.arch x a
  hyp x := by
    refine ⟨by rw [h.arch], fun _ => ?_⟩
    have hv : vcpuAt σ' x = vcpuAt σ x := by simp [vcpuAt, h.kheap]
    rw [hv, h.arch, h.machine.vcpu]
    exact ⟨rfl, VcpuRunRel.refl _ _⟩
  fpu x := fun _ => by
    have : tcbOf σ' = tcbOf σ := by funext p; simp [tcbOf, h.kheap]
    simp [fpuOfState, this, h.machine.fpu]

theorem PasRefined.of_frameQ {σ σ' : State Z} (hp : PasRefined aag σ) (h : FrameQT σ σ') : PasRefined aag σ' :=
  PasRefined.of_same hp h.kheap h.cdt h.irqNode (by rw [h.arch])

theorem PIV.modifyQ (hmq : aag.mayEditReadyQueues) (f : State Z → State Z) (hF : ∀ s, FrameQT s (f s)) :
    PIV aag (NonDet.modify f : SMonad Z Unit) :=
  IV.modify f (fun s _ => Integrity.of_frameQT hmq (hF s)) fun s hs => hs.of_frameQ (hF s)

/-! ### Reads and asserts -/

theorem PIV.assert (P : Prop) : PIV aag (NonDet.assert P : SMonad Z Unit) := by
  intro s hs y hy
  obtain ⟨-, e⟩ := hy
  subst e
  exact ⟨Integrity.refl _ _, hs⟩

theorem PIV.assertOpt {α : Type} (o : Option α) : PIV aag (NonDet.assertOpt o : SMonad Z α) := by
  cases o with
  | none => exact IV.fail
  | some a => exact PIV.pure a

theorem PIV.threadGet {α : Type} (f : Tcb → α) (t : ObjRef) : PIV aag (threadGet f t : SMonad Z α) := by
  intro s hs y hy
  obtain ⟨x, hk, e⟩ := threadGet_memT hy
  rw [e]
  exact ⟨Integrity.refl _ _, hs⟩

/-! ### Queue edits -/

theorem setSchedulerAction_piv (a : SchedulerAction) : PIV aag (setSchedulerAction a : SMonad Z Unit) :=
  PIV.modify _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩

theorem setTcbQueue_piv (hmq : aag.mayEditReadyQueues) (d : Domain) (p : Priority) (q : ReadyQueue) :
    PIV aag (setTcbQueue d p q : SMonad Z Unit) :=
  PIV.modifyQ hmq _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩

theorem tcbSchedAction_piv (hmq : aag.mayEditReadyQueues) (act : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) :
    PIV aag (tcbSchedAction act t : SMonad Z Unit) := by
  unfold tcbSchedAction
  refine PIV.bind (PIV.threadGet _ _) fun d => PIV.bind (PIV.threadGet _ _) fun p => ?_
  refine PIV.bind ?_ fun q => PIV.bind (PIV.pure _) fun q' => setTcbQueue_piv hmq _ _ _
  unfold getTcbQueue
  exact PIV.bind (PIV.gets _) fun _ => PIV.pure _

theorem tcbReleaseRemove_piv (hmq : aag.mayEditReadyQueues) (t : ObjRef) : PIV aag (tcbReleaseRemove t : SMonad Z Unit) := by
  unfold tcbReleaseRemove
  refine PIV.bind (PIV.gets _) fun qs => PIV.bind ?_ fun _ => PIV.bind (PIV.pure _) fun qs' => ?_
  · exact PIV.when _ fun _ => PIV.modifyQ hmq _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩
  · exact PIV.modifyQ hmq _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩

theorem rescheduleRequired_piv (hmq : aag.mayEditReadyQueues) : PIV aag (rescheduleRequired : SMonad Z Unit) := by
  unfold rescheduleRequired
  refine PIV.bind (PIV.gets _) fun action => ?_
  cases action with
  | switchThread t =>
    dsimp only
    refine PIV.bind (PIV.gets _) fun sched => PIV.bind (PIV.when _ fun _ => ?_) fun _ => setSchedulerAction_piv _
    refine PIV.bind (PIV.threadGet _ _) fun scOpt => PIV.bind (PIV.assertOpt _) fun scp => ?_
    refine PIV.bind (PIV.getsThe _) fun suff => PIV.bind (PIV.getsThe _) fun ready => ?_
    exact PIV.bind (PIV.assert _) fun _ => tcbSchedAction_piv hmq _ _
  | resumeCurThread => dsimp only; exact setSchedulerAction_piv _
  | chooseNewThread => dsimp only; exact setSchedulerAction_piv _

theorem possibleSwitchTo_piv (hmq : aag.mayEditReadyQueues) (t : ObjRef) : PIV aag (possibleSwitchTo t : SMonad Z Unit) := by
  unfold possibleSwitchTo
  refine PIV.bind (PIV.threadGet _ _) fun scOpt => PIV.bind (PIV.gets _) fun inq => PIV.when _ fun _ => ?_
  refine PIV.bind (PIV.gets _) fun curDom => PIV.bind (PIV.threadGet _ _) fun targetDom =>
    PIV.bind (PIV.gets _) fun action => ?_
  refine PIV.ite _ (fun _ => tcbSchedAction_piv hmq _ _) fun _ => PIV.ite _ (fun _ => ?_) fun _ =>
    setSchedulerAction_piv _
  exact PIV.bind (rescheduleRequired_piv hmq) fun _ => tcbSchedAction_piv hmq _ _

end

end Fl4ProofsA64.P4
