/-
P3x (aarch64, W10-S5 V2, stage S1): IPC / scheduler / interrupt `PI NeR` instances through the frame bridge (`ExtPresBrA`).
Each is `unfold; pi` over leaves that already have `SPresInst` / `VPresInst` or V1 instances.
-/
import Fl4ProofsA64.P3.ExtPresBrA
import Fl4ProofsA64.P3.ExtPresTopA
open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec
noncomputable section

/-! ## Leaves -/

instance epv_doMachineOp {α : Type} (mop : NonDet MachineState α) : PI NeR (doMachineOp (Z := Unit) mop) :=
  ⟨by unfold doMachineOp; pi⟩


/-- A read of the current VCPU, then a continuation: under `NE` the current VCPU is `none`, so only `k none` runs. -/
theorem epv_curBind' {β : Type} (k : Option (ObjRef × Bool) → SMonad Unit β) (h : PresR NeR (k none)) :
    PresR NeR (NonDet.gets (fun s : State Unit => s.archState.armCurrentVcpu) >>= k) :=
  fun σ x hx hN => by
    obtain ⟨y, hy, hx⟩ := hx
    have e : y = (σ.archState.armCurrentVcpu, σ) := hy
    subst e
    rw [hN.2] at hx
    exact h σ x hx hN

instance (priority := high) epv_curBind {β : Type} (k : Option (ObjRef × Bool) → SMonad Unit β) [h : PI NeR (k none)] :
    PI NeR (NonDet.gets (fun s : State Unit => s.archState.armCurrentVcpu) >>= k) := ⟨epv_curBind' k h.pres⟩

theorem epv_when_false {P : Prop} {d : Decidable P} (h : ¬P) (m : SMonad Unit Unit) :
    PresR NeR (@NonDet.when (State Unit) P d m) := by
  unfold NonDet.when; rw [if_neg h]; exact PresR.pure _

instance epv_modCurNone : PI NeR (NonDet.modify fun s : State Unit =>
    { s with archState := { s.archState with armCurrentVcpu := none } }) :=
  ⟨PresR.modify _ (fun s h => ⟨fun p ko e => h.1 p ko e, rfl⟩)⟩

instance epv_vcpuSave_none : PI NeR (vcpuSave (Z := Unit) none) := ⟨by unfold vcpuSave; exact PresR.fail⟩
instance epv_vcpuInvalidateActive : PI NeR (vcpuInvalidateActive (Z := Unit)) := ⟨by unfold vcpuInvalidateActive; pi⟩
instance epv_vcpuFlush : PI NeR (vcpuFlush (Z := Unit)) :=
  ⟨by unfold vcpuFlush; exact epv_curBind' _ (epv_when_false (fun h => h rfl) _)⟩
instance epv_headInsufficientLoop (p : ObjRef) : PI NeR (headInsufficientLoop (Z := Unit) p) :=
  ⟨by unfold headInsufficientLoop; pi⟩
/-- A TCB read, then a continuation: under `NE` the TCB has no VCPU. -/
theorem epv_tcbBind {β : Type} (t : ObjRef) (k : Tcb → SMonad Unit β)
    (h : ∀ tcb, tcb.tcbArch.tcbVcpu = none → PresR NeR (k tcb)) :
    PresR NeR (NonDet.getsThe (getTcb (Z := Unit) t) >>= k) := by
  intro σ x hx hN
  obtain ⟨y, hy, hx⟩ := hx
  have hy' : y ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy'; exact absurd hy' (Set.notMem_empty _)
  | some tcb =>
    rw [hg] at hy'
    have e1 : y = (tcb, σ) := hy'
    subst e1
    exact h tcb ((hN.1 t _ (getTcb_kheapA hg)).2.2.2 tcb rfl).1 σ x hx hN

instance epv_vcpuSwitch_none : PI NeR (vcpuSwitch (Z := Unit) none) :=
  ⟨by unfold vcpuSwitch; exact epv_curBind' _ (PresR.pure ())⟩

instance epv_archSwitchToThread (t : ObjRef) : PI NeR (archSwitchToThread (Z := Unit) t) :=
  ⟨by unfold archSwitchToThread; exact epv_tcbBind t _ (fun tcb hv => by rw [hv]; pi)⟩

instance epv_handleOverrun (p : ObjRef) (u : Ticks) : PI NeR (handleOverrun (Z := Unit) p u) :=
  ⟨by unfold handleOverrun; pi⟩

instance epv_getIrqState (irq : Irq) : PI NeR (getIrqState (Z := Unit) irq) := ⟨PresR.gets _⟩

/-! ## Scheduler, interrupts -/

instance (cap : Cap) : PI NeR (isFinalCap (Z := Unit) cap) := ⟨by unfold isFinalCap; pi⟩
instance (slot : CslotPtr) (cleanupInfo : Cap) : PI NeR (emptySlot (Z := Unit) slot cleanupInfo) := ⟨emptySlot_ne slot cleanupInfo⟩
set_option maxHeartbeats 1000000 in
instance (candidate : ObjRef) (ct : ObjRef) (ctSchdble : Bool) : PI NeR (scheduleSwitchThreadBranch (Z := Unit) candidate ct ctSchdble) := ⟨by unfold scheduleSwitchThreadBranch; pi⟩
instance : PI NeR (nextDomain (Z := Unit)) := ⟨by unfold nextDomain; pi⟩
instance : PI NeR (scheduleChooseNewThread (Z := Unit)) := ⟨by unfold scheduleChooseNewThread; pi⟩
instance : PI NeR (schedule (Z := Unit)) := ⟨by unfold schedule; pi⟩
instance : PI NeR (vgicMaintenance (Z := Unit)) := ⟨by unfold vgicMaintenance; pi⟩
instance (irq : Irq) : PI NeR (vppiEvent (Z := Unit) irq) := ⟨by unfold vppiEvent; pi⟩
instance (irq : Irq) : PI NeR (handleReservedIrq (Z := Unit) irq) := ⟨by unfold handleReservedIrq; pi⟩
instance (irq : Irq) : PI NeR (handleInterrupt (Z := Unit) irq) := ⟨by unfold handleInterrupt; pi⟩
instance (inKernel : Bool) : PI NeR (maybeHandleInterrupt (Z := Unit) inKernel) := ⟨by unfold maybeHandleInterrupt; pie⟩
instance : PI NeR (preemptionPoint (Z := Unit)) := ⟨by unfold preemptionPoint; pie⟩

end

end Fl4ProofsA64.P3.Sched
