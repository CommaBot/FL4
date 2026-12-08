/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, stage C2a-full: `archSwitchToThread` with no FPU `[S]`** (only the VCPU-free `[S]` remains).

WIP.
-/
import Fl4ProofsA64.P4.ConfSchedArchFpu

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- **A step that only rewrites unobserved state** is `StatesEquivFor` to its own start: the heap is rewritten TCB-to-TCB and agrees on the observed objects, the arch state keeps
the fields the equivalences read (`ArchKeep`), the machine memory/devices/VCPU state are kept, and the hardware FPU view of the observed objects is unchanged. -/
theorem StatesEquivFor.ofFpu {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} (σ : State DetExt)
    (K : ObjRef → Option KernelObject) (M : MachineState) (A : ArchState)
    (hk : ∀ x, P x → K x = σ.kheap x) (hc : ∀ p, K p = σ.kheap p ∨ ∃ t t', σ.kheap p = some (.tcb t) ∧ K p = some (.tcb t'))
    (hm : M.underlyingMemory = σ.machineState.underlyingMemory ∧ M.deviceState = σ.machineState.deviceState ∧ M.vcpuState = σ.machineState.vcpuState)
    (ht : A.armAsidTable = σ.archState.armAsidTable) (hvc : A.armCurrentVcpu = σ.archState.armCurrentVcpu)
    (hn : A.armGicvcpuNumlistregs = σ.archState.armGicvcpuNumlistregs) (hf : ∀ x, P x → hwFpuOf { σ with kheap := K, machineState := M, archState := A } x = hwFpuOf σ x) :
    StatesEquivFor P Q R S σ { σ with kheap := K, machineState := M, archState := A } := by
  have hp : ∀ p, asidPoolOf { σ with kheap := K, machineState := M, archState := A } p = asidPoolOf σ p := fun p => by
    rcases hc p with h | ⟨t, t', h1, h2⟩
    · simp [asidPoolOf, h]
    · simp [asidPoolOf, h1, h2]
  have hv : ∀ p, vcpuAt { σ with kheap := K, machineState := M, archState := A } p = vcpuAt σ p := fun p => by
    rcases hc p with h | ⟨t, t', h1, h2⟩
    · simp [vcpuAt, h]
    · simp [vcpuAt, h1, h2]
  exact
    { kheap := fun x hx => (hk x hx).symm
      machine := ⟨fun x _ => hm.1.symm ▸ rfl, fun x _ => hm.2.1.symm ▸ rfl⟩
      cdt := fun _ _ => rfl
      cdtList := fun _ _ => rfl
      isOriginal := fun _ _ => rfl
      irqStates := fun _ _ => rfl
      irqNode := fun _ _ => rfl
      readyQueues := fun _ _ => rfl
      asids := fun c _ _ => ⟨congrFun ht.symm _, fun p _ => ⟨by rw [hp], fun q q' h1 h2 => by rw [hp, h1] at h2; cases h2; rfl⟩⟩
      hyp := fun x _ => ⟨hn.symm, by rw [hvc], by simp [hwVcpuOf, hv, hm.2.2, hvc, hn]⟩
      fpu := fun x hx => (hf x hx).symm
      releaseQueue := rfl }

end

end Fl4ProofsA64.P4
