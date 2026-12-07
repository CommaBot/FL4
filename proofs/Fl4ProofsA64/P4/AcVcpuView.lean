/-
P4 (DESIGN.md §9), S4 (`AcVcpuFinish`), AArch64: **the statement of the foreign-VCPU flush view** (`FlushViewOk`), proved by the
E2 executor (S1) and consumed by `AcVcpuFinish`'s assembly as a lemma parameter until then.

`HypView σ σ' y`: the content of `IntegrityHyp` for the VCPU `y` as an equality: same `numListRegs`, same `vcpuExtraLrs`, and the
same hardware-completed VCPU (`vcpuOfState`). `FlushViewOk vc`: `fl4VcpuFlush vc` (any state, any label of `vc`) is a `FlushRel`
step (the object / arch / machine frame of `AcVcpuFlush`) after which **every** VCPU's view is the one before: the saved
hardware state is exactly what `vcpuOfState` adds on top of the object, and every other VCPU is not current. No premises
(the lemma's proof needs none: the saves, `vcpuInvalidateActive` and the `armCurrentVcpu := none` of `vcpuFlush` are the
completion `vcpuOfState` describes).
-/
import Fl4ProofsA64.P4.AcVcpuFlush

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

/-- The hyp view of the VCPU `y` kept (an equality, `IntegrityHyp`'s content). -/
def HypView (σ σ' : State Unit) (y : ObjRef) : Prop :=
  σ.archState.armGicvcpuNumlistregs = σ'.archState.armGicvcpuNumlistregs ∧
  vcpuExtraLrs σ.archState.armGicvcpuNumlistregs (vcpuAt σ y) =
    vcpuExtraLrs σ'.archState.armGicvcpuNumlistregs (vcpuAt σ' y) ∧
  vcpuOfState σ.machineState.vcpuState (curVcpuOf σ.archState.armCurrentVcpu y) σ.archState.armGicvcpuNumlistregs (vcpuAt σ y) =
    vcpuOfState σ'.machineState.vcpuState (curVcpuOf σ'.archState.armCurrentVcpu y) σ'.archState.armGicvcpuNumlistregs (vcpuAt σ' y)

/-- **S1** (statement): the flush of the VCPU `vc`, whoever owns it, when the number of list registers fits the 64-bit register index
(`vcpuSave` reads LR `vreg` as `ofNat 64 vreg`; l4v bounds `numlistregs ≤ 64`). -/
def FlushViewOk (vc : ObjRef) : Prop :=
  ∀ σ : State Unit, σ.archState.armGicvcpuNumlistregs ≤ 2 ^ 64 → ∀ x ∈ ((fl4VcpuFlush vc : SMonad Unit Unit) σ).1, FlushRel vc σ x.2 ∧ ∀ y, HypView σ x.2 y

end

end Fl4ProofsA64.P4
