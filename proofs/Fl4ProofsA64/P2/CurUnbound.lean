/-
# `CurUnbound`: the invoking thread has no bound VCPU (AArch64)

One shared definition for P2-A64I's `GateEp`, P2-A64VT's `VtEntA`, `vxa`'s `VxPreR.hub` and the top's `VcEnt.ctub`.

**[P]** on the native entries (`syscall_local`, `vm_fault`, `timer_irq`, `set_timer`, `rr`, `nbw`, `ARMVCPURun` entry):
enforced by `crates/fl4-kernel-aarch64/src/entry.rs` (bound threads go to the gate).
On the `fl4_entry_vcpu_run` entries (`local_vm_timer_irq`, `local_arm_vcpu_run_exit`) it currently relies on a kernel
fix the Architect is preparing (`decode_set_tcb` / `decode_run` / `entry.rs`), so that `RUN_VCPU ≠ 0 → VCPU = 0`
holds unconditionally (on current `main`, `ARMVCPUSetTCB(v2, T)` while `T` is `RUNNING_VM` with `RUN_VCPU = v1`
reaches `RUN_VCPU = v1 ∧ VCPU = v2`).
-/
import Fl4ProofsA64.P2.OwnMap

namespace Fl4ProofsA64.P2

open Aeneas.Std in
/-- **[P]** The invoking thread `cur` has no bound VCPU (`vcpuOf cur = 0`). See the module docstring. -/
def CurUnbound (vcpuOf : U64 → U64) (cur : U64) : Prop := vcpuOf cur = 0#u64

end Fl4ProofsA64.P2
