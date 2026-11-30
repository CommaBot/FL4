/-
# P2 (AArch64 vcpu run): the `ARMVCPURun` bodies' program premise (`IsProg`, `NoZero`) (line P2-A64V, gen 1)

The `ARMVCPURun` local paths of `fl4_core::localvm` (DESIGN.md §7), over `Fl4CoreA64`, as `P2/ProgVmF.lean` is
for the VM fault:

* `vrun_isProg` / `vrun_noZero`: AArch64's `localvm.handle_arm_vcpu_run_local` is the generated tree
  `R.vrunBodyG number slot vc n hw_ok` on every store and Arch instance, without a `zero` / `clr` node (the tree
  of `P2/VcpuRunProgSrc.lean`'s `vrunBodyG`, equal to the body by `vrun_eq_G`; the body's own generated equation
  fails at its match on a tuple projection, as x86_64's `vinv_isProg`);
* `vexitA_isProg` / `vexitA_noZero`: the same for `localvm.handle_arm_vcpu_run_exit_local`
  (`R.localvm.handle_arm_vcpu_run_exit_local vc stop w1 w2 w3 hvc`).

The trees are `P2/ProgGenVr*.lean`, last in the chain `Vf` → `Tm` → `St` → `Nb` → `Vr` (on top of
`P2/ProgGenNbTop.lean`, so they import together with the timer / set-timer / NBWait trees). Regenerate (repo
root):

```
GEN_EXTRA="proofs/Fl4ProofsA64/P2/VcpuRunProgSrc.lean" GEN_BASE="syscall.handle_vm_fault_local \
  localtimer.handle_timer_irq_local localtimer.handle_set_timer_local syscall.handle_nbwait_local" \
  GEN_BASE_MOD=Fl4ProofsA64.P2.ProgGenNbTop GEN_IMPORTS="Fl4ProofsA64.P2.VcpuRunProgSrc" \
  python3 xtask/scripts/gen_prog.py --arch aarch64 Vr vrunBodyG localvm.handle_arm_vcpu_run_exit_local
```

(38 functions beyond `Nb`: `vcpu.decode` with every VCPU label, `finish`, the VCPU register-copy loops not on
the timer path, whose measures `gen_prog.py`'s `MEASURE` names.)

So the [P] `IsProg` and [W] `NoZero` parts of the program premise of both paths hold for the concrete trees.

No premises.
-/
import Fl4ProofsA64.P2.ProgGenVrTop
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64

/-- The `ARMVCPURun` body as a family over the Arch instance (`E2E.LocalPath.F`). -/
abbrev vrunBody (S : Type) (number : Std.I64) (slot : obj.Slot) (vc n : U64) (hw_ok : Bool) :
    ∀ {A : Type}, machine.Arch A → machine.Store S → S → A → Result (Bool × S × A) :=
  fun ar m s a => localvm.handle_arm_vcpu_run_local m ar s a number slot vc n hw_ok

/-- **`IsProg` for the `ARMVCPURun` body**: it is the generated tree, on every store and Arch instance. -/
theorem vrun_isProg (S : Type) (number : Std.I64) (slot : obj.Slot) (vc n : U64) (hw_ok : Bool) :
    IsProg (vrunBody S number slot vc n hw_ok) (R.vrunBodyG number slot vc n hw_ok) := by
  intro A ar st
  funext s a
  show localvm.handle_arm_vcpu_run_local st ar s a number slot vc n hw_ok = _
  rw [vrun_eq_G, R.vrunBodyG_eq st ar, bind_proj3]

/-- The `ARMVCPURun` tree has no `zero` / `clr` node. -/
theorem vrun_noZero (number : Std.I64) (slot : obj.Slot) (vc n : U64) (hw_ok : Bool) :
    NoZero (R.vrunBodyG number slot vc n hw_ok) :=
  R.vrunBodyG_nz number slot vc n hw_ok

/-- The synchronous-exit body (`handle_arm_vcpu_run_exit_local`) as a family over the Arch instance. -/
abbrev vexitABody (S : Type) (vc stop w1 w2 w3 : U64) (hvc : Option (obj.Tcb × U64)) :
    ∀ {A : Type}, machine.Arch A → machine.Store S → S → A → Result (Bool × S × A) :=
  fun ar m s a => localvm.handle_arm_vcpu_run_exit_local m ar s a vc stop w1 w2 w3 hvc

/-- **`IsProg` for the synchronous-exit body**. -/
theorem vexitA_isProg (S : Type) (vc stop w1 w2 w3 : U64) (hvc : Option (obj.Tcb × U64)) :
    IsProg (vexitABody S vc stop w1 w2 w3 hvc) (R.localvm.handle_arm_vcpu_run_exit_local vc stop w1 w2 w3 hvc) := by
  intro A ar st
  funext s a
  rw [R.localvm.handle_arm_vcpu_run_exit_local_eq st ar, bind_proj3]

/-- The synchronous-exit tree has no `zero` / `clr` node. -/
theorem vexitA_noZero (vc stop w1 w2 w3 : U64) (hvc : Option (obj.Tcb × U64)) :
    NoZero (R.localvm.handle_arm_vcpu_run_exit_local vc stop w1 w2 w3 hvc) :=
  R.localvm.handle_arm_vcpu_run_exit_local_nz vc stop w1 w2 w3 hvc

end Fl4ProofsA64.P2.PathObl
