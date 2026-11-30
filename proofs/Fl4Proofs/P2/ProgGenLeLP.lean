/-
# P2 (localvm): the program premises of `local_vm_syscall` `SysVMEnter` (line P2-LVM, gen 1)

The generated trees (`P2/ProgGenLe*.lean`, `xtask/scripts/gen_prog.py Le localvm.handle_vm_enter_local` on top of
the L / Io / Tm / Lv / Cd / Pm chains: 9 functions beyond them, `vcpu.enter`, `complete_signal`, `sanitize_vmcs`,
`check_budget_restart`, `syscall_prefix` and their helpers) give, on every store and Arch instance:

* `venter_isProg` / `venter_noZero`: `localvm.handle_vm_enter_local` is
  `R.localvm.handle_vm_enter_local number v n`, without `zero` / `clr`.

So the [P] `IsProg` and [W] `NoZero` premises of the `SysVMEnter` path hold for the concrete tree, as
`vexit_isProg` / `vexit_noZero` (`P2/ProgGenLvLP.lean`) for `local_vm_exit`. Regenerate (repo root):

```
X="proofs/Fl4Proofs/P2/IoPrune.lean proofs/Fl4Proofs/P2/IoProgSrc.lean proofs/Fl4Proofs/P2/InvProgSrc.lean proofs/Fl4Proofs/P2/InvPmProgSrc.lean"; B="syscall.handle_vm_fault_local syscall.handle_syscall_local localtimer.handle_set_timer_local"
GEN_EXTRA="$X" GEN_RENAME="decIo=decIoG hinvIo=hinvIoG" GEN_BASE="$B ioBodyG localtimer.handle_timer_irq_local syscall.handle_reply_recv_vm_local localvm.handle_vcpu_exit_local localvm.handle_vm_timer_irq_local invBodyG invBodyPmG" GEN_BASE_MOD=Fl4Proofs.P2.ProgGenPmTop python3 xtask/scripts/gen_prog.py Le localvm.handle_vm_enter_local
```

No named premises.
-/
import Fl4Proofs.P2.ProgGenLeTop
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P2.PathObl

/-- The `SysVMEnter` body as `E2E.LocalPath.F`. -/
abbrev venterBody (S : Type) (number : I64) (v n : U64) : ∀ {A : Type}, machine.Arch A → machine.Store S → S → A →
    Result (Bool × S × A) :=
  fun ar m s a => localvm.handle_vm_enter_local m ar s a number v n

/-- **`IsProg` for the `SysVMEnter` body**: the generated tree on every store and Arch instance. -/
theorem venter_isProg (S : Type) (number : I64) (v n : U64) :
    IsProg (venterBody S number v n) (R.localvm.handle_vm_enter_local number v n) := by
  intro A ar st
  funext s a
  show localvm.handle_vm_enter_local st ar s a number v n = _
  rw [R.localvm.handle_vm_enter_local_eq st ar, bind_proj3]

theorem venter_noZero (number : I64) (v n : U64) : NoZero (R.localvm.handle_vm_enter_local number v n) :=
  R.localvm.handle_vm_enter_local_nz number v n

end Fl4Proofs.P2
