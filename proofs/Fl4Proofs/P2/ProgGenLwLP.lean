/-
# P2 (localvm): the program premises of `local_vm_syscall`'s VCPU state invocations (line P2-LVM gen 1)

The generated trees (`P2/ProgGenLw*.lean`, `xtask/scripts/gen_prog.py Lw vinvBodyG` on top of the chains up to
`Le`: 11 functions beyond them, `vcpu.decode` with its five loops, `vcpu.sanitize_vmcb`, `vcpu.reply`, `vinvPost`,
`vinvTailG`, `vinvBodyG`; `vcpu.decode`'s `Arch::vcpu_sync` calls are the leaf `AR.vcpu_sync` of
`P2/ProgGenSync.lean`, `ArchCall.vcpu_sync`) give, on every store and Arch instance:

* `vinv_isProg` / `vinv_noZero`: `localvm.handle_vcpu_invocation_local` is `R.vinvBodyG number slot v`, without
  `zero` / `clr` (the tree of `P2/LvmInvProgSrc.lean`'s `vinvBodyG`, equal to the body by `vinv_eq_G`; the body's
  own generated equation fails at its match on a tuple projection, as `hinvIo`'s).

So the [P] `IsProg` and [W] `NoZero` premises of the VCPU-invocation path hold for the concrete tree. Regenerate
(repo root):

```
X="proofs/Fl4Proofs/P2/IoPrune.lean proofs/Fl4Proofs/P2/IoProgSrc.lean proofs/Fl4Proofs/P2/InvProgSrc.lean proofs/Fl4Proofs/P2/InvPmProgSrc.lean proofs/Fl4Proofs/P2/LvmInvProgSrc.lean"; B="syscall.handle_vm_fault_local syscall.handle_syscall_local localtimer.handle_set_timer_local"
GEN_EXTRA="$X" GEN_RENAME="decIo=decIoG hinvIo=hinvIoG" GEN_BASE="$B ioBodyG localtimer.handle_timer_irq_local syscall.handle_reply_recv_vm_local localvm.handle_vcpu_exit_local localvm.handle_vm_timer_irq_local invBodyG invBodyPmG localvm.handle_vm_enter_local" GEN_BASE_MOD=Fl4Proofs.P2.ProgGenLeTop GEN_IMPORTS="Fl4Proofs.P2.ProgGenSync Fl4Proofs.P2.LvmInvProgSrc" python3 xtask/scripts/gen_prog.py Lw vinvBodyG
```

No named premises.
-/
import Fl4Proofs.P2.ProgGenLwTop
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P2.PathObl

/-- The VCPU-invocation body as `E2E.LocalPath.F`. -/
abbrev vinvBody (S : Type) (number : I64) (slot : obj.Slot) (v : U64) : ∀ {A : Type}, machine.Arch A →
    machine.Store S → S → A → Result (Bool × S × A) :=
  fun ar m s a => localvm.handle_vcpu_invocation_local m ar s a number slot v

/-- **`IsProg` for the VCPU-invocation body**: the generated tree on every store and Arch instance. -/
theorem vinv_isProg (S : Type) (number : I64) (slot : obj.Slot) (v : U64) :
    IsProg (vinvBody S number slot v) (R.vinvBodyG number slot v) := by
  intro A ar st
  funext s a
  show localvm.handle_vcpu_invocation_local st ar s a number slot v = _
  rw [vinv_eq_G, R.vinvBodyG_eq st ar, bind_proj3]

theorem vinv_noZero (number : I64) (slot : obj.Slot) (v : U64) : NoZero (R.vinvBodyG number slot v) :=
  R.vinvBodyG_nz number slot v

end Fl4Proofs.P2
