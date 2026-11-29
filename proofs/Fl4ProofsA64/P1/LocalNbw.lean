/-
# P1 (AArch64): NBWait beside the serial gate, the number facts (line p2a64t)

`syscall.handle_nbwait_local` over `Fl4CoreA64` is the x86_64 text (line P2-NBW's
`P1/FastNBWait.lean`) with `NEXT_IP - 4` and one more cap arm (`HighVSpace`, declining). The two
number facts the refinement (`nbwait_local_same`) uses, over AArch64's (identical) numbering:

* `rng_nbwait` (x86_64 `rng_nbwait`): `SysNBWait` is in the native range;
* `nbw_ne_arms` (x86_64 `nbw_ne_arms`): it is none of `dispatch_syscall`'s earlier arms.

`nbwait_local_same` / `nbwait_local_decline` / `nbwait_local_triple` themselves are in
`P1/LocalNbwRun.lean`, over line p2a64's read-congruence layer (`P1/LocalVcpuKeep.lean`,
`LocalPre` in `P1/LocalVcpuRun.lean`, `check_budget_restart_suf` in `P1/FastVmLocal.lean`) and
`RoT` (`P1/LocalTimerBase.lean`).

No named premises.
-/
import Fl4ProofsA64.P1.LocalTimerSet
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

/-- The native syscall range: NBWait. -/
theorem rng_nbwait : ¬ fl4_abi.syscall.SysNBWait < fl4_abi.syscall.SYSCALL_MIN ∧
    ¬ fl4_abi.syscall.SysNBWait > fl4_abi.syscall.SYSCALL_MAX := by
  constructor
  · unfold fl4_abi.syscall.SysNBWait fl4_abi.syscall.SYSCALL_MIN
    first | decide | simp | (simp [IScalar.lt_equiv]) | (simp [IScalar.lt_equiv]; omega)
  · unfold fl4_abi.syscall.SysNBWait fl4_abi.syscall.SYSCALL_MAX
    first | decide | simp | (simp [IScalar.lt_equiv]) | (simp [IScalar.lt_equiv]; omega)

/-- NBWait is none of the `dispatch_syscall` arms before its own. -/
theorem nbw_ne_arms :
    ¬ fl4_abi.syscall.SysNBWait = fl4_abi.syscall.SysSend ∧
    ¬ fl4_abi.syscall.SysNBWait = fl4_abi.syscall.SysNBSend ∧
    ¬ fl4_abi.syscall.SysNBWait = fl4_abi.syscall.SysCall ∧
    ¬ fl4_abi.syscall.SysNBWait = fl4_abi.syscall.SysRecv ∧
    ¬ fl4_abi.syscall.SysNBWait = fl4_abi.syscall.SysNBRecv ∧
    ¬ fl4_abi.syscall.SysNBWait = fl4_abi.syscall.SysWait ∧
    ¬ fl4_abi.syscall.SysNBWait = fl4_abi.syscall.SysReplyRecv := by
  unfold fl4_abi.syscall.SysNBWait fl4_abi.syscall.SysSend fl4_abi.syscall.SysNBSend fl4_abi.syscall.SysCall
    fl4_abi.syscall.SysRecv fl4_abi.syscall.SysNBRecv fl4_abi.syscall.SysWait fl4_abi.syscall.SysReplyRecv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end Fl4ProofsA64.P1
