/-
P4 (DESIGN.md §9), x86_64 confidentiality **W18 S5: the Rust runs of the `SysVMEnter` entry (no-VCPU fallback) at the witness pair**
(`ConfEntryVmEnterPreX`, over `ConfEntryFaultPreX`; prefix `cewn_`).

`S3Ev.vmEnter` runs `syscall.handle_syscall … fl4_abi.syscall.SysVMEnter` (`-23`, outside `SYSCALL_MIN … SYSCALL_MAX`), and its extended-spec event is
`.unknownSyscall fl4SysVMEnterNum`. In FL4 `handle_unknown_syscall` enters a VM only if `a.virtualization() != 0` and the current thread has a bound VCPU; at the
witness platform `warI1` (`noVirt_warI1`: `virtualization` answers 0 at every arch state) it falls through to `unknown_syscall_fault`, as any unknown number.
* `vmEnter_unk_sys`, `vmEnter_no_dbg`: `UnkSys` and `NoDbgSys` (its `SysVMEnter` clause is discharged by `NoVirt`) at `n = SysVMEnter`.
* `w1_two_runs_vmEnter`: the two distinct Rust runs at `w1 ≠ w1h`, through `unk_run_of`.
**Scope: the no-VCPU / non-virtualized fallback path; no guest VM is entered.**
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4` (as `w1_two_runs_unk`). No [J]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryFaultPreX

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
open Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

set_option maxHeartbeats 8000000

theorem vmEnter_unk_sys (s : WSt) : UnkSys (L := wL) fl4_abi.syscall.SysVMEnter s :=
  Or.inl (by first | (simp [fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SysVMEnter]; done) |
    (simp [fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SysVMEnter]; decide) | decide)

theorem vmEnter_no_dbg (s : WSt) (a : MachineState) : NoDbgSys (L := wL) JBoot.warI1 fl4_abi.syscall.SysVMEnter s a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => Or.inl (noVirt_warI1 _)⟩ <;>
    (simp [fl4_abi.syscall.SysDebugPutChar, fl4_abi.syscall.SysDebugDumpScheduler, fl4_abi.syscall.SysDebugHalt,
        fl4_abi.syscall.SysDebugSnapshot, fl4_abi.syscall.SysDebugCapIdentify, fl4_abi.syscall.SysDebugNameThread,
        fl4_abi.syscall.SysDebugGetThreadAffinity, fl4_abi.syscall.SysDebugSendIPI, fl4_abi.syscall.SysSetTLSBase,
        fl4_abi.syscall.SysVMEnter])

theorem w1_two_runs_vmEnter (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4) :
    (∃ r ev σ', syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState fl4_abi.syscall.SysVMEnter = ok r ∧
      KEvSpec (.sysU fl4_abi.syscall.SysVMEnter) true ev ∧ EvOut true ev JBootQ.σ1 σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ') ∧
    (∃ r ev σ', syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState fl4_abi.syscall.SysVMEnter = ok r ∧
      KEvSpec (.sysU fl4_abi.syscall.SysVMEnter) true ev ∧ EvOut true ev σ1h σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ') ∧
    w1h ≠ JBootQ.w1 ∧ σ1h ≠ JBootQ.σ1 :=
  ⟨unk_run_of O hFpu hFW hCfg jReachU40_w1I1 σ1_nonIdle _ (vmEnter_unk_sys _) (vmEnter_no_dbg _ _),
   unk_run_of O hFpu hFW hCfg σ1h_jReachU40 σ1_nonIdle _ (vmEnter_unk_sys _) (vmEnter_no_dbg _ _), w1h_ne, σ1h_ne⟩

end

end Fl4Proofs.P4
