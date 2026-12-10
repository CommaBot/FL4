/-
P4 (DESIGN.md §9), x86_64 confidentiality **W23: the closed non-interference theorem for `SysCall` with `SchedContextConsumed` on the root thread's own scheduling-context cap** (`ConfEntryScCapClosedX`; prefix `cwr_`).

**`witPair_scConsumed_call_closed_x`** is the first closed x86 theorem whose syscall takes the success path and rewrites state. At the flag-set pair `cwr_sf scl_c scl_m` / `cwr_shf scl_c scl_m` (the root thread's `CAP` word is `scl_c` = the address of its SC cap, its `MSG_INFO` word is
label `SchedContextConsumed`, length 0) the unique outcome of `SysCall`'s body (`scb_sys`) is the state with the reply written into the caller's registers (badge, consumed time of the same SC, message info), the root's SC consumed time updated and the root thread restarted
(`scb_out`); if `checkBudgetRestart` returns false the body does not run (`cwx_run_mem` covers both branches). The theorem has the strong form of `witPair_call_closed_x`:
* the input facts: `PasRefined aagWX` of both worlds, `ReadsEquivX`, `AffectsEquivX lo`, and the two Rust stores differ;
* `∃` two Rust runs (`cwr_wf` / `cwr_whf`) of `syscall.handle_syscall … SysCall` that return `ok`, end at spec outcomes of `fl4KernelEntrySyscall` and satisfy `RJ` (`cwr_run_of`);
* **for all** pairs of spec outcomes `ReadsEquivX ∧ AffectsEquivX lo` (`cwr_pair_all`).
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4` (the Rust runs) and the clock premise `hSuf` (`cewx4_Suf` after the clock read, as in `witPair_call_closed_x`). No [J]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryScCapCloseX
import Fl4Proofs.P4.ConfEntryScCapEventX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-- **`SysCall` (`SchedContextConsumed` on the root's SC cap) at the flag-set root-thread pair: a closed 0-`[J]`, 0-`[S]` Rust-level two-run non-interference theorem** (module docstring). -/
theorem witPair_scConsumed_call_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP (cwr_sf scl_c scl_m).curThread (cwr_sf scl_c scl_m)).1,
      ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    (PasRefined aagWX (liftX (cwr_sf scl_c scl_m) xExt) ∧ PasRefined aagWX (liftX (cwr_shf scl_c scl_m) xExt) ∧
      ReadsEquivX aagWX (liftX (cwr_sf scl_c scl_m) xExt) (liftX (cwr_shf scl_c scl_m) xExt) ∧
      AffectsEquivX aagWX ExL.lo (liftX (cwr_sf scl_c scl_m) xExt) (liftX (cwr_shf scl_c scl_m) xExt) ∧
      cwr_whf scl_c64 scl_m64 ≠ cwr_wf scl_c64 scl_m64) ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 (cwr_wf scl_c64 scl_m64) (cwr_sf scl_c scl_m).machineState fl4_abi.syscall.SysCall = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 (cwr_whf scl_c64 scl_m64) (cwr_shf scl_c scl_m).machineState fl4_abi.syscall.SysCall = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall (cwr_sf scl_c scl_m)).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall (cwr_shf scl_c scl_m)).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall (cwr_sf scl_c scl_m)).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall (cwr_shf scl_c scl_m)).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) :=
  witPair_scConsumed_call_of_pair O hFpu hFW hCfg (cwr_pair_all (u40_w1I1 O).2.2.1 hSuf)

end

end Fl4Proofs.P4
