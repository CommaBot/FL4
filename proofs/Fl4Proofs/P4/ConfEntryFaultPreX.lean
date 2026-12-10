/-
P4 (DESIGN.md §9), x86_64 confidentiality **W13 S3: the Rust runs of the VM-fault and unknown-syscall entries at the witness pair**
(`ConfEntryFaultPreX`, over `ConfEntryWitPX`; twin of `user_run_of` / `w1_two_runs`).

At the two reachable Rust stores `w1 ≠ w1h` (spec `σ1 ≠ σ1h`, differing only in the hidden idle thread's `FAULT_IP`; the current thread is the root
`rT ≠ idle`), the entries `handle_vm_fault` (`kernel_entry_reachU45nv` clause `hVm`) and `handle_syscall` at a number below `SYSCALL_MIN`
(clause `hSU`) return `ok` and end at an `EvOut` outcome related by `RJ`.
* `vmf_run_of`, `unk_run_of`: the run at any `JReachU40` world, as `user_run_of`.
* `σ1_vmfHw` / `σ1h_vmfHw`: `VmfHw` (`[P]` of `kernel_entry_reachU45nv`) at both worlds, at `ad` the opaque fault address, `c = 0`, `ft = x64DataFault`.
* `unkNo`: `UnkSys` / `NoDbgSys` at `n = -100`.
* `w1_two_runs_vmf`, `w1_two_runs_unk`: the two distinct runs.
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4` (as `w1_two_runs`). No [J]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryWitPX
import Fl4Proofs.P3.XTopJointKEntryEv5

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
open Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

set_option maxHeartbeats 8000000

/-- **A Rust run of the VM-fault entry** at any `JReachU40` world of the witness platform. -/
theorem vmf_run_of (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    {s : WSt} {σ : State Unit} (hJ : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR s σ.machineState σ)
    (hct : σ.curThread ≠ σ.idleThread) (ad c : U64) (ft : VMFaultType) (hv : VmfHw ad c ft σ) :
    ∃ r σ', syscall.handle_vm_fault wst JBoot.warI1 s σ.machineState ad c = ok r ∧
      EvOut false (.vmFaultEvent ft) σ σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -⟩ := u40_w1I1 O
  obtain ⟨Z, H, Cs, Ac, Lst, D, J, hX, hCB, hW, hI, hN, hR, hFl, hPg, hSys, hIrq, hUs, hVm, hTr, hSU⟩ :=
    kernel_entry_reachU45nv JBoot.warI1 wAR ipiMR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hFpu hFW hCfg
      noVirt_warI1 hJ
  obtain ⟨r, hr, σ', ho, hrj, -⟩ := outOf_spec (hVm ad c ft hct hv)
  exact ⟨r, σ', hr, ho, hrj⟩

/-- **A Rust run of the unknown-syscall entry** (a number below `SYSCALL_MIN`) at any `JReachU40` world. -/
theorem unk_run_of (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    {s : WSt} {σ : State Unit} (hJ : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR s σ.machineState σ)
    (hct : σ.curThread ≠ σ.idleThread) (n : I64) (hu : UnkSys (L := wL) n s) (hn : NoDbgSys (L := wL) JBoot.warI1 n s σ.machineState) :
    ∃ r ev σ', syscall.handle_syscall wst JBoot.warI1 s σ.machineState n = ok r ∧
      KEvSpec (.sysU n) true ev ∧ EvOut true ev σ σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -⟩ := u40_w1I1 O
  obtain ⟨Z, H, Cs, Ac, Lst, D, J, hX, hCB, hW, hI, hN, hR, hFl, hPg, hSys, hIrq, hUs, hVm, hTr, hSU⟩ :=
    kernel_entry_reachU45nv JBoot.warI1 wAR ipiMR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hFpu hFW hCfg
      noVirt_warI1 hJ
  obtain ⟨r, hr, ev, σ', hk, ho, hrj, -⟩ := outOf_spec (hSU n hct hu hn)
  exact ⟨r, ev, σ', hr, hk, ho, hrj⟩

/-! ## `VmfHw` at the pair -/

theorem σ1_rT : JBootQ.σ1.kheap JBootQ.σ1.curThread = some (.tcb rootTcbV) := kh1_rT
theorem σ1h_rT : σ1h.kheap σ1h.curThread = some (.tcb rootTcbV) := by
  show σ1h.kheap JBootQ.σ1.curThread = _
  rw [σ1h_kheap, Function.update_of_ne]
  · exact kh1_rT
  · exact fun h => by revert h; decide

/-- `VmfHw` at any state whose current thread's TCB is the root's and whose registers are zero. -/
theorem vmfHw_of {σ : State Unit} (hk : σ.kheap σ.curThread = some (.tcb rootTcbV)) :
    VmfHw (UScalar.mk (getFaultAddressVal (gctState σ.machineState))) 0#u64 .x64DataFault σ where
  addr := rfl
  err := fun x hx => by
    rw [hk] at hx
    cases hx
    rfl
  lt := by decide
  kind := by decide

theorem σ1_vmfHw : VmfHw (UScalar.mk (getFaultAddressVal (gctState JBootQ.σ1.machineState))) 0#u64 .x64DataFault JBootQ.σ1 :=
  vmfHw_of (σ := JBootQ.σ1) σ1_rT
theorem σ1h_vmfHw : VmfHw (UScalar.mk (getFaultAddressVal (gctState σ1h.machineState))) 0#u64 .x64DataFault σ1h :=
  vmfHw_of (σ := σ1h) σ1h_rT

/-! ## `UnkSys` / `NoDbgSys` at `n = -100` -/

theorem unk_sys (s : WSt) : UnkSys (L := wL) (-100)#i64 s :=
  Or.inl (by first | (simp [fl4_abi.syscall.SYSCALL_MIN]; done) | (simp [fl4_abi.syscall.SYSCALL_MIN]; decide) | decide)

theorem no_dbg (s : WSt) (a : MachineState) : NoDbgSys (L := wL) JBoot.warI1 (-100)#i64 s a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
    | (simp [fl4_abi.syscall.SysDebugPutChar, fl4_abi.syscall.SysDebugDumpScheduler, fl4_abi.syscall.SysDebugHalt,
        fl4_abi.syscall.SysDebugSnapshot, fl4_abi.syscall.SysDebugCapIdentify, fl4_abi.syscall.SysDebugNameThread,
        fl4_abi.syscall.SysDebugGetThreadAffinity, fl4_abi.syscall.SysDebugSendIPI, fl4_abi.syscall.SysSetTLSBase,
        fl4_abi.syscall.SysVMEnter]; done)
    | (intro h; exfalso; revert h; simp [fl4_abi.syscall.SysVMEnter])
    | (intro h; exfalso; revert h; simp [fl4_abi.syscall.SysVMEnter]; decide)

/-! ## The two distinct runs -/

theorem w1_two_runs_vmf (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4) :
    (∃ r σ', syscall.handle_vm_fault wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState (UScalar.mk (getFaultAddressVal (gctState JBootQ.σ1.machineState))) 0#u64 = ok r ∧
      EvOut false (.vmFaultEvent .x64DataFault) JBootQ.σ1 σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ') ∧
    (∃ r σ', syscall.handle_vm_fault wst JBoot.warI1 w1h σ1h.machineState (UScalar.mk (getFaultAddressVal (gctState σ1h.machineState))) 0#u64 = ok r ∧
      EvOut false (.vmFaultEvent .x64DataFault) σ1h σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ') ∧
    w1h ≠ JBootQ.w1 ∧ σ1h ≠ JBootQ.σ1 :=
  ⟨vmf_run_of O hFpu hFW hCfg jReachU40_w1I1 σ1_nonIdle _ _ _ σ1_vmfHw,
   vmf_run_of O hFpu hFW hCfg σ1h_jReachU40 σ1_nonIdle _ _ _ σ1h_vmfHw, w1h_ne, σ1h_ne⟩

theorem w1_two_runs_unk (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4) :
    (∃ r ev σ', syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState ((-100)#i64) = ok r ∧
      KEvSpec (.sysU ((-100)#i64)) true ev ∧ EvOut true ev JBootQ.σ1 σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ') ∧
    (∃ r ev σ', syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState ((-100)#i64) = ok r ∧
      KEvSpec (.sysU ((-100)#i64)) true ev ∧ EvOut true ev σ1h σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ') ∧
    w1h ≠ JBootQ.w1 ∧ σ1h ≠ JBootQ.σ1 :=
  ⟨unk_run_of O hFpu hFW hCfg jReachU40_w1I1 σ1_nonIdle _ (unk_sys _) (no_dbg _ _),
   unk_run_of O hFpu hFW hCfg σ1h_jReachU40 σ1_nonIdle _ (unk_sys _) (no_dbg _ _), w1h_ne, σ1h_ne⟩

end

end Fl4Proofs.P4
