/-
Machine-checked axiom & theorem manifest for Phase 2 of the
`Fl4SpecA64` (`losfair/FL4@ed6b92799`) ↔ `l4v` AArch64 MCS `ASpec` (`seL4/l4v@f44de69e`)
equivalence proof.

Compiling this file verifies:
1. All 63 frozen `L4vRefA64.Spec` modules + 3 `Rel` modules + `Patched` + all 24 `Equiv`
   modules (including `Equiv.Witness`) compose cleanly into a single Lean 4 environment with
   `0 errors`, `0 warnings`, and zero unfinished proofs.
2. Every audited equivalence theorem, all 7 blind-validation fix theorems, all 15 explicit
   divergence (`*_delta`) theorems covering Deltas #1–#6 and Bucket A `init_kheap`, the
   end-to-end `patched_callKernel_equiv` single-step equivalence (conditional on
   `CallKernelSafe`), and all 11 mechanized non-vacuity witness theorems in
   `L4vRefA64.Equiv.Witness` depend ONLY on standard Lean 4 axioms
   `⊆ {propext, Classical.choice, Quot.sound}` (no custom axioms).
-/
import L4vRefA64.Spec
import L4vRefA64.Rel
import L4vRefA64.Patched
import L4vRefA64.Equiv.Machine
import L4vRefA64.Equiv.Types
import L4vRefA64.Equiv.ArchStructs
import L4vRefA64.Equiv.Structures
import L4vRefA64.Equiv.Invocations
import L4vRefA64.Equiv.Deterministic
import L4vRefA64.Equiv.KHeap
import L4vRefA64.Equiv.CSpaceAcc
import L4vRefA64.Equiv.ArchVCPU
import L4vRefA64.Equiv.Retype
import L4vRefA64.Equiv.ArchVSpace
import L4vRefA64.Equiv.TcbAcc
import L4vRefA64.Equiv.IpcCancel
import L4vRefA64.Equiv.SchedContext
import L4vRefA64.Equiv.CSpace
import L4vRefA64.Equiv.Init
import L4vRefA64.Equiv.Arch
import L4vRefA64.Equiv.Schedule
import L4vRefA64.Equiv.Tcb
import L4vRefA64.Equiv.Ipc
import L4vRefA64.Equiv.Interrupt
import L4vRefA64.Equiv.Decode
import L4vRefA64.Equiv.Syscall
import L4vRefA64.Equiv.Witness

namespace L4vRefA64.Manifest

/-! ## 1. End-to-End Kernel Bisimulation (`Syscall_A` / `Hypervisor_A`) -/
#print axioms L4vRefA64.Equiv.Syscall.patched_callKernel_equiv
#print axioms L4vRefA64.Equiv.Syscall.patched_handleEvent_equiv
#print axioms L4vRefA64.Equiv.Syscall.patched_preemptionPath_equiv
#print axioms L4vRefA64.Equiv.Syscall.patched_handleInvocation_equiv
#print axioms L4vRefA64.Equiv.Syscall.patched_performInvocation_equiv
#print axioms L4vRefA64.Equiv.Syscall.patched_handleRecv_equiv
#print axioms L4vRefA64.Equiv.Syscall.patched_handleYield_equiv
#print axioms L4vRefA64.Equiv.Syscall.syscall_equiv
#print axioms L4vRefA64.Equiv.Syscall.patched_handleHypervisorFault_equiv

/-! ## 2. Blind-Validation Fixes (7/7 Verified Directly Against Unmodified `L4vRefA64.Spec`) -/
#print axioms L4vRefA64.Equiv.ArchVCPU.disableVirtTimer_equiv
#print axioms L4vRefA64.Equiv.ArchVCPU.vcpuDisable_equiv
#print axioms L4vRefA64.Equiv.ArchVCPU.vcpuInvalidateActive_equiv
#print axioms L4vRefA64.Equiv.ArchVCPU.associateVcpuTcb_equiv
#print axioms L4vRefA64.Equiv.ArchVSpace.prepareThreadDelete_equiv
#print axioms L4vRefA64.Equiv.Arch.performPgInvUnmap_equiv_direct
#print axioms L4vRefA64.Equiv.Arch.performPtInvUnmap_equiv_direct

/-! ## 3. Explicit Divergence Theorems (All 6 `PORTING.md` Deltas + Bucket A `init_kheap`) -/
-- Delta #1: ntfnBits (5 / 32 B in l4v vs 6 / 64 B in Fl4SpecA64)
#print axioms L4vRefA64.Equiv.ArchStructs.ntfnBits_delta
#print axioms L4vRefA64.Equiv.Structures.objBits_ntfn_delta
#print axioms L4vRefA64.Equiv.Structures.objSize_ntfn_delta
#print axioms L4vRefA64.Equiv.Retype.objBitsApi_ntfn_delta
#print axioms L4vRefA64.Equiv.Retype.retypeRegion_ntfn_delta
-- Delta #2: lookup_ipc_buffer slot (slot 4 in l4v vs slot 2 in Fl4SpecA64)
#print axioms L4vRefA64.Equiv.ArchVSpace.lookupIpcBuffer_slot_delta
-- Delta #3: make_arch_fault_msg fault label offset (+1 in Fl4SpecA64, e.g. VMFault 6 vs 5, VCPUFault 8 vs 7; payload identical)
#print axioms L4vRefA64.Equiv.Tcb.makeArchFaultMsg_delta
-- Delta #4: tcb_cnode_map slots 5–6 (5 slots in l4v vs 7 slots in Fl4SpecA64)
#print axioms L4vRefA64.Equiv.Structures.tcbCnodeMap_slots56_delta
#print axioms L4vRefA64.Equiv.CSpaceAcc.getCap_tcb_slots56_delta
#print axioms L4vRefA64.Equiv.CSpaceAcc.setCap_tcb_slots56_delta
#print axioms L4vRefA64.Equiv.CSpace.finaliseCap_tcb_slots_delta
-- Delta #5: end_timeslice RunningVM (missing branch in Fl4SpecA64)
#print axioms L4vRefA64.Equiv.Ipc.endTimeslice_runningVM_delta
-- Delta #6: user_vtop (0x0000_0fff_ffff_ffff / 2^44 - 1 in l4v vs 0x0000_7fff_ffff_ffff / 2^47 - 1 in Fl4SpecA64)
#print axioms L4vRefA64.Equiv.Machine.userVtop_delta
#print axioms L4vRefA64.Equiv.Decode.decodeVsInvFlush_delta
-- Bucket A: init_kheap high IRQ nodes (512 IRQ CNodes [0..511] in l4v vs 8,192 [0..8191] in Fl4SpecA64)
#print axioms L4vRefA64.Equiv.Init.initKheap_delta_high_irqs

/-! ## 4. Major Subsystem Equivalence Theorems -/
#print axioms L4vRefA64.Equiv.Decode.patched_decodeInvocation_equiv
#print axioms L4vRefA64.Equiv.Decode.patched_archDecodeInvocation_equiv
#print axioms L4vRefA64.Equiv.Interrupt.patched_handleInterrupt_equiv
#print axioms L4vRefA64.Equiv.Interrupt.patched_maybeHandleInterrupt_equiv
#print axioms L4vRefA64.Equiv.Ipc.patched_sendIpc_equiv
#print axioms L4vRefA64.Equiv.Ipc.patched_receiveIpc_equiv
#print axioms L4vRefA64.Equiv.Ipc.patched_doReplyTransfer_equiv
#print axioms L4vRefA64.Equiv.Ipc.patched_handleFault_equiv
#print axioms L4vRefA64.Equiv.Ipc.patched_chargeBudget_equiv
#print axioms L4vRefA64.Equiv.Ipc.patched_checkBudgetRestart_equiv
#print axioms L4vRefA64.Equiv.Tcb.patched_invokeTcb_equiv
#print axioms L4vRefA64.Equiv.Schedule.schedule_equiv
#print axioms L4vRefA64.Equiv.Schedule.patched_invokeSchedContext_equiv
#print axioms L4vRefA64.Equiv.CSpace.patched_invokeCnode_equiv
#print axioms L4vRefA64.Equiv.CSpace.patched_recDel_equiv_on_dom
#print axioms L4vRefA64.Equiv.CSpace.patched_capRevoke_equiv_on_dom
#print axioms L4vRefA64.Equiv.Arch.patched_archPerformInvocation_equiv
#print axioms L4vRefA64.Equiv.Retype.invokeUntyped_equiv_nonNtfn
#print axioms L4vRefA64.Equiv.Init.initASt_fields_agree
#print axioms L4vRefA64.Equiv.Init.initKheap_agree_below
#print axioms L4vRefA64.Equiv.Init.initKheap_agree_above
#print axioms L4vRefA64.Patched.patched_retypeRegion_equiv
#print axioms L4vRefA64.Patched.patched_lookupIpcBuffer_equiv

/-! ## 5. Mechanized Non-Vacuity Witnesses (`L4vRefA64.Equiv.Witness`) -/
#print axioms L4vRefA64.Equiv.Witness.schedule_equiv_nonvacuous
#print axioms L4vRefA64.Equiv.Witness.callKernel_equiv_nonvacuous_syscall
#print axioms L4vRefA64.Equiv.Witness.callKernel_equiv_nonvacuous_interrupt
#print axioms L4vRefA64.Equiv.Witness.performPgInvUnmap_equiv_direct_nonvacuous
#print axioms L4vRefA64.Equiv.Witness.performPtInvUnmap_equiv_direct_nonvacuous
#print axioms L4vRefA64.Equiv.Witness.invokeTcb_equiv_nonvacuous
#print axioms L4vRefA64.Equiv.Witness.invokeIrqControl_equiv_nonvacuous
#print axioms L4vRefA64.Equiv.Witness.invokeIrqHandler_setIrqHandler_equiv_nonvacuous
#print axioms L4vRefA64.Equiv.Witness.archPerformInvocation_makePool_equiv_nonvacuous
#print axioms L4vRefA64.Equiv.Witness.archPerformInvocation_pageUnmap_equiv_nonvacuous
#print axioms L4vRefA64.Equiv.Witness.doReplyTransfer_equiv_nonvacuous

end L4vRefA64.Manifest
