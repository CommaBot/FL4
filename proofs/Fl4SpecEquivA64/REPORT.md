# Machine-Checked Equivalence Report: `Fl4SpecA64` ↔ `l4v` AArch64 MCS `ASpec`

- **Date:** 2026-12-05 (UTC)
- **Target `Fl4SpecA64` tree:** `proofs/Fl4SpecA64/` on `losfair/FL4@ed6b92799`
- **Upstream `l4v` (`ASpec`, AArch64 TX2/MCS) commit:** `seL4/l4v@f44de69e426184f5edff14aeb8d8e03385f33c01` (`seL4/seL4@c98d70adf15e8be7d3b99085c28d057069ba7155`)
- **Blind-validation origin commit:** `losfair/FL4@82371d59` → verified fixed after Lean 4 caught 7 real `do`-block early-return porting bugs (all 7 verified directly against unmodified `L4vRefA64.Spec`).
- **Lean toolchain:** Lean 4.36 (`proofs/lean-toolchain`).

---

## 1. Executive Conclusions

1. **Full-stack machine-checked equivalence complete (`92/92` modules, `36,446` lines, `1,308` public theorems, `0` errors, `0` warnings, `0` `sorry`).**
   Every authored specification module in `proofs/Fl4SpecA64` — from `Machine` / `Types` / `Structures` through `KHeap`, `CSpace`, `VCPU`, `VSpace`, `Arch`, `Retype`, `SchedContext`, `Schedule`, `Tcb`, `Ipc`, `Interrupt`, `Decode`, `Init`, and `Syscall` (`call_kernel`) — is proven to satisfy **single-step equivalence, conditional on `CallKernelSafe`** (matching both reachable states and failure flags) against the mechanically emitted Isabelle/HOL reference `L4vRefA64.Spec`, modulo **only** the 6 documented `proofs/Fl4SpecA64/PORTING.md` behavioral deltas plus the 1 `init_kheap` high-IRQ difference.
2. **All unconstrained state quantifiers eliminated and non-vacuity mechanically witnessed (`L4vRefA64.Equiv.Witness`).**
   - Every `Safe` side-condition predicate across all 24 `proofs/Fl4SpecEquivA64/L4vRefA64/Equiv/*.lean` modules constrains intermediate states strictly to states reachable via monadic execution antecedents (`(r, s') ∈ (m s).1`), with **zero** unconstrained `∀ s : Structures_A.state` quantifiers.
   - All 5 interrupt handlers in `L4vRefA64/Equiv/Interrupt.lean` (`handle_reserved_irq_p`, `handle_interrupt_p`, `maybe_handle_interrupt_p`, `vppiEvent`, `vgicMaintenance`) are unconditional `MRel SR Eq` theorems requiring no side conditions.
   - `L4vRefA64/Equiv/Witness.lean` (imported and axiom-audited in `L4vRefA64/Manifest.lean`) constructs concrete states and directly instantiates `patched_callKernel_equiv` (both `.SyscallEvent .SysYield` and `.Interrupt`), `schedule_equiv`, `performPgInvUnmap_equiv_direct`, `performPtInvUnmap_equiv_direct`, `patched_invokeTcb_equiv` (with `some (newCap, srcSlot)`), `patched_invokeIrqControl_equiv`, `patched_invokeIrqHandler_equiv` (`SetIRQHandler`), `patched_archPerformInvocation_equiv` (`MakePool` + `PageUnmap`), and `patched_doReplyTransfer_equiv` (**11/11 mechanized non-vacuity witness theorems green**).
3. **Zero undocumented behavioral discrepancies remaining.**
   All behavioral discrepancies between `L4vRefA64.Spec` and `Fl4SpecA64` are accounted for by `PORTING.md` Deltas #1–#6 plus the documented `init_kheap` high-IRQ difference.
4. **Blind-validation findings verified fixed.**
   All 7 real Lean 4 `do`-block early-return porting bugs (`8` `return ()` sites) caught during blind validation against `82371d59` are confirmed fixed by direct equivalence theorems against unmodified `L4vRefA64.Spec` (**7/7 green**).
5. **Minimal TCB & strict proof hygiene verified.**
   - `L4vRefA64/Spec/*.lean` (61 modules) + `L4vRefA64/Spec.lean` are 100% mechanically emitted by `tools/emit_l4v_ref.py` from Isabelle's checked `ASpec` export (`aspec-full.jsonl`, SHA-256 `5b45f4611d1987a6a6f5257530805dc1f3cbbe8efd02d8e1aedbb7b16a245665`), verified byte-for-byte idempotent (`diff -rq` = 0).
   - All **65** audited theorems in `L4vRefA64.Manifest` (including all 11 witness theorems) depend exclusively on standard Lean 4 axioms `⊆ {propext, Classical.choice, Quot.sound}` (`63` use standard axioms, `2` use zero axioms; zero `sorryAx`, zero custom axioms).
   - Across all 92 `.lean` files: `0` `sorry`, `0` `admit`, `0` `bv_decide`, `0` `native_decide`, `0` `axiom` declarations, `0` `unsafe`/`implemented_by`/`extern`, `0` compiler warnings.

---

## 2. Architecture & Artifact Inventory

### 2.1 Minimal-TCB Mechanical HOL → Lean 4 Pipeline
- **TCB boundary:** `proofs/Fl4SpecEquivA64/tools/ExportASpec.ML`, `proofs/Fl4SpecEquivA64/tools/emit_l4v_ref.py`, and `L4vRefA64/Prim.lean` are part of the TCB connecting Isabelle `ASpec` to `L4vRefA64/Spec/*.lean`. Reproducing the 0-diff idempotency check from scratch requires an Isabelle2025-2 run on pinned `seL4/l4v@f44de69e`.
- **Isabelle exporter (`proofs/Fl4SpecEquivA64/tools/ExportASpec.ML`):** Extracts checked Isabelle2025-2 AArch64 MCS `ASpec` declarations and definitions to JSONL.
- **Syntax-directed emitter (`proofs/Fl4SpecEquivA64/tools/emit_l4v_ref.py`):** Emits frozen read-only `L4vRefA64/Spec/*.lean` (61 modules) + `L4vRefA64/Spec.lean` with zero `Fl4SpecA64`-specific patches or semantic shortcuts, verified byte-for-byte idempotent (`diff -rq` = 0).
- **Minimal divergence isolation (`L4vRefA64/Patched.lean`):** Isolates the documented `PORTING.md` behavioral deltas in a `365`-line explicit overlay while every delta is also proven as an explicit divergence theorem (`*_delta`) directly against unmodified `L4vRefA64.Spec`.

### 2.2 Complete Module Inventory (`92` Lean Files, `36,446` Lines, `1,308` Public Theorems)

| Layer | Modules | Lines | Public Thms | Status |
|---|---:|---:|---:|---|
| `L4vRefA64.Prim` | 1 | 507 | 0 | `OK` (frozen HOL primitives) |
| `L4vRefA64.Spec` (`Spec/*.lean` + `Spec.lean`) | 62 | 6,381 | 0 | `OK` (frozen emitted HOL spec, 0 diff) |
| `L4vRefA64.Rel` (`Monad`, `Embed`, `Rel`) | 3 | 2,335 | 129 | `OK` (`0 errors`, `0 warnings`) |
| `L4vRefA64.Patched` | 1 | 365 | 7 | `OK` (`0 errors`, `0 warnings`) |
| `L4vRefA64.Equiv.*` (24 modules, incl. `Witness`) | 24 | 26,730 | 1,172 | `OK` (`0 errors`, `0 warnings`) |
| `L4vRefA64.Manifest` | 1 | 128 | 0 (65 `#print axioms`) | `OK` (`0 errors`, `0 warnings`) |
| **Total** | **92** | **36,446** | **1,308** | **ALL GREEN** |

#### Per-Module `L4vRefA64.Equiv.*` Breakdown (`24/24` Modules)

| # | Module | Lines | Public Thms | Key Coverage / Deltas / Fixes |
|---:|---|---:|---:|---|
| 1 | `Equiv.Machine` | 918 | 197 | `MachineTypes`, `Machine_A`, `ConfigRel`, `OpaqueRel`; **Delta #6a `userVtop_delta`** |
| 2 | `Equiv.Types` | 175 | 21 | `Types_A`, `CapRights_A`, `VMRights_A`, `ExceptionTypes_A`, `Event_H` |
| 3 | `Equiv.ArchStructs` | 338 | 68 | `Arch_Structs_A`, `ArchTypes_A`; **Delta #1a `ntfnBits_delta`** |
| 4 | `Equiv.Structures` | 488 | 71 | `Structures_A`, `objBits`/`objSize`; **Delta #1b/1c**, **Delta #4a `tcbCnodeMap_slots56_delta`** |
| 5 | `Equiv.Invocations` | 117 | 21 | `Invocations_A`, `ArchInvocation_A` |
| 6 | `Equiv.Deterministic` | 752 | 46 | `Deterministic_A`, `holLfp_rel_eq_true`, `next_not_child_graph_iff` |
| 7 | `Equiv.KHeap` | 2,024 | 146 | `KHeap_A`, `pt_walk_graph_iff`, `pt_lookup_from_level_graph_iff`, `update_time_stamp` |
| 8 | `Equiv.CSpaceAcc` | 877 | 30 | `CSpaceAcc_A`; **Delta #4b/4c `getCap_tcb_slots56_delta` / `setCap_tcb_slots56_delta`** |
| 9 | `Equiv.ArchVCPU` | 759 | 40 | `FPU_A`, `ArchTcb_A`, `VCPUAcc_A`; **Blind-Val Fixes 1–4/7** |
| 10 | `Equiv.Retype` | 515 | 27 | `Retype_A`; **Delta #1d/1e `objBitsApi_ntfn_delta` / `retypeRegion_ntfn_delta`** |
| 11 | `Equiv.ArchVSpace` | 1,149 | 50 | `ArchVSpace_A`, `ArchCSpace_A`; **Delta #2 `lookupIpcBuffer_slot_delta`**; **Blind-Val Fix 5/7** |
| 12 | `Equiv.TcbAcc` | 178 | 4 | `TcbAcc_A`, `storeWordOffs`, `setMessageInfo`, `setMrs`, `replyFromKernel` |
| 13 | `Equiv.IpcCancel` | 1,200 | 66 | `IpcCancel_A`, `isFinalCap`, `emptySlot`, `cancelIpc`, **Delta #4c'** |
| 14 | `Equiv.SchedContext` | 1,501 | 52 | `SchedContext_A`, refill/budget helpers, `suspend`, `unbindFromSc` |
| 15 | `Equiv.CSpace` | 2,922 | 79 | `CSpace_A`, `resolveAddressBits'`, Knaster–Tarski `recDel`/`capRevoke`, **Delta #4d `finaliseCap_tcb_slots_delta`** |
| 16 | `Equiv.Init` | 391 | 14 | `Init_A`, `initASt_fields_agree`, `initKheap_agree_below/above`, **Bucket A `initKheap_delta_high_irqs`** |
| 17 | `Equiv.Arch` | 1,378 | 45 | `VCPU_A` (13/13 direct), `Arch_A`, `archPerformInvocation` (run-antecedent `ArchPerformSafe`); **Blind-Val Fixes 6–7/7** |
| 18 | `Equiv.Schedule` | 1,175 | 27 | `Schedule_A.schedule` (unmodified `schedule_equiv`, run-antecedent `ScheduleSafe`/`SwitchScSafe`), `invokeSchedContext` |
| 19 | `Equiv.Tcb` | 800 | 22 | `Tcb_A`, `invokeTcb` (run-antecedent `InvokeTcbSafe`); **Delta #3 `makeArchFaultMsg_delta`** |
| 20 | `Equiv.Ipc` | 2,499 | 41 | `Ipc_A`, `sendIpc`, `receiveIpc`, `doReplyTransfer`, `handleFault`, `chargeBudget`, `checkBudgetRestart` (structural `TransferCapsLoopSafe` & `sendIpcSafe_of_fault`); **Delta #5 `endTimeslice_runningVM_delta`** |
| 21 | `Equiv.Interrupt` | 469 | 12 | `Interrupt_A`, `handleInterrupt`, `maybeHandleInterrupt`, `vppiEvent`, `vgicMaintenance` (all 5 unconditional `MRel SR Eq`) |
| 22 | `Equiv.Decode` | 3,279 | 67 | `ArchDecode_A`, `Decode_A`, `decodeInvocation`; **Delta #6b `decodeVsInvFlush_delta`** |
| 23 | `Equiv.Syscall` | 1,245 | 14 | `Hypervisor_A`, `Syscall_A`, `syscall_equiv`, `patched_handleEvent_equiv`, `patched_preemptionPath_equiv`, **`patched_callKernel_equiv`** (run-antecedent `CallKernelSafe`) |
| 24 | `Equiv.Witness` | 1,581 | 12 | `mkStateL_rel` + **11 mechanized non-vacuity witness theorems** instantiating all major equivalence theorems on concrete states |

---

## 3. Blind-Validation Evidence (`82371d59` → Fixed)

During blind validation against `losfair/FL4@82371d59`, attempting to prove Lean 4 equivalence against `L4vRefA64.Spec` independently uncovered **7 real porting bugs** (`8` Lean 4 `do`-block early-return `return ()` sites that short-circuited the remainder of their enclosing monadic `do`-blocks instead of evaluating `pure ()`).

All 7 functions were fixed (`return ()` → `pure ()`), and every single one is proven **directly equivalent to unmodified `L4vRefA64.Spec`**:

| # | `proofs/Fl4SpecA64` File & Line | Bug Caught on `82371d59` | Direct Verification Theorem |
|---:|---|---|---|
| 1 | `AARCH64/VCPU.lean:177` (`disableVirtTimer`) | `\| none => return ()` skipped `writeVCPUHardwareReg .vcpuRegCNTV_CTL 0`, `checkExportArchTimer`, and `enableFpuEL01` | `L4vRefA64.Equiv.ArchVCPU.disableVirtTimer_equiv` |
| 2 | `AARCH64/VCPU.lean:214` (`vcpuDisable`) | `\| none => return ()` skipped VGIC disable (`setGicVcpuCtrlHcr 0`), `dsb`, `isb`, and `disableVirtTimer none` | `L4vRefA64.Equiv.ArchVCPU.vcpuDisable_equiv` |
| 3 | `AARCH64/VCPU.lean:246` (`vcpuInvalidateActive`) | `\| _ => return ()` skipped clearing `armCurrentVcpu := none` | `L4vRefA64.Equiv.ArchVCPU.vcpuInvalidateActive_equiv` |
| 4 | `AARCH64/VCPU.lean:373, 377` (`associateVcpuTcb`) | Two `\| none => return ()` sites returned early whenever `tVcpu = none` or `v.vcpuTcb = none`, never associating VCPU and TCB | `L4vRefA64.Equiv.ArchVCPU.associateVcpuTcb_equiv` |
| 5 | `AARCH64/VSpace.lean:432` (`prepareThreadDelete`) | `\| none => return ()` skipped `fpuRelease threadPtr` | `L4vRefA64.Equiv.ArchVSpace.prepareThreadDelete_equiv` |
| 6 | `AARCH64/Arch.lean:266` (`performPgInvUnmap`) | `\| _ => return ()` skipped `getCap`/`setCap` clearing `mapData` | `L4vRefA64.Equiv.Arch.performPgInvUnmap_equiv_direct` |
| 7 | `AARCH64/Arch.lean:341` (`performPtInvUnmap`) | `\| _ => return ()` skipped `getCap`/`setCap` clearing `mapData` | `L4vRefA64.Equiv.Arch.performPtInvUnmap_equiv_direct` |

---

## 4. Complete Divergence Inventory (All 6 `PORTING.md` Deltas + `init_kheap` High IRQs)

Every single behavioral discrepancy between unmodified `L4vRefA64.Spec` (`seL4/l4v@f44de69e`) and `proofs/Fl4SpecA64` is machine-checked as an explicit divergence theorem against unmodified `L4vRefA64.Spec`:

| ID | Category | Upstream `l4v` (`ASpec`) | `Fl4SpecA64` | Explicit Divergence Theorem(s) |
|---|---|---|---|---|
| **Delta #1** | `PORTING.md` | `Arch_Structs_A.ntfn_bits = 5` (`32` B) | `Fl4SpecA64.ntfnBits = 6` (`64` B) | `ArchStructs.ntfnBits_delta`, `Structures.objBits_ntfn_delta`, `Structures.objSize_ntfn_delta`, `Retype.objBitsApi_ntfn_delta`, `Retype.retypeRegion_ntfn_delta` |
| **Delta #2** | `PORTING.md` | `lookup_ipc_buffer` reads TCB slot `4` (`tcb_timeout_handler`) | `lookupIpcBuffer` reads TCB slot `2` (`tcb_ipcframe`) | `ArchVSpace.lookupIpcBuffer_slot_delta` |
| **Delta #3** | `PORTING.md` | `make_arch_fault_msg` returns `(label_H, msg)` (e.g., `VMFault` label `5`, `VCPUFault` label `7`) | `makeArchFaultMsg` returns `(label_H + 1, msg)` (label offset by `+1`, e.g., `VMFault` `6`, `VCPUFault` `8`; payload `pL.2 = pH.2` identical) | `Tcb.makeArchFaultMsg_delta` (`MRel SR (fun pH pL => pL.1 = pH.1 + 1 ∧ pL.2 = pH.2)`) |
| **Delta #4** | `PORTING.md` | `tcb_cnode_map` exposes 5 slots (`0..4`); `finalise_cap (.ThreadCap _) true` returns `.Zombie r none 5` | exposes 7 slots (`0..6`, incl. `tcbBoundNotification`/ext slots 5–6); `finaliseCap` returns `.zombie r none 7` | `Structures.tcbCnodeMap_slots56_delta`, `CSpaceAcc.getCap_tcb_slots56_delta`, `CSpaceAcc.setCap_tcb_slots56_delta`, `CSpace.finaliseCap_tcb_slots_delta` |
| **Delta #5** | `PORTING.md` | `end_timeslice` handles `.RunningVM` alongside `.Running` | omits `.RunningVM` case | `Ipc.endTimeslice_runningVM_delta` |
| **Delta #6** | `PORTING.md` (Stage 3) | `Machine_A.user_vtop = 0x0000_0fff_ffff_ffff` (`2^44 - 1`, 44-bit) | `Fl4SpecA64.userVtop = 0x0000_7fff_ffff_ffff` (`2^47 - 1`, 47-bit), affecting `decodeVsInvFlush` bounds | `Machine.userVtop_delta`, `Decode.decodeVsInvFlush_delta` |
| **Bucket A** | Equivalence Finding | `init_kheap` populates `512` IRQ node CNodes (`irq : BitVec 9`, `0..511`), leaving `512 ≤ irq < 8192` `none` | `initKheap` populates `8,192` IRQ node CNodes (`irq : BitVec 13`, `0..8191`, i.e., `7,680` extra empty CNodes at `512 ≤ irq < 8192`) | `Init.initKheap_delta_high_irqs` (with agreement theorems `Init.initKheap_agree_below`, `Init.initKheap_agree_above`, `Init.initASt_fields_agree`) |

---

## 5. End-to-End Top-Level Theorem (`patched_callKernel_equiv`) & Mechanized Non-Vacuity

### 5.1 Top-Level Single-Step Equivalence Theorem (Conditional on `CallKernelSafe`)

In `proofs/Fl4SpecEquivA64/L4vRefA64/Equiv/Syscall.lean`:

```lean
theorem patched_callKernel_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (ev : Event_H.event)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : CallKernelSafe ev sH) :
    MRelStep SR Eq
      (call_kernel_p ev sH)
      (Fl4SpecA64.callKernel (embEvent ev) sL)
```

where:
- `SR := StateRel RestRel (StateExtRel.exstRel RestRel)` relates every field of `Structures_A.state ZH` and `Fl4SpecA64.State ZL`.
- `ConfigRel` aligns platform configuration constants (`timeSlice`, `maxDomain`, `numPriorities`, `minBudget`, `wcetScale`, `maxReleaseTime`, `maxIRQ`, `gicVCPUMaxNumLR`, etc.).
- `OpaqueRel RestRel` relates opaque machine operations (`do_machine_op` primitives) across `RestRel`.
- `CallKernelSafe ev sH` expresses all well-formedness side conditions strictly on states reachable along actual monadic steps (zero unconstrained `∀ s : Structures_A.state` quantifiers):
  1. `HandleEventSafe ev sH` (`ChargeBudgetSafe` after `update_time_stamp`, and run-antecedent `HandleInvSafe` / `HandleYieldSafe` / `HandleRecvSafe` / `SendIpcSafe` / `ReceiveIpcSafe` / `DoReplyTransferSafe` — ensuring non-ext target slots, valid `ArchObjectCap` in unmap slots, structural-recursion `TransferCapsLoopSafe` on cap transfers, non-empty refills on reply transfer, and termination-domain membership for `recDel`/`capRevoke`);
  2. `ChargeBudgetSafe s1.consumed_time s1` on any preempted intermediate state `s1` reached via `(Sum.inl (), s1) ∈ (handle_event_p ev sH).1` entering `preemption_path_p`;
  3. `ScheduleSafe s2` on any post-event/post-preemption state `s2` reached via `(r, s2) ∈ (holHandleE (handle_event_p ev) (fun _ => preemption_path_p) sH).1` entering unmodified `Schedule_A.schedule`.
- `MRelStep SR Eq mH mL` asserts both exact failure-flag equivalence (`mH.2 = true ↔ mL.2`) and bidirectional result/state correspondence.

### 5.2 Mechanized Non-Vacuity Witnesses (`L4vRefA64/Equiv/Witness.lean`)

To prove that every `Safe` side condition is jointly satisfiable with `StateRel` on concrete states, `proofs/Fl4SpecEquivA64/L4vRefA64/Equiv/Witness.lean` builds concrete states `(sH, sL := mkStateL sH rL)` and directly instantiates all **11** target equivalence theorems. These 11 concrete non-vacuity witnesses are conditional on `ConfigRel` (consistent: all 8 `Fl4SpecA64` configuration fields come from `opaque kernelConfig` in `proofs/Fl4SpecA64/Machine.lean:198`) and `OpaqueRel RestRel` (opaque machine ops, together with `hr : RestRel rH rL`):

| # | Witness Theorem in `L4vRefA64.Equiv.Witness` | Instantiated Equivalence Theorem & Concrete Scenario |
|---:|---|---|
| 1 | `schedule_equiv_nonvacuous` | `Schedule.schedule_equiv` on idle-SC / `.Inactive` TCB / valid 2-entry `domain_list` state |
| 2 | `callKernel_equiv_nonvacuous_syscall` | `Syscall.patched_callKernel_equiv` on `.SyscallEvent .SysYield` |
| 3 | `callKernel_equiv_nonvacuous_interrupt` | `Syscall.patched_callKernel_equiv` on `.Interrupt` (all `irq_oracle` branches covered via `.IRQTimer`) |
| 4 | `performPgInvUnmap_equiv_direct_nonvacuous` | `Arch.performPgInvUnmap_equiv_direct` on concrete 0-bit CNode holding `.FrameCap` |
| 5 | `performPtInvUnmap_equiv_direct_nonvacuous` | `Arch.performPtInvUnmap_equiv_direct` on concrete 0-bit CNode holding `.PageTableCap` |
| 6 | `invokeTcb_equiv_nonvacuous` | `Tcb.patched_invokeTcb_equiv` on `.ThreadControlSched` with `some (.CNodeCap ..., (0x3000#64, []))` (including concrete `RecDelDom` proof on null slot) |
| 7 | `invokeIrqControl_equiv_nonvacuous` | `Interrupt.patched_invokeIrqControl_equiv` on `.IRQControl 0#9` |
| 8 | `invokeIrqHandler_setIrqHandler_equiv_nonvacuous` | `Interrupt.patched_invokeIrqHandler_equiv` on `.SetIRQHandler 0#9 (.NotificationCap ...)` |
| 9 | `archPerformInvocation_makePool_equiv_nonvacuous` | `Arch.patched_archPerformInvocation_equiv` on `.InvokeASIDControl (.MakePool ...)` |
| 10 | `archPerformInvocation_pageUnmap_equiv_nonvacuous` | `Arch.patched_archPerformInvocation_equiv` on `.InvokePage (.PageUnmap ...)` |
| 11 | `doReplyTransfer_equiv_nonvacuous` | `Ipc.patched_doReplyTransfer_equiv` on concrete sender TCB + `.BlockedOnReply` receiver TCB + `.Reply` object |

---

## 6. Integrity, Hygiene & Axiom Audit Summary

| Audit Check | Verification | Result |
|---|---|---|
| **Frozen Spec Idempotency** | Re-run `tools/emit_l4v_ref.py` into temp dir + `diff -rq` | **0 diff** across all 61 `Spec/*.lean` + `Spec.lean` |
| **Full Authored Rebuild (`29` modules)** | Rebuild `L4vRefA64.Manifest` via `tools/build.py` | **`BUILD OK: 29 rebuilt, 92 total`**, `0 errors`, **`WARNINGS=0`** |
| **Proof Hygiene Audit (all 92 files)** | Comment-stripped scan for `sorry`, `admit`, `bv_decide`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` | **0 matches** across all 8 categories |
| **Non-Vacuity Structural Audit (`Equiv/*`)** | Scan all 24 `Equiv/*.lean` files for unconstrained `∀ s : Structures_A.state` in `def *Safe` | **0 matches** |
| **Axiom Audit (`L4vRefA64.Manifest`)** | `#print axioms` on all **65** top-level, blind-validation, delta, subsystem, and witness theorems (enforced automatically by `tools/build.py`) | **`AXIOM_AUDIT PASS: 65/65`** (`63` ⊆ `{propext, Classical.choice, Quot.sound}`, `2` zero axioms: `ntfnBits_delta`, `finaliseCap_tcb_slots_delta`) |
