# a64p10 Step-0 (read-only): `KGuestA.vcpuExit` and `handle_unknown_syscall` / `TRAP_SYSCALLS`

Baseline: `par/p4-d7a@3bb942b85` (+ nothing). Estimates are raw lines ×1.6 (stated as raw → ×1.6). No code written.

## 0. Key facts found
1. **`vcpuExit` has no caller on AArch64.** `handle_vcpu_exit` is called nowhere in `crates/fl4-kernel-aarch64`
   (`git grep`: only `syscall.rs` definition and `localvm.rs`/x86 users). `DESIGN.md:499` already says so. A64 guest exits
   are `runExit`/`runVppi` (proved, P3 `Stage3VcpuExitWireA`, P4 E2). So a `vcpuExit` top is completeness of `KGuestA`, not
   reachable-kernel coverage. Option D below deletes the ctor instead.
2. **`vcpuExit` already has everything in `Stage3KEntryTopA` except a spec op.** `kGuestBodyA`/`kGuestCodeA`/`kCodeA_body`
   have the arm (`kCodeA_body` `.guest` case closes with `unfold syscall.handle_vcpu_exit; kassocA`). `KEventA.guest e op`
   takes `op` as a parameter, so **no P3 signature changes** — only a new spec op def + a `hbody` plug-in.
3. **Unknown syscall / trap has no `KEventA` ctor.** `kRuns (.syscall ..)` pins the *non*-trap in-range branch, so
   `unknown_syscall_fault` (trap flag set → number from `X8`, `trapped_syscall_number!`) and `handle_unknown_syscall`
   (number out of `[SYSCALL_MIN, SYSCALL_MAX]`: PRINTING/DEBUG_BUILD debug calls, `SysSetTLSBase`, `SysVMEnter`, else
   `unknown_syscall_fault`) are outside every P3/P4 top. P1 has them (`EntryXGTop`: `unknown_syscall_fault.xgF`,
   `set_tls_base_self.xgF`, `handle_unknown_syscall.xgF` with `hNative : number ≠ SysVMEnter`). Spec side exists:
   `Fl4Spec.Syscall` `.unknownSyscall n` (budget → `handleFault (.unknownSyscallException n)`); A64 message arm
   `set_mrs_fault_unknownA` (`P3/EpFaultMoreA`) exists.
4. **Spec gap for trapped threads with an IPC buffer.** `set_mrs_fault_unknownA` is scoped `buf = 0 ∨ TRAP flag clear`
   (`TrapOffA`); `faults.rs:89` copies `TRAP_EXTRA` registers to the buffer when `buf ≠ 0 ∧ TRAP set`: FL4's l4h trap
   extension, **not in the spec** (`Ext/Tcb` item 3). So a P3 trap arm needs a named scope premise `buf = 0` ([S]), or a
   spec extension module + refinement of the extra copy (separate, below).
5. `SysVMEnter` (`vcpu::enter`) has no A64 spec/refinement (`vmEnter` only in `Fl4Spec/Ext/VirtKernel`; P3 has just the
   `number ≠ SysVMEnter` premise at `OuterEntryA:1310`). Treat as [S]-excluded, separate stage.

## 1. `vcpuExit`
Body (Rust/Lean): `unless stalled { update_timestamp; ct := cur_thread; vcpu.check ct; check_budget }; if irq ≠ NO_IRQ
{ handle_interrupt irq }`, then `finish`.

**Spec op (new, no existing spec edited):** `fl4VcpuExitOpA (irq : Option Irq) (stalled) : SMonad Unit Unit` in a new P3 module
= `unless stalled (updateTimeStamp; vcpuCheck ct; checkBudget)`; `match irq | some i => fl4HandleInterrupt i`. Then
`kOpA (.guest (.vcpuExit irq stalled) (fl4VcpuExitOpA ..)) >>= fl4Finish` (≈ `fl4VcpuExitV` of `Ext/VirtKernel` for A64).

### P3 work (new module `P3/Stage3VcpuExitEntryA`, plug-in `kBody_vcpuExitA` for `kernelEntry_recGA`)
| piece | existing to reuse | new (raw) |
|---|---|---|
| spec op def + `NO_IRQ`↔`Option` bridge | `fl4VcpuCheck`, `fl4HandleInterrupt` | 20 |
| prefix: `update_timestamp` + `vcpu.check` at the body record (ct may be `runningVM`, three branches: no run link / signal ends run / guest stays) | `JStage3A.timestampA_vcpu`, `vcpu_check_refinesA`, `JStage3A.vcpuCheckVmA` (but that is the *finish-time* `KExitVmAt` form; need a body-time `JStage3QA` form) | 110 |
| `check_budget` after the check | `hBudget` plug as in `JStage3A.vcpuRunExitA` | 30 |
| `handle_interrupt irq` half alone (`interruptBodyA` only exposes timestamp+budget+dispatch together) | `irqBudgetEndA`, `IrqVmA` (`runningVM` caller) | 70 |
| `stalled = true` (no prefix; the SC is already detached/settled, entry record needs `BodyOKA` without the timestamp) | `A64RelS3` ctor facts | 40 |
| assembly into `StepPostA … A64RelS3` + `hGap` plumbing | `kBody_runExitA` is the template (331-line wire file incl. runVppi) | 40 |
Raw ≈ 310 → **×1.6 ≈ 500 lines.** Largest risk: body-time `vcpu.check` record (new record shape for the three branches).

### P4 work (new `P4/AcEntryVcpuExitS3b`, mirrors `AcEntryRunExitS3b` 115 lines)
`BodyIntegrity`: `updateTimeStamp` = machine-only (`FrameC`); `VK.check` (exists, `ct` the subject's); `fl4CheckBudget_iv`
(exists); `fl4HandleInterrupt` integrity + `VmFin`/`IrqVm` carry (`fl4HandleInterrupt_vmfin`, `interrupt_body_vmfin` exist) with the
`SigInv`/`NtfnQueueBlockedA` side from `AcIrqBridge`; then `kernelEntry_integrityA2`. Raw ≈ 90 → **×1.6 ≈ 145 lines**.
Premises as E2: `PasRefined`, `hown` (ct subject's), `hV`, `BudP.ofInv`. Witness (`AcWit…`) optional: raw 50 → 80.

### P3 statements that would change: **none.** (`KEventA`, `KGuestA`, `kBodyA`, `kCodeA`, `kOpA`, `kCodeA_body`, `kernelEntry_recGA` untouched.)

## 2. unknown syscall / `TRAP_SYSCALLS`
New P3 ctor `KEventA.unknownSyscall (number : I64) (trap : Bool)` (or two: `trapSyscall`/`unknownSyscall`):
- **trap** (`flags & TRAP ≠ 0`): body = `syscall()` prefix (cur_thread, NEXT_IP, set FAULT_IP) → `unknown_syscall_fault (X8)`
  (= `budget_ok`; `handle_fault (UnknownSyscall n)`), spec op `fl4SyscallFaultIP ct >> fl4BudgetFault (.unknownSyscallException n)`.
- **out-of-range number** (`handle_unknown_syscall`, native, `number ≠ SysVMEnter` [S]): PRINTING/DEBUG branches (constants of
  `fl4_abi.config`, reduced by `simp` as in `EntryXGTop`; the debug calls are not spec events: either `DEBUG_BUILD = false` in
  the extracted config, then they vanish, or a named [S] scope — to check against `Funs.lean` value), `SysSetTLSBase` (spec: a
  register write on ct's TCB: `fl4SetTlsBase`-style or scoped out), else `unknown_syscall_fault`.

### Exactly which existing P3 statements change (signature audit)
All in `P3/Stage3KEntryTopA.lean`; **no theorem *signature* changes**:
1. `inductive KEventA`: +1 ctor (exhaustive matches: only the four below; `kRuns` has `| _ => True`; `git grep` finds no other
   `match`/`cases` on `KEventA` — every other user takes `e` as a parameter).
2. `kBodyA`, `kCodeA`, `kOpA`: +1 arm each (defs; bodies of `kBodyA`/`kCodeA` for old ctors unchanged, so no downstream `rfl`/`simp` breaks).
3. `kCodeA_body` proof: +1 `cases` arm (same `unfold syscall.syscall/…; kassocA` style as the `.syscall` case).
4. `kRuns`: +1 arm pinning the branch (trap flag set, or number out of range) — `| _ => True` falls through for old ctors.
The P3 `.syscall` ctor's `kRuns` is **not** edited. A P4 file `match`ing `kRuns`/`KEventA` exhaustively: none found (E1, `AcBridge`,
`AcEntryTopS3b`, `AcEntryTwoStageS3b`, `A64Wit2bGapA` are parametric in `e`). Risk: a `cases e` I did not see in a file that
imports `KEventA` indirectly — compile-driven (A64 root) will show; expected churn ≤ 2 files.

### P3 work (new `P3/Stage3KEntryUnknownA`, + the TopA edits)
| piece | reuse | new (raw) |
|---|---|---|
| TopA edits (ctor, 3 arms, `kCodeA_body` arm, `kRuns`) | — | 45 |
| trap path: prefix + `budget_ok` gate + `handle_fault` unknown arm via `JS.deliverFaultA` with `usrFault_unknownA` | E1 arms in `Stage3KEntryFaultA` (≈ 25 lines per arm), `set_mrs_fault_unknownA`, `syscall` arm prefix lemma | 70 |
| `X8` number agreement (spec `n = X8 value`) + [S] `buf = 0` scope | `TrapOffA` | 25 |
| out-of-range path: PRINTING/DEBUG constants, SetTLSBase (own-register write), VMEnter excluded, falls to the trap-style fault | `EntryXGTop` shape; `JS.deliverFaultA` | 70 |
| `hGap`/record assembly | existing `A64RelS3` fault arms | 20 |
Raw ≈ 230 → **×1.6 ≈ 370 lines.**
Follow-up (not in this stage): trap-extension copy (`TRAP_EXTRA`, `buf ≠ 0`) needs a **new spec ext module** on top of
`Fl4SpecA64` (extra register words in the fault message) + refinement of `faults.rs:65-` — raw 150 → 240 lines; `SysVMEnter` separate.

### P4 work (new `P4/AcEntryUnknownS3b`, reuses E1's `budgetThen_integrity` / `faultEntry_integrity`)
Op = `fl4SyscallFaultIP ct` (own TCB register write, ct subject's → `AcEntrySyscallS3b` already proves the same prefix) then
`fl4BudgetFault (.unknownSyscallException n)` (E1: `budgetOk_kept` + `handleFault_cur`, any handler). SetTLSBase: own-register
write (`asUser`-class, subject's) raw 20. Raw ≈ 70 → **×1.6 ≈ 110 lines.** Needs `hcase`/`hFin` plug-ins as E1.

## 3. Totals and recommendation
| item | P3 | P4 | total (×1.6) |
|---|---|---|---|
| `vcpuExit` | 500 | 145 (+80 wit) | ≈ 645 (725 with wit) |
| unknown/trap (buf=0 scope, VMEnter excluded) | 370 (+TopA edits incl.) | 110 | ≈ 480 |
| trap-extension spec + refinement (follow-up) | 240 | +20 | ≈ 260 |
Order: unknown/trap first (reachable on A64, fits E1 pattern, one small TopA edit; P3 PR then P4 PR), then `vcpuExit` only if
wanted; both can be separate P3 PRs (disjoint new files; `Stage3KEntryTopA` touched only by the unknown PR).
**Option D (recommended for `vcpuExit`):** since it is unreachable on A64, either document it as a declared [S4] limit (already
in `DESIGN.md:499`) or delete the ctor `KGuestA.vcpuExit` (edits: `KGuestA`, `kGuestBodyA`, `kGuestCodeA`, `kCodeA_body` arm;
no theorem signature) and save ≈ 645 lines. Decision for Architect: D vs proving it (the proof is also the template for an x86-style
exit if A64 ever adds a caller).
Other P3 premises that become named: [S] `buf = 0` for trapped threads, [S] `number ≠ SysVMEnter`, [P] config constants.
