## Summary

Phase 2a of P4 (integrity, DESIGN §9) for AArch64. **This PR is stacked on #163** (P4 Phase 1; base `57a9ce527`, which carries #163's tree). Merge #163 first, then rebase with `git rebase --onto origin/main <#163 head> <branch>`. **Squash on merge.**

It closes four of the declared limits of #163 and adds the witnesses that go with them. Rust, extraction, the l4v port and the P3 *statements* are unchanged: the only edit to an existing P3 file is the new `KEventA` constructor in `P3/Stage3KEntryTopA` (signature diff below).

| Part | Files | What |
|---|---|---|
| `KEventA.unknownSyscall` and its P3 body (A2) | `P3/Stage3KEntryTopA` (+90), `P3/Stage3KEntryUnknownA` (new, 184) | the unknown-syscall / `TRAP_SYSCALLS` entry as a `kernelEntry_recA` body |
| P4 top and witness for it (A2) | `P4/AcEntryUnknownS3b` (93), `P4/AcWitUnknownS3b` (114) | `kernelEntryUnknown_integrityA`, `wit_unknown_integrityA` |
| Interrupt entry while the current thread may run a guest (A3) | `P4/AcIrqVmBridge` (124) | `kernelEntryIrqVm_integrityA` over P3's `kernelEntryIrq_recVmGA` |
| Interrupt witness at the `wit_top_irqVm` world (E1) | `P4/AcWitIrqVm` (55) | `wit_irqVm_integrityA` |
| Endpoint fault handler at spec level (A4b) | `P4/AcWitIpcFault` (242) | `wit_handleFault_ep` |
| `BudgetSuff` removed from both interrupt tops (A1, S2f) | `par/p5-budgetsuff@ea84a8dbb`: `AcIrqSgOp`, `AcIrqSgPrim`, `AcIrqSgTmo`, `AcIrqBudSg` (new), `AcIrqTop`, `AcIrqVm`, `AcIrqBridge`, `AcWitness` (edited) | `BudgetSuff` and `fl4CheckBudget_suff_iv` are deleted; the interrupt tops gain `hown` (the subject owns the current thread, for the budget step's `BudP`) |

Root import lists carry one line per new module.

## What is proved

### New entry theorems

Each says, as in #163: every Rust result that P3 relates to a spec outcome `τ` satisfies `KExitA`, `Integrity aag σ τ` and `PasRefined aag τ`.

| Entry | Theorem | Witness | Witness status |
|---|---|---|---|
| Unknown syscall (trap, or number beyond the API range) | `kernelEntryUnknown_integrityA` | `wit_unknown_integrityA` | closed at `w1`; out-of-range branch (`-21`) with a `Null` handler; the trapped-thread branch is not witnessed |
| Interrupt, current thread may be in `TS_RUNNING_VM` | `kernelEntryIrqVm_integrityA` | `wit_irqVm_integrityA` (`P4/AcWitIrqVm`, 55) | at the `wit_top_irqVm` world: the premises hold; the current thread is `running`, so no guest is taken |

`wit_handleFault_ep` (A4b) is a **spec-level** witness that the premises of `handleFault_cur` hold with an endpoint fault handler; it is not a Rust-level witness of delivery and does not compute an outcome of the run.

### Unknown syscall (`P3/Stage3KEntryUnknownA`, `P4/AcEntryUnknownS3b`)

`KEventA.unknownSyscall (number : I64) (fnum : U64)` is a `syscall` entry that is a fault: either the current thread traps system calls (the fault's number is the raw `X8`), or `number` is below/above the API range and none of the debug numbers (`-12` to `-19`), `SetTLSBase` (`-20`) or `VMEnter`. `fnum` is the fault's number and `kRuns` pins it. The spec body is `fl4SyscallFaultIP` then `fl4BudgetFault (.unknownSyscallException fnum)`.

- `unknownFront_recA` (P3): the `FAULT_IP` write (`KEntryFaultInA.faultIpA`), the budget gate and, on `true`, the fault delivery (`FaultDeliverA`, as for the other fault entries), ending in `FaultEndA` with `BodyOKA`. `unknownPrefixA` exposes the record after the write for P4.
- `kernelEntryUnknown_integrityA` (P4): integrity of the write (`faultIP_kept`, the subject's own thread), then E1's `faultGate_kept`, `budgetThen_integrity`, `handleFault_cur` and `finishFault`.

### Interrupt entry with a guest-capable current thread (`P4/AcIrqVmBridge`)

`kernelEntryIrqVm_integrityA` is `kernelEntryIrq_integrityA` with `kernelEntryIrq_recVmGA` in place of `kernelEntryIrq_recGA`: no `SActA` binder, `ChargeEntryVmA` instead of `ChargeEntryA`, and `NoVirtNext` derived through `irqBudgetEndVmA`. Everything after the body (`interrupt_integrityA`, `finVm_irqBody`, `vmFin_of_rec`, `sigSet_*`) is unchanged and does not depend on the current thread's state. The top takes `hown` (the subject owns the current thread), as the Phase-1 interrupt top now does (below). This removes the declared limit "an ordinary interrupt taken while the current thread runs a guest is not covered by any P4 theorem".

## Signature diff of existing P3 statements

Only `proofs/Fl4ProofsA64/P3/Stage3KEntryTopA.lean` changes (+90 lines, no deletions):

| Item | Change |
|---|---|
| `inductive KEventA` | +1 constructor `unknownSyscall (number : I64) (fnum : U64)` |
| `kBodyA`, `kCodeA`, `kOpA`, `kRuns` | +1 arm each (definitions; arms for existing constructors unchanged; `kRuns` keeps `\| _ => True`) |
| `kCodeA_body` | +1 `cases` arm (the proof of the existing arms is unchanged) |

No theorem or definition has a changed signature; `git diff -U0 | grep -E '^[-+](theorem|lemma|def|structure|inductive)'` on that file shows no `-` line. Every other user of `KEventA` takes the event as a parameter (checked by the A64 root build: 9,831 jobs, 0 error, 0 `sorry` at A2's head).

## Premises

New binders, relative to #163's tables.

| Theorem | [S] | [P] | [J] (P3 / fault-entry shaped) |
|---|---|---|---|
| `kernelEntryUnknown_integrityA` | `kRuns` scope: trap branch (`number = X8`), or out-of-range and not a debug / `SetTLSBase` / `VMEnter` number; `buf = 0` for a trapped thread (the l4h trap extension copies `TRAP_EXTRA` registers into the IPC buffer, which the spec does not model: `EpFaultMoreA.TrapOffA`); the policy flags | `hMax`, `hV` (`numListRegs ≤ 64`), config constants of `ordinaryUnknownRoute_eqA`, `FaultEnvA`/`ArchSwFA`/`FinPlatA` | `deliver` (the handler cap's scope after the gate, as `hcase` of the user-exception entry), `SysChargeA`, `hFin` |
| `kernelEntryIrqVm_integrityA` | `numNodes = 1`; `hown` (the current thread is the subject's, for the budget step's `BudP`) | `hl` (`numListRegs ≤ 64`), `IrqEnvA`, `hmbA`, `hag`, `hmax`, `htu`, `v2` | `hCharge`, `hct`, `hsch`, `line`, `orc`, `hres`, `hGap` (P3's `kernelEntryIrq_recVmGA`) |

### Changed signature of the Phase-1 interrupt top

`kernelEntryIrq_integrityA` (#163) changes in this PR (A1): the [S] binder `hS` (`BudgetSuff` after the timestamp) is **removed** and replaced by `hown : aag.objAbs σ.curThread = aag.subject`, which the budget step needs for `BudP`. So the sufficient-refill scope is gone, and the exhausted-budget branch (the timeout fault of the current thread) is now covered. In exchange, **an interrupt taken while the current thread belongs to another label is out of scope**. This is the standard l4v integrity assumption (the subject is the label of the current thread). `kernelEntryIrqVm_integrityA` has the same `hown`. The interrupt witness policy `witAag` gives every object to the subject (so `hown := rfl`); see the vacuity table.

## Binder and vacuity table

"Closed" means every hypothesis of the theorem is instantiated at one state.

| Theorem | Binders added over its sibling | Witness | Closed? | What the witness exercises | What it does not |
|---|---|---|---|---|---|
| `kernelEntryUnknown_integrityA` | `fnum`, `run : kRuns …`, `deliver`, `SysChargeA` (sibling `kernelEntryUserException_integrityA`) | `wit_unknown_integrityA` at `w1`, number `-21` | yes | `unknown_syscall_fault` with the bit-cast number, root thread not trapping, `Null` handler (the thread becomes `inactive`); the `FAULT_IP` write is the identity at `w1` | trapped-thread branch (`X8`); endpoint handler delivery; `buf ≠ 0` |
| `kernelEntryIrqVm_integrityA` | none added; `sact` removed, `hEnt : ChargeEntryVmA`; no `BudgetSuff` binder, `hown` as in the sibling (sibling `kernelEntryIrq_integrityA`) | `wit_irqVm_integrityA` (E1) at `wit_top_irqVm`'s state | yes | the premises hold at the root-thread state; the oracle line is the reserved one | the guest-resume branch of `finish` (no witness has a current thread in `runningVM` at the Rust level); the exhausted-budget path (`hCharge` vacuous at `w1`); same weak `witAag` policy as the Phase-1 interrupt witness |
| `kernelEntryIrq_integrityA` (changed, A1) | `hS` removed, `hown` added | `wit_irq_integrityA` | yes | the reserved-IRQ path at `w1`; `hown := rfl` | the exhausted-budget / timeout path of the budget step (proved, but `hCharge` is vacuous at `w1`); a bystander-owned current thread (out of scope); `Integrity witAag` constrains little because `witAag` gives the bystander no objects |
| handler delivery (`handleFault_cur`) | — | `wit_handleFault_ep` (A4b) | spec level | the premises of `handleFault_cur` with an endpoint handler on `σ_ipc`'s `call` variant | a Rust-level delivery run; non-emptiness of the outcome set |

## Declared limits

- `vcpuExit` is not proved: it has no caller on AArch64 (`entry.rs` never calls `handle_vcpu_exit`), so it stays a declared limit (DESIGN §9).
- The trapped-thread branch of the unknown syscall is proved but not witnessed; with a thread that has an IPC buffer the trap extension is outside the spec (`TrapOffA`), so `buf = 0` is an [S] scope.
- `SysVMEnter` has no AArch64 spec (`vmEnter` exists only in `Fl4Spec/Ext/VirtKernel`): `number ≠ SysVMEnter` is an [S] scope.
- No witness has a current thread running a guest, so the guest branch of the finish step is not exercised at the Rust level.
- The exhausted-budget / timeout path of the interrupt entry's budget step is proved (A1) but no witness reaches it: `hCharge` is discharged by absurdity at `w1` (the refill is sufficient there).
- The interrupt witness policy `witAag` gives every object to the subject, so `Integrity` constrains the bystander only trivially there; a `wsAag`-style split (as for the unknown-syscall witness) is left out.
- An interrupt taken while a thread of another label is current is out of scope (`hown`).
- Everything else under #163's "Declared limits" is unchanged.

## Verification

- A2 (`par/p5-unknown@c5040872d`): A64 root 9,831 jobs, 0 error, 0 `sorry`.
- A3 (`par/p5-irqvm@a0073b6af`): A64 root 9,833 jobs, 0 error, 0 `sorry`.
- Combined branch, after each merge (A64 root, incremental, 0 error, 0 `sorry` in the build log): A2 + A4b + A3 `796a10f86`: 9,835 jobs; + E1's witness `9bf42d7fb`: 9,837 jobs; + A1 `92075f10c`: **9,845 jobs**. `BudgetSuff` and `fl4CheckBudget_suff_iv` are deleted (no definition, lemma or binder remains; the four docstrings that mentioned it are reworded, so `git grep BudgetSuff -- proofs` has no hit).
- Independent review: pending (together with the Phase-2a merge).

