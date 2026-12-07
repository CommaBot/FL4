# P4 entry-top coverage (Step-0, read-only; S1b ① executor, 2026-12-07 ~11:20Z)

Base read: `par/p4-int@46e70f371` (r10) + `par/p4-s1b1@43c3abcdb` (hYield and the yield half of `Inv0` retired) + `par/p4-l2ext@6d3956464`
(tcbscl folded in; `schedHookU`; `AcEntrySyscallS3b` changed there). **r11 (`p4-int-r11@862bda00e`) also carries S1b ②
(`par/p4-s1b3@800fb1370`: `SigInv.nrb → bs`, `NotRecvBound` retired)**, so the `NotRecvBound` entries below disappear once r11 is merged. No code written.

## What "every event" means here
The Rust-level entry is `kCodeA` over `KEventA` (`P3/Stage3KEntryTopA`): `syscall` (in range, thread does not trap), `userException`,
`vmFault`, `interrupt irq service`, and `guest` with `vcpuFault | vgic | vppi | vcpuExit | runExit | runVppi`. The spec event
`fl4HandleEvent` (`Ext/Entry`) has six: `syscallEvent | unknownSyscall | userLevelFault | interrupt | vmFaultEvent | hypervisorEvent`;
`userLevelFault`↔`KEventA.userException`, `vmFaultEvent`↔`.vmFault`, `hypervisorEvent`↔`.guest .vcpuFault` (the VCPU fault).
P4's bridge is `AcBridge.kernelEntry_integrityA` (any `KEventA`, premise `EntryIntegrity aag e view σ` [W]); a per-event top is a
theorem that discharges `EntryIntegrity` for that `e` (plus its P3 body premises) with the P3 `kernelEntry_*` theorem.

## Table (one row per event)
Legend: top = Rust-level `*_integrityA`; spec = spec-level pieces that exist; W1 = closed witness at `w1`.

| # | Event | Rust-level top (file) | Binders: [P]/[S] vs hooks/unproved | spec-level pieces | witness |
|---|---|---|---|---|---|
| 1 | syscall Send/NBSend/Call | `kernelEntrySend_integrityA` (`AcEntrySendS3b`) | [P] `hMax`, platform, debug-reply off, `hLimit`; [S] `FinFacts` (`Inv0.runningVM` ∧ `NotRecvBound`), `NoVirtNext`, `hNoVM` (VCPU scope), `maySendIrqs`; **hooks**: `ArmEnv` (`FinRest`, `ArchFinOk` [W]), `RestHooksA` (`hk : TcbHooks` = `susp/restart/rr/sched`, `fin : FinFacts`; `hnw`, `hne`, `hYield` are gone), `del/delSrc` | `armRest_entry`, perform arms (`AcPerformArmsS3b`, `AcPerformTcbArmsS3b`, `AcS3bTops`), preempt path `preempt_send_kept`, finish `fl4Finish_sig` | `wit_syscall_integrityA_partial` (`AcWitSyscallS3b`): partial — `delSrc` is refutable as stated (`AcWitDebtS3b`), hooks taken as hypotheses |
| 2 | Recv/NBRecv/Wait/NBWait | `kernelEntryRecv_integrityA` (`AcEntryRecvS3b`) | like 1 minus `ArmEnv`/hooks (no perform arm); `FinFacts` [S]; `hLimit`; debt: none beyond `FinFacts` | `recvTail_integrity` (`AcIpcRecv`), `AcRecvS3b` | `wit_recv_integrityA` (`AcWitRecvS3b`, cap-fault arm only; `hY` now only `NotRecvBound`) |
| 3 | ReplyRecv / NBSendRecv / NBSendWait | `kernelEntryComb_integrityA` (`AcEntryRecvS3b`) | like 1: `ArmEnv`, `hHooks` (`RestHooksA`, guarded by `AtPostBudgetA`), `hNoVM`, `FinFacts` | second half from `RecvPreA` (`IpcCoreA`) | `wit_comb_integrityA` (`AcWitCombS3b`, first half `lookupFail`, second half cap-fault receive) |
| 4 | Yield | `kernelEntryYield_integrityA` (`AcEntryYieldS3b`) | [J] `SysChargeA`, [P] `hLimit`, platform, `FinFacts` | `yield_kept` | `wit_yield_integrityA` (`AcWitYieldS3b`) |
| 5 | **all syscalls dispatched** | `kernelEntrySyscall_integrityA` (`AcEntrySyscallS3b`) = dispatch over 1–4 | `Sc : SysScopeA`, `D : EntryDebtA` (= everything not proved: `ArchFinOk` [W], `FinRest`, `del/delSrc`, `RestHooksA`, `FinFacts`, VCPU scope) | — | `wit_syscall_integrityA_partial` only for the Send class |
| 6 | **syscall with an out-of-range number / thread traps syscalls** (spec `unknownSyscall`, `fl4HandleEvent .unknownSyscall n`) | **missing at P3 and P4**: `KEventA` has no such constructor and `kRuns` for `.syscall` pins "in range ∧ thread does not trap" | — | spec pieces: `fl4UpdateTimestamp`, `fl4CheckBudgetRestart`, `handleFault_cur` (`AcIpcEntry`, `unknownSyscallException`) | none |
| 7 | user-level fault / user exception (`KEventA.userException number code`; spec `userLevelFault`) | **missing**: no `kernelEntry_*_integrityA`; only the generic `kernelEntry_integrityA` with `EntryIntegrity` [W]. P3 side exists (`kernelEntry_recA` in `Stage3KEntryFaultFinA`, `budgetFault_refinesA`) | — | `handleFault_cur`/`handleFault_step` (`AcIpcEntry`, needs `IpcInvA`, `VfhSpecA`, subject's current thread; no [J]/[P]/[W]), budget half `fl4CheckBudgetRestart`/`fl4CheckBudget_iv` (`AcVcpuBudget`, `AcEntryFrontS3b.budgetOk_kept`) | none |
| 8 | VM fault (`.vmFault addr esr`; spec `vmFaultEvent`) | **missing**: same as 7 | — | `vmFault_cur` (catch of `handleVmFault` then `handleFault`; `AcIpcEntry`) | none |
| 9 | hypervisor/VCPU fault (`.guest (.vcpuFault hsr)`; spec `hypervisorEvent`) | **missing**: P3 `kernelEntry_vcpuFaultA`; no P4 top | — | `hypFault_cur` (`AcIpcEntry`); `fl4BudgetVcpuFault` (`Ext/GuestTrap`) has no P4 lemma | none |
| 10 | interrupt (`.interrupt irq service`, non-VM) | `kernelEntryIrq_integrityA` (`AcIrqBridge`) over `interrupt_integrityA` (`AcIrqTop`) | [P] `hMax`…; [S] `Inv0` (now runningVM only), `NotRecvBound`/`bs` (r11), `BudgetSuff`, `NoVirtNext`; **hook** `hres` (the reserved-IRQ handler branch); `maySendIrqs`, `mayFireTimers` | `fl4HandleInterrupt_sig` (signal/timer/reserved), `fl4Awaken_iv`, `fl4Finish_sig` | `wit_irq_integrityA` (`AcWitness`: only the reserved-IRQ line at `w1`) |
| 11 | guest exit: `.guest (.runExit stop w1 w2 w3)` (exit of `ARMVCPURun`) | **missing top**; P3 `kernelEntry_runExitA` (`Stage3VcpuExitWireA`) | — | spec: `VKs.exit2` / `fl4HandleVcpuRunExit_ok'` (`AcVcpuExit2`; premises `BudP` (TmoCur: valid timeout handler), `FreeSt` of the current thread, the current thread is the subject's, `hm`), `fl4CompleteRun_fin`, `fl4CheckBudget_iv`; finish `fl4Finish_sig` | none |
| 12 | `.guest (.runVppi irq)` | **missing** (P3 `kernelEntry_runVppiA`) | — | spec body (`fl4HandleVppi…`, `RUN_VCPU` VPPI mask) has no P4 integrity lemma (`vppiEvent` only appears in `AcVcpuExit*`/`AcVcpuWrite` as a mask write) | none |
| 13 | `.guest (.vgic eisr)` (VGIC maintenance) | **missing** (P3 `kernelEntry_vgicA`) | — | `fl4VgicEntryBody = fl4AcceptedIrqBody (fl4VgicMaint eisr)`: no P4 lemma for `fl4VgicMaint` (grep: none) | none |
| 14 | `.guest (.vppi irq)` | **missing** (P3 `kernelEntry_vppiA`) | — | `fl4VppiEntryBody = fl4AcceptedIrqBody (fl4VppiEvent irq)`: only the mask write in `AcVcpuWrite`/`AcVcpuExit` | none |
| 15 | `.guest (.vcpuExit irq stalled)` (VM exit with a pending IRQ) | **missing** (P3 `kernelEntryIrq_recVmGA`, `Stage3KEntryIrqVmA`); P4 `AcIrqBridge.kernelEntryIrq_integrityA` covers only the non-VM branch (`fl4VcpuCheck` is excluded by `Inv0.runningVM`) | — | `fl4VcpuCheck_iv` (`AcFinish`), `VK.check` (`AcVcpuCheck`, subject's own thread) | none |

Timer is not an event of its own: it is the `interrupt` event's timer line (`fl4HandleInterrupt_signal_iv`, `fl4Awaken_iv`), covered by row 10.

## Counts
* Rust-level top present: rows 1–5 (syscalls) and 10 (IRQ, non-VM): 6 of 15 rows. Every one of them still carries unproved hooks (`ArmEnv`/`ArchFinOk` [W], `RestHooksA.hk`, `del/delSrc`, `hres`, `FinFacts`/`NoVirtNext`/`hNoVM` [S]).
* Rust-level top **missing**: rows 6, 7, 8, 9, 11, 12, 13, 14, 15 (9 rows). For all of them the P3 refinement top exists (except row 6), so each needs
  (a) a spec-level `EntryIntegrity` (or a `BodyIntegrity` + `fl4Finish_sig`, the two-stage composition `AcEntryTwoStageS3b.kernelEntry_integrityA2`) and (b) the `AcBridge`-style wrapper.
* Closed witnesses at `w1`: rows 1 (partial), 2, 3, 4, 10 (reserved line only). None for rows 6–9, 11–15 (they need a `w1`-like world with a fault handler / a VCPU; "another world" — `AcWitIpcA` has the fault-IPC witness machinery, not wired to these tops).

## Estimates for the missing tops (spec-level work; P3 side exists unless noted)
Common shape: `Integrity ∧ PasRefined` for `[updateTimestamp; checkBudgetRestart; when restart (…)]` from `PasRefined ∧ IpcInvA ∧ VfhSpecA ∧ (cur thread subject's) ∧ mayEditReadyQueues`, then `fl4Finish_sig` with the finish scope at the post-body state (`FinFacts` [S] until S4; the r11 version has `bs`).
* **7 user exception, 8 VM fault, 9 hypervisor fault** (`fl4BudgetFault`-shaped): the three body pieces exist (`handleFault_cur`, `vmFault_cur`, `hypFault_cur`); missing = the budget-restart prefix (`fl4UpdateTimestamp_keep`, `fl4CheckBudgetRestart` — `checkBudget_iv` exists in `AcVcpuBudget`, the `restart` write is `budgetOk_kept`), the `fl4SyscallFaultIP`-free `KEventA` plumbing, and the wrapper. **≈ 120–180 lines per event, ≈ 250–350 for the three sharing one prefix lemma.** Premise surface: `IpcInvA`, `VfhSpecA` from `JStage3EntryA` (0-premise: `IpcInvA.ofEntry`, `vfhSpec_of_entry`), `FinFacts` [S] at the post-body state.
* **6 unknown syscall**: needs first a decision at P3 (is it a `KEventA` constructor or does `handle_syscall_general` already route it to the fault path?). Spec side = row 7 with `unknownSyscallException`; once P3 has the constructor ≈ 60–100 lines. **Open question for the Architect / P3 owner.**
* **11 runExit**: spec-level done (`VKs.exit2`, `fl4HandleVcpuRunExit_ok'`, premises `BudP`, `FreeSt`, current thread subject's, `hm`); missing: the `BudP` / `TmoCur` fact at the post-body state of the guest entry (an entry-record fact: valid timeout handler + aligned receivers), the wrapper and `fl4Finish_sig`. ≈ 150–250.
* **12 runVppi, 14 vppi**: the body reads `RUN_VCPU`, sets one VPPI-masked word in the VCPU object (a VCPU-object write; `AcVcpuWrite` has the primitive) and (14) enters `fl4AcceptedIrqBody`; ≈ 150–200 each, sharing the `AcVcpuWrite` lemma.
* **13 vgic**: `fl4VgicMaint` (reads the VGIC list registers, signals the VCPU's notification / handler): the new lemma is the signal arm (`AcSignal*` machinery); ≈ 200–300.
* **15 vcpuExit with IRQ**: `fl4VcpuCheck` of the subject's thread (`VK.check` exists) + `interrupt_integrityA` for the IRQ line; the guest has `runningVM`, so `Inv0.runningVM` must be replaced by `VK.check`'s premise `FreeSt`; ≈ 150–250.
Sum for the 9 missing rows: **≈ 1000–1600 lines** at Step-0 accuracy (the three fault events and `runExit` are the best understood; 6, 13 and 15 have open design questions).

## Observations for the PR
1. The six sibling tops listed in `AcBridge.lean`'s docstring ("…Irq…, …Recv…, …Send…, …Comb…, `runExitA`, `runVppiA`") — the last two were never added; neither were the fault events or `vgic/vppi/vcpuFault/vcpuExit`. `AcBridge.kernelEntry_integrityA` is therefore the only top that mentions them, with `EntryIntegrity` [W] undischarged.
2. Row 5's `EntryDebtA` is the honest summary of rows 1–4: it lists the hooks that are left. After this series: `ArchInvOk`, `hYield`, `hne`, `hnw`, `hA` / `InstKeeps`/`TcbHooks.sched`, the yield half of `Inv0`, `NotRecvBound` (r11) are gone; `TcbHooks.susp/restart/rr`, `ArchFinOk` [W], `FinRest`, `del/delSrc` (refutable as stated), `hres`, `hNoVM`/`NoVirtNext`/`Inv0.runningVM` [S] remain.
3. `AcWitDebtS3b` is the non-vacuity gate for rows 1–3; rows 6–9, 11–15 have no gate yet — a faulting-thread witness (a thread with a valid fault handler endpoint) is needed to show their premises are jointly satisfiable.
