# BudgetSuff retirement: plan (Phase-1b, not started in code)

Goal: drop `BudgetSuff` (exhausted-budget branch of `fl4CheckBudget`) from `interrupt_integrityA` / `kernelEntryIrq_integrityA`.
Estimate 420-520 lines, 6+ hours of build iterations. Local merge of `par/p4-int` r14 (conflict in `AcIrqBridge` resolved by taking theirs: `hl` replaces `hFv`) is on local branch `par/p4-s2f-merge-r14-local`, unbuilt.

## Pieces
1. **`hown`** binder at the IRQ top (`aag.objAbs σ.curThread = aag.subject`), `BudP` via `BudP.ofInv` + `BudP.fck` over the timestamp frame (as `AcEntryFrontS3b.budgetOk_kept`). Witness: `witAag` has the subject owning nothing, so `hown` fails; needs a policy where the subject owns the current thread (~60 lines in `AcWitness`: `witPol`, `witAag_wf/refined/nontrivial`).
2. **`SigInv`/`NodesIn`/`NoVirtNext` across the timeout branch** (`fl4EndTimeslice` -> `fl4HandleTimeout` -> `fl4SendFaultIpc` -> `fl4SendIpc`). `Carry` does not fit. Plan: `SgKeep σ σ'` = ntfn objects iff; every TCB keeps `tcbBoundNotification` (both directions); a TCB whose old state is `blockedOnNotification` keeps its state. `SgOp m` = every outcome of `m` is an `SgKeep` step, closed under bind/when/ite (copy `EpOp`/`TkOp` in `AcIpcTmoKeep`). Atoms are state-dependent (`setThreadState t st` needs `t` not notification-blocked): prove with a Hoare triple tracking the current thread (running) and the dequeued receiver (`blockedOnReceive`).
3. **Primitives (about 12)**: `threadSet` (bound-preserving f), `setThreadState`, `tcbEpDequeue`, `tcbEpAppend`/`sendIpcBlocked`, `fl4DoIpcTransfer` (+ `fl4DoFaultTransfer`, register writes), `replyUnlinkTcb`, `replyPush`, `schedContextDonate`, `ifSporadicCurScTestRefillUnblockCheck`, `possibleSwitchTo`, `tcbSchedAction`/`postpone`/`rescheduleRequired` (already `IsFC`), `getEndpoint`/`getCap` (`IsRO`). ~250-350 lines.
4. `fl4CheckBudget_sig` (`IV` with `BudP` in, `SigInv ∧ NodesIn ∧ NoVirtNext` out; frame branch by `SigInv.of_frameC`; `NoVirtNext` needs `irqState` kept: ~20 lines), then rewire `interrupt_body_sig`, `interrupt_integrityA` (AcIrqTop), `finVm_irqBody` (AcIrqVm) and `kernelEntryIrq_integrityA` (AcIrqBridge): ~100 lines.

## Reuse
`fl4CheckBudget_iv`, `endTs_timeout`, `endTs_queue` (AcVcpuBudget), `fl4HandleTimeout_own` (AcIpcTmoOwn), `BudP.ofInv`, `SigInv.of_frameC`, `EpOp`/`TkOp` combinators.

## Declared limit meanwhile
`BudgetSuff` stays an [S] entry fact (the head refill is sufficient after the timestamp): derivable at `w1` by `wit_hsufI` (needs `hsl`); the exhausted branch is vacuous there.
