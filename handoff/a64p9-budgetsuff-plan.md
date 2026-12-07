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

## Step-0 re-estimate on `57a9ce527` (r15, S0 delta 7)
Delta 7 touched `AcIpcTmo`/`AcIpcTmo2` (`FaultPl`, `ScBack` guards in `SendK`/timeout, Integrity side), `AcSignal*` (`Inv0` dropped from `SigInv` docs, `.sigDonate` edge in the ntfn donate arm) and `AcIrqVm` (+151 lines). **None of the 12 primitives is affected**: `SgOp` talks about ntfn objects, `tcbBoundNotification` and notification-blocked states only, not about policy edges. Consequences: (a) reuse of `fl4HandleTimeout_own` / `endTs_timeout` needs their new `FaultPl`/`ScBack` arguments (re-read, ~10 lines); (b) `SigInv` has no `Inv0` field now, so the carry proof has 4 fields (`pas qb bs bnd`) as in the plan; (c) `AcIrqVm` (`finVm_irqBody`) now holds the `BudgetSuff` hS binder too and must be rewired (+~15 lines).
**Estimate** ~470 lines (plan 420-520); **cap 750 (x1.6), stop 600**. No S0 change. Risk: item 2 (SgOp tree).
**Order (module by module, each built before the next, count lines):**
1. `AcIrqSgOp.lean` (new, ~60): `SgKeep`, `SgOp`, bind/when/ite/pure/ro/fc, `SigInv.of_sgKeep`.
2. `AcIrqSgPrim.lean` (new, ~170): the 12 atoms with Hoare side conditions (current thread running, dequeued receiver `blockedOnReceive`).
3. `AcIrqSgTmo.lean` (new, ~90): `fl4SendIpc` / `fl4SendFaultIpc` / `fl4HandleTimeout` / `fl4EndTimeslice` / `fl4ChargeBudget` as `SgOp` under `BudP`-derived hypotheses.
4. `AcIrqBudSig.lean` (new, ~50): `fl4CheckBudget_sig` (+ `irqState` kept for `NoVirtNext`).
5. Rewire `AcIrqTop`, `AcIrqVm`, `AcIrqBridge` (~60) and `AcWitness` `hown` policy (~60).
First full build is a cold A64 cone (35-100 min); modules 1-4 build incrementally. Wall-clock about 6-8 h.
