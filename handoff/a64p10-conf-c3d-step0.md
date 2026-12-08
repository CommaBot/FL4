# C3d Reply line, Step-0 (E1, 2026-12-08)

Base: `par/p6-conf-c3b@a064da340` (+ the Fable round-3 wording P2s). Estimates are base × 1.6 per module. Bases come from the line counts
of the neighbours: `ConfDonate` 245, `ConfCallDonate` 311, `ConfRecvDonate` ~200 (first pass, three branches), `ConfSendDonTop` 136,
`ConfWitDon` ~560 (witnesses of four heads). Fault **delivery** and the timeout handler (C3f) are not touched.

## What C3d covers

The Reply invocation `performInvocation … (.invokeReply reply grant)` is `doReplyTransfer sender reply grant` (`Fl4Spec/Ipc.lean`):
`getReplyTcb`, then, for a receiver `blockedOnReply reply`: `replyRemove` (pop the reply off the SC's stack; **if it was the head and the
caller has no SC, `schedContextDonate scPtr caller`: the context goes back**), `ifSporadicCurScTestRefillUnblockCheck`, then either the
normal arm (`doIpcTransfer sender none 0 grant receiver`, `setThreadState receiver running`) or the **fault-reply arm**
(`getMessageInfo`, `lookupIpcBuffer`, `getMrs`, `handleFaultReply`, `tcbFault := none`, `restart`/`inactive`), then, if the receiver now
has a runnable SC, `possibleSwitchTo` when `refillReady ∧ refillSufficient`, else `handleTimeout` (C3f) / `postpone`.
ReplyRecv, NBSendRecv and NBSendWait are `handleInvocation` followed by `handleRecv`.

It also **removes `FreshStack`** (the Architect gave it to C3d): `bindScReply` with a non-empty `scReplies` rewrites the old head's
`replySc` (`setReplyObjRef replyScUpdate r none`); `DonCallHead.ctx` / `DonRecvCall.ctx` stop requiring `scReplies = []`.

## Modules (×1.6)

| Module | Content | Base | ×1.6 |
|--------|---------|------|------|
| `ConfReplyRemove` | `replyRemove` as a state function with outcome equation + equivalence: `replyUnlinkSc` (head / non-head, pop, fix up the next head), `replyUnlinkTcb`, the conditional `schedContextDonate scPtr caller` (reuses `donStep`, `donStep_equiv`, `donMid`), `scWithReply` (a choice over states: pinned by the head's `ctx`) | 150 | 240 |
| `ConfFreshStack` | `bindStep` / `replyDonStep` for a non-empty `scReplies`; `callDon_facts`, `recvDon_facts`, `DonCallHead`, `DonRecvCall`, the four tops and `ConfWitDon` follow (heads lose the `scReplies = []` field) | 90 | 145 |
| `ConfReplyXfer` | `doReplyTransfer`'s normal arm: outcome function (`replyRemove` ∘ transfer `none` ∘ run ∘ `possibleSwitchTo`), reuses `xferStep`/`rxStep` (the endpoint is `none` here), `swStep`, `runSwStep`; heads `ReplyHead` (no SC return), `ReplyScHead` (SC returns); ReadsRespects of both | 250 | 400 |
| stitching | per branch base 30 → 48: {no reply TCB (no-op), receiver not blocked on the reply (no-op), normal without SC return, normal with SC return} = 4 | 120 | 190 |
| composition | `ReplyRecv` / `NBSendRecv` / `NBSendWait` = `handleInvocation` ∘ `handleRecv`: `ReadsRespects` of a sequence from the two tops, with the post-state invariant of the first as the precondition of the second | 100 | 160 |
| **Pass 1 modules** | | **710** | **1,135** |
| `ConfFaultReply` | `handleFaultReply` for `unknownSyscall`/`userException`/`timeout` (`setRegister` loop over `syscallMessage`/`exceptionMessage`/`timeoutMessage` through `sanitiseRegister`; `capFault`/`archFault` return `true`), reading the sender's message (registers + IPC buffer: E2's `BufPre`), `tcbFault := none`, `restart`/`inactive` | 150 | 240 |
| stitching | the fault-reply branch | 30 | 48 |
| **Fault reply** | | **180** | **288** |

## Witness items, separate (under the existing `jS` / `WitSt`, new members `repM`-style, not a new family)

| Item | Content | ×1.6 |
|------|---------|------|
| W1 | a Reply with SC return, one-label policy: the callee `1` holds `7` (linked to reply `3`, caller `5` blocked on it); pre-state `PasRefined`/`AcInvQcapA`/`EpCapPre`, a differing pair, both runs, `ReadsEquiv`/`PasRefined` post-states | 200 |
| W2 | the same, **cross-label** under `aag3` (the context returns to a `mid` caller, `lo` replier): `Good` through unlink / push / bind / donate | 130 |
| W3 | a Reply without SC (plain Call, no donation), both policies | 130 |
| W4 | a fault reply (a faulted receiver, `capFault` or `unknownSyscall`), one-label | 150 |
| **Witnesses** | | **610** |

## Total and proposal

Everything: 1,135 + 288 + 610 = **≈2,033 (stop line would be ≈1,630)**, over the 1,600 allowance. Proposal, **pass 1 ≈ 1,595**:
the five modules above (1,135) + W1, W2, W3 (460). **Pass 2 ≈ 440**: fault reply (288) + W4 (150).

## [S] premises that come with it (named, in docstrings)

* `RefillOk`: the returned context's head refill is ready and sufficient (the else-arm is `handleTimeout` / `postpone`, C3f / refill line);
* `NonSporadic` (as in the donation tops; removal `ConfRefill`, deferred);
* `NoSwitch` (as before, C5).
`FreshStack` goes away.

## Reused, so the estimate stays small

`donStep`, `donStep_equiv`, `swStep_equiv`, `runSw_equiv`, `bindStep`, `replyPushStep`, `unlinkStep`, `xferStep`/`rxStep`, `ReadsRespects.of_outcome_unit`,
`.or`/`.ex`, the `donM` witness family and `WitSt.of_*` lemmas, `WitAag`/`Good`.

## Risk

`scWithReply` is a `partialInv` over states (a choice); the heads must pin the owner (the SC `7`) so the outcome function does not depend
on the choice. The fault-reply arm reads the sender's IPC buffer through memory (`getMrs`), as `BufPre` in E2's line; if E2's `BufPre` is
not in the base when pass 2 starts, pass 2 waits for it.
