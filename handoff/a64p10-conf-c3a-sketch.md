# a64p10 C3a/C3e/C3g interface sketch (read-only, before the C3 go)

Base `par/p6-conf-c2@53814fe74`. For E1 (C3b/c) and the C3 executor. What the C2 modules offer and what C3a (transfer), C3e (Wait/Poll)
and C3g (cancel) need, so the leaf lemmas are written once.

## What exists (C2)
* `ReadsRespects aag l P f`, `EquivValid.bind/ite/when/mapMx/liftM/getsThe`, `EquivValid2.bindE` (`ConfEquivValid`).
* Frame lemmas on `kheap` (`ConfFrame`): `StatesEquivFor/ReadsEquiv/AffectsEquiv.write_same` (same object at `p`) and `.write_unobs` (different
  objects at an unobserved `p`), non-architecture objects only (`NonArch`); `kheap_eq_of_obs` (observed ⇒ equal).
* Pattern of `ConfSignal`: **outcome lemma** (`sendSignal_pending_eq`: the one outcome as an equation, from P3 `*_eq` lemmas) + **observed / unobserved split**.
  The same shape works for every step with a single outcome.

## What C3 needs beyond `kheap` writes (frame lemmas to add once, in `ConfFrame`-style modules)
1. **Memory** (`machineState.underlyingMemory`/`deviceState`): `memWrite_same` / `memWrite_unobs` (IPC buffers, message copy). `EquivMachine` is on `P`-labelled addresses.
2. **CDT / `isOriginalCap`** (cap transfer): `cdt`/`isOriginal` writes at slot `s` with label of `s.1`; same/unobs. `PolicyWfNI.grant_same`: a Grant transfer
   is within one label, so the transferred-cap branch is observed or the whole label is unobserved; no cross-label CDT edge (`cdt_same_label`).
3. **Scheduler**: `schedulerAction`, `readyQueues d p` (per-domain, equivalence `S`), `releaseQueue` (per-label restriction), `curSc`. `possibleSwitchTo`,
   `tcbSchedEnqueue/Dequeue`, `rescheduleRequired`. `ReadsEquiv` has `schedulerAction`/`curDomain`/`curTime`/`curSc` equal (or readable): a wake of a
   thread of an unobserved label must leave them equal (the target's domain is its label's; `domMap`).
4. **Time**: the refill check (`ifSporadicCurScTestRefillUnblockCheck`, `refillReady`) reads `curTime`, which is equal in both runs (C2 ruling); SC objects are `kheap`.
5. **Machine/hyp**: not needed for C3a/e/g (no VCPU touched).

## C3a transfer (`doIpcTransfer`, `doNormalTransfer`, `copyMrs`, `transferCaps`, fault transfer)
Reads: sender TCB (registers, `tcbIpcBuffer`), sender buffer memory, extra-cap lookups in the sender's CSpace (`lookupExtraCaps`). Writes: receiver TCB
registers, receiver buffer memory, receiver CNode slots (`transferCaps`). The subject is the sender, so the sender-side reads are of the subject's label (equal in
both runs); the receiver is observed (`aag.canRead`/`canAffect`) or not. **Statement shape**: `ReadsRespects aag l (TransferPre sender recv) (doIpcTransfer ...)` with
`TransferPre` = both TCBs exist, the sender is `canRead`, buffer addresses valid (the single-outcome conditions). Cap transfer only with Grant (`grant_same`).
Risk: `transferCaps` is a loop (`mapMx`) with `ifM`; use `EquivValid.mapMx` with `P`-preservation.

## C3e Wait/Poll (`receiveSignal`, `receiveSignalBlocked`, `doNbrecvFailedTransfer`, `completeSignal`)
Active ⇒ the receiver takes the badge (register write) and the ntfn becomes idle (`setNotification`, observed/unobs), `maybeDonateSc`, refill check.
Idle/waiting ⇒ block: `setThreadState`, `tcbNtfnAppend` (queue write on the notification), `maybeReturnSc`. The queue order is observed only through the notification
(observed iff the notification is), so the append is `write_same` on the ntfn when the ntfn is observed.

## C3g cancel (`cancelIpc`, `blockedCancelIpc`, `cancelSignal`, `replyRemoveTcb`, `cancelAllIpc`)
Single-outcome only on the cases by `tcbState`; dequeue from an `ep`/`ntfn` queue (`tcbEpDequeue`, `tcbNtfnDequeue`), `setThreadState inactive`, SC/Reply unlink
(`replyUnlinkTcb`, `schedContextUnbind*`). Needs the TCB-state frame lemma (the stopped thread is the subject or an observed/unobserved label) and
the observed/unobserved split for **two** objects at once (the queue object and the TCB): the unobserved case needs `write_unobs` twice with a joint
`NonArch`; lemma `write_unobs_two`.

## Proposed module order (counts after each)
`ConfMem` (memory frame, ~120) → `ConfSched` (scheduler/queue frame, ~250) → `ConfCdt` (~150) → `ConfTransfer` (C3a, ~500) → `ConfCancel` (C3g, ~600)
→ `ConfWait` (C3e, ~400) → `ConfSignalWake` (wake-path Signal: `cancelIpc`, `maybeDonateSc`, `possibleSwitchTo`, refill; ~600) → witnesses (~300).
