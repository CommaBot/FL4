# C3b/C3c wave 2, Step-0 (E1, 2026-12-07)

Base: `par/p6-conf-c3b` (stitched tops `ConfSendTop`, `ConfRecvTop`, `ConfTopInv`). All estimates are base × 1.6, from the line counts
of the modules already written (`ConfSendPartner` 375 lines for two partner branches, `ConfRecvPartner` 249, `ConfIpcWait` 354).
Each line below removes the named scope premises of the tops; the premise names are in the docstrings of `ConfSendTop` / `ConfRecvTop`.

| # | Line | What the spec does there | Frame lemmas it needs | Base | ×1.6 | Premises removed |
|---|------|--------------------------|------------------------|------|------|------------------|
| 1 | **Call without Grant/GrantReply, fault sender** | `sendIpc`/`receiveIpc` else-arm: `setThreadState thread .inactive` instead of `replyPush`; sender with a fault (`threadGet tcbFault ≠ none`) takes the call arm | `blockStep` (have), `doIpcTransfer` fault arm (needs line 4's fault copy; this line only the `.inactive` arm) | 90 | 145 | `hg : call = true → cg ∨ cgr` (send top), `CallWait` grant condition (recv reply top) |
| 2 | **Donation and return** | `canDonate ∧ scOpt = none`: `schedContextDonate (sender's sc) dest`; `replyPush … canDonate = true` (donate arm); plain Send to a receiver that has a Reply object (`replyUnlinkTcb dest`); receiver with a scheduling context (`scOpt ≠ none`, no donation); `maybeReturnSc` on Reply/ReplyRecv | `ConfSched` (release queue, E2), `ConfRelease`, `ConfReplyPush` (have: no-donate arm), the sc / sc-link frame (`schedContextDonate`, label of the donated context) | 600 | 960 | `NoDonate` (`canDonate = false`), plain partner `reply = none`, receiver / sender without scheduling context (`SendHead.sender` sc = none, `RecvHead.dest` sc = none), `ReplyFree r` (reply object in use) |
| 3 | **Bound notification (`completeSignal`)** | `receiveIpc` with a bound, active notification: `completeSignal` (set register badge, idle the notification, `maybeDonateSc`, `refillUnblockCheck`); bound but idle: the normal path | `ConfSignal` (C2: signal frame), `ConfSched` | 250 | 400 | `Unbound p` (every receive branch, `SendHead.unbound`) |
| 4 | **Full transfer: IPC buffer, extra caps, sender fault** | `doIpcTransfer` general arm: message words via the buffers (`ConfMem`), `transferCaps` with CDT insert (`ConfCdt`), `doFaultTransfer` (fault message into the receiver's registers) | `ConfMem`, `ConfCdt` (E2), the unwrapped-badge case | 800 | 1,280 | `RegsOnly`: `TransferRegsPre` (no buffer / no extra caps / `ipcBufOfA = none`) and sender fault `none` |

Total base 1,740, ×1.6 = **2,785** (range 2,200–3,500 given line 4's dependence on E2's memory and CDT lemmas).

Order that keeps each step closing: 1 → 3 → 2 → 4. Line 1 is nearly free and removes the awkward `hg` hypothesis; line 3 reuses
C2; line 2 needs the scheduler frame; line 4 is the long one and shares with E2's `ConfMem` / `ConfCdt` (agree on who writes the
buffer-read lemma before starting). Lines 2 and 4 each touch the `Reply` stack, so the stack design (`handoff/a64p10-conf-replystack.md`,
open item "who may read the members of the stack") must be accepted first.

## Not in these lines

* `sendIpc` with `recvEP []` and `receiveIpc` with `sendEP []`: the spec `NonDet.fail`s; the tops exclude them in the premise (no outcome to compare).
* The whole-syscall stitch (`handleSyscall` → `sendIpc` / `receiveIpc` with the cap lookup): the `*_inv_reads_respects` tops take `EpCapPre` as the premise; `EpCapPre.of_lookup` produces it, the step that connects them is the syscall layer.
* Witnesses: each top has a premise-level witness on the no-partner branch (`iW`); partner branches have outcome witnesses at branch level (`ConfSendPartnerWit`, `ConfRecvPartnerWit`). A state that has both an `EpCapPre` and a waiting partner has not been built.
