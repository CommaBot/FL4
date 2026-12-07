# C3 donation line, Step-0 (E1, 2026-12-07)

Base: `par/p6-conf-c3b@c33145858`. Estimates are base × 1.6 per module (base from the line counts of the neighbours: `ConfReplyPush` 83,
`ConfSched` 119, `ConfRelease` 98, `ConfSendPartner` 375 for two branches). Budget 1,000 / stop 800.

## What the donation line removes

Premises of the tops: `NoDonate` (`canDonate = false`), `SendHead.sender` / `RecvHead.dest` without scheduling context, plain partner
`reply = none`, `ReplyFree`, and the `NtfnQuiet` no-SC clause. With no scheduling context `possibleSwitchTo` and the refill checks are
no-ops (`scOpt = none`); **with one they are not**: `possibleSwitchTo` enqueues / calls `rescheduleRequired`, which reads
`getScRefillSufficient` / `getScRefillReady` of the switch target. So the line cannot stop at `schedContextDonate`.

## Modules

| Module | Content | Base | ×1.6 |
|--------|---------|------|------|
| `ConfDonate` | `schedContextDonate` (dequeue of the old owner, `tcbReleaseRemove` (have `relDeq`), `testReschedule`, the two tcb + one sc write), `bindScReply`, `replyPush` donate arm | 180 | 290 |
| `ConfSwitch` | `possibleSwitchTo` / `rescheduleRequired` / `tcbSchedEnqueue` **with** a scheduling context: refill predicates, domain, release-queue membership (reuses `rqUpd`, `schedUpd`) | 160 | 255 |
| `ConfRefill` | `ifSporadic…RefillUnblockCheck` (`isRoundRobin`, `refillReady`, `updateRefillHd`, overlapping loop) for dest / sender scheduling context | 140 | 225 |
| `ConfReplyUnlink` | `replyUnlinkTcb dest r` (plain partner with a Reply object), drops `ReplyFree` | 60 | 95 |
| `ConfReturnSc` | real `maybeReturnSc` (also drops the no-SC clause of `NtfnQuiet`) and `completeSignal`'s `maybeDonateSc` arm | 100 | 160 |
| stitching | per branch, base 30 → 48: Send {donate-plain, sc-receiver no donate, reply-linked plain, Call donate, Call sc-no-donate} = 5; Receive {sender-sc plain, Call donate, Call sc-no-donate} = 3; bound-return = 1 → 9 branches | 270 | 430 |
| witnesses | `WitSt` extended with scheduling contexts (it has `noSc` today) and one donating post-state per top, both policies | 150 | 240 |
| **Total** | | **1,060** | **≈1,695** |

## Over budget: proposal

Everything above is ≈1,695, over 1,000. Proposed first pass (**≈1,000**), the rest stays named:

* `ConfDonate` 290 + `ConfSwitch` 255 + `ConfReplyUnlink` 95;
* `ConfRefill` replaced by the named scope premise `NonSporadic` (the scheduling contexts involved are not sporadic, so the guards
  of `ifSporadic…` are false): 30;
* stitching for 4 branches (Send donate-plain, Send Call-donate, Receive Call-donate, Receive sender-sc plain): 190;
* witnesses: one donating post-state for Send and for Receive-with-Reply, one policy: 140.

Second pass (≈700): `ConfRefill` 225 (drops `NonSporadic`), `ConfReturnSc` 160, the 5 remaining branches 240, rest of the witnesses 100.
