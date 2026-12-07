# S0 delta 7 — Step-0 (read-only; base `par/p4-d6-wip@d3a0ab161` = p4-int r14 + VmFacts line)

Source: Fable's S0 review (4 P1 + P2). Line numbers are A64 `P4/AcIntegrity.lean`. Estimates are x1.6 (new lines incl. repair of
callers). "x86" = `Fl4Proofs/P4/*` (it mirrors `tcbCompleteYieldToAct`, `tcbReply`, `tcbTimeoutBlock/Reply`, `scReturn`,
`schedBind` edges; it does NOT have `tcbVcpuComplete`, `ntfnActivateConsume`, `tcbNtfnWake`, `scNtfnDonate`, `tcbBoundWake`, `ntfnBind`).

## Checks the lead asked for
* **`tcbVcpuComplete` writes 7 registers: confirmed.** `fl4CompleteRun` (`Ext/ARMVCPURun.lean:448-457`): `badge_register := 0`; `x2,x3,x4,x5 := stop.word,w1,w2,w3`;
  `setMessageInfo` (msgInfo register); `faultRegister := nextInstructionRegister` value. = {badge, x2, x3, x4, x5, msgInfo, faultIP}.
  `fl4ReadStateToFrame` only *reads* registers (its writes are frame memory = `vmRunBuf`).
* **`completeYieldTo` writes only 3 registers**: `replyFromKernel` (`TcbAcc.lean:53`) = `badge_register := 0`, `setMrs` of `wordsFromTime` = **one** word (`Structs.lean:604`, so only MR0 = `x2`; no IPC-buffer write) and `setMessageInfo` = {badge, x2, msgInfo}.
* **P1-4: split into a separate `Auth` ctor — confirmed, and it is the minimal fix** (details below).

## Per item

### P1-1a `tcbCompleteYieldToAct` (:269)
* New guard: `∀ r, r ∉ YieldRegs → regs.userRegs r = t.tcbArch.tcbContext.userRegs r`, `YieldRegs = {badge_register, x2, msgInfoRegister}` (same guard on `tcbCompleteYieldTo` :259 is a free P2 — it has the same hole but under a label guard).
* Consumers (`git grep -w`): `AcFinYield` (1: the only proof that builds it), `AcFinish`/`AcFinishY` (docstrings only), `AcTrans` (2 pattern sites, A64) ; x86: `AcIntegrity` (1) + `AcTrans` (2) (definition + patterns only, no proof builds it).
* Can the consumer give it? Yes: the register context after `completeYieldToWith` is `setRegs tc.tcbArch R` with `R` from `replyFromKernel_xfE` (`AcFinYield:206-214`), which today returns `∃ R` with no property. Needs the lemma `replyFromKernel` ⇒ "`R r = old r` off {badge,x2,msgInfo}" (a `setRegister`-closure for the user monad: `URO`-style, I have the pattern in `AcVcpuFinish1`). ≈ 35 lines.
* Estimate: A64 ≈ 50 → **80**; x86 ≈ 6 (guard + 2 patterns) → **10**. x86 affected: yes (small).

### P1-1b `tcbVcpuComplete` (:325)
* New guard: `∀ r, r ∉ {badge_register, x2, x3, x4, x5, msgInfoRegister, faultRegister} → regs.userRegs r = t.userRegs r` (7 registers).
* Consumers: `AcVcpuFinish1` (`completeTail_int`, 3 mentions), `AcVcpuFinish4`/`5` (1+2: pass-through), `AcTrans` (2). x86: none.
* Real behaviour satisfies it: the tail is `asUser ct (setRegister …)` ×4 + `setMessageInfo` + `getRegister nextIP; setRegister faultIP`. My `TailForm`/`URO` closure (`AcVcpuFinish1`) says "registers changed" with an arbitrary `regs`; add a write-set parameter `W` to `URO` and `setRegister` (target ∈ W) / `getRegister` (identity) lemmas: ≈ 45 lines + 8 in `completeTail_int`.
* Estimate ≈ 60 → **95**. x86 affected: no.

### P1-1c `ntfnActivateConsume` (:331) — cannot be stated as asked
* "The bound TCB is in runningVM" is **not expressible**: every `IntegrityAtomic` constructor sees one object (`some (.notification x)` → …), not the heap. Making atoms state-aware is a redesign of `IntegrityObj`/`trans` (hundreds of lines) and not worth it.
* Feasible guard: `∃ tl, (tl, .receive, l) ∈ aag.policy` (`l` = the notification's label): the consumed notification must be one some label receives from. The consumer has it: `ct` is bound to `n`, so `StateObjsToPolicy.bound` gives `(objAbs ct, .receive, objAbs n)` (same derivation as `tcbBoundWake`'s `hrecv`); in `AcVcpuFinish5` we hold `hp : PasRefined`. Together with `activate` this closes "any notification anywhere with a bound TCB".
* Honest residual: the notification is still consumed regardless of the receiver's state; the only precise fix is the state-aware atom. Recommend documenting it.
* Estimate ≈ 20 → **32** (A64 only; patterns in `AcTrans` ×2).

### P1-2 `tcbNtfnWake` (:194)
* New guard (copy of `tcbBoundWake` :152): `sc' = t.tcbSchedContext ∨ (t.tcbSchedContext = none ∧ ∃ sc, sc' = some sc ∧ (objAbs ntfn, Auth.sigDonate, objAbs sc) ∈ policy)` (edge name after the P1-4 split; before it `schedBind`).
* Consumers: `AcWake` (the builder, takes `hsc`), `AcWake3`, `AcWake5`, `AcSignalBound1-4` (thread the hypothesis), `AcWitIpcA` (3, witness), `AcTrans` (2). x86: none.
* Real behaviour satisfies it: the donated context is `x.ntfnSc` (`maybeDonateSc`, `SchedContext.lean:324`: `scOpt = none` branch only), whose edge is `StateObjsToPolicy.ntfnSc` (`hp.objs … (.ntfnSc n sc …)`, already used at `AcSignalBound2:126`/`AcIpcSignal:152`). The weakening `sc' ≠ none` in the current statement is what the callers' `hsc` parameters carry; they must be restated (≈ 6 signatures).
* Estimate ≈ 50 → **80**. x86: no.

### P1-3 `scNtfnDonate` (:204)
* New guard: `sc.scTcb = none ∧ (∃ w, t' = some w ∧ (objAbs w, .receive, objAbs ntfn) ∈ policy)` (plus the edge name change `schedBind→sigDonate` of the existing `(objAbs ntfn, _, l)`).
* Consumers: `AcSignalBound2` (3: `maybeDonate…`), `AcWake5` (2), `AcNeg` (1 pattern), `AcTrans` (2). x86: none.
* Real behaviour satisfies it: `maybeDonateSc` runs `schedContextDonate` only under `scTcb = none` (`SchedContext.lean:329`) and the donee is the waiter blocked on `ntfn` (state `blockedOnNotification ntfn` gives `(waiter, receive, ntfn)` via `tcbStToAuth`). Both facts are in the monadic path the proofs already walk.
* Estimate ≈ 25 → **40**. x86: no.

### P1-4 `schedBind` overload (`AcIntegrity:220`, `Pas.lean:94,106`) — separate `Auth`: confirmed
* Today: `(s, ntfnBind, n) ⇒ (n, schedBind, s)` (Pas :106) gives the owner of `n` `hasAuthToLabel _ .schedBind s` over *every* label `s` holding any notification cap to `n`; `tcbSc` (:220 first disjunct), `scLink` (:353), … read that as "may rewrite scheduling links at `s`".
* Fix: add `Auth.sigDonate` ("this notification may donate this context to its waiter"). Edits:
  1. `Fl4AcBase/Pas.lean` (shared by x86 and A64): ctor; closure :94 → `(ntfn, .sigDonate, sc) ⇒ (sc, .schedBind, t)`; closure :106 → `(s, .ntfnBind, n) ⇒ (n, .sigDonate, s)`. (7 `schedBind` uses in the file; check `Auth` has no exhaustive `match` elsewhere: only `deriving`.)
  2. `StateObjsToPolicy.ntfnSc` edge (`AcDefs:~192`, A64 + x86 mirror) → `.sigDonate`. The ~16 `hp.objs _ _ _ (.ntfnSc …)` sites stay unchanged (the edge type is inferred) — **do not rename those**.
  3. Guards of `tcbBoundWake`, `tcbNtfnWake`, `scNtfnDonate` (above) use `.sigDonate`.
  4. Explicit mentions of the ntfn→sc edge: `AcArmRestOwn:520-528` (`hsb`), `AcArmRestLink` (4), `AcScLink` (10, some are the ntfn edge), `AcScInv` (the `bind` rows), `AcIpcSignal` (6), `AcSignalBound2` (8), `AcSignal2` (3), `AcWake4` (3), `AcFinSc/AcFinScArm`. Mechanical; ~12 files, 1–4 lines each.
  5. `AcWitIpcA:556` witness policy gets `(·, .sigDonate, ·)` entries; `AcNeg` (`aagG_not_wf` and the 9 `schedBind` mentions) re-checked.
* Is the kernel behaviour still provable? Yes: every use of the old closure is "the ntfn's context may be handed to a waiter / bound by its owner", which is exactly `sigDonate`; the `scLink`/`tcbSc` owners keep `schedBind` through `scTcb`/`tcbSc`/`scReply`/`scYieldFrom` edges.
* Estimate ≈ 80 → **130**; x86: yes — `Pas.lean` is shared, x86 `AcDefs` (1 `ntfnBind`, `schedBind` ×8), `AcIntegrity` (19), `AcNeg` (9) need the rename check (~20 lines).

### P2 (cheap ones; the Architect said fix before the PR)
| item | guard | consumers | est. (x1.6) | x86 |
|---|---|---|---|---|
| `tcbReply` `sc'` (:174) | `sc' = t.tcbSchedContext ∨ sc' = none ∨ ∃ sc, sc' = some sc ∧ (objAbs sc, schedBind, l) ∈ policy` | `AcIpcReply:440`, `AcIpcCancel:129`, `AcFinReply:348`, witness | 45 | yes (≈ 10) |
| `tcbTimeoutBlock`/`Reply` `sc'`,`pl` (:230,:237) | same `sc'` guard; `pl` : restrict `senderCanGrant` to what `fl4SendFaultIpc` builds — **needs a read of that function** (not done) | `AcIpcReply:502`, `AcIpcTmo2:390` | 30 | yes (≈ 10) |
| `scReturn` `y` (:347) | `y = sc.scYieldFrom ∨ y = none` (as `scSubjectBound`) | `AcIpc*` (reply return paths) | 15 | yes (≈ 5) |
| `vmRunBuf` terminal-state | skip (bounded by own RW frame cap; Fable: acceptable) | — | 0 | — |
| `AcNeg`: `not_integrity_scReplies` is near-vacuous; no negatives for the newest rules | new theorems: (a) `activate`/`notify` rewrite no `tcbSchedContext`/`scTcb` of an unrelated label; (b) `tcbVcpuComplete` leaves registers outside the 7 fixed; (c) owner of `n` cannot rewrite a context at a holder's label (needs P1-4); (d) repair `scReplies` hypothesis | `AcNeg` | 120 | A64 (+ x86 `AcNeg` for (a),(c) ≈ 40) |

## Totals and order
* A64: P1-1a 80 + P1-1b 95 + P1-1c 32 + P1-2 80 + P1-3 40 + P1-4 130 + P2 (90 + AcNeg 120) ≈ **670 lines**; x86 ≈ **95 lines** (P1-1a 10, P1-4 20, P2 25, AcNeg 40).
* Suggested order (each step compiles on its own): P1-4 (Auth split, shared file first) → P1-2/P1-3 (use `sigDonate`) → P1-1c → P1-1a → P1-1b → P2 → `AcNeg` last. Each step touches `Pas`/`AcIntegrity`, so it is one executor, not parallel.
* **Risk to flag**: P1-1c cannot reach "bound TCB is runningVM" without state-aware atoms; the Architect should accept the weaker `receive`-edge guard (or approve a redesign).
* Build cost: `Pas.lean` is shared ⇒ the first step rebuilds A64 + x86 P4 (both ≈ 10k jobs); schedule one full A64 root + one x86 P4 run per step (not per edit).
