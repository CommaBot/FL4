# a64p10 C0 proposal: `subjectReads` / `subjectAffects` for FL4, direction table, C0 cap

Base `par/p4-int@57a9ce527`. Rulings applied (Architect via Lead, 2026-12-07): (1) time and timers are nondeterministic input at
domain boundaries, timing channels out of scope; (2) the confidentiality config has `numDomains ≥ 2` with domain ↔ label
one-to-one, separate from P1/P2's `NUM_DOMAINS = 1`.

## 0. l4v names, verified against source (not memory)

Checked on `seL4/l4v` (`master`) and at the commit FL4 cites, `f44de69e426184f5edff14aeb8d8e03385f33c01` (rt branch;
`proof/infoflow/InfoFlow.thy` is byte-identical to `master`, 466 lines). **Neither has any MCS (scheduling-context, Reply-object,
release-queue) clause in `proof/infoflow`: the InfoFlow proof is not ported to MCS, so every MCS edge below is FL4's own design.**

| name | where (verified) | note |
|---|---|---|
| `subjectReads`, `subjectAffects` (inductive sets over `'a auth_graph`) | `InfoFlow.thy` | reads: 15 rules; affects: 13 rules (below) |
| `aag_can_read`, `_irq`, `_asid`, `_domain`; `aag_can_affect_label`; `aag_can_affect*` | `InfoFlow.thy` | |
| `states_equiv_for`, `equiv_for`, `equiv_asids`, `idle_equiv`, `globals_equiv` | `InfoFlow.thy` | |
| `reads_equiv`, `reads_equiv_g`, `affects_equiv` | `InfoFlow.thy` | `reads_equiv` also fixes `cur_thread`, `cur_domain`, `scheduler_action`, `irq_state`, `work_units_completed` |
| `reads_respects`, `reads_respects_g`, `reads_equiv_valid(_inv)`, `spec_reads_respects` | `InfoFlow.thy` | `reads_respects aag l P f = equiv_valid_inv (reads_equiv aag) (affects_equiv aag l) P f` |
| `pas_domains_distinct` | `InfoFlow.thy:35` | `∀d. ∃l. pasDomainAbs d = {l}` (every domain exactly one label; a label may own several domains) |
| `pas_wellformed_noninterference` | `PasUpdates.thy:22` | **not** what the Step-0 said: it is "`pas_wellformed` holds for every label as subject" ∧ `SilcLabel ∉ pasDomainAbs d` ∧ `pas_domains_distinct` |
| `domain_sep_inv`, `guarded_pas_domain`, `silc_inv`, `noninterference_policy`, `scheduler_affects_equiv` (arch hook `arch_scheduler_affects_equiv`) | `infoflow/*` | present |
| ~~`big_step_NI`~~ | **does not exist** | the Step-0 name was wrong: the top is `Noninterference_Base.thy` (`Noninterference`, `Nonleakage_gen`, `confidentiality_u`, unwinding over `uwr`/`Step`/`policy2`) |

Step-0 doc corrections: `pas_wellformed_noninterference` (above) and `big_step_NI`. Its structure and estimates are otherwise unchanged.

## 1. l4v rules FL4 inherits unchanged (policy edges that already exist in `Auth`)

`subjectReads` (l4v): `Read`; self; `SyncSend|Receive` → the endpoint; endpoint-queue rule (a `Notify|SyncSend|Reset` on `ep` and a
`SyncSend|Receive` thread `t ∈ reads l` → `ep ∈ reads l`); Write/Read-page ↔ thread pair; `SyncSend`/`Call`/`Receive` on a readable ep →
the sender/receiver; `Reply` and `DeleteDerived` both ways.
`subjectAffects` (l4v): self; `Control|Write`; `Receive|Notify|SyncSend|Call|Reset` → the target; `affects_send` (sender → receiver's
`Write` label, IPC buffer); `affects_recv` (receiver → sync senders: back-channel); `Reply` back/forward; `DeleteDerived` (+ two-agent);
`affects_reset`; `ASIDPoolMapsASID`; `affects_ep_bound_trans` (signal → ep of a thread bound to that ntfn).
`affects_equiv aag l s s'` is `True` when `l` is not affected by the subject; else equality of the states restricted to `reads l`.

## 2. Direction table for the four FL4 MCS edges

Edge `(a, X, b)` is `a`'s label authority over `b`'s label. "Reads" = what enters `subjectReads` (information may flow *to* the subject);
"Affects" = what enters `subjectAffects` (information may flow *from* the subject). Tags use `Rd(b)` = `b ∈ subjectReads(l)` given the premise.

| edge (policy origin) | what the kernel step does | Reads rule | Affects rule | direction |
|---|---|---|---|---|
| **`timerBound`** `(thread label o, ·, ntfn n)` (`StateObjsToPolicy.bound`; cap with Read on a ntfn) | timer fire: signal to the bound ntfn with the timer's badge; no return value, no error, unconditional on `n`'s state | **(R1)** like `Notify` in the queue rule: `(o, timerBound, n)`, `t` Receive-blocked on `n`, `t ∈ reads l` ⇒ `n ∈ reads l`. **(R2) reverse closure** `(o, timerBound, n)` ∧ `n ∈ reads l` ⇒ `o ∈ reads l` (see note T) | like `Notify`: `n ∈ affects o` (`affects_ep`), `affects_send` (receiver's `Write` label), `affects_ep_bound_trans` | **one-way `o → n`**; nothing flows back (no result, no state of `n` read by the fire) |
| **`ntfnBind`** `(s, ·, n)` (any ntfn cap, any rights; `decodeSchedContextBind`) | binds `n` and an SC: **reads** `n`'s `ntfnSc` and the SC's `scNtfn` to decide (error code returned to caller), then **writes** both | `n ∈ reads s` (the caller learns whether `n`/SC is already bound) | `n ∈ affects s` (writes `ntfnSc`) | **two-way** (≡ `Read ∪ Write` on `n`); `PolicyWf` already forces `(n, sigDonate, s)` |
| **`sigDonate`** `(n, ·, sc)` (`StateObjsToPolicy.ntfnSc`) | a signal on `n` that wakes a waiter `t` moves `sc` from `n` to `t` (`scTcb`, `tcbSchedContext`); the waiter's resulting state depends on `sc` | **(R3)** `n ∈ reads l` ∧ `(n, sigDonate, sc)` ⇒ `sc ∈ reads l` (the donation outcome depends on `sc`'s state) | **(A1)** `(l, Notify|timerBound, n)` ∧ `(n, sigDonate, sc)` ⇒ `sc ∈ affects l` (signal writes `sc`) | **one-way `n → sc`** for the signal itself; the waiter's later return of `sc` is covered by the derived `schedBind (sc, t)` below |
| **`schedBind`** `(sc label a, ·, thread label b)` (`scTcb`, `tcbSc`, `scReply`, `scYieldFrom`; and by `PolicyWf` through Call/Reply/ntfn) | owner (un)binds, configures, yields to; the bound thread runs on the context and, on reply / `maybeReturnSc` / yield, **writes the context's links** (`scTcb`, `scReplies`, `scYieldFrom`); the replier reads `sc.scReplies` / `scTcb` to decide | **(R4)** `(a, schedBind, b)` ∧ `b`'s subject ⇒ `a ∈ reads b` (the replier / returner reads the context chain) | **(A2)** both: `b ∈ affects a` (owner rewrites `tcbSchedContext`, scheduling) **and** `a ∈ affects b` (return/reply/yield rewrite `sc`) | **two-way**; budget consumption is a *time* effect and is excluded by ruling (1) |

Notes.
* **T (timers).** `fl4Awaken` fires `fl4TimerFires`, whose signal is `∃ t tc n b, bound ntfn of some thread t` (Timer.lean): thread, notification and
  badge are all nondeterministic, so the spec step reads **no** owner state. For two runs to take the same fire, the NI top must treat `(t, n, b)` as an
  *environment input shared by both runs* (like l4v's event stream), and (R2) is what makes the guard `tcbBoundNotification t = some n` agree on `reads l` when
  `n ∈ reads l`. Without (R2) a fire guard could be enabled in one run and not in the other. (R2) costs only a policy-level rule; if the Architect prefers
  to drop it, the fire must instead be modelled as total (`σ1 = σ ∨ …` already present, but the matched "skip" is then a leak of whether the guard held).
  The wake-up of a `t'` blocked on `n` is covered by the existing queue rule (R1) (`t'` is receive-blocked, `n ∈ reads` ⇒ `t' ∈ reads`).
* **`timerBound` vs `schedBind`/`sigDonate` asymmetry, the Lead's question**: `timerBound` is one-way because a fire never inspects the target
  (unconditional send, nondeterministic badge) and the budget it implicitly "spends" is time. `schedBind` is two-way not because of budget (time, out) but
  because a bound/donated thread **returns** the context: `maybeReturnSc`, `replyRemove`, `completeYieldTo` write the owner's `sc` and read its chain
  (R4, A2). `sigDonate` is one-way at the edge but contributes the reverse flow through the derived `schedBind (sc, t)` the moment a waiter takes the context.
* **Passive SC across labels.** Do **not** forbid it; require it in the policy: `PolicyNI` adds *`(a, schedBind, b)` with `a ≠ b` ⇒ `a ∈ flowsTo b ∧ b ∈ flowsTo a`* (mutual
  flow, where `flowsTo` is the `subjectReads`/`subjectAffects` relation of §1+2). Consequence: a one-way policy (high client → low server) cannot donate; the usual
  `Call`/`Reply` pair (already two-way via `affects_recv`/`Reply` edges) can. `PolicyWf` already derives `schedBind` from `syncSend`+`receive`+`schedBind`, so the clause is
  checkable per policy without a state proof. Domain separation is not weakened: with label ↔ domain 1:1 and `guardedSwitchTo`'s domain assert, the donated server only runs in its own
  domain's quantum; consumption on the foreign context is time. **Open risk**: the single per-core **release queue** is shared across domains; equivalence must compare its per-label
  projection (C5), and `awaken` order across labels is a time effect (ruling 1) so its relative order for other labels is an input, not a state read. If the Architect wants
  simplicity for the first lines (C1/C2), forbidding cross-label donation there costs nothing: the first deliverable (NBSend/Signal) does not donate.

## 3. C0 contents and cap proposal

**C0 = policy level only** (no state equivalences, no monad framework), new module on `Fl4AcBase` (generic in `L, O, I, A, D` like `Pas.lean`), plus an AArch64 instance file.

| item | lines (raw) |
|---|---|
| `SubjectReads`/`SubjectAffects` inductives: l4v's 15 + 13 rules (transcribed, names kept) + (R1)–(R4), (A1)–(A2) | 230 |
| `aag_can_read*`/`aag_can_affect*`/`canAffectLabel` abbreviations | 60 |
| `PasDomainsDistinct`, `PolicyWfNI` (= per-label `PolicyWf` ∧ domains distinct ∧ no SilcLabel), `NIConfig` (`numDomains ≥ 2`, 1:1 domain↔label, separate from P1/P2) | 110 |
| passive-SC clause (§2) and `timerBound` (R2) as `PolicyWfNI` fields | 40 |
| policy-level lemmas: reads/affects monotone in the graph; `subjectReads` ⊇ self; every `PolicyWf` edge class lands in a rule (one lemma per FL4 `Auth`); a 2-label concrete policy where `H ⇝ L` absent and `¬(H ∈ reads L)` (non-vacuity), and the reverse (`H→L` edge ⇒ `H ∈ reads L`) | 120 |
| statements only: `DomainSepInv`, `GuardedPasDomain`, `SilcInv` (no preservation proofs) | 70 |
| DESIGN §9 text (time scope, config, edge table) | doc |
| **Total** | **~630 → ×1.6 ≈ 1000** |

Proposed **cap 1000 / stop 800** lines, one executor, ~8 h. Not included (named, not hidden): preservation proofs of `DomainSepInv`/`SilcInv`/`GuardedPasDomain` over each syscall class (l4v spends
thousands of lines here); they go to C3/C4. Acceptance for C0: `lake build` of the new modules, 0 sorry, axioms clean, the §0 table verified item by item, the §2 table's rules each exercised by a concrete example
(a lemma showing the intended flow is allowed and the opposite is not), and a Lead/Architect sign-off on §2 **before** C1 starts.

## 4. Decisions needed (before coding)

1. §2 table: (R1)–(R4), (A1), (A2) as written; in particular **`schedBind` two-way** and **`timerBound` one-way with reverse-read (R2)**.
2. Passive SC across labels: **allowed only with mutual flow** (recommended) vs forbidden outright.
3. C0 cap 1000 / stop 800.
