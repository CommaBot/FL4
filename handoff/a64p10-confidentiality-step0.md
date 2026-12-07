# a64p10 Step-0: Confidentiality (DESIGN §9), l4v-style information flow

Read-only survey, base `par/p4-int@57a9ce527`. l4v facts are from memory of `proof/infoflow` (rt commit `f44de69e4`,
not re-fetched in this Step-0); every l4v name below should be re-checked against the checkout before it is copied.
Line/hour numbers are crude (no P4 confidentiality precedent in FL4); the ×1.6 column is the planning number.

## 1. What l4v InfoFlow is (the parts we must map)

| l4v piece | role | FL4 P4 today |
|---|---|---|
| `pas_refined` (access-control) | policy ⇄ state | `PasRefined aag σ` (`P4/AcDefs`) **have** |
| `integrity` | one step only changes what the subject may | `Integrity aag σ σ'` (`P4/AcIntegrity`) **have** |
| `pas_wellformed_noninterference` / `noninterference_policy` | per-label `pas_wellformed` ∧ `SilcLabel ∉ pasDomainAbs` ∧ `pas_domains_distinct` (verified, see `a64p10-conf-c0-proposal.md` §0) | `PolicyWf` is the AC version only. **Missing** |
| `domain_sep_inv`, `guarded_pas_domain`, `silc_inv`, `pas_cur_domain` | cross-domain cap separation, current thread in `pasSubject`'s domain, no label-crossing CDT shared state | explicitly "not here" (AcDefs docstring item 3). **Missing** |
| `states_equiv_for P f` / `equiv_for` | per-label equality of objects, ASIDs, IRQ state, memory, CDT, ready queues | **Missing** |
| `reads_equiv aag s t` | `s`, `t` equal on everything the subject can *read* (`aag_can_read`, `aag_can_read_label`) | **Missing** |
| `affects_equiv aag l s t` | equal on what *other* labels' actions can affect the subject (scheduler, IPC receivers, domain time) | **Missing** |
| `globals_equiv`, `scheduler_affects_equiv`, `idle_equiv` | untouched kernel globals, scheduler-visible state, idle thread | **Missing** (idle thread exists as `idleSt`/`idleScPtr`) |
| `equiv_valid_2` / `reads_respects` / `reads_respects_g` / `equiv_valid_inv` | two-run relational Hoare logic over the NonDet monad with a `reads_equiv ∧ affects_equiv` pre/post | **Missing** — needs a Hoare layer for `SMonad` (P3 has `Fl4Spec.NonDet` wp but no 2-run) |
| `silc_dom_equiv`, `pas_domains_distinct`, `Noninterference_Base.thy` (`Noninterference`, `Nonleakage_gen`, `confidentiality_u`; `big_step_NI` does not exist) | top: one **domain-switch-to-domain-switch** big step, system instantiation `ADT_A_if`, `partitionIntegrity` | **Missing** |

Two l4v facts that govern the plan: (1) the l4v access-control proof is **not ported to MCS**, and the l4v InfoFlow proof is
also non-MCS (and non-SMP, ARM/32-bit and AArch64 variants only for the non-VCPU kernel); everything MCS/Stage-2/VCPU is
FL4's own design with no template. (2) l4v NI is **per-domain-switch big step**: the unwinding runs one domain's whole
quantum between two domain-list ticks; the scheduler is a fixed list independent of state.

## 2. Mapping onto P4 (what carries over)

- `PAS` already has `domainAbs : Domain → Set L`, `mayChangeDomains`, `maySendIrqs`, `mayFireTimers`, `irqAbs`, `asidAbs` — i.e. the
  NI-only fields (`domainAbs`, `irqAbs`) are present and `domMap` is already in `PasRefined`. The flags are policy-flag
  premises that NI will need as *requirements on the policy* (`NoMayActivate…`, see §4).
- `AuthGraph` `Auth` has FL4 MCS additions (`schedBind`, `sigDonate`, `ntfnBind`, `timerBound`). Confidentiality needs the **read**
  closure: `aag_can_read` = `{control, read, receive-from-ep-of-syncSend…}` with `schedBind`/`sigDonate`/`ntfnBind`/`timerBound`
  assigned a read/affect polarity. This is a policy decision (Architect), not a proof; wrong choice makes `reads_respects` of SC
  donation unprovable.
- `Integrity` is reused as-is for the "outside the readable set nothing changes" half: `reads_respects` follows l4v's
  `integrity_reads` shape: *if the step is not integrity-allowed to change X then both runs leave X equal*. So
  `Integrity` + one new notion (`ReadsEquiv`) + the 2-run triple covers the data-flow half; the scheduler/affects half is new.
- The per-syscall P3/P4 decomposition (decode → perform, `EntryIntegrity` tops per Rust-level entry; Send/Recv/Comb/Yield/IRQ/runExit/runVppi
  exist) gives the **syscall classes** to attach `reads_respects` to; the integrity lemmas (`archInvOk`, `Carry`, `FinK`, `Links`, `TL`) give the
  frame facts (what the step may not write). They do not give *what it may read*: every op's read set (e.g. `lookupCap` through
  CNode guards, IPC buffer reads) needs its own lemma, as in l4v.

## 3. First non-vacuous deliverable (C1)

**Goal: `reads_respects` for one syscall class with a two-label witness, in 2 labels `L ≠ H`, policy with no `H → L` read edge.**

Recommended class: **NBSend / Signal on a notification owned by L, from an L thread** (the `Send/NBSend` Rust top; no blocking, no donation, no
cap transfer): `reads_respects aag l (fl4HandleSyscallNBSend…)` — cheapest because the operation touches the sender's TCB, one
CSpace lookup, one notification object, and at most one wakeup (receiver `setThreadState` + `possibleSwitchTo`).
Contents:
1. `ReadsEquiv`/`AffectsEquiv` for `State Z` with `refl/symm/trans`, split per label (`statesEquivFor`), at the AArch64 spec types.
2. `EquivValid` (two-run) framework for `SMonad` with `bind/ite/when/gets/modify/assert/throw/catch` rules and the three frame rules
   (`reads_respects` from `Integrity` + `readsEquiv`-preserving writes, `modify_ok_label`, `affects_equiv` from `domain-unchanged`).
3. Primitive `reads_respects` for the ~25 leaves the class uses (`getObject`, `setObject`, `getCap`, `lookupSlot`, `threadGet/Set`, `setThreadState`,
   `possibleSwitchTo`, `tcbSchedEnqueue`, `rescheduleRequired`, `sendSignal`).
4. The theorem plus a **non-vacuity gate**: a 2-label world (reuse `w1`'s witness machinery; add a second TCB/notification pair and a
   non-reading policy) with two states `s ≠_H t` that are `ReadsEquiv L` but distinguishable by `H`-only content, and `¬(s = t)`;
   plus a **counter-witness** (a policy with an `H→L` read edge makes the same theorem's premise false), to rule out a
   `reads_equiv`-collapses-to-equality definition. Acceptance: both witnesses by `decide`/`rfl`, the main theorem uses `AffectsEquiv`
   non-trivially (the Signal wake-up case: receiver in another label changes the scheduler).

## 4. FL4-specific blockers (ranked)

1. **Time as a covert channel (MCS).** `update_timestamp` reads the hardware counter; `check_budget`, refills, `consumed`,
   `releaseQ`/`awaken`, `sched_context_consume` returns elapsed time to user, and `fl4Awaken` fires **TCB timers** (FL4 Ext
   `Ext/Timer`: any finite sequence of signals, to any thread's bound notification). l4v NI says nothing about time and the l4v
   proof has no MCS. Options: (a) treat all time-derived state as **nondeterministic input at domain boundaries** and exclude it from
   `ReadsEquiv` (`ksCurTime`, `scConsumed`, refills, `domainTime`) while requiring policy-level `mayFireTimers = False` for
   non-trusted pairs and `readTime` capabilities to be read-edges; (b) require the *domain scheduler* to be the only source of
   cross-label time coupling and make **one label = one domain** (so all intra-quantum time use is intra-label). Recommend (a)+(b)
   (as l4v: NI of data/state, not timing); state it in DESIGN §9 as an explicit scope limit.
2. **Single domain today.** `Schedule.lean` has `numDomains`, `domainList`, `domainTime`; the FL4 build may configure one domain, in
   which NI degenerates (no isolation by domain; ready queues are shared). `domainAbs` only used by `domMap`. NI needs `numDomains ≥ 2`,
   a *label-to-domain separation* invariant (`domain_sep_inv`: caps do not cross) and `valid_domain_list` (state-independent schedule).
   The DESIGN says "domain scheduler keeps seL4's global schedule", which is compatible, but **SMP**: each core has its own ready queues and
   `SchedControl`; the domain schedule is global but P3/P4 is the *serial gate* model. NI is stated on the serial model only; the
   SMP/gate refinement is an additional (not covered) link.
3. **MCS donation / reply objects.** A passive server running on the client's SC makes the server's execution time/state depend on the
   caller; l4v has no clause. The `schedBind`/`sigDonate`/`ntfnBind` edges must become read/affect edges (policy decision §2); `reads_respects`
   for Call/ReplyRecv with donation needs the donation step to be `affects_equiv`-clean for the SC's *old* owner (the SC leaves the
   caller's budget view). Hardest piece after time.
4. **IRQ and VCPU/guest.** IRQ delivery: a pending IRQ for label `H` while `L` runs is a domain-switch-granularity effect; l4v handles with `pas_cur_domain`
   plus irqs state in `states_equiv_for`. FL4 adds the virtual GIC (`fl4VgicMaint`, `fl4VppiEvent`), VCPU register state (flush/`HypView`, `vcpuOfState`
   closed form from S1/S4) and Stage-2: guest-visible hardware state is a new `equiv_for` component (`vcpuSave` exact trace helps: `Tr`
   framework). The hardware vGIC list registers and CNTV state are shared across VCPUs: flush before switch makes it per-label (S1 gives
   exactly this for foreign VCPUs).
5. **Hypervisor-visible extensions** with *no* PAS read model: CDT/`Links`/`TL`, ASID pool counters, `cdt` shared across labels.
   `silc_inv` (state-level: *no* cdt edge across labels not allowed by policy) is not yet stated.
6. **Hooks still open in P4** (`FinFacts`, `ArchFinOk`, `FinRest`, `NoVirtNext`, `hres`) are integrity hooks; confidentiality needs the same facts on
   the *two-run* side (both runs finalise equal caps). Any integrity hook that is not discharged becomes a hook in C2+; resolve first.

## 5. Staged plan (raw lines → ×1.6)

Hours are one executor's wall-clock including afkprover builds (≈15–25 min per touched-module round), at the observed P4 pace
(~35–50 proof lines/h on the `Tr`/`IsKT` kind of closure work, higher for pure definitions). Lines are Lean.

| Stage | Content | raw lines | ×1.6 lines | ×1.6 hours |
|---|---|---|---|---|
| C0 | Policy: NI well-formedness (`PolicyNI`: read closure, `domain_sep_inv`, `guarded_pas_domain`, `silc_inv`, `valid_domain_list`); Architect decision on `schedBind/sigDonate/ntfnBind/timerBound` polarity and the time scope (§4.1); DESIGN §9 text | 600 | 960 | 8 |
| C1 | `ReadsEquiv`/`AffectsEquiv`/`StatesEquivFor` + `EquivValid` framework for `SMonad` (+ refl/symm/trans) | 1400 | 2240 | 18 |
| C2 | **First deliverable**: NBSend/Signal `reads_respects` + two-label non-vacuity gate (§3) | 1500 | 2400 | 20 |
| C3 | Remaining IPC: Send/Recv/Call/Reply/ReplyRecv/Comb incl. passive donation, notification Wait, Yield | 5000 | 8000 | 65 |
| C4 | CNode/CDT, Untyped, TCB invocations, SC/SchedControl, IRQ handler invocations | 6000 | 9600 | 75 |
| C5 | Scheduler, domain ticks, timer `fl4Awaken`, `scheduler_affects_equiv` | 2500 | 4000 | 32 |
| C6 | AArch64 VSpace/ASID (S4 `LvUniq`/`Asid` facts reused) + FL4 Ext: Stage-2, HighVSpace, VCPU/vGIC | 4500 | 7200 | 58 |
| C7 | Top: unwinding, domain-to-domain big step, `ADT_A_if`-style system instance, w1 world + gate | 3000 | 4800 | 40 |
| | **Total** | ~24.5k | ~39k | ~315 h (~13 days of one executor; 3–4 parallel executors after C1: ~5–6 days wall) |

Parallelism: C0 and C1 serialize; C3/C4/C5/C6 split after C2 (the frame `EquivValid` is the shared dependency). Risks that can
change the numbers by ×1.5+: (i) `EquivValid` for FL4's `NonDet` with `throw`/`Preempted` outcomes (l4v's is for `NonDet` with `fail`),
(ii) donation (§4.3), (iii) integrity hooks left open at the start of C3.

## 6. Decisions needed before C0

1. **Time/ timing scope**: NI of functional state only, time and timers as nondeterministic domain-boundary inputs (recommend). Else a
   different, much larger "time-protection" project.
2. **numDomains ≥ 2 in the verified configuration** and label ↔ domain 1:1 for NI (recommend), or NI on a single domain (then
   confidentiality is vacuous across labels in the same domain and only data-level).
3. Polarity of the FL4 MCS `Auth` edges for reads (`schedBind`, `sigDonate`, `ntfnBind`, `timerBound`).
4. Whether integrity hooks (`FinFacts`, `ArchFinOk`, `FinRest`) must be closed before C3 (recommend yes for the ones C3/C4 re-use).
