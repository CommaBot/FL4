# Step-0: the closed IRQ-entry witness `wit_irq_integrityA` (read-only; nothing was built)

Read at `par/p4-s2f-fin@a3ad10496` (= `p4-int@2d4275b34` + `p4-d6@21b26e0c3` + S2f) and `fork/par/p4-s1b3@800fb1370` (S1b ②).

## 1. What exists
* The top: `kernelEntryIrq_integrityA` (`P4/AcIrqBridge.lean`), S1. It is `kernelEntryIrq_recGA` (P3) plus `interrupt_integrityA` (`P4/AcIrqTop.lean`).
* Its witness already exists: `wit_irq_integrityA` (`P4/AcWitness.lean:138`, 171 lines in the module). It is built on the P3 interrupt witness
  `wit_top_irq` / `wit_irqJ` (`P3/A64WitIrqA.lean`, 502 lines): the `w1` boot state, running root thread, line `wIrq = 5` unmasked.
* Its hypotheses are only the P3 world: `hL` (the oracle yields `wIrq`), `O : OpaqueWA` **[P]**, `hsl` (`MIN_BUDGET ≤ sl`), `hr`, `a : WA`,
  `ha : WClock a …`. **0 [W], 0 open hooks, no [S] left unproved**: every P4 binder below is discharged inside the proof.
* Scope (its docstring): it exercises only the reserved-IRQ path at `w1`. It shows the premises, a two-label policy with a non-trivial
  bystander, and the conclusion are jointly satisfiable. The signal and timer-wake paths run vacuously (no notification, no timer).

## 2. Binders of `kernelEntryIrq_integrityA`, one by one (p4-int has `hrb` too; s1b3 drops it)
| binder | discharged at `w1` by | status / owning line |
|---|---|---|
| P3 premises `hA … hGap` (≈38: platform, `IrqEnvA`, `X`, `sact`, `noSwitch`, `hvp`, clock, `V C CI R Act`, `hNow`, `hAr`, `hEnt`, `hni`, `hct`, `hsch`, `hCharge`, `line`, `hres`, `orc`, `arch`, `PF`, `hGap`) | `wit_top_irq` | closed; they are the named [P] world (`OpaqueWA`) |
| `aag` and the 4 flags `hm hact hfire hsend` | `witAag` (flags `True`) | closed (`witAag_wf`, `witAag_refined`) |
| `hP : PasRefined aag σ` | `witAag_refined` | closed |
| `h0 : Inv0 σ` (no pending `tcbYieldTo`, no `runningVM`) | `witI_objs` (the one TCB is `witTcbA`, boot TCBs idle) | **S1b ① retires it** (`tcbCompleteYieldToAct` + `scYieldClear` under `activate`, `tcbVcpuComplete`, `ntfnActivateConsume`, `VcpuRunRel`; all in `p4-d6`; the proof of `fl4FinishAfterSchedule` for them, `AcVcpuFinish`, is **not on any fork branch yet**). Until it lands `Inv0` stays a binder, closed at `w1` |
| `hrb : ∀ n, NotRecvBound n σ` | vacuous (`witI_objs.2`: no notification at `w1`) | **gone in s1b3** (`BoundShape`, `sigSet_boundShape`, derived from `X`, no binder) |
| `hS` half 1: `BudgetSuff x.2` after the timestamp | `wit_hsufI` (head refill sufficient: needs `hsl`) | open [S] scope; the exhausted-budget branch is vacuous at `w1` (`hCharge`, `hsch`). No owner; keep |
| `hS` half 2: `NoVirtNext x.2` (the next line is not a VGIC / virtual PPI line) | `wit_hres (wIrq < 5376)` with `hL` | **retired by S4d / hCR** (`vppiBlk`, `par/p4-hcr@cde78f986`, not merged into the IRQ top yet) |
| inside `SigInv`, derived from `X` (no binder): `qb` (`sigSet_queueBlocked`), `bs` (`sigSet_boundShape`, s1b3), `bnd` (`sigSet_bound`) | n/a | closed |

## 3. The three places to watch
* **`SigInv` / `BoundShape`**: closed by derivation from the P3 record (`irqCap_ntfn`, `tcbBound_of`); s1b3 has it. At `w1` the bound-notification
  set is empty, so `bs` is trivial. If S1b ② (`tcbBoundWake`, `boundWake_chain`) adds a donation-edge argument to `sendSignal_iv`, it is
  consumed inside `fl4Awaken_iv` / `fl4HandleInterrupt_signal_iv`, not at the top; no new top binder expected.
* **`Inv0`**: only `fl4ActivateThread_iv` / `fl4VcpuCheck_iv` (`AcFinish`) read it. When S1b ① replaces them, the top loses `h0`; the
  replacement `fl4VcpuCheck` for a foreign guest thread needs only `activate` (`tcbVcpuComplete` has no authority guard), for the
  subject's own thread `PasRefined.run_vcpu_owned` (from `runTcb`). So no new state binder is expected. The witness loses `h0` and the
  `witI_objs` Inv0 half.
* **Timer path**: `fl4Awaken_iv` (`AcTimer`) takes `SigInv`, `mayFireTimers` only; the `fl4TimerFires` closure is empty at `w1`
  (no timer-bound TCB: `witI_objs` has no notification). So the witness covers the timer path **vacuously**. A closed witness in
  the Architect's sense (no [W], no hook) does not need more. A witness that fires a timer needs a world with a bound TCB +
  notification + a due timer (A64-P7 rich, `AcWitIpcA`/`AcWitCombS3b` territory).

## 4. Estimate and proposed cap
* Keeping `wit_irq_integrityA` closed as S1b ① / S4d retire `Inv0` / `NoVirtNext`: net **−10 to +40 lines** in `AcWitness.lean` (drop
  `h0`, `hnn` and the `NoVirtNext` half; if the new finish proof adds a state binder, discharge it from `witI_objs`). **Cap 80, stop 60.**
* Optional richer witness (one bound TCB, one notification signalled by the line, one timer due): about 250 lines on top of the P3
  witness world (new `witISA`-like state, `wit_irqJ` variant). **Cap 300.** Not required by the gate; owner A64-P7 rich.
* Gate check to run once S1b ① lands: `#print axioms Fl4ProofsA64.P4.wit_irq_integrityA` (expect the three standard axioms) and a grep
  of its closure for `sorry`; its hypotheses must stay exactly `hL O hsl hr a ha`.
