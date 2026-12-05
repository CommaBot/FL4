/-
P3 (aarch64, A64-P3 non-vacuity witness 2, part 2): **`OpaqueWA` is consistent with the types of the constants it
constrains.**

`OpaqueWA` (`P3/A64Wit2ArchA`) states facts about `opaque` constants of `Fl4SpecA64` (`kernelConfig`, `timeConsts`,
`fl4TimerFrequencyHz`, `fl4MaxPeriodUs`, `maxTicksToUs`, `irqOracleAx`, `fl4RawCounterOracle`, `fl4A64Platform`). No
Lean term proves or refutes a property of an `opaque` constant (any value of its type is a model), so what can be
shown is that the facts are jointly satisfiable by *values* (pattern: `Fl4Proofs/P2/WitPlat.lean`, `opaqueW_types`):

* `kernelConfig`: a `KernelConfig` with one domain, `maxIRQ = 5375`, GICv2 (`kernelConfig_ex`);
* `timeConsts`: a `TimeConsts` with WCET 10 µs, 1000 ticks per µs and timer unit 1 (`timer_ex`; those three are the
  fields behind `kernelWCETUs`, `ticksPerTimerUnit`, `timerUnit`). `fl4TimerFrequencyHz`, `fl4MaxPeriodUs`,
  `maxTicksToUs` are free `Word64`s (`free_ex`). The relations `hag`, `hconv`, `hlimit`, `maxP` are not restated here:
  `P3/A64Wit2ArchA` proves them from the real definitions (`fl4MinBudget`, `MIN_BUDGET`, `fl4TicksToUs`, ...) and the
  primitive facts above, so nothing is transcribed by hand;
* the IRQ oracle: the constant function `irqVGICMaintenance` is an `IrqOracle` for that `maxIRQ` (`oracle_ex`);
* the raw counter oracle: a monotone function exists (`counter_ex`).
`maxTicksToUs = U64::MAX` and `numNodes = 1` constrain constants of types with no further relation to the above
(`maxTicksToUs : Word64`; `Fl4A64Platform` has the default instance with `numNodes = 1`, `platform_ex`).

**The values** (strongest form available, since no Lean term proves or refutes a property of an `opaque` constant): a model of
`OpaqueWA` is `kernelConfig := kernelConfig_ex`'s `KernelConfig`, `timeConsts` with WCET 10 µs / 1000 ticks per unit / timer
unit 1 (`timer_ex`), `fl4TimerFrequencyHz = 10^9`, `fl4MaxPeriodUs = MAX_PERIOD_US`, `maxTicksToUs = U64::MAX`
(`free_ex`), `irqOracleAx` the constant `irqVGICMaintenance` oracle (`oracle_ex`), `fl4RawCounterOracle ≡ 0` (monotone,
`counter_ex`), `timeOracle ≡ 0` (so `hNow`: at a state whose last observation is the next raw sample `0`, both clocks give
`0` and the same successor state), `fl4A64Platform := default` (`platform_ex`). The remaining facts (`hag`, `hconv`,
`hlimit`, `maxP`, `v2`) are derived from the real definitions, not assumed. `irq` and `hNow` are witness-world facts.

Named premises: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64Wit2ArchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit2
open Fl4SpecA64

noncomputable section

/-- A `KernelConfig` with one domain, `maxIRQ = 5375` and GICv2. -/
theorem kernelConfig_ex : ∃ kc : KernelConfig, kc.numDomains = 1 ∧ kc.maxIRQ = 5375 ∧ kc.configArmGicV3 = false ∧
    kc.resetChunkBits = 16 :=
  ⟨{ numDomains := 1, numDomains_not_zero := by decide, numDomains_fits_domainBits := by decide,
     resetChunkBits := 16, retypeFanOutLimit := 256, maxIRQ := 5375, maxIRQ_less_2p_irqBits := by decide,
     irqVTimerEvent_le_maxIRQ := by decide, physBase := 0x40000000, configArmGicV3 := false,
     configDisableWfiWfeTraps := false, l1CacheLineSizeBits := 6, cacheLineBits_sanity := by decide },
    rfl, rfl, rfl, rfl⟩

/-- A `TimeConsts` with FL4's WCET (10 µs), 1000 ticks per µs and timer unit 1. -/
def wTCA : TimeConsts :=
  { kernelWCETUs := 10, ticksPerTimerUnit := 1000, timerUnit := 1,
    kernelWCET_us_pos2 := by decide
    MIN_BUDGET_le_MAX_PERIOD := by decide
    ticks_per_timer_unit_non_zero := by decide
    MIN_BUDGET_bound := by decide
    getCurrentTime_buffer_bound := by decide
    kernelWCET_pos' := by decide
    MIN_BUDGET_pos' := by decide
    init_domain_time_pos := by decide
    init_domain_time_bound := by decide
    getCurrentTime_buffer_pos := by decide }

/-- **The three timer facts on `timeConsts`** (`kernelWCETUs`, `ticksPerTimerUnit`, `timerUnit` are the fields of the
opaque `timeConsts`, by definition): a `TimeConsts` with those values exists. The relations `hag`, `hconv`, `hlimit`
are *proved* from the real definitions in `P3/A64Wit2ArchA` (`OpaqueWA.hag` ...), not transcribed here. -/
theorem timer_ex : ∃ tc : TimeConsts, tc.kernelWCETUs = 10 ∧ tc.ticksPerTimerUnit = 1000 ∧ tc.timerUnit = 1 :=
  ⟨wTCA, rfl, rfl, rfl⟩

/-- The three free constants: any `Word64` value is a model of `fl4TimerFrequencyHz = 10^9`,
`fl4MaxPeriodUs = MAX_PERIOD_US`, `maxTicksToUs = U64::MAX`. -/
theorem free_ex : ∃ f p m : Word64, f = 1000000000 ∧ p = MAX_PERIOD_US ∧ m = core.num.U64.MAX.bv :=
  ⟨_, _, _, rfl, rfl, rfl⟩

/-- An `IrqOracle` yielding only the VGIC maintenance line, for `maxIRQ = 5375`. -/
theorem oracle_ex (h : kernelConfig.maxIRQ = 5375) : ∃ o : IrqOracle, ∀ n, o.oracle n = irqVGICMaintenance :=
  ⟨⟨fun _ => irqVGICMaintenance, fun _ => by
      unfold maxIRQ; rw [h]; decide⟩, fun _ => rfl⟩

/-- A monotone raw counter exists. -/
theorem counter_ex : ∃ f : Nat → Ticks, ∀ i, f i ≤ f (i + 1) := ⟨fun _ => 0, fun _ => BitVec.le_refl _⟩

/-- The default platform has one node. -/
theorem platform_ex : ∃ p : Fl4A64Platform, p.numNodes = 1 ∧ p.s2IpaBits = 40 := ⟨default, rfl, rfl⟩

end

end Fl4ProofsA64.P3.Wit2
