/-
P3 (aarch64, A64-P3 non-vacuity witness 2, part 2): **`OpaqueWA` is consistent with the types of the constants it
constrains.**

`OpaqueWA` (`P3/A64Wit2ArchA`) states facts about `opaque` constants of `Fl4SpecA64` (`kernelConfig`, `timeConsts`,
`fl4TimerFrequencyHz`, `fl4MaxPeriodUs`, `maxTicksToUs`, `irqOracleAx`, `fl4RawCounterOracle`, `fl4A64Platform`). No
Lean term proves or refutes a property of an `opaque` constant (any value of its type is a model), so what can be
shown is that the facts are jointly satisfiable by *values* (pattern: `Fl4Proofs/P2/WitPlat.lean`, `opaqueW_types`):

* `kernelConfig`: a `KernelConfig` with one domain, `maxIRQ = 5375`, GICv2 (`kernelConfig_ex`);
* `timeConsts`, `fl4TimerFrequencyHz`, `fl4MaxPeriodUs`: a `TimeConsts` with WCET 10 µs, 1000 ticks per µs and timer unit 1,
  a 10^9 Hz counter and `fl4MaxPeriodUs = MAX_PERIOD_US`, for which the three arithmetic relations behind
  `hag` (`fl4MinBudget = MIN_BUDGET`), `hconv` (`fl4TicksToUs = ticksToUs`) and `hlimit`
  (`fl4MaxReleaseTime = MAX_RELEASE_TIME`) hold (`timer_ex`; the formulas are `fl4UsToTicks` / `fl4TicksToUs` /
  `usToTicks` / `ticksToUs` with the constants replaced by the values, transcribed by hand);
* the IRQ oracle: the constant function `irqVGICMaintenance` is an `IrqOracle` for that `maxIRQ` (`oracle_ex`);
* the raw counter oracle: a monotone function exists (`counter_ex`).
`maxTicksToUs = U64::MAX` and `numNodes = 1` constrain constants of types with no further relation to the above
(`maxTicksToUs : Word64`; `Fl4A64Platform` has the default instance with `numNodes = 1`, `platform_ex`).

Named premises: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64Wit2ArchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit2
open Fl4SpecA64

noncomputable section

/-- A `KernelConfig` with one domain, `maxIRQ = 5375` and GICv2. -/
theorem kernelConfig_ex : ∃ kc : KernelConfig, kc.numDomains = 1 ∧ kc.maxIRQ = 5375 ∧ kc.configArmGicV3 = false :=
  ⟨{ numDomains := 1, numDomains_not_zero := by decide, numDomains_fits_domainBits := by decide,
     resetChunkBits := 8, retypeFanOutLimit := 256, maxIRQ := 5375, maxIRQ_less_2p_irqBits := by decide,
     irqVTimerEvent_le_maxIRQ := by decide, physBase := 0x40000000, configArmGicV3 := false,
     configDisableWfiWfeTraps := false, l1CacheLineSizeBits := 6, cacheLineBits_sanity := by decide },
    rfl, rfl, rfl⟩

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

theorem wConvA (t : Word64) : BitVec.ofNat 64 (t.toNat * 1000000 / 1000000000) = t / (1000 / 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_udiv]
  have h1 : t.toNat * 1000000 / 1000000000 = t.toNat / 1000 := by omega
  have h2 : ((1000 : Word64) / 1).toNat = 1000 := rfl
  rw [h1, h2]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) t.isLt)

/-- **The arithmetic behind `hag`, `hconv`, `hlimit`** at `wTCA`, a 10^9 Hz counter and `fl4MaxPeriodUs = MAX_PERIOD_US`
(the formulas of `fl4MinBudget`, `MIN_BUDGET`, `fl4TicksToUs`, `ticksToUs`, `fl4MaxReleaseTime`, `MAX_RELEASE_TIME`). -/
theorem timer_ex : ∃ (tc : TimeConsts) (freq maxP : Word64),
    tc.kernelWCETUs = 10 ∧ maxP = MAX_PERIOD_US ∧ maxP.toNat < 2 ^ 61 ∧
    2 * BitVec.ofNat 64 (min maxTime.toNat (tc.kernelWCETUs.toNat * freq.toNat / 1000000)) =
      2 * ((tc.kernelWCETUs * tc.ticksPerTimerUnit) / tc.timerUnit) ∧
    (∀ t : Word64, BitVec.ofNat 64 (t.toNat * 1000000 / freq.toNat) = t / (tc.ticksPerTimerUnit / tc.timerUnit)) ∧
    maxTime - 5 * BitVec.ofNat 64 (min maxTime.toNat (maxP.toNat * freq.toNat / 1000000)) =
      maxTime - 5 * ((MAX_PERIOD_US * tc.ticksPerTimerUnit) / tc.timerUnit) :=
  ⟨wTCA, 1000000000, MAX_PERIOD_US, rfl, rfl, by decide, by decide, wConvA, by decide⟩

/-- An `IrqOracle` yielding only the VGIC maintenance line, for `maxIRQ = 5375`. -/
theorem oracle_ex (h : kernelConfig.maxIRQ = 5375) : ∃ o : IrqOracle, ∀ n, o.oracle n = irqVGICMaintenance :=
  ⟨⟨fun _ => irqVGICMaintenance, fun _ => by
      unfold maxIRQ; rw [h]; decide⟩, fun _ => rfl⟩

/-- A monotone raw counter exists. -/
theorem counter_ex : ∃ f : Nat → Ticks, ∀ i, f i ≤ f (i + 1) := ⟨fun _ => 0, fun _ => BitVec.le_refl _⟩

/-- The default platform has one node. -/
theorem platform_ex : ∃ p : Fl4A64Platform, p.numNodes = 1 := ⟨default, rfl⟩

end

end Fl4ProofsA64.P3.Wit2
