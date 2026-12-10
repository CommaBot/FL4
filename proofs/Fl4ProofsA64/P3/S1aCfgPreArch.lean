import Fl4ProofsA64.P3.S1aCfgSys
import Fl4ProofsA64.P3.A64Wit2ArchA

/-!
P3 (aarch64, W36 slot 4): **the arch numbers of the witness's ConfigureFlags** (`cfgArchOK`): at `bud = 20` µs, `us_to_ticks = 20000`, `max_period_us ≥ 20`, `min_budget = MIN_BUDGET = 20000 ≤ 20000`.
`CfgArchOK a s 20 mx0 20000 mb0` with `mx0 = fl4MaxPeriodUs`, `mb0 = MIN_BUDGET` (as `U64`s), for every arch state the clock returns.
Premises: [P] `Wit2.OpaqueWA` (the platform constants). No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3 Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

/-- The maximal period (as a `U64`). -/
def mx0 : U64 := ⟨fl4MaxPeriodUs⟩
/-- The minimal budget (as a `U64`). -/
def mb0 : U64 := ⟨MIN_BUDGET⟩

theorem minBudget_le (O : OpaqueWA) : mb0 ≤ 20000#u64 := by
  show MIN_BUDGET ≤ (20000#64)
  unfold MIN_BUDGET kernelWCETTicks usToTicks
  rw [O.wcetUs, O.tpt, O.tu]
  decide

theorem us20 (O : OpaqueWA) : fl4UsToTicks (20#64) = 20000#64 := by
  unfold fl4UsToTicks
  rw [O.freq]
  first | decide | rfl

theorem cfgArchOK (O : OpaqueWA) (a : WA) (s : BS) : CfgArchOK a s 20#u64 mx0 20000#u64 mb0 := by
  intro a1 _
  refine ⟨?_, ?_, ?_, ?_, minBudget_le O⟩
  · obtain ⟨v, ev, hv⟩ := specEx (Wit2.ar1_maxPeriod' O a1)
    have : v = mx0 := by cases v; exact congrArg UScalar.mk hv
    rw [ev, this]
  · show (20#64) ≤ fl4MaxPeriodUs
    rw [O.period]
    decide
  · obtain ⟨v, ev, hv⟩ := specEx (Wit2.ar1_usToTicks a1 20#u64)
    have : v = 20000#u64 := by
      cases v
      have h20 : (20#u64 : U64).bv = 20#64 := rfl
      rw [h20] at hv
      exact congrArg UScalar.mk (hv.trans (us20 O))
    rw [ev, this]
  · obtain ⟨v, ev, hv⟩ := specEx (Wit2.ar1_minBudget a1)
    have : v = mb0 := by cases v; exact congrArg UScalar.mk hv
    rw [ev, this]

end

end Fl4ProofsA64.P3.Wit
