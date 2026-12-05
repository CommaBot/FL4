import Fl4ProofsA64.P0.Totality
import Fl4SpecA64.Ext.SchedControl

/-! Platform agreement for AArch64 scheduling-context configuration.

[P] `ScMaxPeriodA ar a` relates the maximum returned by the architecture
to `Fl4SpecA64.fl4MaxPeriodUs`. The `ScCfgTimeAgreeA` [P] fields also
relate the architecture's conversion and minimum to the FL4 spec and
fix the kernel WCET used in microsecond error payloads.
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

/-- [P] The architecture reports the FL4 spec's maximum period in microseconds. -/
abbrev ScMaxPeriodA {A : Type} (ar : machine.Arch A) (a : A) : Prop :=
  ∃ v : U64, sporadic.max_period_us ar a = ok v ∧ v.bv = Fl4SpecA64.fl4MaxPeriodUs

/-- [P] Platform agreement for ConfigureFlags' argument decoder. -/
structure ScCfgTimeAgreeA {A : Type} (ar : machine.Arch A) (a : A) : Prop where
  maxPeriod : ScMaxPeriodA ar a
  usToTicks : ∀ us, ar.us_to_ticks a us ⦃ v => v.bv = Fl4SpecA64.fl4UsToTicks us.bv ⦄
  minBudget : sporadic.min_budget ar a ⦃ v => v.bv = Fl4SpecA64.fl4MinBudget ⦄
  wcetUs : Fl4SpecA64.kernelWCETUs = 10

/-- The release limit follows from the platform's period and conversion
agreements. -/
theorem ScCfgTimeAgreeA.maxRelease {A : Type} {ar : machine.Arch A} {a : A}
    (h : ScCfgTimeAgreeA ar a) :
    sporadic.max_release_time ar a ⦃ v => v.bv = Fl4SpecA64.fl4MaxReleaseTime ⦄ := by
  obtain ⟨m, hm, hv⟩ := h.maxPeriod
  unfold sporadic.max_release_time
  rw [hm, bind_ok]
  apply WP.spec_bind (h.usToTicks m)
  intro r hr
  simp only [lift, bind_ok]
  apply (WP.spec_ok _).2
  change (core.num.U64.wrapping_sub core.num.U64.MAX (core.num.U64.wrapping_mul r 5#u64)).bv =
    Fl4SpecA64.fl4MaxReleaseTime
  rw [core.num.U64.wrapping_sub_bv_eq, core.num.U64.wrapping_mul_bv_eq, hr, hv]
  unfold Fl4SpecA64.fl4MaxReleaseTime
  rw [BitVec.mul_comm (Fl4SpecA64.fl4UsToTicks _)]
  congr 1

end Fl4ProofsA64.P3.Sched
