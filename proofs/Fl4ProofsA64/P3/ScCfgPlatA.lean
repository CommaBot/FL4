import Fl4ProofsA64.P0.Totality
import Fl4SpecA64.Ext.SchedControl

/-! Platform agreement for AArch64 scheduling-context configuration.

[P] `ScMaxPeriodA ar a` relates the maximum returned by the architecture
to `Fl4SpecA64.fl4MaxPeriodUs`.
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

/-- [P] The architecture reports the FL4 spec's maximum period in microseconds. -/
abbrev ScMaxPeriodA {A : Type} (ar : machine.Arch A) (a : A) : Prop :=
  ∃ v : U64, sporadic.max_period_us ar a = ok v ∧ v.bv = Fl4SpecA64.fl4MaxPeriodUs

end Fl4ProofsA64.P3.Sched
