/-
# P2 (AArch64 local timer): the thread a firing timer wakes has no bound VCPU

AArch64's `localtimer.may_run_here` (`crates/fl4-core/src/localtimer.rs`) checks `vcpu::bound(t) == 0` between the
yield check and the scheduling-context check; `may_run_here_vcpu` (`P2/FootTimerMay.lean`) reads that conjunct back.
Here:

* **`wake_ok_vcpu`**: an accepted `wake_ok s cpu ct w n` reads the woken thread `w`'s `VCPU` word (TCB offset 3664,
  P1 `vcA`) as zero at `s` (`wake_ok_true`, `may_run_here_vcpu`).

The woken-thread fact of P2-A64T gen 10's `FW7` proposal (`fire_wk_aw_core`'s `wake_ok`; `VcEnt.vof` then turns the
word into `vcpuOf w = 0`).

No named premises.
-/
import Fl4ProofsA64.P2.FootTimerFireWc
import Fl4ProofsA64.P2.FootTimerMay
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **An accepted `wake_ok`: the woken thread has no bound VCPU.** -/
theorem wake_ok_vcpu {X : S} {cpu ct w n : U64} (h : localtimer.wake_ok st X cpu ct w n = ok true) :
    L.mem X (vcA w) = 0#u64 :=
  may_run_here_vcpu (wake_ok_true h).2.1

end

end Fl4ProofsA64.P2
