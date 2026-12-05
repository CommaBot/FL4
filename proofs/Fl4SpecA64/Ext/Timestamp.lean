import Fl4SpecA64.KHeap
import Fl4SpecA64.Ext.SchedControl

/-!
FL4 records the raw AArch64 counter from CNTPCT_EL0 at EL2 or CNTVCT_EL0
at EL1, after ISB. The clock observation is independent of the l4v
clamped clock. See `fl4-arch-aarch64/src/timer.rs:now` and
`fl4-core/src/sched.rs:update_timestamp`.
-/

namespace Fl4SpecA64

open Fl4Spec Classical

noncomputable section

/-- The raw counter sample at each observation, supplied by the platform. -/
opaque fl4RawCounterOracle : Nat → Ticks

/-- Record one post-ISB counter observation without clamping it. -/
def fl4ReadRawCounter : MachineMonad Ticks := fun ms =>
  let index := ms.timeState + 1
  let ticks := fl4RawCounterOracle index
  ({(ticks, { ms with timeState := index, lastMachineTime := ticks })}, False)

/-- FL4's wrapping elapsed and accumulated times, with the concrete
multidomain saturating expiration comparison. -/
def fl4TimestampState {Z : Type} (now : Ticks) (s : State Z) : State Z :=
  let used := now - s.curTime
  { s with
    curTime := now
    consumedTime := s.consumedTime + used
    domainTime := if numDomains > 1 then
      if min maxTime.toNat (used.toNat + fl4MinBudget.toNat) ≥ s.domainTime.toNat then 0
      else s.domainTime - used
    else s.domainTime }

/-- Read the hardware once, then update the scheduler's timestamp. -/
def fl4UpdateTimestamp {Z : Type} : SMonad Z Unit := do
  let now ← doMachineOp fl4ReadRawCounter
  NonDet.modify (fl4TimestampState now)

end

end Fl4SpecA64
