import Fl4SpecA64.Decode

/-!
FL4's AArch64 tick conversion, minimum budget and SC consumed-time update.
See `crates/fl4-arch-aarch64/src/timer.rs` and `fl4-core`'s
`sporadic.rs:min_budget` and `schedcontext.rs:update_consumed`.
-/

namespace Fl4SpecA64

open Fl4Spec Classical

noncomputable section

/-- The AArch64 counter's boot frequency, read from `CNTFRQ_EL0`. -/
opaque fl4TimerFrequencyHz : Word64

/-- `crates/fl4-arch-aarch64/src/timer.rs`: compute the product and
quotient before saturating to a 64-bit tick count. -/
def fl4UsToTicks (us : Word64) : Ticks :=
  BitVec.ofNat 64 (min maxTime.toNat (us.toNat * fl4TimerFrequencyHz.toNat / 1000000))

/-- `sporadic::min_budget`: twice the converted kernel WCET. -/
def fl4MinBudget : Ticks := 2 * fl4UsToTicks kernelWCETUs

/-- `timer::ticks_to_us` divides the full u128 product before casting the
quotient to u64. The effective boot frequency is positive. -/
def fl4TicksToUs (ticks : Ticks) : Word64 :=
  BitVec.ofNat 64 (ticks.toNat * 1000000 / fl4TimerFrequencyHz.toNat)

/-- [P] Conditional agreement with l4v's ticks-to-microseconds conversion. -/
def Fl4TicksToUsLegacyAgree : Prop := ∀ ticks, fl4TicksToUs ticks = ticksToUs ticks

/-- `sporadic::sufficient`, including the Reply tail's zero-usage test. -/
def fl4RefillSufficient (usage : Ticks) (refill : Refill) : Bool :=
  decide (fl4MinBudget ≤ refillCapacity usage refill)

theorem fl4RefillSufficient_eq_l4v (hmin : fl4MinBudget = MIN_BUDGET) :
    fl4RefillSufficient = refillSufficient := by
  unfold fl4RefillSufficient refillSufficient
  rw [hmin]

/-- FL4's `schedcontext::update_consumed` uses the full u64 tick cap. -/
abbrev fl4MaxConsumedTicks : Ticks := maxTime

variable {Z : Type} [StateExt Z]

/-- Reduce the SC's consumed ticks by the capped amount and return the
converted value. The timer model supplies the cap and conversion. -/
def schedContextUpdateConsumedWith (cap : Ticks) (toUs : Ticks → Word64) (scPtr : ObjRef) : SMonad Z Time := do
  let sc ← getSchedContext scPtr
  let consumed ← pure sc.scConsumed
  if cap ≤ consumed then
    setScObjRef scConsumedUpdate scPtr (consumed - cap)
    return toUs cap
  else
    setScObjRef scConsumedUpdate scPtr 0
    return toUs sc.scConsumed

theorem schedContextUpdateConsumedWith_eq_l4v (scPtr : ObjRef) :
    schedContextUpdateConsumedWith (Z := Z) maxTicksToUs ticksToUs scPtr = schedContextUpdateConsumed scPtr := rfl

/-- The SC read/reset and conversion that supplies the FL4 timeout payload. -/
def fl4SchedContextUpdateConsumed (scPtr : ObjRef) : SMonad Z Time :=
  schedContextUpdateConsumedWith fl4MaxConsumedTicks fl4TicksToUs scPtr

theorem fl4SchedContextUpdateConsumed_eq_l4v (hcap : fl4MaxConsumedTicks = maxTicksToUs)
    (hconv : Fl4TicksToUsLegacyAgree) (scPtr : ObjRef) :
    fl4SchedContextUpdateConsumed (Z := Z) scPtr = schedContextUpdateConsumed scPtr := by
  unfold fl4SchedContextUpdateConsumed
  rw [hcap, funext hconv, schedContextUpdateConsumedWith_eq_l4v]

end

end Fl4SpecA64
