import Fl4SpecA64.Decode

/-!
FL4's platform-dependent scheduling-context time bound and tick comparisons.
See pinned seL4 `c98d70ad`, `include/kernel/sporadic.h:36–50` and
`src/object/schedcontrol.c:118–140`, and FL4's
`crates/fl4-core/src/sporadic.rs:30–38` and `schedcontext.rs:367–379`.
-/

namespace Fl4SpecA64

open Fl4Spec Classical

noncomputable section

/-- The platform's maximum period in microseconds, `getMaxUsToTicks() / 8`
when `CONFIG_KERNEL_STATIC_MAX_PERIOD_US = 0`. -/
opaque fl4MaxPeriodUs : Word64

/-- The AArch64 counter's boot frequency, read from `CNTFRQ_EL0`. -/
opaque fl4TimerFrequencyHz : Word64

/-- `crates/fl4-arch-aarch64/src/timer.rs`: compute the product and
quotient before saturating to a 64-bit tick count. -/
def fl4UsToTicks (us : Word64) : Ticks :=
  BitVec.ofNat 64 (min maxTime.toNat (us.toNat * fl4TimerFrequencyHz.toNat / 1000000))

/-- `sporadic::min_budget`: twice the converted kernel WCET. -/
def fl4MinBudget : Ticks := 2 * fl4UsToTicks kernelWCETUs

/-- [P] The supported timer platform has a positive minimum in ticks.
This is the FL4 counterpart of l4v's `MIN_BUDGET_pos'`. -/
def Fl4MinBudgetPos : Prop := 0 < fl4MinBudget

theorem fl4MinBudget_eq_l4v (h : fl4UsToTicks kernelWCETUs = usToTicks kernelWCETUs) :
    fl4MinBudget = MIN_BUDGET := by
  unfold fl4MinBudget MIN_BUDGET kernelWCETTicks
  rw [h]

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

/-- The release-time limit reserves five maximum periods in counter ticks. -/
def fl4MaxReleaseTime : Time := maxTime - 5 * fl4UsToTicks fl4MaxPeriodUs

set_option maxRecDepth 1024 in
theorem fl4MaxReleaseTime_eq_l4v (hmax : fl4MaxPeriodUs = MAX_PERIOD_US)
    (hconv : fl4UsToTicks MAX_PERIOD_US = usToTicks MAX_PERIOD_US) :
    fl4MaxReleaseTime = MAX_RELEASE_TIME := by
  unfold fl4MaxReleaseTime MAX_RELEASE_TIME MAX_PERIOD
  rw [hmax, hconv]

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

/-- The consumed reply's time word with an explicit platform conversion. -/
def returnConsumedWith (cap : Ticks) (toUs : Ticks → Word64) (scPtr : ObjRef) : SMonad Z (List Data) := do
  let consumed ← schedContextUpdateConsumedWith cap toUs scPtr
  return wordsFromTime consumed

theorem returnConsumedWith_eq_l4v (scPtr : ObjRef) :
    returnConsumedWith (Z := Z) maxTicksToUs ticksToUs scPtr = returnConsumed scPtr := rfl

/-- Complete a live yield by sending its time word before clearing the two links. -/
def completeYieldToWith (cap : Ticks) (toUs : Ticks → Word64) (t : ObjRef) : SMonad Z Unit := do
  let yt ← getTcbObjRef Tcb.tcbYieldTo t
  NonDet.maybeM (fun sc => do
    (do
      let consumed ← schedContextUpdateConsumedWith cap toUs sc
      replyFromKernel t (0, wordsFromTime consumed))
    schedContextCancelYieldTo t) yt

theorem completeYieldToWith_eq_l4v (t : ObjRef) :
    completeYieldToWith (Z := Z) maxTicksToUs ticksToUs t = completeYieldTo t := by
  simp only [completeYieldToWith, completeYieldTo, setConsumed, schedContextUpdateConsumedWith_eq_l4v]

/-- The activation path sends the FL4 conversion of the consumed time. -/
def fl4CompleteYieldTo (t : ObjRef) : SMonad Z Unit :=
  completeYieldToWith fl4MaxConsumedTicks fl4TicksToUs t

/-- ConfigureFlags uses FL4's platform maximum and tests converted ticks
for the minima and ordering, as in seL4 `src/object/schedcontrol.c:118–140`.
The range-error bounds are in microseconds. -/
def decodeFl4SchedControlInvocation (label : Data) (args : List Data) (excaps : List Cap) :
    SEMonad Z SchedControlInvocation := do
  NonDetE.unlessE (genInvocationType label = .schedControlConfigureFlags) <|
    NonDetE.throwError .illegalOperation
  NonDetE.whenE (excaps.length = 0) <| NonDetE.throwError .truncatedMessage
  NonDetE.whenE (args.length < timeArgLen * 2 + 3) <| NonDetE.throwError .truncatedMessage
  let budgetUs ← NonDetE.returnOk <| parseTimeArgA 0 args
  NonDetE.whenE (budgetUs > fl4MaxPeriodUs) <|
    NonDetE.throwError (.rangeError (ucast 64 MIN_BUDGET_US) (ucast 64 fl4MaxPeriodUs))
  let periodUs ← NonDetE.returnOk <| parseTimeArgA timeArgLen args
  NonDetE.whenE (periodUs > fl4MaxPeriodUs) <|
    NonDetE.throwError (.rangeError (ucast 64 MIN_BUDGET_US) (ucast 64 fl4MaxPeriodUs))
  let budgetTicks := fl4UsToTicks budgetUs
  let periodTicks := fl4UsToTicks periodUs
  NonDetE.whenE (budgetTicks < fl4MinBudget) <|
    NonDetE.throwError (.rangeError (ucast 64 MIN_BUDGET_US) (ucast 64 fl4MaxPeriodUs))
  NonDetE.whenE (periodTicks < fl4MinBudget) <|
    NonDetE.throwError (.rangeError (ucast 64 MIN_BUDGET_US) (ucast 64 fl4MaxPeriodUs))
  NonDetE.whenE (periodTicks < budgetTicks) <|
    NonDetE.throwError (.rangeError (ucast 64 MIN_BUDGET_US) (ucast 64 periodUs))
  let targetCap ← NonDetE.returnOk <| the excaps.head?
  NonDetE.whenE (¬isSchedContextCap targetCap) <| NonDetE.throwError (.invalidCapability 1)
  let scPtr ← NonDetE.returnOk <| objRefOf targetCap
  NonDetE.assertE (MIN_REFILLS ≤ maxRefillsCap targetCap)
  let extraRefills ← NonDetE.returnOk <| the args[2 * timeArgLen]?
  NonDetE.whenE (unat extraRefills > maxRefillsCap targetCap - MIN_REFILLS) <|
    NonDetE.throwError (.rangeError 0 (BitVec.ofNat 64 (maxRefillsCap targetCap - MIN_REFILLS)))
  let badge ← NonDetE.returnOk <| the args[2 * timeArgLen + 1]?
  let flags ← NonDetE.returnOk <| the args[2 * timeArgLen + 2]?
  NonDetE.returnOk <| .invokeSchedControlConfigureFlags scPtr
     budgetTicks periodTicks (unat extraRefills + MIN_REFILLS) badge flags

omit [StateExt Z] in
private theorem returnOk_bind {α β : Type} (x : α) (f : α → SEMonad Z β) :
    (NonDetE.returnOk x >>= f) = f x := by
  have hp {γ δ : Type} (y : γ) (g : γ → NonDet (State Z) δ) :
      NonDet.bind (NonDet.pure y) g = g y := by
    funext s
    simp only [NonDet.bind, NonDet.pure, Set.mem_singleton_iff, exists_eq_left, false_or]
    ext <;> simp
  show ExceptT.mk (NonDet.bind (NonDet.pure (.ok x)) (ExceptT.bindCont f)) = f x
  rw [hp]
  rfl

/-- The FL4 decoder agrees with l4v when the maximum and the three time
comparisons and the converted values agree for the arguments being decoded. -/
theorem decodeFl4SchedControlInvocation_eq_l4v (label : Data) (args : List Data) (excaps : List Cap)
    (hmax : fl4MaxPeriodUs = MAX_PERIOD_US)
    (hbudgetTicks : fl4UsToTicks (parseTimeArgA 0 args) = usToTicks (parseTimeArgA 0 args))
    (hperiodTicks : fl4UsToTicks (parseTimeArgA timeArgLen args) = usToTicks (parseTimeArgA timeArgLen args))
    (hbudget : fl4UsToTicks (parseTimeArgA 0 args) < fl4MinBudget ↔
      parseTimeArgA 0 args < MIN_BUDGET_US)
    (hperiod : fl4UsToTicks (parseTimeArgA timeArgLen args) < fl4MinBudget ↔
      parseTimeArgA timeArgLen args < MIN_BUDGET_US)
    (horder : fl4UsToTicks (parseTimeArgA timeArgLen args) < fl4UsToTicks (parseTimeArgA 0 args) ↔
      parseTimeArgA timeArgLen args < parseTimeArgA 0 args) :
    decodeFl4SchedControlInvocation (Z := Z) label args excaps =
      decodeSchedControlInvocationFlags label args excaps := by
  unfold decodeFl4SchedControlInvocation decodeSchedControlInvocationFlags
  rw [hmax]
  simp only [returnOk_bind, NonDetE.whenE, hbudget, hperiod, horder]
  simp only [hbudgetTicks, hperiodTicks]

end

end Fl4SpecA64
