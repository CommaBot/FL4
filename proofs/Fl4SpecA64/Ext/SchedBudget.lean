import Fl4SpecA64.Ext.SchedControl
import Fl4SpecA64.Ext.Reply
import Fl4SpecA64.Ext.Timestamp

/-!
FL4's AArch64 budget charging and scheduler-control execution use the
platform release-time limit and the minimum in counter ticks. See pinned
seL4 `include/kernel/sporadic.h:36–50`, FL4's `sporadic::max_release_time`
and `sched::commit_time`.
-/

namespace Fl4SpecA64

open Fl4Spec Classical

noncomputable section

variable {Z : Type} [StateExt Z]

/-- The head can cover the usage and the FL4 kernel's minimum budget. -/
def fl4GetScRefillSufficient (scPtr : ObjRef) (usage : Ticks) : SMonad Z Bool :=
  NonDet.getsThe fun s => (do
    let head ← readRefillHead scPtr
    Lookup.oreturn (fl4RefillSufficient usage head)) s

theorem fl4GetScRefillSufficient_eq_l4v (hmin : fl4MinBudget = MIN_BUDGET)
    (scPtr : ObjRef) (usage : Ticks) :
    fl4GetScRefillSufficient (Z := Z) scPtr usage = getScRefillSufficient scPtr usage := by
  unfold fl4GetScRefillSufficient getScRefillSufficient readScRefillSufficient
  rw [fl4RefillSufficient_eq_l4v hmin]

/-- The first overrun loop stops at the FL4 platform release-time limit. -/
def headRefillOverrunWith (limit : Ticks) (scPtr : ObjRef) (usage : Ticks) : RMonad Z Bool := do
  let head ← readRefillHead scPtr
  Lookup.oreturn (decide (head.rAmount ≤ usage ∧ head.rTime < limit))

def handleOverrunWith (limit : Ticks) (scPtr : ObjRef) (usage : Ticks) : SMonad Z Ticks :=
  NonDet.whileLoop (fun usage s => the (headRefillOverrunWith limit scPtr usage s) = true)
    (fun usage => chargeEntireHeadRefill scPtr usage) usage

def refillHeadInsufficientWith (minimum : Ticks) (scPtr : ObjRef) : RMonad Z Bool := do
  let head ← readRefillHead scPtr
  Lookup.oreturn (decide (head.rAmount < minimum))

def headInsufficientLoopWith (minimum : Ticks) (scPtr : ObjRef) : SMonad Z Unit :=
  NonDet.whileLoop (fun _ s => the (refillHeadInsufficientWith minimum scPtr s) = true)
    (fun _ => mergeNonoverlappingHeadRefill scPtr) ()

/-- Charge a periodic SC using the FL4 limits for the overrun, partial
charge and insufficient-head stages. -/
def refillBudgetCheckWith (limit minimum : Ticks) (usage : Ticks) : SMonad Z Unit := do
  let scPtr ← NonDet.gets fun s : State Z => s.curSc
  let robin ← isRoundRobin scPtr
  NonDet.assert (¬robin)
  let usage' ← handleOverrunWith limit scPtr usage
  let head ← getRefillHead scPtr
  NonDet.when (usage' > 0 ∧ head.rTime < limit) <| do
    let sc ← getSchedContext scPtr
    let used ← pure { rTime := head.rTime + sc.scPeriod, rAmount := usage' : Refill }
    updateRefillHd scPtr fun r => { r with rAmount := head.rAmount - usage' }
    updateRefillHd scPtr fun r => { r with rTime := head.rTime + usage' }
    scheduleUsed scPtr used
  headInsufficientLoopWith minimum scPtr

/-- Charge a periodic SC with the FL4 release-time limit and minimum budget. -/
def fl4RefillBudgetCheck (usage : Ticks) : SMonad Z Unit :=
  refillBudgetCheckWith fl4MaxReleaseTime fl4MinBudget usage

theorem fl4RefillBudgetCheck_eq_l4v (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hmin : fl4MinBudget = MIN_BUDGET) (usage : Ticks) :
    fl4RefillBudgetCheck (Z := Z) usage = refillBudgetCheck usage := by
  unfold fl4RefillBudgetCheck
  rw [hlimit, hmin]
  rfl

/-- FL4's `sched::commit_time` on the local scheduler view. -/
def fl4CommitTime : SMonad Z Unit := do
  let csc ← NonDet.gets fun s : State Z => s.curSc
  let active ← getScActive csc
  NonDet.when (active ∧ csc ≠ idleScPtr) <| do
    let consumed ← NonDet.gets fun s : State Z => s.consumedTime
    NonDet.when (0 < consumed) <| do
      let robin ← isRoundRobin csc
      if robin
      then refillBudgetCheckRoundRobin consumed
      else fl4RefillBudgetCheck consumed
    updateSchedContext csc fun sc => { sc with scConsumed := sc.scConsumed + consumed }
  NonDet.modify fun s => { s with consumedTime := 0 }

/-! ### Global time -/

theorem fl4CommitTime_eq_l4v (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hmin : fl4MinBudget = MIN_BUDGET) :
    fl4CommitTime (Z := Z) = commitTime := by
  simp only [fl4CommitTime, commitTime, fl4RefillBudgetCheck_eq_l4v hlimit hmin]

/-- Resume with the FL4 minimum budget on the local view. -/
def fl4SchedContextResume (scPtr : ObjRef) : SMonad Z Unit := do
  let sc ← getSchedContext scPtr
  let tptr ← NonDet.assertOpt sc.scTcb
  let sched ← NonDet.gets (schedulable tptr)
  NonDet.when sched <| do
    let ts ← threadGet Tcb.tcbState tptr
    let ready ← getScRefillReady scPtr
    let sufficient ← fl4GetScRefillSufficient scPtr 0
    NonDet.when (runnable ts ∧ scActive sc ∧ ¬(ready ∧ sufficient)) <| do
      -- C code also asserts that tptr is not in ready q (l4v comment)
      let d ← threadGet Tcb.tcbDomain tptr
      let prio ← threadGet Tcb.tcbPriority tptr
      let queue ← getTcbQueue d prio
      NonDet.assert (¬(tptr ∈ queue))
      postpone scPtr

/-! ### Consumed time -/

theorem fl4SchedContextResume_eq_l4v (hmin : fl4MinBudget = MIN_BUDGET) (scPtr : ObjRef) :
    fl4SchedContextResume (Z := Z) scPtr = schedContextResume scPtr := by
  simp only [fl4SchedContextResume, schedContextResume, fl4GetScRefillSufficient_eq_l4v hmin]

/-- FL4 ConfigureFlags for a local SC and, when bound, a local thread.
The same-core stall and migration have no abstract effect. -/
def invokeFl4SchedControlConfigureFlags (iv : SchedControlInvocation) : SMonad Z Unit :=
  match iv with
  | .invokeSchedControlConfigureFlags scPtr budget period mrefills badge flag => do
    let sc ← getSchedContext scPtr
    NonDet.when (sc.scTcb ≠ none) <| do
      let tcbPtr ← NonDet.assertOpt sc.scTcb
      tcbReleaseRemove tcbPtr
      tcbSchedAction tcbSchedDequeue tcbPtr
      let curSc ← NonDet.gets fun s : State Z => s.curSc
      NonDet.when (curSc = scPtr) fl4CommitTime
    if period = budget
    then refillNew scPtr MIN_REFILLS budget 0
    else do
      let active ← getScActive scPtr
      if active ∧ sc.scTcb ≠ none
      then do
        let tcbPtr ← NonDet.assertOpt sc.scTcb
        let st ← getThreadState tcbPtr
        if runnable st
        then refillUpdate scPtr period budget mrefills
        else refillNew scPtr mrefills budget period
      else refillNew scPtr mrefills budget period
    NonDet.when (sc.scTcb ≠ none) <| do
      fl4SchedContextResume scPtr
      let tcbPtr ← NonDet.assertOpt sc.scTcb
      let st ← getThreadState tcbPtr
      let ct ← NonDet.gets fun s : State Z => s.curThread
      if tcbPtr = ct then rescheduleRequired
      else NonDet.when (runnable st) <| possibleSwitchTo tcbPtr
    setScObjRef scBadgeUpdate scPtr badge
    setScObjRef scSporadicUpdate scPtr (testBit flag scSporadicFlag)

theorem invokeFl4SchedControlConfigureFlags_eq_l4v
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME) (hmin : fl4MinBudget = MIN_BUDGET)
    (iv : SchedControlInvocation) :
    invokeFl4SchedControlConfigureFlags (Z := Z) iv = invokeSchedControlConfigureFlags iv := by
  cases iv
  simp only [invokeFl4SchedControlConfigureFlags, invokeSchedControlConfigureFlags,
    fl4CommitTime_eq_l4v hlimit hmin, fl4SchedContextResume_eq_l4v hmin]

def fl4EndTimeslice (canTimeout : Bool) : SMonad Z Unit := do
  let scPtr ← NonDet.gets fun s : State Z => s.curSc
  let roundRobin ← isRoundRobin scPtr
  let ct ← NonDet.gets fun s : State Z => s.curThread
  let ts ← getThreadState ct
  let valid ← match ts with
    | .ext .runningVM => pure false -- FL4 hook
    | _ => isValidTimeoutHandler ct
  if canTimeout ∧ ¬roundRobin ∧ valid
  then do
    let sc ← getSchedContext scPtr
    fl4HandleTimeout ct (.timeout sc.scBadge)
  else do
    let ready ← getScRefillReady scPtr
    let sufficient ← fl4GetScRefillSufficient scPtr 0
    if ready ∧ sufficient
    then tcbSchedAction tcbSchedAppend ct -- not_queued & ready & sufficient & runnable
    else postpone scPtr

def fl4ChargeHead (cscPtr : ObjRef) (consumed : Ticks) : SMonad Z Unit :=
  NonDet.when (cscPtr ≠ idleScPtr) <| do
    let robin ← isRoundRobin cscPtr
    if robin
    then refillResetRr cscPtr
    else fl4RefillBudgetCheck consumed
    updateSchedContext cscPtr (fun sc => { sc with scConsumed := sc.scConsumed + consumed })

def fl4ChargeBudget (consumed : Ticks) (canTimeout : Bool) : SMonad Z Unit := do
  let cscPtr ← NonDet.gets fun s : State Z => s.curSc
  fl4ChargeHead cscPtr consumed
  NonDet.modify fun s : State Z => { s with consumedTime := 0 }
  let ct ← NonDet.gets fun s : State Z => s.curThread
  let sched ← NonDet.gets (schedulable ct)
  NonDet.when sched <| do
    fl4EndTimeslice canTimeout
    rescheduleRequired
    NonDet.modify fun s : State Z => { s with reprogramTimer := true }

def fl4CheckBudget : SMonad Z Bool := do
  let csc ← NonDet.gets fun s : State Z => s.curSc
  let consumed ← NonDet.gets fun s : State Z => s.consumedTime
  let sufficient ← fl4GetScRefillSufficient csc consumed
  if sufficient
  then do
    let domExp ← NonDet.gets isCurDomainExpired
    return !domExp
  else do
    let consumed ← NonDet.gets fun s : State Z => s.consumedTime
    fl4ChargeBudget consumed true
    return false

def fl4CheckBudgetRestart : SMonad Z Bool := do
  let result ← fl4CheckBudget
  let cur ← NonDet.gets fun s : State Z => s.curThread
  let st ← getThreadState cur
  NonDet.when (¬result ∧ runnable st) <| setThreadState cur .restart
  return result

private theorem fl4EndTimeslice_eq_l4v (hmin : fl4MinBudget = MIN_BUDGET)
    (hcap : fl4MaxConsumedTicks = maxTicksToUs) (hconv : Fl4TicksToUsLegacyAgree) :
    (fl4EndTimeslice : Bool → SMonad Z Unit) = endTimeslice := by
  have e : (fl4GetScRefillSufficient : ObjRef → Ticks → SMonad Z Bool) = getScRefillSufficient :=
    funext fun sc => funext fun ticks => fl4GetScRefillSufficient_eq_l4v hmin sc ticks
  unfold fl4EndTimeslice endTimeslice
  rw [e, show (@fl4HandleTimeout Z _) = handleTimeout from funext fun t => funext fun f =>
    fl4HandleTimeout_eq_l4v hcap hconv t f] <;> rfl

private theorem fl4ChargeBudget_eq_l4v (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hmin : fl4MinBudget = MIN_BUDGET)
    (hcap : fl4MaxConsumedTicks = maxTicksToUs) (hconv : Fl4TicksToUsLegacyAgree) :
    (fl4ChargeBudget : Ticks → Bool → SMonad Z Unit) = chargeBudget := by
  have e : (fl4RefillBudgetCheck : Ticks → SMonad Z Unit) = refillBudgetCheck :=
    funext fun ticks => fl4RefillBudgetCheck_eq_l4v hlimit hmin ticks
  unfold fl4ChargeBudget fl4ChargeHead chargeBudget
  rw [e, fl4EndTimeslice_eq_l4v hmin hcap hconv]

theorem fl4CheckBudget_eq_l4v (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hmin : fl4MinBudget = MIN_BUDGET)
    (hcap : fl4MaxConsumedTicks = maxTicksToUs) (hconv : Fl4TicksToUsLegacyAgree) :
    fl4CheckBudget (Z := Z) = checkBudget := by
  simp only [fl4CheckBudget, checkBudget, fl4GetScRefillSufficient_eq_l4v hmin,
    fl4ChargeBudget_eq_l4v hlimit hmin hcap hconv]

theorem fl4CheckBudgetRestart_eq_l4v (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hmin : fl4MinBudget = MIN_BUDGET)
    (hcap : fl4MaxConsumedTicks = maxTicksToUs) (hconv : Fl4TicksToUsLegacyAgree) :
    fl4CheckBudgetRestart (Z := Z) = checkBudgetRestart := by
  simp only [fl4CheckBudgetRestart, checkBudgetRestart, fl4CheckBudget_eq_l4v hlimit hmin hcap hconv]

/-- The clock reading and budget check at FL4 syscall entry. -/
def fl4BudgetOk : SMonad Z Bool := do
  fl4UpdateTimestamp
  fl4CheckBudgetRestart

end

end Fl4SpecA64
