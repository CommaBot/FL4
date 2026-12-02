import Fl4SpecA64.Ext.SchedBudget
import Fl4SpecA64.Ext.Timer

/-!
FL4 schedule and the reprogram decision. The timer view supplies ARMED
and the earliest custom TCB timer from the local core. A deadline
request carries the logical time. The platform adapter handles the
physical compare value for a logical zero.
-/

namespace Fl4SpecA64

open Fl4Spec Classical

noncomputable section

structure Fl4TimerView where
  armed : Time
  earliest : Time

def fl4Deadline (now amount : Time) (domainTime release : Option Time)
    (precision earliest : Time) : Time :=
  let expiry := now + amount
  let expiry := match domainTime with
    | none => expiry
    | some left => if now + left < expiry then now + left else expiry
  let expiry := match release with
    | none => expiry
    | some time => if time < expiry then time else expiry
  let deadline := expiry - precision
  if earliest ≠ 0 ∧ earliest < deadline then earliest else deadline

abbrev fl4KeepsDeadline (now armed deadline : Time) (isIdle : Bool) : Prop :=
  now < armed ∧ (armed = deadline ∨ (armed < deadline ∧ isIdle = false))

def fl4ProgrammedDeadline (deadline : Time) : Time :=
  if deadline = 0 then 1 else deadline

/-- Compare the concrete advance against the allocation limit before
reading the zero-duration sentinel. -/
def fl4NextDomainIndex (limit index start : Nat) (domains : List (Domain × DomainDuration)) : Nat :=
  let advance := (index + 1) % 2^64
  if advance ≥ limit then start
  else if ((domains[advance]?).map Prod.snd).getD 0 = 0 then start else advance

section
variable {Z : Type} [StateExt Z]

def fl4NextDomain (limit : Nat) : SMonad Z Unit := do
  NonDet.modify fun s =>
    let index := fl4NextDomainIndex limit s.domainIndex s.domainStartIndex s.domainList
    let entry := the s.domainList[index]?
    { s with
      domainIndex := index
      curDomain := entry.1
      domainTime := ucast 64 entry.2
      reprogramTimer := true }
  doExtendedOp <| NonDet.modify fun s => workUnitsCompletedUpdate (fun _ => 0) s

def fl4ReleaseDeadline (queue : List ObjRef) : SMonad Z (Option Time) :=
  match queue.head? with
  | none => pure none
  | some t => do
    let sc ← getTcbObjRef Tcb.tcbSchedContext t >>= NonDet.assertOpt
    let head ← getRefillHead sc
    pure (some head.rTime)

def fl4SetNextInterrupt (timer : State Z → Fl4TimerView) : SMonad Z Unit := do
  let s ← NonDet.get
  let sc ← getTcbObjRef Tcb.tcbSchedContext s.curThread >>= NonDet.assertOpt
  let head ← getRefillHead sc
  let release ← fl4ReleaseDeadline s.releaseQueue
  let domain := if numDomains > 1 then some s.domainTime else none
  let inputs := timer s
  let deadline := fl4Deadline s.curTime head.rAmount domain release (fl4UsToTicks 1) inputs.earliest
  unless fl4KeepsDeadline s.curTime inputs.armed deadline (decide (s.curThread = s.idleThread)) do
    doMachineOp <| setDeadline deadline

def fl4SwitchSchedContext : SMonad Z Unit := do
  let s ← NonDet.get
  let target ← getTcbObjRef Tcb.tcbSchedContext s.curThread >>= NonDet.assertOpt
  NonDet.when (target ≠ s.curSc) do
    NonDet.modify fun r => { r with reprogramTimer := true }
    ifConstantBandwidthRefillUnblockCheck (some target)
  let reprogram ← NonDet.gets fun r => r.reprogramTimer
  NonDet.when reprogram fl4CommitTime
  NonDet.modify fun r => { r with curSc := target }

def fl4ScAndTimer (timer : State Z → Fl4TimerView) : SMonad Z Unit := do
  fl4SwitchSchedContext
  let reprogram ← NonDet.gets fun s => s.reprogramTimer
  NonDet.when reprogram do
    fl4SetNextInterrupt timer
    NonDet.modify fun s => { s with reprogramTimer := false }

/-- Execution changes the chosen TCB and its ready membership. The
ordered hardware root trace is handled by the architecture boundary. -/
def fl4SwitchToThread (t : ObjRef) : SMonad Z Unit := do
  tcbSchedAction tcbSchedDequeue t
  NonDet.modify fun s => { s with curThread := t }

def fl4ChooseThread : SMonad Z Unit := do
  let s ← NonDet.get
  let q := s.readyQueues s.curDomain
  if ∀ prio, q prio = [] then
    NonDet.modify fun r => { r with curThread := s.idleThread }
  else fl4SwitchToThread (the (maxNonEmptyQueue q).head?)

def fl4ChooseNewThread (limit : Nat) : SMonad Z Unit := do
  let domTime ← NonDet.gets fun s => s.domainTime
  NonDet.when (domTime = 0) (fl4NextDomain limit)
  fl4ChooseThread

/-- Select a pending switch target using the queues after the outgoing
thread has been offered to its ready queue. -/
def fl4SelectCandidate (limit : Nat) (candidate current idle : ObjRef)
    (domain : Domain) (wasRunnable : Bool) : SMonad Z Unit := do
  let prio ← threadGet Tcb.tcbPriority candidate
  let currentPrio ← if current = idle then pure 0 else threadGet Tcb.tcbPriority current
  let fastFail := current = idle ∨ prio < currentPrio
  let highest ← NonDet.gets (isHighestPrio domain prio)
  if fastFail ∧ ¬highest then
    tcbSchedAction tcbSchedEnqueue candidate
    setSchedulerAction .chooseNewThread
    fl4ChooseNewThread limit
  else if wasRunnable ∧ prio = currentPrio then
    tcbSchedAction tcbSchedAppend candidate
    setSchedulerAction .chooseNewThread
    fl4ChooseNewThread limit
  else fl4SwitchToThread candidate

def fl4SelectAction (limit : Nat) : SMonad Z Unit := do
  let s ← NonDet.get
  NonDet.when (s.schedulerAction ≠ .resumeCurThread) do
    let wasRunnable := schedulable s.curThread s
    NonDet.when wasRunnable (tcbSchedAction tcbSchedEnqueue s.curThread)
    match s.schedulerAction with
    | .resumeCurThread => pure ()
    | .chooseNewThread => fl4ChooseNewThread limit
    | .switchThread candidate =>
      fl4SelectCandidate limit candidate s.curThread s.idleThread s.curDomain wasRunnable

def fl4SelectThread (limit : Nat) : SMonad Z Unit := do
  fl4SelectAction limit
  setSchedulerAction .resumeCurThread

/-- Local schedule with the silent pending-IPI tail. TCB timers run once
before the release queue is traversed. -/
def fl4Schedule (limit : Nat) (timer : State Z → Fl4TimerView) : SMonad Z Unit := do
  fl4Awaken
  awaken
  checkDomainTime
  fl4SelectThread limit
  fl4ScAndTimer timer

end

end

end Fl4SpecA64
