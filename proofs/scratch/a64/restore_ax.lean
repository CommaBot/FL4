import Fl4ProofsA64
import Lean
open Lean Elab Command

/- All axioms reachable from every declaration of every `Fl4ProofsA64` module (one shared DFS). -/
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut stack : Array Name := #[]
  let mut roots : Nat := 0
  for (n, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? n then
      if (`Fl4ProofsA64).isPrefixOf mods[i.toNat]! then
        stack := stack.push n; roots := roots + 1
  let mut seen : NameHashSet := {}
  let mut axs : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.checked.get.find? n then
      if let .axiomInfo _ := ci then axs := axs.push n
      for m in ci.type.getUsedConstants do stack := stack.push m
      if let some v := ci.value? (allowOpaque := true) then
        for m in v.getUsedConstants do stack := stack.push m
      match ci with
      | .inductInfo v => for m in v.ctors do stack := stack.push m
      | _ => pure ()
  let nmods := (mods.filter (fun m => (`Fl4ProofsA64).isPrefixOf m)).size
  logInfo m!"AUDIT modules={nmods} roots={roots} visited={seen.size} axioms={axs.toList}"
#print axioms Fl4ProofsA64.P3.Sched.BodyEndA.ofCurBA
#print axioms Fl4ProofsA64.P3.Sched.sendSignal_curBA
#print axioms Fl4ProofsA64.P3.Sched.BodyEndA.ofSignalA
#print axioms Fl4ProofsA64.P3.Sched.BodyEndA.ofRestartCurA
#print axioms Fl4ProofsA64.P3.Sched.BodyEndA.ofBlkSendA
#print axioms Fl4ProofsA64.P3.Sched.sendSignal_ctStMA
#print axioms Fl4ProofsA64.P3.restart_invA
#print axioms Fl4ProofsA64.P3.JStage3A.restartStopped_stepA
#print axioms Fl4ProofsA64.P3.JSyscallA.signalWaitingA
#print axioms Fl4ProofsA64.P3.JSyscallA.signalBoundRecvA
#print axioms Fl4ProofsA64.P3.JSyscallA.resumeStoppedA
#print axioms Fl4ProofsA64.P3.JSyscallA.scYieldSwitchRecA
#print axioms Fl4ProofsA64.P3.JSyscallA.sendBlockA
#print axioms Fl4ProofsA64.P3.IpcScopeA.sound
#print axioms Fl4ProofsA64.P3.TcbScopeA.sound
#print axioms Fl4ProofsA64.P3.ScScopeA.sound
#print axioms Fl4ProofsA64.P3.IpcScopeA.invSpecA
#print axioms Fl4ProofsA64.P3.JSyscallA.sendNoblockDispA
#print axioms Fl4ProofsA64.P3.JSyscallA.replyDetachedDispA
#print axioms Fl4ProofsA64.P3.JStage3TA.replyRecv_recA
#print axioms Fl4ProofsA64.P3.JStage3TA.replyRecv_recFA
#print axioms Fl4ProofsA64.P3.LoopInvA.wakeGenA
#print axioms Fl4ProofsA64.P3.JSyscallA.dispatchA
#print axioms Fl4ProofsA64.P3.Sched.sendIpc_recv_blA
#print axioms Fl4ProofsA64.P3.JSyscallA.sendRecvDispA
#print axioms Fl4ProofsA64.P3.JSyscallA.sendDonateDispA
#print axioms Fl4ProofsA64.P3.JSyscallA.sendNoDonDispA
#print axioms Fl4ProofsA64.P3.JSyscallA.faultNoDonRelA
#print axioms Fl4ProofsA64.P3.JSyscallA.replyLiveDispA
#print axioms Fl4ProofsA64.P3.JSyscallA.replyFaultDispA
#print axioms Fl4ProofsA64.P3.JSyscallA.sendBlockDispA
#print axioms Fl4ProofsA64.P3.DispScope4A.invSpecA
#print axioms Fl4ProofsA64.P3.Sched.BodyEndA.ofStopA
#print axioms Fl4ProofsA64.P3.Sched.BodyEndA.ofBlkFaultA
#print axioms Fl4ProofsA64.P3.JSyscallA.faultRecvA
#print axioms Fl4ProofsA64.P3.JSyscallA.faultDonateA
#print axioms Fl4ProofsA64.P3.JSyscallA.faultNullA
#print axioms Fl4ProofsA64.P3.JSyscallA.faultBlockA
#print axioms Fl4ProofsA64.P3.JSyscallA.deliverFaultA
#print axioms Fl4ProofsA64.P3.userException_recFA
#print axioms Fl4ProofsA64.P3.vmFault_recFA
#print axioms Fl4ProofsA64.P3.unknownSyscall_recFA
