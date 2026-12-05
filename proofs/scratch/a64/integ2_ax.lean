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
  logInfo m!"modules {nmods}, declarations {roots}, visited {seen.size}, axioms: {axs.qsort Name.lt}"

#print axioms Fl4ProofsA64.P3.cnCopy_pinA
#print axioms Fl4ProofsA64.P3.cnRotate_pinA
#print axioms Fl4ProofsA64.P3.JSyscallA.cnodeRotate_runA
#print axioms Fl4ProofsA64.P3.JSyscallA.cnCopy_armA
#print axioms Fl4ProofsA64.P3.JSyscallA.faultTailA
#print axioms Fl4ProofsA64.P3.JSyscallA.dispatchA
#print axioms Fl4ProofsA64.P3.Sched.kernelEntry_stage3A
#print axioms Fl4ProofsA64.P3.JSyscallA.scCfgA
#print axioms Fl4ProofsA64.P3.JSyscallA.readFpuA
#print axioms Fl4ProofsA64.P3.ScScopeA.sound
#print axioms Fl4ProofsA64.P3.TcbScopeA.sound
#print axioms Fl4ProofsA64.P3.JStage3A.tmoHandlerEpA
#print axioms Fl4ProofsA64.P3.JStage3A.timeoutSelA
#print axioms Fl4ProofsA64.P3.kentryChargeIrqSendAllA
#print axioms Fl4ProofsA64.P3.kentryChargeRestartSendAllA
#print axioms Fl4ProofsA64.P3.JSyscallA.replyLiveA
#print axioms Fl4ProofsA64.P3.JSyscallA.replyFaultA
#print axioms Fl4ProofsA64.P3.kernelEntryComb_recGA
#print axioms Fl4ProofsA64.P3.syscallComb_refinesA
#print axioms Fl4ProofsA64.P3.JSyscallA.combinedBodyScopeA
#print axioms Fl4ProofsA64.P3.JSyscallA.decErrSpecA
#print axioms Fl4ProofsA64.P3.JSyscallA.sendBodyErrAllA
#print axioms Fl4ProofsA64.P3.RecvPreA.unbCoreA
#print axioms Fl4ProofsA64.P3.RecvPreA.recvPushUnbA_core
#print axioms Fl4ProofsA64.P3.RecvPreA.maybeReturnScA
#print axioms Fl4ProofsA64.P3.Endp.schedFootE0A_ks
#print axioms Fl4ProofsA64.P3.JStage3BA.cancelFoot_tcbOffA
#print axioms Fl4ProofsA64.P3.JStage3BA.cancelFoot_ntfnOffA
#print axioms Fl4ProofsA64.P3.RecvPreA.pushXportA
#print axioms Fl4ProofsA64.P3.RecvPreA.recvPushA_repA
#print axioms Fl4ProofsA64.P3.RecvPreA.recvPushDonA_repA
