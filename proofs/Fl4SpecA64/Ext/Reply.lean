import Fl4SpecA64.Ipc
import Fl4SpecA64.Ext.SchedControl

/-!
FL4 Reply and timeout delivery. The l4v IPC control flow is shared with
`Ipc_A`. The Reply budget branch uses FL4's minimum, and fault transfer
uses FL4's counter conversion and consumed-time cap.
-/

namespace Fl4SpecA64

open Fl4Spec Classical

noncomputable section

set_option maxRecDepth 4096
variable {Z : Type} [StateExt Z]

/-- `faults.rs:set_mrs_fault`: use FL4's consumed-time word on timeout.
The other fault messages use the existing architecture cases. -/
def fl4MakeFaultMsg (fault : Fault) (thread : ObjRef) : SMonad Z (Data × List Data) :=
  match fault with
  | .timeout badge => do
    let tcb ← NonDet.getsThe (getTcb thread)
    match tcb.tcbSchedContext with
    | none => return (5, [badge])
    | some sc => do
      let consumed ← fl4SchedContextUpdateConsumed sc
      return (5, badge :: wordsFromTime consumed)
  | _ => makeFaultMsg fault thread

theorem fl4MakeFaultMsg_eq_l4v
    (hcap : fl4MaxConsumedTicks = maxTicksToUs) (hconv : Fl4TicksToUsLegacyAgree)
    (fault : Fault) (thread : ObjRef) :
    fl4MakeFaultMsg (Z := Z) fault thread = makeFaultMsg fault thread := by
  cases fault <;> simp only [fl4MakeFaultMsg, makeFaultMsg, fl4SchedContextUpdateConsumed_eq_l4v hcap hconv] <;> rfl

def fl4DoFaultTransfer (badge : Data) (sender receiver : ObjRef) (buf : Option ObjRef) :
    SMonad Z Unit := do
  let fault ← threadGet Tcb.tcbFault sender
  let f ← match fault with
    | some f => pure f
    | none => NonDet.fail
  let (label, msg) ← fl4MakeFaultMsg f sender
  let sent ← setMrs receiver buf msg
  setMessageInfo receiver ⟨sent, 0, 0, label⟩
  asUser receiver <| setRegister badge_register badge

private theorem fl4DoFaultTransfer_eq_l4v
    (hcap : fl4MaxConsumedTicks = maxTicksToUs) (hconv : Fl4TicksToUsLegacyAgree)
    (badge : Data) (sender receiver : ObjRef) (buf : Option ObjRef) :
    fl4DoFaultTransfer (Z := Z) badge sender receiver buf = doFaultTransfer badge sender receiver buf := by
  simp only [fl4DoFaultTransfer, doFaultTransfer, fl4MakeFaultMsg_eq_l4v hcap hconv] <;> rfl

def fl4DoIpcTransfer (sender : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (receiver : ObjRef) : SMonad Z Unit := do
  let recvBuffer ← lookupIpcBuffer true receiver
  let fault ← threadGet Tcb.tcbFault sender
  match fault with
  | none => do
    let sendBuffer ← lookupIpcBuffer false sender
    doNormalTransfer sender sendBuffer ep badge grant receiver recvBuffer
  | some _f => fl4DoFaultTransfer badge sender receiver recvBuffer

theorem fl4DoIpcTransfer_eq_l4v
    (hcap : fl4MaxConsumedTicks = maxTicksToUs) (hconv : Fl4TicksToUsLegacyAgree)
    (sender : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool) (receiver : ObjRef) :
    fl4DoIpcTransfer (Z := Z) sender ep badge grant receiver = doIpcTransfer sender ep badge grant receiver := by
  simp only [fl4DoIpcTransfer, doIpcTransfer, fl4DoFaultTransfer_eq_l4v hcap hconv] <;> rfl

def fl4SendIpc (block call : Bool) (badge : Badge) (canGrant canGrantReply canDonate : Bool)
    (thread epptr : ObjRef) : SMonad Z Unit := do
  let ep ← getEndpoint epptr
  match ep, block with
  | .idleEP, true => sendIpcBlocked thread epptr badge canGrant canGrantReply call
  | .sendEP _queue, true => sendIpcBlocked thread epptr badge canGrant canGrantReply call
  | .idleEP, false => return ()
  | .sendEP _queue, false => return ()
  | .recvEP (dest :: _queue), _ => do
    tcbEpDequeue dest epptr
    let recvState ← getThreadState dest
    let reply ← match recvState with
      | .blockedOnReceive _ reply _data => pure reply
      | _ => NonDet.fail
    fl4DoIpcTransfer thread (some epptr) badge canGrant dest
    NonDet.maybeM (replyUnlinkTcb dest) reply
    let scOpt ← getTcbObjRef Tcb.tcbSchedContext dest
    let fault ← threadGet Tcb.tcbFault thread
    if call ∨ fault ≠ none then
      if (canGrant ∨ canGrantReply) ∧ reply ≠ none then
        replyPush thread dest (the reply) canDonate
      else
        setThreadState thread .inactive
    else NonDet.when (canDonate ∧ scOpt = none) <| do
      let threadSc ← getTcbObjRef Tcb.tcbSchedContext thread
      schedContextDonate (the threadSc) dest
    setThreadState dest .running
    let destSc ← getTcbObjRef Tcb.tcbSchedContext dest
    ifSporadicCurScTestRefillUnblockCheck destSc
    possibleSwitchTo dest
  | .recvEP [], _ => NonDet.fail

theorem fl4SendIpc_eq_l4v
    (hcap : fl4MaxConsumedTicks = maxTicksToUs) (hconv : Fl4TicksToUsLegacyAgree)
    (block call : Bool) (badge : Badge) (grant grantReply donate : Bool) (thread ep : ObjRef) :
    fl4SendIpc (Z := Z) block call badge grant grantReply donate thread ep = sendIpc block call badge grant grantReply donate thread ep := by
  simp only [fl4SendIpc, sendIpc, fl4DoIpcTransfer_eq_l4v hcap hconv] <;> rfl

def fl4SendFaultIpc (tptr : ObjRef) (handlerCap : Cap) (fault : Fault) (canDonate : Bool) :
    SMonad Z Bool :=
  match handlerCap with
  | .endpointCap _ref _badge rights => do
    threadSet (fun tcb => { tcb with tcbFault := some fault }) tptr
    fl4SendIpc true false (capEpBadge handlerCap)
      (decide (Rights.allowGrant ∈ rights)) (decide (Rights.allowGrantReply ∈ rights)) canDonate tptr
      (capEpPtr handlerCap)
    return true
  | .nullCap => return false
  | _ => NonDet.fail

private theorem fl4SendFaultIpc_eq_l4v
    (hcap : fl4MaxConsumedTicks = maxTicksToUs) (hconv : Fl4TicksToUsLegacyAgree)
    (tptr : ObjRef) (handler : Cap) (fault : Fault) (canDonate : Bool) :
    fl4SendFaultIpc (Z := Z) tptr handler fault canDonate = sendFaultIpc tptr handler fault canDonate := by
  simp only [fl4SendFaultIpc, sendFaultIpc, fl4SendIpc_eq_l4v hcap hconv] <;> rfl

def fl4HandleTimeout (tptr : ObjRef) (ex : Fault) : SMonad Z Unit := do
  let valid ← isValidTimeoutHandler tptr
  NonDet.assert valid
  let timeoutHandlerSlot ← pure (getTcbTimeoutHandlerPtr tptr)
  let timeoutHandlerCap ← getCap timeoutHandlerSlot
  let _ ← fl4SendFaultIpc tptr timeoutHandlerCap ex false
  return ()

theorem fl4HandleTimeout_eq_l4v
    (hcap : fl4MaxConsumedTicks = maxTicksToUs) (hconv : Fl4TicksToUsLegacyAgree)
    (tptr : ObjRef) (fault : Fault) :
    fl4HandleTimeout (Z := Z) tptr fault = handleTimeout tptr fault := by
  simp only [fl4HandleTimeout, handleTimeout, fl4SendFaultIpc_eq_l4v hcap hconv] <;> rfl

def fl4DoReplyTransfer (sender reply : ObjRef) (grant : Bool) : SMonad Z Unit := do
  let recvOpt ← getReplyTcb reply
  NonDet.maybeM (fun receiver => do
      let state ← getThreadState receiver
      match state with
      | .blockedOnReply r => do
        NonDet.assert (r = reply)
        replyRemove receiver reply
        let scOpt ← getTcbObjRef Tcb.tcbSchedContext receiver
        ifSporadicCurScTestRefillUnblockCheck scOpt
        let fault ← threadGet Tcb.tcbFault receiver
        match fault with
        | none => do
          fl4DoIpcTransfer sender none 0 grant receiver
          setThreadState receiver .running
        | some f => do
          let mi ← getMessageInfo sender
          let buf ← lookupIpcBuffer false sender
          let mrs ← getMrs sender buf mi
          let restart ← handleFaultReply f receiver mi.miLabel mrs
          threadSet (fun tcb => { tcb with tcbFault := none }) receiver
          setThreadState receiver (if restart then .restart else .inactive)
        let scOpt ← getTcbObjRef Tcb.tcbSchedContext receiver
        let state ← getThreadState receiver
        NonDet.when (scOpt ≠ none ∧ runnable state) <| do
          let scPtr ← NonDet.assertOpt scOpt
          let sc ← getSchedContext scPtr
          let curtime ← NonDet.gets fun s : State Z => s.curTime
          if refillReady curtime (refillHd sc) ∧ fl4RefillSufficient 0 (refillHd sc)
          then possibleSwitchTo receiver
          else do
            let tcb ← NonDet.getsThe (getTcb receiver)
            if isEpCap tcb.tcbTimeoutHandler ∧
               ¬(fault.elim false isTimeoutFault = true)
            then fl4HandleTimeout receiver (.timeout sc.scBadge)
            else postpone scPtr
      | _ => return ())
    recvOpt

theorem fl4DoReplyTransfer_eq_l4v (hmin : fl4MinBudget = MIN_BUDGET)
    (hcap : fl4MaxConsumedTicks = maxTicksToUs) (hconv : Fl4TicksToUsLegacyAgree)
    (sender reply : ObjRef) (grant : Bool) :
    fl4DoReplyTransfer (Z := Z) sender reply grant = doReplyTransfer sender reply grant := by
  simp only [fl4DoReplyTransfer, doReplyTransfer, fl4DoIpcTransfer_eq_l4v hcap hconv,
    fl4HandleTimeout_eq_l4v hcap hconv, fl4RefillSufficient_eq_l4v hmin] <;> rfl

end

end Fl4SpecA64
