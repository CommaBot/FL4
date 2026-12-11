/-
P4 (DESIGN.md §9), S3a, AArch64: **`sendG` and `xferG`**, `fl4SendIpc` / l4v's `sendIpc` with the fault message `FT` as a
parameter, and `FaultXfer` (a fault message writes only the receiver's registers and buffer after a charge frame). Moved out of
`AcIpcDisp` so that the reply file (which `AcIpcInv`, hence `AcIpcDisp`, imports) can use the send in the timeout fault.

No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcSendTop
import Fl4ProofsA64.P4.AcIpcMsg
import Fl4ProofsA64.P4.AcIpcRecv

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ σ' σ'' : State Z}

/-- The message transfer, with the fault message `FT`. -/
def xferG (FT : Badge → ObjRef → ObjRef → Option ObjRef → SMonad Z Unit) (sender : ObjRef) (ep : Option ObjRef)
    (badge : Badge) (grant : Bool) (receiver : ObjRef) : SMonad Z Unit := do
  let recvBuffer ← lookupIpcBuffer true receiver
  let fault ← threadGet Tcb.tcbFault sender
  match fault with
  | none => do
    let sendBuffer ← lookupIpcBuffer false sender
    doNormalTransfer sender sendBuffer ep badge grant receiver recvBuffer
  | some _f => FT badge sender receiver recvBuffer

/-- `fl4SendIpc` / `sendIpc` (their text, with the fault message `FT`). -/
def sendG (FT : Badge → ObjRef → ObjRef → Option ObjRef → SMonad Z Unit)
    (block call : Bool) (badge : Badge) (canGrant canGrantReply canDonate : Bool)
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
    xferG FT thread (some epptr) badge canGrant dest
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

theorem fl4SendIpc_eqG : (fl4SendIpc : _ → _ → _ → _ → _ → _ → _ → _ → SMonad Z Unit) = sendG fl4DoFaultTransfer := rfl

theorem sendIpc_eqG : (sendIpc : _ → _ → _ → _ → _ → _ → _ → _ → SMonad Z Unit) = sendG doFaultTransfer := rfl

/-- A fault message writes only the receiver's registers and buffer, after scheduler-neutral steps. -/
def FaultXfer (FT : Badge → ObjRef → ObjRef → Option ObjRef → SMonad Z Unit) : Prop :=
  ∀ {σ : State Z} {badge : Badge} {sender recv : ObjRef} {buf : Option ObjRef} {B : Set ObjRef} {x : Unit × State Z},
    (∀ b, buf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B) →
    x ∈ ((FT badge sender recv buf : SMonad Z Unit) σ).1 → ∃ σ1, FrameC σ σ1 ∧ XferA recv B σ1 x.2

theorem faultXfer_fl4 : FaultXfer (Z := Z) fl4DoFaultTransfer := fun hb h => fl4DoFaultTransfer_xfer hb h

theorem faultXfer_l4v : FaultXfer (Z := Z) doFaultTransfer := fun hb h => doFaultTransfer_xfer hb h

end

end Fl4ProofsA64.P4
