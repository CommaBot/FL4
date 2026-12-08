import Lean
import Fl4AcBase.ConfPolicy
import Fl4AcBase.ConfEquivValid
import Fl4ProofsA64.P4.ConfBufCopy
import Fl4ProofsA64.P4.ConfCallDonate
import Fl4ProofsA64.P4.ConfCancel
import Fl4ProofsA64.P4.ConfCancelIpc
import Fl4ProofsA64.P4.ConfCancelReply
import Fl4ProofsA64.P4.ConfCapInsert
import Fl4ProofsA64.P4.ConfCdt
import Fl4ProofsA64.P4.ConfDerive
import Fl4ProofsA64.P4.ConfDonTopInv
import Fl4ProofsA64.P4.ConfDonate
import Fl4ProofsA64.P4.ConfEquiv
import Fl4ProofsA64.P4.ConfExtraAll
import Fl4ProofsA64.P4.ConfExtraLookup
import Fl4ProofsA64.P4.ConfExtraLoop
import Fl4ProofsA64.P4.ConfExtraLoopB
import Fl4ProofsA64.P4.ConfExtraTransfer
import Fl4ProofsA64.P4.ConfFaultTransfer
import Fl4ProofsA64.P4.ConfFrame
import Fl4ProofsA64.P4.ConfFrame2
import Fl4ProofsA64.P4.ConfIpcBufRead
import Fl4ProofsA64.P4.ConfIpcInv
import Fl4ProofsA64.P4.ConfIpcNoPartner
import Fl4ProofsA64.P4.ConfIpcWait
import Fl4ProofsA64.P4.ConfLkpBase
import Fl4ProofsA64.P4.ConfLookup
import Fl4ProofsA64.P4.ConfMem
import Fl4ProofsA64.P4.ConfNoGrant
import Fl4ProofsA64.P4.ConfNtfnComplete
import Fl4ProofsA64.P4.ConfRRDet
import Fl4ProofsA64.P4.ConfRecvCore
import Fl4ProofsA64.P4.ConfRecvDonTop
import Fl4ProofsA64.P4.ConfRecvDonate
import Fl4ProofsA64.P4.ConfRecvNoGrant
import Fl4ProofsA64.P4.ConfRecvPartner
import Fl4ProofsA64.P4.ConfRecvSlots
import Fl4ProofsA64.P4.ConfRecvTop
import Fl4ProofsA64.P4.ConfRelease
import Fl4ProofsA64.P4.ConfReplyPush
import Fl4ProofsA64.P4.ConfReplyRecv
import Fl4ProofsA64.P4.ConfReplyRemove
import Fl4ProofsA64.P4.ConfReplySc
import Fl4ProofsA64.P4.ConfReplyTop
import Fl4ProofsA64.P4.ConfReplyUnlinkSc
import Fl4ProofsA64.P4.ConfReplyXfer
import Fl4ProofsA64.P4.ConfResolve
import Fl4ProofsA64.P4.ConfSc
import Fl4ProofsA64.P4.ConfSched
import Fl4ProofsA64.P4.ConfSendDonTop
import Fl4ProofsA64.P4.ConfSendDonate
import Fl4ProofsA64.P4.ConfSendPartner
import Fl4ProofsA64.P4.ConfSendTop
import Fl4ProofsA64.P4.ConfSignal
import Fl4ProofsA64.P4.ConfStep
import Fl4ProofsA64.P4.ConfSwitch
import Fl4ProofsA64.P4.ConfTopInv
import Fl4ProofsA64.P4.ConfTransfer
import Fl4ProofsA64.P4.ConfTransferBuf
import Fl4ProofsA64.P4.ConfTransferCaps
import Fl4ProofsA64.P4.ConfWait
import Fl4ProofsA64.P4.ConfWaitBlock
import Fl4ProofsA64.P4.ConfWake
import Fl4ProofsA64.P4.ConfWitBuf
import Fl4ProofsA64.P4.ConfWitCancel
import Fl4ProofsA64.P4.ConfWitDon
import Fl4ProofsA64.P4.ConfWitFam
import Fl4ProofsA64.P4.ConfWitFault
import Fl4ProofsA64.P4.ConfWitLab
import Fl4ProofsA64.P4.ConfWitOut
import Fl4ProofsA64.P4.ConfWitRefined
import Fl4ProofsA64.P4.ConfWitReply
import Fl4ProofsA64.P4.ConfWitReplySc
import Fl4ProofsA64.P4.ConfWitUnwrap
import Fl4ProofsA64.P4.ConfWitVar
import Fl4ProofsA64.P4.ConfWitWait
import Fl4ProofsA64.P4.ConfWitWake
import Fl4ProofsA64.P4.ConfWitXfer

open Lean Elab Command

/-- Every theorem declared in a `Conf*` module: its axioms must be among `propext`, `Classical.choice`, `Quot.sound`. -/
elab "#scan_conf_axioms" : command => do
  let env ← getEnv
  let ok : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut tot : Nat := 0
  let mut bad : Nat := 0
  for (n, ci) in env.constants.map₁.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if (m.toString.startsWith "Fl4ProofsA64.P4.Conf" || m.toString.startsWith "Fl4AcBase.Conf") && ci.isTheorem then
        let ax ← liftCoreM (collectAxioms n)
        tot := tot + 1
        let extra := ax.filter fun a => !ok.contains a
        if !extra.isEmpty then
          bad := bad + 1
          logInfo m!"AXIOM {n}: {extra}"
    | none => pure ()
  logInfo m!"scanned {tot} Conf theorems, {bad} with a non-standard axiom"

#scan_conf_axioms
