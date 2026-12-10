/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4, F4: the buffered fault transfer and fault reply, as top-level names**: thin
wrappers of `xibf_doIpcTransfer_rr` (the fault message of a handler `d` that has an IPC buffer `rb`, as `handle_fault` calls
`doIpcTransfer`) and `xrfb_reply_fault_rr` (the fault arm of the Reply from a replier with an IPC buffer). They are not yet inside
`xc4ft_handleFault_rr`, whose handler has no buffer (`Xc4Head.dest`). [S]: `XibfIpcPre` / `XrfbHead` of the wrapped theorems.
No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfC4FaultRrX
import Fl4Proofs.P4.ConfIpcFaultBufX
import Fl4Proofs.P4.ConfIpcReplyFaultBufX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The fault message into a handler with an IPC buffer, as `handle_fault` sends it. -/
theorem xc4ft_faultTransferBuf_rr (aag : PASX L) (l : L) (t d rb e : ObjRef) (f : Fault) (b : Badge) (R : CapRights)
    (hp : aag.canRead t) :
    ReadsRespectsX aag l (XibfIpcPre t d rb f)
      (doIpcTransfer t (some e) b (decide (Rights.allowGrant ∈ R)) d : SMonad DetExt Unit) :=
  xibf_doIpcTransfer_rr aag l t d rb f (some e) b (decide (Rights.allowGrant ∈ R)) hp

/-- The fault arm of the Reply from a replier with an IPC buffer. -/
theorem xc4ft_replyFaultBuf_rr (aag : PASX L) (l : L) (p r d sb : ObjRef) (f : Fault) (g : Bool) (hp : aag.canRead p)
    (hnw : sb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64) (hrd : ∀ a ∈ ptrRange sb msgAlignBits, aag.canRead a) :
    ReadsRespectsX aag l (XrfbHead p r d sb f) (doReplyTransfer p r g : SMonad DetExt Unit) :=
  xrfb_reply_fault_rr aag l p r d sb f g hp hnw hrd

end

end Fl4Proofs.P4

#print axioms Fl4Proofs.P4.xc4ft_faultTransferBuf_rr
#print axioms Fl4Proofs.P4.xc4ft_replyFaultBuf_rr
