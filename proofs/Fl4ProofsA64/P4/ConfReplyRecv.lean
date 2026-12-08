/-
P4 (DESIGN.md §9), confidentiality **C3d, the composed syscalls** `ReplyRecv` and `NBSendRecv` at the IPC level: the first invocation
(`doReplyTransfer` for a Reply cap, `sendIpc` non-blocking for an endpoint cap), then `receiveIpc` with a Reply cap on the thread's endpoint.
`ReadsRespects.seq` chains two `reads_respects` operations when the second one's precondition holds after the first (`hQ`).

**Scope precondition ([S], the named hypothesis `hQ`)**: the receive's precondition (`RecvReplyPreD`: the waiting-Call branches, the thread's
own endpoint wait, its notification and the free Reply object) holds in every state the first invocation reaches. The first invocation
writes only the caller, the Reply object, the context and the dequeued receiver; the receive's precondition names the endpoint, the thread
itself and the Reply object it will link. It is **not proved here**: it is the frame lemma of the syscall layer (C3i, with the cap lookups
`handleInvocation` / `handleRecv`). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfReplyTop
import Fl4ProofsA64.P4.ConfSendDonTop
import Fl4ProofsA64.P4.ConfRecvDonTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- **Sequencing**: `reads_respects` of `f ; g` from that of `f` and `g` and the transfer of the second precondition. -/
theorem ReadsRespects.seq {β : Type} {aag : PASA L} {l : L} {P Q : State Unit → Prop} {f : NonDet (State Unit) Unit}
    {g : NonDet (State Unit) β} (hf : ReadsRespects aag l P f) (hg : ReadsRespects aag l Q g)
    (hQ : ∀ s x, P s → x ∈ (f s).1 → Q x.2) :
    ReadsRespects aag l P (f >>= fun _ => g) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨a, ha, hxa⟩ := bind_mem hx
  obtain ⟨b, hb, hyb⟩ := bind_mem hy
  have H := hf s t hI hA hs ht a ha b hb
  exact hg a.2 b.2 H.2.1 H.2.2 (hQ s a hs ha) (hQ t b ht hb) x hxa y hyb

/-- **`ReplyRecv`** (IPC level): the Reply, then the receive with a Reply cap; `hQ` is the frame hypothesis (see the header). -/
theorem replyRecv_reads_respects (aag : PASA L) (l : L) (p r e r' : ObjRef) (g : Bool) (badge : Badge) (R m : CapRights)
    (hp : aag.canRead p) (hr : aag.canRead r) (hown : aag.objAbs p = aag.subject) (he : aag.canRead e)
    (hQ : ∀ s x, ReplyPre aag p r g s → x ∈ (doReplyTransfer p r g s).1 → RecvReplyPreD aag p e r' x.2) :
    ReadsRespects aag l (ReplyPre aag p r g)
      ((doReplyTransfer p r g : SMonad Unit Unit) >>= fun _ =>
        (receiveIpc p (.endpointCap e badge R) true (.replyCap r' m) : SMonad Unit Unit)) :=
  (doReplyTransfer_reads_respects aag l p r g hp hr).seq (receiveIpc_reply_don_reads_respects aag l badge R m p e r' hown he) hQ

/-- **`NBSendRecv`** (IPC level): a non-blocking Send on `e'`, then the receive with a Reply cap on `e`; `hQ` is the frame hypothesis. -/
theorem nbSendRecv_reads_respects (aag : PASA L) (l : L) (p e e' r' : ObjRef) (badge badge' : Badge) (cg cgr : Bool) (R m : CapRights)
    (hp : aag.canRead p) (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) (he' : aag.canRead e')
    (hQ : ∀ s x, SendDonPre aag p e' false false cg cgr s → x ∈ (sendIpc false false badge' cg cgr true p e' s).1 →
      RecvReplyPreD aag p e r' x.2) :
    ReadsRespects aag l (SendDonPre aag p e' false false cg cgr)
      ((sendIpc false false badge' cg cgr true p e' : SMonad Unit Unit) >>= fun _ =>
        (receiveIpc p (.endpointCap e badge R) true (.replyCap r' m) : SMonad Unit Unit)) :=
  (sendIpc_don_reads_respects aag l false false badge' cg cgr p e' hp he').seq
    (receiveIpc_reply_don_reads_respects aag l badge R m p e r' hown he) hQ

end

end Fl4ProofsA64.P4
