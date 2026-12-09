/-
P4 (DESIGN.md §9), confidentiality **C3d, the composed syscalls** `ReplyRecv` and `NBSendRecv` at the IPC level: the first invocation
(`doReplyTransfer` for a Reply cap, `sendIpc` non-blocking for an endpoint cap), then `receiveIpc` with a Reply cap on the thread's endpoint.
`ReadsRespects.seq` chains two `reads_respects` operations: its precondition is the first one's together with "the second one's precondition
holds after every outcome of the first", stated **per state** (`ReplyRecvPre`, `NbSendRecvPre`). (An earlier version took that as a hypothesis
quantified over all states, which `ReplyPre` does not constrain and which is false for some states: vacuous. Removed.)

**Scope precondition ([S], the second conjunct of `ReplyRecvPre` / `NbSendRecvPre`)**: the receive's precondition (`RecvReplyPreD`: the
waiting-Call branches, the thread's own endpoint wait, its notification and the free Reply object) holds after the first invocation. The
first invocation writes only the caller, the Reply object, the context and the dequeued receiver; the receive's precondition names the
endpoint, the thread itself and the Reply object it will link. It is **not derived here**: it is the frame lemma of the syscall layer (C3i,
with the cap lookups `handleInvocation` / `handleRecv`). It is satisfiable (`ConfWitReplyRecv`). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfReplyTop
import Fl4ProofsA64.P4.ConfSendDonTop
import Fl4ProofsA64.P4.ConfRecvDonTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- **Sequencing**: `reads_respects` of `f ; g` from that of `f` and `g`. The precondition is that of `f` together with "every state `f`
can reach satisfies `g`'s precondition" (a per-state fact, not a universally quantified frame hypothesis). -/
theorem ReadsRespects.seq {β : Type} {aag : PASA L} {l : L} {P Q : State Unit → Prop} {f : NonDet (State Unit) Unit}
    {g : NonDet (State Unit) β} (hf : ReadsRespects aag l P f) (hg : ReadsRespects aag l Q g) :
    ReadsRespects aag l (fun s => P s ∧ ∀ x ∈ (f s).1, Q x.2) (f >>= fun _ => g) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨a, ha, hxa⟩ := bind_mem hx
  obtain ⟨b, hb, hyb⟩ := bind_mem hy
  have H := hf s t hI hA hs.1 ht.1 a ha b hb
  exact hg a.2 b.2 H.2.1 H.2.2 (hs.2 a ha) (ht.2 b hb) x hxa y hyb

/-- The precondition of `ReplyRecv`: the Reply is covered, and **in this state** the receive's precondition holds after every outcome of the Reply. -/
def ReplyRecvPre (aag : PASA L) (p r e r' : ObjRef) (g : Bool) (σ : State Unit) : Prop :=
  ReplyPre aag p r g σ ∧ ∀ x ∈ (doReplyTransfer p r g σ).1, RecvReplyPreD aag p e r' x.2

/-- **`ReplyRecv`** (IPC level): the Reply, then the receive with a Reply cap. -/
theorem replyRecv_reads_respects (aag : PASA L) (l : L) (p r e r' : ObjRef) (g : Bool) (badge : Badge) (R m : CapRights)
    (hp : aag.canRead p) (hr : aag.canRead r) (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) :
    ReadsRespects aag l (ReplyRecvPre aag p r e r' g)
      ((doReplyTransfer p r g : SMonad Unit Unit) >>= fun _ =>
        (receiveIpc p (.endpointCap e badge R) true (.replyCap r' m) : SMonad Unit Unit)) :=
  (doReplyTransfer_reads_respects aag l p r g hp hr).seq (receiveIpc_reply_don_reads_respects aag l badge R m p e r' hown he)

/-- The precondition of `NBSendRecv`. -/
def NbSendRecvPre (aag : PASA L) (p e e' r' : ObjRef) (badge' : Badge) (cg cgr : Bool) (σ : State Unit) : Prop :=
  SendDonPre aag p e' false false cg cgr σ ∧ ∀ x ∈ (sendIpc false false badge' cg cgr true p e' σ).1, RecvReplyPreD aag p e r' x.2

/-- **`NBSendRecv`** (IPC level): a non-blocking Send on `e'`, then the receive with a Reply cap on `e`. -/
theorem nbSendRecv_reads_respects (aag : PASA L) (l : L) (p e e' r' : ObjRef) (badge badge' : Badge) (cg cgr : Bool) (R m : CapRights)
    (hp : aag.canRead p) (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) (he' : aag.canRead e') :
    ReadsRespects aag l (NbSendRecvPre aag p e e' r' badge' cg cgr)
      ((sendIpc false false badge' cg cgr true p e' : SMonad Unit Unit) >>= fun _ =>
        (receiveIpc p (.endpointCap e badge R) true (.replyCap r' m) : SMonad Unit Unit)) :=
  (sendIpc_don_reads_respects aag l false false badge' cg cgr p e' hp he').seq
    (receiveIpc_reply_don_reads_respects aag l badge R m p e r' hown he)

end

end Fl4ProofsA64.P4
