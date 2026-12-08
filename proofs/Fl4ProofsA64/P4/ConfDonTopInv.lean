/-
P4 (DESIGN.md §9), confidentiality **C3d, the donating tops from invariants**: the `_inv` forms of `sendIpc_don_reads_respects`,
`receiveIpc_don_reads_respects` and `receiveIpc_reply_don_reads_respects`. As in `ConfTopInv`, `canRead p` and `canRead e` are not
premises (`EpCapPre`, the right `hw` / `hr` and `hown` give them) and no policy edge is assumed: the `EpPeer` of the partner comes from
`PasRefined` (`recv_peer`, `send_peer`, here `sendG_peer` for a sender that owns a scheduling context).
The scope preconditions are those of the heads (`NoSwitch`, non-sporadic context; the reply stack may be non-empty, `FreshStack` is removed; see `ConfDonate`). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfTopInv
import Fl4ProofsA64.P4.ConfSendDonTop
import Fl4ProofsA64.P4.ConfRecvDonTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- A waiting sender with any scheduling-context field has the `syncSend` edge to the endpoint. -/
theorem sendG_peer {aag : PASA L} {σ : State Z} (hp : PasRefined aag σ) {p e d : ObjRef} {pl : SenderPayload} {sco : Option ObjRef}
    (h : SendHeadG p e d pl sco σ) : EpPeer aag d e := by
  obtain ⟨-, xs, -, hks, -⟩ := h.xfer
  exact EpPeer.of_blocked hp hks (q := .sendEP []) (by rw [(h.sender xs hks).1]; exact ⟨_, rfl⟩)

/-! ### Send -/

def PartnerPreDI (p e : ObjRef) (call cg cgr : Bool) (σ : State Z) : Prop :=
  match call, (cg || cgr) with
  | false, _ => ∃ i : ObjRef × ObjRef, DonHead p e i.1 cg i.2 σ
  | true, true => ∃ i : ObjRef × ObjRef × ObjRef, DonCallHead p e i.1 i.2.1 cg i.2.2 σ
  | true, false => (∃ d, RecvHead p e d false none σ) ∨ ∃ i : ObjRef × ObjRef, CallHead p e i.1 i.2 false σ

def SendDonPreI (p e : ObjRef) (block call cg cgr : Bool) (σ : State Z) : Prop :=
  PartnerPreDI p e call cg cgr σ ∨
  ((block = true ∧ NoReceiver e σ) ∨ (block = false ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoReceiver e σ))

theorem partnerPreD_of_I {aag : PASA L} {σ : State Z} (hp : PasRefined aag σ) {p e : ObjRef} (hrd : aag.canRead p)
    {call cg cgr : Bool} (h : PartnerPreDI p e call cg cgr σ) : PartnerPreD aag p e call cg cgr σ := by
  have a : ∀ g, (∃ d, RecvHead p e d g none σ) → PartA aag p e g σ := fun g ⟨d, h⟩ => ⟨d, h, recv_peer hp h⟩
  have b : ∀ g, (∃ i : ObjRef × ObjRef, CallHead p e i.1 i.2 g σ) → PartB aag p e g σ :=
    fun g ⟨i, h⟩ => ⟨i, h, recv_peer hp h.toRecvHead⟩
  have c : ∀ g, (∃ i : ObjRef × ObjRef, DonHead p e i.1 g i.2 σ) → PartDon aag p e g σ :=
    fun g ⟨i, h⟩ => ⟨i, h, recv_peer hp h.toRecvHead⟩
  have d : ∀ g, (∃ i : ObjRef × ObjRef × ObjRef, DonCallHead p e i.1 i.2.1 g i.2.2 σ) → PartCallDon aag p e g σ :=
    fun g ⟨i, h⟩ => ⟨i, h, recv_peer hp h.toRecvHead, by
      obtain ⟨-, xs, -, hks, -⟩ := h.xfer
      exact hp.canRead_sc hks (h.owns xs hks) hrd⟩
  cases call <;> cases cg <;> cases cgr <;> simp only [PartnerPreD, PartnerPreDI, Bool.false_or, Bool.true_or, Bool.or_false] at h ⊢ <;>
    first | exact c _ h | exact d _ h | exact h.imp (a _) (b _)

theorem sendDonPre_of_I {aag : PASA L} {σ : State Z} {p e : ObjRef} {R : CapRights} (c : EpCapPre aag p e R σ)
    (hrd : aag.canRead p) (hw : Rights.allowWrite ∈ R) {block call cg cgr : Bool} (h : SendDonPreI p e block call cg cgr σ) :
    SendDonPre aag p e block call cg cgr σ :=
  h.imp (partnerPreD_of_I c.refined hrd) (fun h => h.imp (fun ⟨hb, hn⟩ => ⟨hb, c.waitPre (Or.inl hw), hn⟩) id)

/-- **`sendIpc` with `canDonate = true`, stitched, from invariants.** -/
theorem sendIpc_don_inv_reads_respects (aag : PASA L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (R : CapRights) (hown : aag.objAbs p = aag.subject) (hw : Rights.allowWrite ∈ R) :
    ReadsRespects aag l (fun σ => EpCapPre aag p e R σ ∧ SendDonPreI p e block call cg cgr σ)
      (sendIpc (Z := Z) block call badge cg cgr true p e) := by
  intro s t hI hA ⟨cs, ps⟩ ⟨ct, pt⟩ x hx y hy
  exact sendIpc_don_reads_respects aag l block call badge cg cgr p e (canRead_subject hown) (cs.canRead_ep hown (Or.inl hw))
    s t hI hA (sendDonPre_of_I cs (canRead_subject hown) hw ps) (sendDonPre_of_I ct (canRead_subject hown) hw pt) x hx y hy

/-! ### Receive -/

def RecvPreDI (p e : ObjRef) (block : Bool) (σ : State Z) : Prop :=
  (((∃ i : ObjRef × Fl4SpecA64.SenderPayload, SendHead p e i.1 i.2 σ) ∨
      (∃ i : ObjRef × Fl4SpecA64.SenderPayload × ObjRef, RecvScHead p e i.1 i.2.1 i.2.2 σ)) ∨
    ((block = true ∧ NoSender e σ ∧ NtfnQuiet p σ) ∨
      (block = false ∧ (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoSender e σ ∧
        NtfnQuiet p σ))) ∨
  ∃ n, BoundActive p e n σ

theorem recvPreD_of_I {aag : PASA L} {σ : State Z} {p e : ObjRef} {R : CapRights} (c : EpCapPre aag p e R σ)
    (hr : Rights.allowRead ∈ R) {block : Bool} (h : RecvPreDI p e block σ) : RecvPreD aag p e block σ := by
  rcases h with ((⟨i, hs⟩ | ⟨i, hs⟩) | ⟨hb, hn, hq⟩ | hnb) | ⟨n, hb⟩
  · exact Or.inl (Or.inl (Or.inl ⟨i, hs, send_peer c.refined hs⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨i, hs, sendG_peer c.refined hs.toSendHeadG⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨hb, c.waitPre (Or.inr hr), hn, hq⟩))
  · exact Or.inl (Or.inr (Or.inr hnb))
  · exact Or.inr ⟨n, hb, boundEdge_of_refined c.refined hb⟩

theorem receiveIpc_don_inv_reads_respects (aag : PASA L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef)
    (hown : aag.objAbs p = aag.subject) (hr : Rights.allowRead ∈ R) :
    ReadsRespects aag l (fun σ => EpCapPre aag p e R σ ∧ RecvPreDI p e block σ)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) block .nullCap : SMonad Z Unit) := by
  intro s t hI hA ⟨cs, ps⟩ ⟨ct, pt⟩ x hx y hy
  exact receiveIpc_don_reads_respects aag l block badge R p e hown (cs.canRead_ep hown (Or.inr hr)) s t hI hA
    (recvPreD_of_I cs hr ps) (recvPreD_of_I ct hr pt) x hx y hy

def RecvReplyPreDI (p e r : ObjRef) (σ : State Z) : Prop :=
  (((∃ i : ObjRef × Fl4SpecA64.SenderPayload, CallWait p e i.1 r i.2 σ ∧ i.2.senderIsCall = true) ∨
      (∃ i : ObjRef × Fl4SpecA64.SenderPayload × ObjRef, DonRecvCall p e i.1 r i.2.1 i.2.2 σ)) ∨
    (NoSender e σ ∧ NtfnQuiet p σ ∧ ReplyFree r σ ∧ ∃ y, σ.kheap r = some (.reply y))) ∨
  ∃ n, BoundActive p e n σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none

theorem recvReplyPreD_of_I {aag : PASA L} {σ : State Z} {p e r : ObjRef} {R : CapRights} (c : EpCapPre aag p e R σ)
    (hown : aag.objAbs p = aag.subject) (hr : Rights.allowRead ∈ R) (h : RecvReplyPreDI p e r σ) : RecvReplyPreD aag p e r σ := by
  rcases h with ((⟨i, hs, hc⟩ | ⟨i, hs⟩) | ⟨hn, hq, hf, y, hy⟩) | ⟨n, hb, hrep⟩
  · exact Or.inl (Or.inl (Or.inl ⟨i, hs, hc, send_peer c.refined hs.toSendHeadG⟩))
  · have pe := sendG_peer c.refined hs.toSendHeadG
    obtain ⟨-, xs, -, hks, -⟩ := hs.xfer
    exact Or.inl (Or.inl (Or.inr ⟨i, hs, pe, c.refined.canRead_sc hks (hs.sender xs hks).2 (pe.read (c.canRead_ep hown (Or.inr hr)))⟩))
  · exact Or.inl (Or.inr ⟨⟨c.waitPre (Or.inr hr), y, hy⟩, hn, hq, hf⟩)
  · exact Or.inr ⟨n, ⟨hb, boundEdge_of_refined c.refined hb⟩, hrep⟩

theorem receiveIpc_reply_don_inv_reads_respects (aag : PASA L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef)
    (hown : aag.objAbs p = aag.subject) (hr : Rights.allowRead ∈ R) :
    ReadsRespects aag l (fun σ => EpCapPre aag p e R σ ∧ RecvReplyPreDI p e r σ)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) true (.replyCap r m) : SMonad Z Unit) := by
  intro s t hI hA ⟨cs, ps⟩ ⟨ct, pt⟩ x hx y hy
  exact receiveIpc_reply_don_reads_respects aag l badge R m p e r hown (cs.canRead_ep hown (Or.inr hr)) s t hI hA
    (recvReplyPreD_of_I cs hown hr ps) (recvReplyPreD_of_I ct hown hr pt) x hx y hy

end

end Fl4ProofsA64.P4
