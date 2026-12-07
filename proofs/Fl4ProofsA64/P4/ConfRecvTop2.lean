/-
P4 (DESIGN.md §9), confidentiality **C3c, the stitched `receiveIpc` with the Inactive arms** (wave 2, line 1): the receive tops of
`ConfRecvTop` without the premises `senderIsCall = false` and the Grant condition of a Call, by the arms of `P4/ConfRecvNoGrant`.
Scope premises as in `ConfRecvTop` (no donation, registers only, `Unbound p`, a free Reply object; the Reply-cap receive is
blocking and takes a Call). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfRecvNoGrant
import Fl4ProofsA64.P4.ConfTop2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- The covered branches of `receiveIpc p (endpointCap e …) block nullCap`: any waiting sender (plain or Call). -/
def RecvPre2 (aag : PASA L) (p e : ObjRef) (block : Bool) (σ : State Unit) : Prop :=
  (∃ i : ObjRef × Fl4SpecA64.SenderPayload, SendHead p e i.1 i.2 σ ∧ EpPeer aag i.1 e) ∨
  ((block = true ∧ EpWaitPre aag p e σ ∧ NoSender e σ ∧ Unbound p σ) ∨
    (block = false ∧ (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoSender e σ ∧ Unbound p σ))

/-- **`receiveIpc` (no Reply cap), stitched, any waiting sender: respects reads.** -/
theorem receiveIpc_reads_respects2 (aag : PASA L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef)
    (he : aag.canRead e) :
    ReadsRespects aag l (RecvPre2 aag p e block) (receiveIpc p (.endpointCap e badge R) block .nullCap : SMonad Unit Unit) := by
  have hpart : ReadsRespects aag l
      (fun σ : State Unit => ∃ i : ObjRef × Fl4SpecA64.SenderPayload, SendHead p e i.1 i.2 σ ∧ EpPeer aag i.1 e)
      (receiveIpc p (.endpointCap e badge R) block .nullCap : SMonad Unit Unit) := by
    refine ReadsRespects.ex (P := fun (i : ObjRef × Fl4SpecA64.SenderPayload) σ => SendHead p e i.1 i.2 σ ∧ EpPeer aag i.1 e)
      (fun i => ?_) ?_
    · by_cases hd : aag.canRead i.1
      · rintro s t hI hA ⟨hs, -⟩ ⟨ht, -⟩ x hx y hy
        cases hc : i.2.senderIsCall
        · exact receiveIpc_plain_reads_respects aag l p e i.1 i.2 hd hc badge R block s t hI hA hs ht x hx y hy
        · exact receiveIpc_call_null_reads_respects aag l p e i.1 i.2 hd hc badge R block s t hI hA hs ht x hx y hy
      · intro s t hI hA hs; exact (hd (hs.2.read he)).elim
    · rintro s t hI hA i j ⟨hs, ps⟩ ⟨ht, -⟩
      exact sender_unique he hI hA hs ht ps
  have hnop : ReadsRespects aag l
      (fun σ : State Unit => (block = true ∧ EpWaitPre aag p e σ ∧ NoSender e σ ∧ Unbound p σ) ∨
        (block = false ∧ (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoSender e σ ∧ Unbound p σ))
      (receiveIpc p (.endpointCap e badge R) block .nullCap : SMonad Unit Unit) := by
    cases block
    · refine (receiveIpc_noSender_nb_reads_respects aag l p e badge R).of_agree ?_ (fun _ _ => rfl)
      rintro σ (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact h
    · refine (receiveIpc_noSender_reads_respects aag l p e badge R).of_agree ?_ (fun _ _ => rfl)
      rintro σ (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h (by decide)
  have hhs : ∀ σ : State Unit, (∃ i : ObjRef × Fl4SpecA64.SenderPayload, SendHead p e i.1 i.2 σ ∧ EpPeer aag i.1 e) →
      HasSend e σ := by
    rintro σ ⟨i, h, -⟩; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩
  have hns : ∀ σ : State Unit, ((block = true ∧ EpWaitPre aag p e σ ∧ NoSender e σ ∧ Unbound p σ) ∨
        (block = false ∧ (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoSender e σ ∧ Unbound p σ)) →
      NoSender e σ := fun σ h => h.elim (fun h => h.2.2.1) (fun h => h.2.2.2.1)
  exact hpart.or hnop (fun s t hI hA hs ht => hasSend_not_noSender he hI hA (hhs s hs) (hns t ht))
    (fun s t hI hA hs ht => noSender_not_hasSend he hI hA (hns s hs) (hhs t ht))

/-- The covered branches of `receiveIpc p (endpointCap e …) true (replyCap r m)`: a waiting Call, with or without Grant. -/
def RecvReplyPre2 (aag : PASA L) (p e r : ObjRef) (σ : State Unit) : Prop :=
  (∃ i : ObjRef × Fl4SpecA64.SenderPayload, CallWait p e i.1 r i.2 σ ∧ i.2.senderIsCall = true ∧ EpPeer aag i.1 e) ∨
  (EpWaitReplyPre aag p e r σ ∧ NoSender e σ ∧ Unbound p σ ∧ ReplyFree r σ)

/-- **`receiveIpc` with a Reply cap (blocking), stitched, a Call with or without Grant: respects reads.** -/
theorem receiveIpc_reply_reads_respects2 (aag : PASA L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef)
    (he : aag.canRead e) :
    ReadsRespects aag l (RecvReplyPre2 aag p e r)
      (receiveIpc p (.endpointCap e badge R) true (.replyCap r m) : SMonad Unit Unit) := by
  have hpart : ReadsRespects aag l
      (fun σ : State Unit => ∃ i : ObjRef × Fl4SpecA64.SenderPayload, CallWait p e i.1 r i.2 σ ∧ i.2.senderIsCall = true ∧
        EpPeer aag i.1 e)
      (receiveIpc p (.endpointCap e badge R) true (.replyCap r m) : SMonad Unit Unit) := by
    refine ReadsRespects.ex (P := fun (i : ObjRef × Fl4SpecA64.SenderPayload) σ =>
      CallWait p e i.1 r i.2 σ ∧ i.2.senderIsCall = true ∧ EpPeer aag i.1 e) (fun i => ?_) ?_
    · by_cases hd : aag.canRead i.1
      · rintro s t hI hA ⟨hs, hc, -⟩ ⟨ht, -, -⟩ x hx y hy
        cases hg : i.2.senderCanGrant <;> cases hgr : i.2.senderCanGrantReply
        · exact receiveIpc_call_nogrant_reads_respects aag l p e i.1 r i.2 hd hc ⟨hg, hgr⟩ badge R m true s t hI hA hs ht x hx y hy
        · exact receiveIpc_call_reads_respects aag l p e i.1 r i.2 hd hc (Or.inr hgr) badge R m true s t hI hA hs ht x hx y hy
        · exact receiveIpc_call_reads_respects aag l p e i.1 r i.2 hd hc (Or.inl hg) badge R m true s t hI hA hs ht x hx y hy
        · exact receiveIpc_call_reads_respects aag l p e i.1 r i.2 hd hc (Or.inl hg) badge R m true s t hI hA hs ht x hx y hy
      · intro s t hI hA hs; exact (hd (hs.2.2.read he)).elim
    · rintro s t hI hA i j ⟨hs, -, ps⟩ ⟨ht, -, -⟩
      exact sender_unique he hI hA hs.toSendHead ht.toSendHead ps
  have hnop := receiveIpc_noSender_reply_reads_respects (Z := Unit) aag l p e r badge R (rc := .replyCap r m) ⟨m, rfl⟩
  have hhs : ∀ σ : State Unit, (∃ i : ObjRef × Fl4SpecA64.SenderPayload, CallWait p e i.1 r i.2 σ ∧ i.2.senderIsCall = true ∧
      EpPeer aag i.1 e) → HasSend e σ := by
    rintro σ ⟨i, h, -⟩; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩
  exact hpart.or hnop (fun s t hI hA hs ht => hasSend_not_noSender he hI hA (hhs s hs) ht.2.1)
    (fun s t hI hA hs ht => noSender_not_hasSend he hI hA hs.2.1 (hhs t ht))

theorem receiveIpc_inv_reads_respects2 (aag : PASA L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef)
    (hown : aag.objAbs p = aag.subject) (hr : Rights.allowRead ∈ R) :
    ReadsRespects aag l (fun σ => EpCapPre aag p e R σ ∧ RecvPre2 aag p e block σ)
      (receiveIpc p (.endpointCap e badge R) block .nullCap : SMonad Unit Unit) := by
  intro s t hI hA ⟨cs, ps⟩ ⟨ct, pt⟩ x hx y hy
  exact receiveIpc_reads_respects2 aag l block badge R p e (cs.canRead_ep hown (Or.inr hr)) s t hI hA ps pt x hx y hy

theorem receiveIpc_reply_inv_reads_respects2 (aag : PASA L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef)
    (hown : aag.objAbs p = aag.subject) (hr : Rights.allowRead ∈ R) :
    ReadsRespects aag l (fun σ => EpCapPre aag p e R σ ∧ RecvReplyPre2 aag p e r σ)
      (receiveIpc p (.endpointCap e badge R) true (.replyCap r m) : SMonad Unit Unit) := by
  intro s t hI hA ⟨cs, ps⟩ ⟨ct, pt⟩ x hx y hy
  exact receiveIpc_reply_reads_respects2 aag l badge R m p e r (cs.canRead_ep hown (Or.inr hr)) s t hI hA ps pt x hx y hy

end

end Fl4ProofsA64.P4
