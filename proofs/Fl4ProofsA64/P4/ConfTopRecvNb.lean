/-
P4 (DESIGN.md §9), confidentiality **C6-2: the non-blocking receive with a Reply cap** (`NBRecv` = `handleRecv false true`), the last of the eleven syscalls.

`receiveIpc p (endpointCap e …) false (replyCap r m)`: a waiting Call, or no sender with a free Reply object (the non-blocking receive fails: `doNbrecvFailedTransfer`, a register write of the
receiver; `ConfIpcNoPartner`), or an active bound notification. The blocking stitch of `ConfRecvTop` with the blocking flag a parameter (the waiting-Call branch lemmas are already generic in it).
`RecvReplyPreIb b` is the receive's state shape per flag. No new premise beyond `ConfRecvTop`'s (`NtfnQuiet`, `ReplyFree`, no scheduling contexts). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfTopInv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- **`receiveIpc` with a free Reply object, with no sender, non-blocking, respects reads.** -/
theorem receiveIpc_noSender_reply_nb_reads_respects (aag : PASA L) (l : L) (p e r : ObjRef) (badge : Badge) (R : CapRights)
    {rc : Cap} (hrc : ∃ m, rc = .replyCap r m) :
    ReadsRespects aag l (fun σ : State Z => (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoSender e σ ∧
        NtfnQuiet p σ ∧ ReplyFree r σ ∧ ∃ y, σ.kheap r = some (.reply y)) (receiveIpc p (.endpointCap e badge R) false rc) := by
  obtain ⟨m, rfl⟩ := hrc
  refine (receiveIpcBlocked_nb_reads_respects aag l p e (some r)).of_agree (fun _ h => h.1) fun σ h => ?_
  obtain ⟨⟨x, hx⟩, ⟨q, hq⟩, hs, hu, hf, y, hy⟩ := h
  rw [receiveIpc_eq_after_reply hu hx hq (by rw [← hf y hy]; exact getReplyTcb_eq hy)]
  rcases hs q hq with rfl | ⟨ts, rfl⟩ <;> rfl

/-- The waiting-Call branch, for either blocking flag. -/
theorem recvCallPartner_rr_b (aag : PASA L) (l : L) (block : Bool) (badge : Badge) (R m : CapRights) (p e r : ObjRef) (he : aag.canRead e) :
    ReadsRespects aag l (RecvCallPartner aag p e r)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) block (.replyCap r m) : SMonad Z Unit) := by
  refine ReadsRespects.ex (P := fun (i : ObjRef × Fl4SpecA64.SenderPayload) σ =>
    CallWait p e i.1 r i.2 σ ∧ i.2.senderIsCall = true ∧ EpPeer aag i.1 e) (fun i => ?_) ?_
  · by_cases hd : aag.canRead i.1
    · rintro s t hI hA ⟨hs, hc, -⟩ ⟨ht, -, -⟩ x hx y hy
      cases hg : i.2.senderCanGrant <;> cases hgr : i.2.senderCanGrantReply
      · exact receiveIpc_call_nogrant_reads_respects aag l p e i.1 r i.2 hd hc ⟨hg, hgr⟩ badge R m block s t hI hA hs ht x hx y hy
      · exact receiveIpc_call_reads_respects aag l p e i.1 r i.2 hd hc (Or.inr hgr) badge R m block s t hI hA hs ht x hx y hy
      · exact receiveIpc_call_reads_respects aag l p e i.1 r i.2 hd hc (Or.inl hg) badge R m block s t hI hA hs ht x hx y hy
      · exact receiveIpc_call_reads_respects aag l p e i.1 r i.2 hd hc (Or.inl hg) badge R m block s t hI hA hs ht x hx y hy
    · intro s t hI hA hs; exact (hd (hs.2.2.read he)).elim
  · rintro s t hI hA i j ⟨hs, -, ps⟩ ⟨ht, -, -⟩
    exact sender_unique he hI hA hs.toSendHeadG ht.toSendHeadG ps

/-- No sender, a free Reply object: the non-blocking receive fails. -/
def NbIdle (p e r : ObjRef) (σ : State Z) : Prop := (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoSender e σ ∧
  NtfnQuiet p σ ∧ ReplyFree r σ ∧ ∃ y, σ.kheap r = some (.reply y)

/-- The covered branches of `receiveIpc p (endpointCap e …) false (replyCap r m)`. -/
def RecvReplyNbPre (aag : PASA L) (p e r : ObjRef) (σ : State Z) : Prop :=
  (RecvCallPartner aag p e r σ ∨ NbIdle p e r σ) ∨ ∃ n, BoundPre aag p e n σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none

/-- **`receiveIpc` with a Reply cap, non-blocking, stitched: respects reads.** -/
theorem receiveIpc_reply_nb_reads_respects (aag : PASA L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef)
    (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) :
    ReadsRespects aag l (RecvReplyNbPre aag p e r)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) false (.replyCap r m) : SMonad Z Unit) := by
  have hnop := receiveIpc_noSender_reply_nb_reads_respects (Z := Z) aag l p e r badge R (rc := .replyCap r m) ⟨m, rfl⟩
  have hpn := (recvCallPartner_rr_b aag l false badge R m p e r he).or hnop
    (fun s t hI hA hs ht => hasSend_not_noSender he hI hA (recvCallPartner_hasSend hs) ht.2.2.1)
    (fun s t hI hA hs ht => noSender_not_hasSend he hI hA hs.2.2.1 (recvCallPartner_hasSend ht))
  have hp := canRead_subject hown
  have hbd : ReadsRespects aag l (fun σ : State Z => ∃ n, BoundPre aag p e n σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) false (.replyCap r m) : SMonad Z Unit) := by
    refine ReadsRespects.ex (P := fun n σ => BoundPre aag p e n σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none) (fun n => ?_) ?_
    · rintro s t hI hA ⟨⟨hs, hed⟩, hrs⟩ ⟨⟨ht, -⟩, hrt⟩ x hx y hy
      exact receiveIpc_bound_reply_reads_respects aag l p e n r (hed.canRead hown) badge R m false s t hI hA ⟨hs, hrs⟩ ⟨ht, hrt⟩ x hx y hy
    · rintro s t hI hA n n' ⟨⟨hs, -⟩, -⟩ ⟨⟨ht, -⟩, -⟩
      exact bound_unique hp hI hA hs ht
  have unb : ∀ σ : State Z, (RecvCallPartner aag p e r σ ∨ NbIdle p e r σ) → QuietTcb p σ := by
    rintro σ (h | ⟨hx, -, -, hu, -⟩)
    · exact recvCallPartner_quiet h
    · exact ⟨hx, hu⟩
  exact hpn.or hbd
    (fun s t hI hA hs hb => by obtain ⟨n, ht, -⟩ := hb; exact quiet_not_bound hown hI hA (unb s hs) ht)
    (fun s t hI hA hb ht => by obtain ⟨n, hs, -⟩ := hb; exact bound_not_quiet hown hI hA hs (unb t ht))

/-- `RecvReplyNbPre` without the edges. -/
def RecvReplyNbPreI (p e r : ObjRef) (σ : State Z) : Prop :=
  ((∃ i : ObjRef × Fl4SpecA64.SenderPayload, CallWait p e i.1 r i.2 σ ∧ i.2.senderIsCall = true) ∨ NbIdle p e r σ) ∨
  ∃ n, BoundActive p e n σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none

theorem recvReplyNbPre_of_I {aag : PASA L} {σ : State Z} {p e r : ObjRef} {R : CapRights} (c : EpCapPre aag p e R σ)
    (h : RecvReplyNbPreI p e r σ) : RecvReplyNbPre aag p e r σ := by
  rcases h with (⟨i, hs, hc⟩ | h) | ⟨n, hb, hrep⟩
  · exact Or.inl (Or.inl ⟨i, hs, hc, send_peer c.refined hs.toSendHeadG⟩)
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨n, ⟨hb, boundEdge_of_refined c.refined hb⟩, hrep⟩

theorem receiveIpc_reply_nb_inv_reads_respects (aag : PASA L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef)
    (hown : aag.objAbs p = aag.subject) (hr : Rights.allowRead ∈ R) :
    ReadsRespects aag l (fun σ => EpCapPre aag p e R σ ∧ RecvReplyNbPreI p e r σ)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) false (.replyCap r m) : SMonad Z Unit) := by
  intro s t hI hA ⟨cs, ps⟩ ⟨ct, pt⟩ x hx y hy
  exact receiveIpc_reply_nb_reads_respects aag l badge R m p e r hown (cs.canRead_ep hown (Or.inr hr)) s t hI hA
    (recvReplyNbPre_of_I cs ps) (recvReplyNbPre_of_I ct pt) x hx y hy

/-- The Reply-cap receive's state shape, per blocking flag. -/
def RecvReplyPreIb (b : Bool) (p e r : ObjRef) (σ : State Z) : Prop :=
  (b = true → RecvReplyPreI p e r σ) ∧ (b = false → RecvReplyNbPreI p e r σ)

end

end Fl4ProofsA64.P4
