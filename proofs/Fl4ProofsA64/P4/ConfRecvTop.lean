/-
P4 (DESIGN.md §9), confidentiality **C3c, the stitched `receiveIpc`** (l4v `receive_ipc_reads_respects`): the whole function, on every
state where it takes one of the branches proved so far, as `ReadsRespects` theorems. The branch is read off the endpoint, which
the caller observes (`canRead e`), so it is the same in both runs; the sender at the head of the queue is observed through its
`EpPeer` edge.

* `receiveIpc_reads_respects` (no Reply cap): any waiting sender, a plain Send or a Call (the Call's sender goes inactive:
  `P4/ConfRecvPartner`, `P4/ConfRecvNoGrant`); a blocking receive, or a non-blocking one, on an endpoint with no sender
  (`P4/ConfIpcNoPartner`).
* `receiveIpc_reply_reads_respects` (Reply cap `r`, blocking): a waiting Call, with or without Grant / GrantReply; no sender, `r` free.

**Scope preconditions** (named in the predicates, to be removed by the line named):
* the partner branch is the register-only transfer (`TransferRegsPre`) and the sender has no scheduling context. Removed by the
  full-transfer line (C3e) and the donation line (C3d).
* `NtfnQuiet p`: the receiver has no bound notification, or one that is not active, and no scheduling context on either side (`maybeReturnSc` is then a no-op). The active bound notification is a branch (`BoundPre`); the case with scheduling contexts is the donation line (C3d).
* `ReplyFree r` / `CallWait`: the Reply object is not in use; a Reply object in use is the donation / return line (C3d).
* the Reply-cap receive is blocking and takes a Call (a plain Send with a Reply cap is not covered).
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfRecvPartner
import Fl4ProofsA64.P4.ConfRecvNoGrant
import Fl4ProofsA64.P4.ConfSendTop
import Fl4ProofsA64.P4.ConfNtfnComplete

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- The endpoint at `e` has a sender at the head of its queue. -/
def HasSend (e : ObjRef) (σ : State Z) : Prop := ∃ d q, σ.kheap e = some (.endpoint (.sendEP (d :: q)))

theorem hasSend_not_noSender {aag : PASA L} {l : L} {e : ObjRef} (he : aag.canRead e) {s t : State Z}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : HasSend e s) (ht : NoSender e t) : False := by
  obtain ⟨d, q, hq⟩ := hs
  have := kheap_eq_of_obs hI hA (Or.inl he)
  rw [hq] at this
  rcases ht _ this.symm with h | ⟨ts, h⟩ <;> cases h

theorem noSender_not_hasSend {aag : PASA L} {l : L} {e : ObjRef} (he : aag.canRead e) {s t : State Z}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : NoSender e s) (ht : HasSend e t) : False := by
  obtain ⟨d, q, hq⟩ := ht
  have := kheap_eq_of_obs hI hA (Or.inl he)
  rw [hq] at this
  rcases hs _ this with h | ⟨ts, h⟩ <;> cases h

/-- The sender at the head and its payload are the same in both runs. -/
theorem sender_unique {aag : PASA L} {l : L} {p e : ObjRef} (he : aag.canRead e) {s t : State Z}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {d d' : ObjRef} {pl pl' : SenderPayload} {sco sco' : Option ObjRef}
    (hs : SendHeadG p e d pl sco s) (ht : SendHeadG p e d' pl' sco' t) (ps : EpPeer aag d e) :
    (d, pl) = (d', pl') := by
  obtain ⟨q, hq⟩ := hs.ep
  obtain ⟨q', hq'⟩ := ht.ep
  have e1 := kheap_eq_of_obs hI hA (Or.inl he)
  rw [hq, hq'] at e1
  have dd : d = d' := (by simpa using e1 : _ ∧ _).1
  subst dd
  have e2 := kheap_eq_of_obs hI hA (Or.inl (ps.read he))
  obtain ⟨-, xs, xr, hks, -⟩ := hs.xfer
  obtain ⟨-, xs', xr', hks', -⟩ := ht.xfer
  rw [hks, hks'] at e2
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at e2
  subst e2
  have h1 := (hs.sender _ hks).1
  have h2 := (ht.sender _ hks').1
  rw [h1] at h2
  injection h2 with _ h3
  rw [h3]

/-- A waiting sender with no scheduling context, a peer of the endpoint. -/
def RecvPartner (aag : PASA L) (p e : ObjRef) (σ : State Z) : Prop :=
  ∃ i : ObjRef × Fl4SpecA64.SenderPayload, SendHead p e i.1 i.2 σ ∧ EpPeer aag i.1 e

/-- The covered branches of `receiveIpc p (endpointCap e …) block nullCap` with the waiting-sender branch `Part`: no sender (blocking or
not), a bound active notification. -/
def RecvPreG (aag : PASA L) (p e : ObjRef) (block : Bool) (Part : State Z → Prop) (σ : State Z) : Prop :=
  (Part σ ∨
    ((block = true ∧ EpWaitPre aag p e σ ∧ NoSender e σ ∧ NtfnQuiet p σ) ∨
      (block = false ∧ (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoSender e σ ∧ NtfnQuiet p σ))) ∨
  ∃ n, BoundPre aag p e n σ

/-- The covered branches of `receiveIpc p (endpointCap e …) block nullCap`: any waiting sender without a scheduling context (plain
or Call). -/
abbrev RecvPre (aag : PASA L) (p e : ObjRef) (block : Bool) (σ : State Z) : Prop := RecvPreG aag p e block (RecvPartner aag p e) σ

/-- **`receiveIpc` (no Reply cap), stitched, for any partner branch `Part` (a waiting sender, quiet receiver): respects reads.** -/
theorem receiveIpc_gen_reads_respects (aag : PASA L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef)
    (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) (Part : State Z → Prop)
    (hpart : ReadsRespects aag l Part (receiveIpc (Z := Z) p (.endpointCap e badge R) block .nullCap : SMonad Z Unit))
    (hhs : ∀ σ, Part σ → HasSend e σ) (hq : ∀ σ, Part σ → QuietTcb p σ) :
    ReadsRespects aag l (RecvPreG aag p e block Part) (receiveIpc (Z := Z) p (.endpointCap e badge R) block .nullCap : SMonad Z Unit) := by
  have hnop : ReadsRespects aag l
      (fun σ : State Z => (block = true ∧ EpWaitPre aag p e σ ∧ NoSender e σ ∧ NtfnQuiet p σ) ∨
        (block = false ∧ (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoSender e σ ∧ NtfnQuiet p σ))
      (receiveIpc (Z := Z) p (.endpointCap e badge R) block .nullCap : SMonad Z Unit) := by
    cases block
    · refine (receiveIpc_noSender_nb_reads_respects aag l p e badge R).of_agree ?_ (fun _ _ => rfl)
      rintro σ (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact h
    · refine (receiveIpc_noSender_reads_respects aag l p e badge R).of_agree ?_ (fun _ _ => rfl)
      rintro σ (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h (by decide)
  have hns : ∀ σ : State Z, ((block = true ∧ EpWaitPre aag p e σ ∧ NoSender e σ ∧ NtfnQuiet p σ) ∨
        (block = false ∧ (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoSender e σ ∧ NtfnQuiet p σ)) →
      NoSender e σ := fun σ h => h.elim (fun h => h.2.2.1) (fun h => h.2.2.2.1)
  have hpn := hpart.or hnop (fun s t hI hA hs ht => hasSend_not_noSender he hI hA (hhs s hs) (hns t ht))
    (fun s t hI hA hs ht => noSender_not_hasSend he hI hA (hns s hs) (hhs t ht))
  have hp := canRead_subject hown
  have hbd : ReadsRespects aag l (fun σ : State Z => ∃ n, BoundPre aag p e n σ)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) block .nullCap : SMonad Z Unit) := by
    refine ReadsRespects.ex (P := fun n σ => BoundPre aag p e n σ) (fun n => ?_) ?_
    · rintro s t hI hA ⟨hs, hed⟩ ⟨ht, -⟩ x hx y hy
      exact receiveIpc_bound_reads_respects aag l p e n (hed.canRead hown) badge R block s t hI hA hs ht x hx y hy
    · rintro s t hI hA n n' ⟨hs, -⟩ ⟨ht, -⟩
      exact bound_unique hp hI hA hs ht
  have unb : ∀ σ : State Z, (Part σ ∨
      ((block = true ∧ EpWaitPre aag p e σ ∧ NoSender e σ ∧ NtfnQuiet p σ) ∨
        (block = false ∧ (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoSender e σ ∧ NtfnQuiet p σ))) →
      QuietTcb p σ := by
    rintro σ (h | ⟨-, hw, -, hu⟩ | ⟨-, hx, -, -, hu⟩)
    · exact hq σ h
    · exact ⟨hw.thread, hu⟩
    · exact ⟨hx, hu⟩
  exact hpn.or hbd
    (fun s t hI hA hs hb => by obtain ⟨n, ht⟩ := hb; exact quiet_not_bound hown hI hA (unb s hs) ht)
    (fun s t hI hA hb ht => by obtain ⟨n, hs⟩ := hb; exact bound_not_quiet hown hI hA hs (unb t ht))

/-- The waiting-sender branch: plain Send or Call (without a Reply cap) from a sender without a scheduling context. -/
theorem recvPartner_rr (aag : PASA L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef) (he : aag.canRead e) :
    ReadsRespects aag l (RecvPartner aag p e) (receiveIpc (Z := Z) p (.endpointCap e badge R) block .nullCap : SMonad Z Unit) := by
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

theorem recvPartner_hasSend {aag : PASA L} {p e : ObjRef} {σ : State Z} (h : RecvPartner aag p e σ) : HasSend e σ := by
  obtain ⟨i, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩

theorem recvPartner_quiet {aag : PASA L} {p e : ObjRef} {σ : State Z} (h : RecvPartner aag p e σ) : QuietTcb p σ := by
  obtain ⟨i, h, -⟩ := h; obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer; exact ⟨⟨xr, hkr⟩, h.unbound⟩

/-- **`receiveIpc` (no Reply cap), stitched, any waiting sender without a scheduling context: respects reads.** -/
theorem receiveIpc_reads_respects (aag : PASA L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef)
    (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) :
    ReadsRespects aag l (RecvPre aag p e block) (receiveIpc (Z := Z) p (.endpointCap e badge R) block .nullCap : SMonad Z Unit) :=
  receiveIpc_gen_reads_respects aag l block badge R p e hown he (RecvPartner aag p e) (recvPartner_rr aag l block badge R p e he)
    (fun _ h => recvPartner_hasSend h) (fun _ h => recvPartner_quiet h)

/-- A waiting Call (with or without Grant) from a sender with no scheduling context, a peer of the endpoint. -/
def RecvCallPartner (aag : PASA L) (p e r : ObjRef) (σ : State Z) : Prop :=
  ∃ i : ObjRef × Fl4SpecA64.SenderPayload, CallWait p e i.1 r i.2 σ ∧ i.2.senderIsCall = true ∧ EpPeer aag i.1 e

/-- The covered branches of `receiveIpc p (endpointCap e …) true (replyCap r m)` with the waiting-Call branch `Part`. -/
def RecvReplyPreG (aag : PASA L) (p e r : ObjRef) (Part : State Z → Prop) (σ : State Z) : Prop :=
  (Part σ ∨ (EpWaitReplyPre aag p e r σ ∧ NoSender e σ ∧ NtfnQuiet p σ ∧ ReplyFree r σ)) ∨
  ∃ n, BoundPre aag p e n σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none

/-- The covered branches of `receiveIpc p (endpointCap e …) true (replyCap r m)`: a waiting Call, with or without Grant. -/
abbrev RecvReplyPre (aag : PASA L) (p e r : ObjRef) (σ : State Z) : Prop := RecvReplyPreG aag p e r (RecvCallPartner aag p e r) σ

/-- **`receiveIpc` with a Reply cap (blocking), stitched, for any waiting-Call branch `Part`: respects reads.** -/
theorem receiveIpc_reply_gen_reads_respects (aag : PASA L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef)
    (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) (Part : State Z → Prop)
    (hpart : ReadsRespects aag l Part (receiveIpc (Z := Z) p (.endpointCap e badge R) true (.replyCap r m) : SMonad Z Unit))
    (hhs : ∀ σ, Part σ → HasSend e σ) (hq : ∀ σ, Part σ → QuietTcb p σ) :
    ReadsRespects aag l (RecvReplyPreG aag p e r Part)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) true (.replyCap r m) : SMonad Z Unit) := by
  have hnop := receiveIpc_noSender_reply_reads_respects (Z := Z) aag l p e r badge R (rc := .replyCap r m) ⟨m, rfl⟩
  have hpn := hpart.or hnop (fun s t hI hA hs ht => hasSend_not_noSender he hI hA (hhs s hs) ht.2.1)
    (fun s t hI hA hs ht => noSender_not_hasSend he hI hA hs.2.1 (hhs t ht))
  have hp := canRead_subject hown
  have hbd : ReadsRespects aag l
      (fun σ : State Z => ∃ n, BoundPre aag p e n σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) true (.replyCap r m) : SMonad Z Unit) := by
    refine ReadsRespects.ex (P := fun n σ => BoundPre aag p e n σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none)
      (fun n => ?_) ?_
    · rintro s t hI hA ⟨⟨hs, hed⟩, hrs⟩ ⟨⟨ht, -⟩, hrt⟩ x hx y hy
      exact receiveIpc_bound_reply_reads_respects aag l p e n r (hed.canRead hown) badge R m true s t hI hA ⟨hs, hrs⟩ ⟨ht, hrt⟩
        x hx y hy
    · rintro s t hI hA n n' ⟨⟨hs, -⟩, -⟩ ⟨⟨ht, -⟩, -⟩
      exact bound_unique hp hI hA hs ht
  have unb : ∀ σ : State Z, (Part σ ∨ (EpWaitReplyPre aag p e r σ ∧ NoSender e σ ∧ NtfnQuiet p σ ∧ ReplyFree r σ)) →
      QuietTcb p σ := by
    rintro σ (h | ⟨h, -, hu, -⟩)
    · exact hq σ h
    · exact ⟨h.thread, hu⟩
  exact hpn.or hbd
    (fun s t hI hA hs hb => by obtain ⟨n, ht, -⟩ := hb; exact quiet_not_bound hown hI hA (unb s hs) ht)
    (fun s t hI hA hb ht => by obtain ⟨n, hs, -⟩ := hb; exact bound_not_quiet hown hI hA hs (unb t ht))

/-- The waiting-Call branch: a Call with or without Grant from a sender without a scheduling context. -/
theorem recvCallPartner_rr (aag : PASA L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef) (he : aag.canRead e) :
    ReadsRespects aag l (RecvCallPartner aag p e r)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) true (.replyCap r m) : SMonad Z Unit) := by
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
    exact sender_unique he hI hA hs.toSendHeadG ht.toSendHeadG ps

theorem recvCallPartner_hasSend {aag : PASA L} {p e r : ObjRef} {σ : State Z} (h : RecvCallPartner aag p e r σ) : HasSend e σ := by
  obtain ⟨i, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩

theorem recvCallPartner_quiet {aag : PASA L} {p e r : ObjRef} {σ : State Z} (h : RecvCallPartner aag p e r σ) : QuietTcb p σ := by
  obtain ⟨i, h, -⟩ := h; obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer; exact ⟨⟨xr, hkr⟩, h.unbound⟩

/-- **`receiveIpc` with a Reply cap (blocking), stitched, a Call with or without Grant: respects reads.** -/
theorem receiveIpc_reply_reads_respects (aag : PASA L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef)
    (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) :
    ReadsRespects aag l (RecvReplyPre aag p e r)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) true (.replyCap r m) : SMonad Z Unit) :=
  receiveIpc_reply_gen_reads_respects aag l badge R m p e r hown he (RecvCallPartner aag p e r)
    (recvCallPartner_rr aag l badge R m p e r he) (fun _ h => recvCallPartner_hasSend h) (fun _ h => recvCallPartner_quiet h)

end

end Fl4ProofsA64.P4
