/-
P4 (DESIGN.md §9), confidentiality **C3c, `receiveIpc` from a sender with a scheduling context, stitched** (donation round 2): the
waiting-sender branch of `ConfRecvTop` is widened by the senders that own a context (`ConfRecvDonate`): a plain Send (the sender
resumes with its own context) and a Call that donates it. The other branches (no sender, a bound active notification) are the generic
stitching of `receiveIpc_gen_reads_respects` / `receiveIpc_reply_gen_reads_respects`.

The sender's context is named by its TCB (readable), so the choice `∃ sc` is unique; a sender with a context and one without cannot
be paired across runs (`sendHeadG_sco_unique`).

**Scope preconditions** are the fields of `RecvScHead` / `DonRecvCall` ([S] `NoSwitch`, non-sporadic (to be removed by
`ConfRefill` (deferred)); `FreshStack` is removed: a non-empty reply stack is handled, with the context readable; the removal line of `NoSwitch` is not yet set). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfRecvTop
import Fl4ProofsA64.P4.ConfRecvDonate

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- The sender's context is the same in both runs: its TCB is readable. -/
theorem sendHeadG_sco_unique {aag : PASA L} {l : L} {p e d d' : ObjRef} {pl pl' : SenderPayload} {sco sco' : Option ObjRef}
    {s t : State Z} (he : aag.canRead e) (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hs : SendHeadG p e d pl sco s) (ht : SendHeadG p e d' pl' sco' t) (ps : EpPeer aag d e) : sco = sco' := by
  have hh := sender_unique he hI hA hs ht ps
  have dd : d = d' := congrArg Prod.fst hh
  subst dd
  have e2 := kheap_eq_of_obs hI hA (Or.inl (ps.read he))
  obtain ⟨-, xs, xr, hks, -⟩ := hs.xfer
  obtain ⟨-, xs', xr', hks', -⟩ := ht.xfer
  rw [hks, hks'] at e2
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at e2
  subst e2
  exact ((hs.sender _ hks).2).symm.trans (ht.sender _ hks').2

/-- A waiting plain Send from a sender that owns a scheduling context. -/
def RecvScPartner (aag : PASA L) (p e : ObjRef) (σ : State Z) : Prop :=
  ∃ i : ObjRef × Fl4SpecA64.SenderPayload × ObjRef, RecvScHead p e i.1 i.2.1 i.2.2 σ ∧ EpPeer aag i.1 e

theorem recvScPartner_rr (aag : PASA L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef) (he : aag.canRead e) :
    ReadsRespects aag l (RecvScPartner aag p e) (receiveIpc (Z := Z) p (.endpointCap e badge R) block .nullCap : SMonad Z Unit) := by
  refine ReadsRespects.ex (P := fun (i : ObjRef × Fl4SpecA64.SenderPayload × ObjRef) σ =>
    RecvScHead p e i.1 i.2.1 i.2.2 σ ∧ EpPeer aag i.1 e) (fun i => ?_) ?_
  · by_cases hd : aag.canRead i.1
    · exact (receiveIpc_sc_reads_respects aag l p e i.1 i.2.2 i.2.1 hd badge R block).of_agree (fun _ x => x.1) (fun _ _ => rfl)
    · intro s t hI hA hs; exact (hd (hs.2.read he)).elim
  · rintro s t hI hA ⟨d, pl, sc⟩ ⟨d', pl', sc'⟩ ⟨hs, ps⟩ ⟨ht, -⟩
    have hh := sender_unique he hI hA hs.toSendHeadG ht.toSendHeadG ps
    have dd : d = d' := congrArg Prod.fst hh
    have pp : pl = pl' := congrArg Prod.snd hh
    subst dd pp
    have hsc := sendHeadG_sco_unique he hI hA hs.toSendHeadG ht.toSendHeadG ps
    exact congrArg (fun c => (d, pl, c)) (Option.some.inj hsc)

/-- Any waiting plain Send or Call: without or with a scheduling context. -/
def RecvPartnerD (aag : PASA L) (p e : ObjRef) (σ : State Z) : Prop := RecvPartner aag p e σ ∨ RecvScPartner aag p e σ

/-- The covered branches of `receiveIpc p (endpointCap e …) block nullCap`, senders with or without a scheduling context. -/
abbrev RecvPreD (aag : PASA L) (p e : ObjRef) (block : Bool) (σ : State Z) : Prop := RecvPreG aag p e block (RecvPartnerD aag p e) σ

theorem recvPartnerD_rr (aag : PASA L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef) (he : aag.canRead e) :
    ReadsRespects aag l (RecvPartnerD aag p e) (receiveIpc (Z := Z) p (.endpointCap e badge R) block .nullCap : SMonad Z Unit) := by
  refine (recvPartner_rr aag l block badge R p e he).or (recvScPartner_rr aag l block badge R p e he) ?_ ?_
  · rintro s t hI hA ⟨i, hs, ps⟩ ⟨j, ht, -⟩
    have := sendHeadG_sco_unique he hI hA hs ht.toSendHeadG ps
    cases this
  · rintro s t hI hA ⟨j, hs, ps⟩ ⟨i, ht, -⟩
    have := sendHeadG_sco_unique he hI hA hs.toSendHeadG ht ps
    cases this

/-- **`receiveIpc` (no Reply cap), stitched, any waiting sender with or without a scheduling context: respects reads.** -/
theorem receiveIpc_don_reads_respects (aag : PASA L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef)
    (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) :
    ReadsRespects aag l (RecvPreD aag p e block) (receiveIpc (Z := Z) p (.endpointCap e badge R) block .nullCap : SMonad Z Unit) :=
  receiveIpc_gen_reads_respects aag l block badge R p e hown he (RecvPartnerD aag p e) (recvPartnerD_rr aag l block badge R p e he)
    (fun _ h => h.elim recvPartner_hasSend (fun h => by
      obtain ⟨i, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩))
    (fun _ h => h.elim recvPartner_quiet (fun h => by
      obtain ⟨i, h, -⟩ := h; obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer; exact ⟨⟨xr, hkr⟩, h.unbound⟩))

/-- A waiting Call that donates its sender's context. -/
def RecvCallDonPartner (aag : PASA L) (p e r : ObjRef) (σ : State Z) : Prop :=
  ∃ i : ObjRef × Fl4SpecA64.SenderPayload × ObjRef, DonRecvCall p e i.1 r i.2.1 i.2.2 σ ∧ EpPeer aag i.1 e ∧ aag.canRead i.2.2

theorem recvCallDonPartner_rr (aag : PASA L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef) (he : aag.canRead e) :
    ReadsRespects aag l (RecvCallDonPartner aag p e r)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) true (.replyCap r m) : SMonad Z Unit) := by
  refine ReadsRespects.ex (P := fun (i : ObjRef × Fl4SpecA64.SenderPayload × ObjRef) σ =>
    DonRecvCall p e i.1 r i.2.1 i.2.2 σ ∧ EpPeer aag i.1 e ∧ aag.canRead i.2.2) (fun i => ?_) ?_
  · by_cases hd : aag.canRead i.1 ∧ aag.canRead i.2.2
    · exact (receiveIpc_calldon_reads_respects aag l p e i.1 r i.2.2 i.2.1 hd.1 hd.2 badge R m true).of_agree (fun _ x => x.1)
        (fun _ _ => rfl)
    · intro s t hI hA hs; exact (hd ⟨hs.2.1.read he, hs.2.2⟩).elim
  · rintro s t hI hA ⟨d, pl, sc⟩ ⟨d', pl', sc'⟩ ⟨hs, ps, -⟩ ⟨ht, -, -⟩
    have hh := sender_unique he hI hA hs.toSendHeadG ht.toSendHeadG ps
    have dd : d = d' := congrArg Prod.fst hh
    have pp : pl = pl' := congrArg Prod.snd hh
    subst dd pp
    have hsc := sendHeadG_sco_unique he hI hA hs.toSendHeadG ht.toSendHeadG ps
    exact congrArg (fun c => (d, pl, c)) (Option.some.inj hsc)

def RecvCallPartnerD (aag : PASA L) (p e r : ObjRef) (σ : State Z) : Prop :=
  RecvCallPartner aag p e r σ ∨ RecvCallDonPartner aag p e r σ

/-- The covered branches of `receiveIpc p (endpointCap e …) true (replyCap r m)`, Calls with or without a scheduling context. -/
abbrev RecvReplyPreD (aag : PASA L) (p e r : ObjRef) (σ : State Z) : Prop :=
  RecvReplyPreG aag p e r (RecvCallPartnerD aag p e r) σ

/-- **`receiveIpc` with a Reply cap (blocking), stitched, a Call with or without a scheduling context: respects reads.** -/
theorem receiveIpc_reply_don_reads_respects (aag : PASA L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef)
    (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) :
    ReadsRespects aag l (RecvReplyPreD aag p e r)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) true (.replyCap r m) : SMonad Z Unit) := by
  have hpart : ReadsRespects aag l (RecvCallPartnerD aag p e r)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) true (.replyCap r m) : SMonad Z Unit) := by
    refine (recvCallPartner_rr aag l badge R m p e r he).or (recvCallDonPartner_rr aag l badge R m p e r he) ?_ ?_
    · rintro s t hI hA ⟨i, hs, -, ps⟩ ⟨j, ht, -⟩
      have := sendHeadG_sco_unique he hI hA hs.toSendHeadG ht.toSendHeadG ps
      cases this
    · rintro s t hI hA ⟨j, hs, ps, -⟩ ⟨i, ht, -, -⟩
      have := sendHeadG_sco_unique he hI hA hs.toSendHeadG ht.toSendHeadG ps
      cases this
  refine receiveIpc_reply_gen_reads_respects aag l badge R m p e r hown he (RecvCallPartnerD aag p e r) hpart ?_ ?_
  · intro σ h
    rcases h with h | h
    · exact recvCallPartner_hasSend h
    · obtain ⟨i, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩
  · intro σ h
    rcases h with h | h
    · exact recvCallPartner_quiet h
    · obtain ⟨i, h, -⟩ := h; obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer; exact ⟨⟨xr, hkr⟩, h.unbound⟩

end

end Fl4ProofsA64.P4
