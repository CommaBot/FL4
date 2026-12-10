/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: the stitched `receiveIpc` with senders that have a scheduling context**
(port of the A64 `ConfRecvDonTop`): `xrt_receiveIpc_don_rr` and `xrt_receiveIpc_reply_don_rr` (a donating Call). The sender's
context is named by its (observed) TCB; its readability is part of the precondition. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcRecvTopX
import Fl4Proofs.P4.ConfIpcRecvDonateX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The sender's context is the same in both runs: its TCB is readable. -/
theorem xrt_sco_unique {aag : PASX L} {l : L} {p e d d' : ObjRef} {pl pl' : SenderPayload} {sco sco' : Option ObjRef}
    {s t : State DetExt} (he : aag.canRead e) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hs : XrpHeadG p e d pl sco s) (ht : XrpHeadG p e d' pl' sco' t) (ps : xbl_EpPeer aag d e) : sco = sco' := by
  have hh := xrt_sender_unique he hI hA hs ht ps
  have dd : d = d' := congrArg Prod.fst hh
  subst dd
  have e2 := xix_kheap_eq hI hA (Or.inl (ps.xst_read he))
  obtain ⟨-, xs, xr, hks, -⟩ := hs.xfer
  obtain ⟨-, xs', xr', hks', -⟩ := ht.xfer
  rw [hks, hks'] at e2
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at e2
  subst e2
  exact ((hs.sender _ hks).2).symm.trans (ht.sender _ hks').2

/-- A waiting plain Send from a sender that owns a scheduling context. -/
def XrtScPartner (aag : PASX L) (p e : ObjRef) (σ : State DetExt) : Prop :=
  ∃ i : ObjRef × SenderPayload × ObjRef, XrdScHead aag p e i.1 i.2.1 i.2.2 σ ∧ xbl_EpPeer aag i.1 e ∧ aag.canRead i.2.2

theorem xrt_scPartner_rr (aag : PASX L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef) (he : aag.canRead e) :
    ReadsRespectsX aag l (XrtScPartner aag p e) (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) := by
  refine ReadsRespectsX.xst_ex (P := fun (i : ObjRef × SenderPayload × ObjRef) σ =>
    XrdScHead aag p e i.1 i.2.1 i.2.2 σ ∧ xbl_EpPeer aag i.1 e ∧ aag.canRead i.2.2) (fun i => ?_) ?_
  · by_cases hd : aag.canRead i.1 ∧ aag.canRead i.2.2
    · exact (xrd_receiveIpc_sc_rr aag l p e i.1 i.2.2 i.2.1 hd.1 hd.2 badge R block).xst_of_agree (fun _ x => x.1) (fun _ _ => rfl)
    · intro s t hI hA hs; exact (hd ⟨hs.2.1.xst_read he, hs.2.2⟩).elim
  · rintro s t hI hA ⟨d, pl, sc⟩ ⟨d', pl', sc'⟩ ⟨hs, ps, -⟩ ⟨ht, -, -⟩
    have hh := xrt_sender_unique he hI hA hs.toXrpHeadG ht.toXrpHeadG ps
    have dd : d = d' := congrArg Prod.fst hh
    have pp : pl = pl' := congrArg Prod.snd hh
    subst dd pp
    have hsc := xrt_sco_unique he hI hA hs.toXrpHeadG ht.toXrpHeadG ps
    exact congrArg (fun c => (d, pl, c)) (Option.some.inj hsc)

/-- Any waiting plain Send or Call: without or with a scheduling context. -/
def XrtPartnerD (aag : PASX L) (p e : ObjRef) (σ : State DetExt) : Prop := XrtPartner aag p e σ ∨ XrtScPartner aag p e σ

/-- The covered branches of `receiveIpc p (endpointCap e …) block nullCap`, senders with or without a scheduling context. -/
abbrev XrtPreD (aag : PASX L) (p e : ObjRef) (block : Bool) (σ : State DetExt) : Prop := XrtPreG aag p e block (XrtPartnerD aag p e) σ

theorem xrt_partnerD_rr (aag : PASX L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef) (he : aag.canRead e) :
    ReadsRespectsX aag l (XrtPartnerD aag p e) (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) := by
  refine (xrt_partner_rr aag l block badge R p e he).xst_or (xrt_scPartner_rr aag l block badge R p e he) ?_ ?_
  · rintro s t hI hA ⟨i, hs, ps⟩ ⟨j, ht, -, -⟩
    have := xrt_sco_unique he hI hA hs ht.toXrpHeadG ps
    cases this
  · rintro s t hI hA ⟨j, hs, ps, -⟩ ⟨i, ht, -⟩
    have := xrt_sco_unique he hI hA hs.toXrpHeadG ht ps
    cases this

/-- **`receiveIpc` (no Reply cap), stitched, any waiting sender with or without a scheduling context: respects reads.** -/
theorem xrt_receiveIpc_don_rr (aag : PASX L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef)
    (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) :
    ReadsRespectsX aag l (XrtPreD aag p e block) (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) :=
  xrt_gen_rr aag l block badge R p e hown he (XrtPartnerD aag p e) (xrt_partnerD_rr aag l block badge R p e he)
    (fun _ h => h.elim xrt_partner_has (fun h => by
      obtain ⟨i, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩))
    (fun _ h => h.elim xrt_partner_quiet (fun h => by
      obtain ⟨i, h, -⟩ := h; obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer; exact ⟨⟨xr, hkr⟩, h.unbound⟩))

/-- A waiting Call that donates its sender's context. -/
def XrtCallDonPartner (aag : PASX L) (p e r : ObjRef) (σ : State DetExt) : Prop :=
  ∃ i : ObjRef × SenderPayload × ObjRef, XrdCallHead aag p e i.1 r i.2.1 i.2.2 σ ∧ xbl_EpPeer aag i.1 e ∧ aag.canRead i.2.2

theorem xrt_callDonPartner_rr (aag : PASX L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef) (he : aag.canRead e) :
    ReadsRespectsX aag l (XrtCallDonPartner aag p e r)
      (receiveIpc (Z := DetExt) p (.endpointCap e badge R) true (.replyCap r m) : SMonad DetExt Unit) := by
  refine ReadsRespectsX.xst_ex (P := fun (i : ObjRef × SenderPayload × ObjRef) σ =>
    XrdCallHead aag p e i.1 r i.2.1 i.2.2 σ ∧ xbl_EpPeer aag i.1 e ∧ aag.canRead i.2.2) (fun i => ?_) ?_
  · by_cases hd : aag.canRead i.1 ∧ aag.canRead i.2.2
    · exact (xrd_receiveIpc_calldon_rr aag l p e i.1 r i.2.2 i.2.1 hd.1 hd.2 badge R m true).xst_of_agree (fun _ x => x.1)
        (fun _ _ => rfl)
    · intro s t hI hA hs; exact (hd ⟨hs.2.1.xst_read he, hs.2.2⟩).elim
  · rintro s t hI hA ⟨d, pl, sc⟩ ⟨d', pl', sc'⟩ ⟨hs, ps, -⟩ ⟨ht, -, -⟩
    have hh := xrt_sender_unique he hI hA hs.toXrpHeadG ht.toXrpHeadG ps
    have dd : d = d' := congrArg Prod.fst hh
    have pp : pl = pl' := congrArg Prod.snd hh
    subst dd pp
    have hsc := xrt_sco_unique he hI hA hs.toXrpHeadG ht.toXrpHeadG ps
    exact congrArg (fun c => (d, pl, c)) (Option.some.inj hsc)

def XrtCallPartnerD (aag : PASX L) (p e r : ObjRef) (σ : State DetExt) : Prop :=
  XrtCallPartner aag p e r σ ∨ XrtCallDonPartner aag p e r σ

/-- The covered branches of `receiveIpc p (endpointCap e …) true (replyCap r m)`, Calls with or without a scheduling context. -/
abbrev XrtReplyPreD (aag : PASX L) (p e r : ObjRef) (σ : State DetExt) : Prop :=
  XrtReplyPreG aag p e r (XrtCallPartnerD aag p e r) σ

/-- **`receiveIpc` with a Reply cap (blocking), stitched, a Call with or without a scheduling context: respects reads.** -/
theorem xrt_receiveIpc_reply_don_rr (aag : PASX L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef)
    (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) :
    ReadsRespectsX aag l (XrtReplyPreD aag p e r)
      (receiveIpc (Z := DetExt) p (.endpointCap e badge R) true (.replyCap r m) : SMonad DetExt Unit) := by
  have hpart : ReadsRespectsX aag l (XrtCallPartnerD aag p e r)
      (receiveIpc (Z := DetExt) p (.endpointCap e badge R) true (.replyCap r m) : SMonad DetExt Unit) := by
    refine (xrt_callPartner_rr aag l badge R m p e r he).xst_or (xrt_callDonPartner_rr aag l badge R m p e r he) ?_ ?_
    · rintro s t hI hA ⟨i, hs, -, ps⟩ ⟨j, ht, -⟩
      have := xrt_sco_unique he hI hA hs.toXrpHeadG ht.toXrpHeadG ps
      cases this
    · rintro s t hI hA ⟨j, hs, ps, -⟩ ⟨i, ht, -, -⟩
      have := xrt_sco_unique he hI hA hs.toXrpHeadG ht.toXrpHeadG ps
      cases this
  refine xrt_reply_gen_rr aag l badge R m p e r hown he (XrtCallPartnerD aag p e r) hpart ?_ ?_
  · intro σ h
    rcases h with h | h
    · exact xrt_callPartner_has h
    · obtain ⟨i, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩
  · intro σ h
    rcases h with h | h
    · exact xrt_callPartner_quiet h
    · obtain ⟨i, h, -⟩ := h; obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer; exact ⟨⟨xr, hkr⟩, h.unbound⟩

end

end Fl4Proofs.P4
