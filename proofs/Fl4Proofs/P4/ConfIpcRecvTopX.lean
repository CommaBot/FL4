/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: the stitched `receiveIpc`** (port of the A64 `ConfRecvTop`, with the
no-sender branches of `ConfIpcNoPartner`): `xrt_receiveIpc_rr` (no Reply cap) and `xrt_receiveIpc_reply_rr` (Reply cap, blocking).
Branches: a waiting sender without scheduling context (plain or Call), no sender, an active bound notification. Scope: registers-only
transfer; a quiet receiver (`XrcQuiet`) outside the bound arm; the Reply object free; a plain Send with a Reply cap is not covered.
No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcRecvNoGrantX
import Fl4Proofs.P4.ConfIpcRecvBoundX
import Fl4Proofs.P4.ConfIpcSendTopX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The endpoint at `e` has no sender queued. -/
def XrtNoSender (e : ObjRef) (σ : State DetExt) : Prop :=
  ∀ q, σ.kheap e = some (.endpoint q) → q = .idleEP ∨ ∃ ts, q = .recvEP ts

/-- **`receiveIpc` without a Reply cap, with no sender, blocking, respects reads.** -/
theorem xrt_noSender_rr (aag : PASX L) (l : L) (p e : ObjRef) (badge : Badge) (R : CapRights) :
    ReadsRespectsX aag l (fun σ : State DetExt => xbl_EpWaitPre aag p e σ ∧ XrtNoSender e σ ∧ XrcQuiet p σ)
      (receiveIpc p (.endpointCap e badge R) true .nullCap) := by
  refine (xbl_rr_receiveIpcBlocked aag l p e).xst_of_agree (fun _ h => h.1) fun σ h => ?_
  obtain ⟨q, hq, -⟩ := h.1.ep
  obtain ⟨x, hx⟩ := h.1.thread
  rw [xrc_eq_after_null h.2.2 hx hq]
  rcases h.2.1 q hq with rfl | ⟨ts, rfl⟩ <;> rfl

/-- The Reply object at `r` is not in use. -/
def XrtReplyFree (r : ObjRef) (σ : State DetExt) : Prop := ∀ y, σ.kheap r = some (.reply y) → y.replyTcb = none

/-- **`receiveIpc` with a free Reply object, with no sender, blocking, respects reads.** -/
theorem xrt_noSender_reply_rr (aag : PASX L) (l : L) (p e r : ObjRef) (badge : Badge) (R : CapRights)
    {rc : Cap} (hrc : ∃ m, rc = .replyCap r m) :
    ReadsRespectsX aag l (fun σ : State DetExt => xbl_EpWaitReplyPre aag p e r σ ∧ XrtNoSender e σ ∧ XrcQuiet p σ ∧ XrtReplyFree r σ)
      (receiveIpc p (.endpointCap e badge R) true rc) := by
  obtain ⟨m, rfl⟩ := hrc
  refine (xbl_rr_receiveIpcBlocked_reply aag l p e r).xst_of_agree (fun _ h => h.1) fun σ h => ?_
  obtain ⟨q, hq, -⟩ := h.1.ep
  obtain ⟨x, hx⟩ := h.1.thread
  obtain ⟨y, hy⟩ := h.1.reply
  have hf := h.2.2.2 y hy
  rw [xrc_eq_after_reply h.2.2.1 hx hq (by rw [← hf]; exact getReplyTcb_eq hy)]
  rcases h.2.1 q hq with rfl | ⟨ts, rfl⟩ <;> rfl

/-- **A non-blocking `receiveIpc` without a Reply cap, with no sender, respects reads.** -/
theorem xrt_noSender_nb_rr (aag : PASX L) (l : L) (p e : ObjRef) (badge : Badge) (R : CapRights) :
    ReadsRespectsX aag l (fun σ : State DetExt => (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧
        XrtNoSender e σ ∧ XrcQuiet p σ) (receiveIpc p (.endpointCap e badge R) false .nullCap) := by
  refine (xbl_rr_receiveIpcBlocked_nb aag l p e none).xst_of_agree (fun _ h => h.1) fun σ h => ?_
  obtain ⟨⟨x, hx⟩, ⟨q, hq⟩, hs, hu⟩ := h
  rw [xrc_eq_after_null hu hx hq]
  rcases hs q hq with rfl | ⟨ts, rfl⟩ <;> rfl

/-- The endpoint at `e` has a sender at the head of its queue. -/
def XrtHasSend (e : ObjRef) (σ : State DetExt) : Prop := ∃ d q, σ.kheap e = some (.endpoint (.sendEP (d :: q)))

theorem xrt_has_not_no {aag : PASX L} {l : L} {e : ObjRef} (he : aag.canRead e) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hs : XrtHasSend e s) (ht : XrtNoSender e t) : False := by
  obtain ⟨d, q, hq⟩ := hs
  have := xix_kheap_eq hI hA (Or.inl he)
  rw [hq] at this
  rcases ht _ this.symm with h | ⟨ts, h⟩ <;> cases h

theorem xrt_no_not_has {aag : PASX L} {l : L} {e : ObjRef} (he : aag.canRead e) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hs : XrtNoSender e s) (ht : XrtHasSend e t) : False := by
  obtain ⟨d, q, hq⟩ := ht
  have := xix_kheap_eq hI hA (Or.inl he)
  rw [hq] at this
  rcases hs _ this with h | ⟨ts, h⟩ <;> cases h

/-- The sender at the head and its payload are the same in both runs. -/
theorem xrt_sender_unique {aag : PASX L} {l : L} {p e : ObjRef} (he : aag.canRead e) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {d d' : ObjRef} {pl pl' : SenderPayload} {sco sco' : Option ObjRef}
    (hs : XrpHeadG p e d pl sco s) (ht : XrpHeadG p e d' pl' sco' t) (ps : xbl_EpPeer aag d e) :
    (d, pl) = (d', pl') := by
  obtain ⟨q, hq⟩ := hs.ep
  obtain ⟨q', hq'⟩ := ht.ep
  have e1 := xix_kheap_eq hI hA (Or.inl he)
  rw [hq, hq'] at e1
  have dd : d = d' := (by simpa using e1 : _ ∧ _).1
  subst dd
  have e2 := xix_kheap_eq hI hA (Or.inl (ps.xst_read he))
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
def XrtPartner (aag : PASX L) (p e : ObjRef) (σ : State DetExt) : Prop :=
  ∃ i : ObjRef × SenderPayload, XrpHead p e i.1 i.2 σ ∧ xbl_EpPeer aag i.1 e

/-- The covered branches of `receiveIpc p (endpointCap e …) block nullCap` with the waiting-sender branch `Part`: no sender (blocking or
not), a bound active notification. -/
def XrtPreG (aag : PASX L) (p e : ObjRef) (block : Bool) (Part : State DetExt → Prop) (σ : State DetExt) : Prop :=
  (Part σ ∨
    ((block = true ∧ xbl_EpWaitPre aag p e σ ∧ XrtNoSender e σ ∧ XrcQuiet p σ) ∨
      (block = false ∧ (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ XrtNoSender e σ ∧ XrcQuiet p σ))) ∨
  ∃ n, XncPre aag p e n σ

/-- The covered branches of `receiveIpc p (endpointCap e …) block nullCap`: any waiting sender without a scheduling context (plain
or Call). -/
abbrev XrtPre (aag : PASX L) (p e : ObjRef) (block : Bool) (σ : State DetExt) : Prop := XrtPreG aag p e block (XrtPartner aag p e) σ

/-- **`receiveIpc` (no Reply cap), stitched, for any partner branch `Part` (a waiting sender, quiet receiver): respects reads.** -/
theorem xrt_gen_rr (aag : PASX L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef)
    (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) (Part : State DetExt → Prop)
    (hpart : ReadsRespectsX aag l Part (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit))
    (hhs : ∀ σ, Part σ → XrtHasSend e σ) (hq : ∀ σ, Part σ → XncQuietTcb p σ) :
    ReadsRespectsX aag l (XrtPreG aag p e block Part) (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) := by
  have hnop : ReadsRespectsX aag l
      (fun σ : State DetExt => (block = true ∧ xbl_EpWaitPre aag p e σ ∧ XrtNoSender e σ ∧ XrcQuiet p σ) ∨
        (block = false ∧ (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ XrtNoSender e σ ∧ XrcQuiet p σ))
      (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) := by
    cases block
    · refine (xrt_noSender_nb_rr aag l p e badge R).xst_of_agree ?_ (fun _ _ => rfl)
      rintro σ (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact h
    · refine (xrt_noSender_rr aag l p e badge R).xst_of_agree ?_ (fun _ _ => rfl)
      rintro σ (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h (by decide)
  have hns : ∀ σ : State DetExt, ((block = true ∧ xbl_EpWaitPre aag p e σ ∧ XrtNoSender e σ ∧ XrcQuiet p σ) ∨
        (block = false ∧ (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ XrtNoSender e σ ∧ XrcQuiet p σ)) →
      XrtNoSender e σ := fun σ h => h.elim (fun h => h.2.2.1) (fun h => h.2.2.2.1)
  have hpn := hpart.xst_or hnop (fun s t hI hA hs ht => xrt_has_not_no he hI hA (hhs s hs) (hns t ht))
    (fun s t hI hA hs ht => xrt_no_not_has he hI hA (hns s hs) (hhs t ht))
  have hp := xnc_canRead_subject hown
  have hbd : ReadsRespectsX aag l (fun σ : State DetExt => ∃ n, XncPre aag p e n σ)
      (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) := by
    refine ReadsRespectsX.xst_ex (P := fun n σ => XncPre aag p e n σ) (fun n => ?_) ?_
    · rintro s t hI hA ⟨hs, hed⟩ ⟨ht, -⟩ x hx y hy
      exact xnc_receiveIpc_bound_rr aag l p e n (hed.canRead hown) badge R block s t hI hA hs ht x hx y hy
    · rintro s t hI hA n n' ⟨hs, -⟩ ⟨ht, -⟩
      exact xnc_bound_unique hp hI hA hs ht
  have unb : ∀ σ : State DetExt, (Part σ ∨
      ((block = true ∧ xbl_EpWaitPre aag p e σ ∧ XrtNoSender e σ ∧ XrcQuiet p σ) ∨
        (block = false ∧ (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ XrtNoSender e σ ∧ XrcQuiet p σ))) →
      XncQuietTcb p σ := by
    rintro σ (h | ⟨-, hw, -, hu⟩ | ⟨-, hx, -, -, hu⟩)
    · exact hq σ h
    · exact ⟨hw.thread, hu⟩
    · exact ⟨hx, hu⟩
  exact hpn.xst_or hbd
    (fun s t hI hA hs hb => by obtain ⟨n, ht⟩ := hb; exact xnc_quiet_not_bound hown hI hA (unb s hs) ht)
    (fun s t hI hA hb ht => by obtain ⟨n, hs⟩ := hb; exact xnc_bound_not_quiet hown hI hA hs (unb t ht))

/-- The waiting-sender branch: plain Send or Call (without a Reply cap) from a sender without a scheduling context. -/
theorem xrt_partner_rr (aag : PASX L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef) (he : aag.canRead e) :
    ReadsRespectsX aag l (XrtPartner aag p e) (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) := by
  refine ReadsRespectsX.xst_ex (P := fun (i : ObjRef × SenderPayload) σ => XrpHead p e i.1 i.2 σ ∧ xbl_EpPeer aag i.1 e)
    (fun i => ?_) ?_
  · by_cases hd : aag.canRead i.1
    · rintro s t hI hA ⟨hs, -⟩ ⟨ht, -⟩ x hx y hy
      cases hc : i.2.senderIsCall
      · exact xrp_receiveIpc_plain_rr aag l p e i.1 i.2 hd hc badge R block s t hI hA hs ht x hx y hy
      · exact xrg_receiveIpc_null_rr aag l p e i.1 i.2 hd hc badge R block s t hI hA hs ht x hx y hy
    · intro s t hI hA hs; exact (hd (hs.2.xst_read he)).elim
  · rintro s t hI hA i j ⟨hs, ps⟩ ⟨ht, -⟩
    exact xrt_sender_unique he hI hA hs ht ps

theorem xrt_partner_has {aag : PASX L} {p e : ObjRef} {σ : State DetExt} (h : XrtPartner aag p e σ) : XrtHasSend e σ := by
  obtain ⟨i, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩

theorem xrt_partner_quiet {aag : PASX L} {p e : ObjRef} {σ : State DetExt} (h : XrtPartner aag p e σ) : XncQuietTcb p σ := by
  obtain ⟨i, h, -⟩ := h; obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer; exact ⟨⟨xr, hkr⟩, h.unbound⟩

/-- **`receiveIpc` (no Reply cap), stitched, any waiting sender without a scheduling context: respects reads.** -/
theorem xrt_receiveIpc_rr (aag : PASX L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef)
    (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) :
    ReadsRespectsX aag l (XrtPre aag p e block) (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) :=
  xrt_gen_rr aag l block badge R p e hown he (XrtPartner aag p e) (xrt_partner_rr aag l block badge R p e he)
    (fun _ h => xrt_partner_has h) (fun _ h => xrt_partner_quiet h)

/-- A waiting Call (with or without Grant) from a sender with no scheduling context, a peer of the endpoint. -/
def XrtCallPartner (aag : PASX L) (p e r : ObjRef) (σ : State DetExt) : Prop :=
  ∃ i : ObjRef × SenderPayload, XrpCallWait p e i.1 r i.2 σ ∧ i.2.senderIsCall = true ∧ xbl_EpPeer aag i.1 e

/-- The covered branches of `receiveIpc p (endpointCap e …) true (replyCap r m)` with the waiting-Call branch `Part`. -/
def XrtReplyPreG (aag : PASX L) (p e r : ObjRef) (Part : State DetExt → Prop) (σ : State DetExt) : Prop :=
  (Part σ ∨ (xbl_EpWaitReplyPre aag p e r σ ∧ XrtNoSender e σ ∧ XrcQuiet p σ ∧ XrtReplyFree r σ)) ∨
  ∃ n, XncPre aag p e n σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none

/-- The covered branches of `receiveIpc p (endpointCap e …) true (replyCap r m)`: a waiting Call, with or without Grant. -/
abbrev XrtReplyPre (aag : PASX L) (p e r : ObjRef) (σ : State DetExt) : Prop := XrtReplyPreG aag p e r (XrtCallPartner aag p e r) σ

/-- **`receiveIpc` with a Reply cap (blocking), stitched, for any waiting-Call branch `Part`: respects reads.** -/
theorem xrt_reply_gen_rr (aag : PASX L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef)
    (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) (Part : State DetExt → Prop)
    (hpart : ReadsRespectsX aag l Part (receiveIpc (Z := DetExt) p (.endpointCap e badge R) true (.replyCap r m) : SMonad DetExt Unit))
    (hhs : ∀ σ, Part σ → XrtHasSend e σ) (hq : ∀ σ, Part σ → XncQuietTcb p σ) :
    ReadsRespectsX aag l (XrtReplyPreG aag p e r Part)
      (receiveIpc (Z := DetExt) p (.endpointCap e badge R) true (.replyCap r m) : SMonad DetExt Unit) := by
  have hnop := xrt_noSender_reply_rr aag l p e r badge R (rc := .replyCap r m) ⟨m, rfl⟩
  have hpn := hpart.xst_or hnop (fun s t hI hA hs ht => xrt_has_not_no he hI hA (hhs s hs) ht.2.1)
    (fun s t hI hA hs ht => xrt_no_not_has he hI hA hs.2.1 (hhs t ht))
  have hp := xnc_canRead_subject hown
  have hbd : ReadsRespectsX aag l
      (fun σ : State DetExt => ∃ n, XncPre aag p e n σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none)
      (receiveIpc (Z := DetExt) p (.endpointCap e badge R) true (.replyCap r m) : SMonad DetExt Unit) := by
    refine ReadsRespectsX.xst_ex (P := fun n σ => XncPre aag p e n σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none)
      (fun n => ?_) ?_
    · rintro s t hI hA ⟨⟨hs, hed⟩, hrs⟩ ⟨⟨ht, -⟩, hrt⟩ x hx y hy
      exact xnc_receiveIpc_bound_reply_rr aag l p e n r (hed.canRead hown) badge R m true s t hI hA ⟨hs, hrs⟩ ⟨ht, hrt⟩
        x hx y hy
    · rintro s t hI hA n n' ⟨⟨hs, -⟩, -⟩ ⟨⟨ht, -⟩, -⟩
      exact xnc_bound_unique hp hI hA hs ht
  have unb : ∀ σ : State DetExt, (Part σ ∨ (xbl_EpWaitReplyPre aag p e r σ ∧ XrtNoSender e σ ∧ XrcQuiet p σ ∧ XrtReplyFree r σ)) →
      XncQuietTcb p σ := by
    rintro σ (h | ⟨h, -, hu, -⟩)
    · exact hq σ h
    · exact ⟨h.thread, hu⟩
  exact hpn.xst_or hbd
    (fun s t hI hA hs hb => by obtain ⟨n, ht, -⟩ := hb; exact xnc_quiet_not_bound hown hI hA (unb s hs) ht)
    (fun s t hI hA hb ht => by obtain ⟨n, hs, -⟩ := hb; exact xnc_bound_not_quiet hown hI hA hs (unb t ht))

/-- The waiting-Call branch: a Call with or without Grant from a sender without a scheduling context. -/
theorem xrt_callPartner_rr (aag : PASX L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef) (he : aag.canRead e) :
    ReadsRespectsX aag l (XrtCallPartner aag p e r)
      (receiveIpc (Z := DetExt) p (.endpointCap e badge R) true (.replyCap r m) : SMonad DetExt Unit) := by
  refine ReadsRespectsX.xst_ex (P := fun (i : ObjRef × SenderPayload) σ =>
    XrpCallWait p e i.1 r i.2 σ ∧ i.2.senderIsCall = true ∧ xbl_EpPeer aag i.1 e) (fun i => ?_) ?_
  · by_cases hd : aag.canRead i.1
    · rintro s t hI hA ⟨hs, hc, -⟩ ⟨ht, -, -⟩ x hx y hy
      cases hg : i.2.senderCanGrant <;> cases hgr : i.2.senderCanGrantReply
      · exact xrg_receiveIpc_nogrant_rr aag l p e i.1 r i.2 hd hc ⟨hg, hgr⟩ badge R m true s t hI hA hs ht x hx y hy
      · exact xrp_receiveIpc_call_rr aag l p e i.1 r i.2 hd hc (Or.inr hgr) badge R m true s t hI hA hs ht x hx y hy
      · exact xrp_receiveIpc_call_rr aag l p e i.1 r i.2 hd hc (Or.inl hg) badge R m true s t hI hA hs ht x hx y hy
      · exact xrp_receiveIpc_call_rr aag l p e i.1 r i.2 hd hc (Or.inl hg) badge R m true s t hI hA hs ht x hx y hy
    · intro s t hI hA hs; exact (hd (hs.2.2.xst_read he)).elim
  · rintro s t hI hA i j ⟨hs, -, ps⟩ ⟨ht, -, -⟩
    exact xrt_sender_unique he hI hA hs.toXrpHeadG ht.toXrpHeadG ps

theorem xrt_callPartner_has {aag : PASX L} {p e r : ObjRef} {σ : State DetExt} (h : XrtCallPartner aag p e r σ) : XrtHasSend e σ := by
  obtain ⟨i, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩

theorem xrt_callPartner_quiet {aag : PASX L} {p e r : ObjRef} {σ : State DetExt} (h : XrtCallPartner aag p e r σ) : XncQuietTcb p σ := by
  obtain ⟨i, h, -⟩ := h; obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer; exact ⟨⟨xr, hkr⟩, h.unbound⟩

/-- **`receiveIpc` with a Reply cap (blocking), stitched, a Call with or without Grant: respects reads.** -/
theorem xrt_receiveIpc_reply_rr (aag : PASX L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef)
    (hown : aag.objAbs p = aag.subject) (he : aag.canRead e) :
    ReadsRespectsX aag l (XrtReplyPre aag p e r)
      (receiveIpc (Z := DetExt) p (.endpointCap e badge R) true (.replyCap r m) : SMonad DetExt Unit) :=
  xrt_reply_gen_rr aag l badge R m p e r hown he (XrtCallPartner aag p e r)
    (xrt_callPartner_rr aag l badge R m p e r he) (fun _ h => xrt_callPartner_has h) (fun _ h => xrt_callPartner_quiet h)

end

end Fl4Proofs.P4
