/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: the stitched `sendIpc` without donation** (port of the A64 `ConfSendTop`):
`xst_sendIpc_rr`. Partner branches: plain Send, Call with and without Grant / GrantReply; no receiver: blocking waits,
non-blocking is dropped. The branch is read off the endpoint (readable). Scope: `canDonate = false`; the partner transfer is
registers only (`xix_RegsPre`), the receiver has no scheduling context; a plain Send's receiver has no Reply object. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcNoGrantX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `ReadsRespects` moves to a computation with the same outcomes on a stronger precondition. -/
theorem ReadsRespectsX.xst_of_agree {α : Type} {aag : PASX L} {l : L} {P Q : State DetExt → Prop} {f g : NonDet (State DetExt) α}
    (h : ReadsRespectsX aag l P f) (hP : ∀ s, Q s → P s) (e : ∀ s, Q s → g s = f s) : ReadsRespectsX aag l Q g := by
  intro s t hI hA hs ht x hx y hy
  rw [e s hs] at hx
  rw [e t ht] at hy
  exact h s t hI hA (hP s hs) (hP t ht) x hx y hy

/-- The endpoint at `e` has no receiver queued. -/
def XstNoReceiver (e : ObjRef) (σ : State DetExt) : Prop :=
  ∀ q, σ.kheap e = some (.endpoint q) → q = .idleEP ∨ ∃ ts, q = .sendEP ts

/-- **A blocking `sendIpc` with no receiver respects reads.** -/
theorem xst_block_rr (aag : PASX L) (l : L) (call : Bool) (badge : Badge) (cg cgr cd : Bool)
    (p e : ObjRef) : ReadsRespectsX aag l (fun σ : State DetExt => xbl_EpWaitPre aag p e σ ∧ XstNoReceiver e σ)
      (sendIpc true call badge cg cgr cd p e) := by
  refine (xbl_rr_sendIpcBlocked aag l p e badge cg cgr call).xst_of_agree (fun _ h => h.1) fun σ h => ?_
  obtain ⟨q, hq, -⟩ := h.1.ep
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hq)]
  rcases h.2 q hq with rfl | ⟨ts, rfl⟩ <;> rfl

/-- Two preconditions the runs cannot be split across: `ReadsRespects` of the union. -/
theorem ReadsRespectsX.xst_or {α : Type} {aag : PASX L} {l : L} {P Q : State DetExt → Prop} {f : NonDet (State DetExt) α}
    (hP : ReadsRespectsX aag l P f) (hQ : ReadsRespectsX aag l Q f)
    (hPQ : ∀ s t, ReadsEquivX aag s t → AffectsEquivX aag l s t → P s → Q t → False)
    (hQP : ∀ s t, ReadsEquivX aag s t → AffectsEquivX aag l s t → Q s → P t → False) :
    ReadsRespectsX aag l (fun σ => P σ ∨ Q σ) f := by
  intro s t hI hA hs ht x hx y hy
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact hP s t hI hA hs ht x hx y hy
  · exact (hPQ s t hI hA hs ht).elim
  · exact (hQP s t hI hA hs ht).elim
  · exact hQ s t hI hA hs ht x hx y hy

/-- A precondition indexed by a choice that is the same in both runs. -/
theorem ReadsRespectsX.xst_ex {α ι : Type} {aag : PASX L} {l : L} {P : ι → State DetExt → Prop} {f : NonDet (State DetExt) α}
    (h : ∀ i, ReadsRespectsX aag l (P i) f)
    (u : ∀ s t, ReadsEquivX aag s t → AffectsEquivX aag l s t → ∀ i j, P i s → P j t → i = j) :
    ReadsRespectsX aag l (fun σ => ∃ i, P i σ) f := by
  intro s t hI hA ⟨i, hs⟩ ⟨j, ht⟩ x hx y hy
  obtain rfl := u s t hI hA i j hs ht
  exact h i s t hI hA hs ht x hx y hy

/-- The endpoint at `e` has a receiver at the head of its queue. -/
def XstHasRecv (e : ObjRef) (σ : State DetExt) : Prop := ∃ d q, σ.kheap e = some (.endpoint (.recvEP (d :: q)))

theorem xst_has_not_no {aag : PASX L} {l : L} {e : ObjRef} (he : aag.canRead e) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hs : XstHasRecv e s) (ht : XstNoReceiver e t) : False := by
  obtain ⟨d, q, hq⟩ := hs
  have := xix_kheap_eq hI hA (Or.inl he)
  rw [hq] at this
  rcases ht _ this.symm with h | ⟨ts, h⟩ <;> cases h

theorem xst_no_not_has {aag : PASX L} {l : L} {e : ObjRef} (he : aag.canRead e) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hs : XstNoReceiver e s) (ht : XstHasRecv e t) : False := by
  obtain ⟨d, q, hq⟩ := ht
  have := xix_kheap_eq hI hA (Or.inl he)
  rw [hq] at this
  rcases hs _ this with h | ⟨ts, h⟩ <;> cases h

/-- A non-blocking `sendIpc` on an endpoint with no receiver does nothing. -/
theorem xst_nb_rr (aag : PASX L) (l : L) (call : Bool) (badge : Badge) (cg cgr cd : Bool) (p e : ObjRef) :
    ReadsRespectsX aag l (fun σ : State DetExt => (∃ q, σ.kheap e = some (.endpoint q)) ∧ XstNoReceiver e σ)
      (sendIpc (Z := DetExt) false call badge cg cgr cd p e) := by
  refine xix_rr_of_step id (fun σ ⟨⟨q, hq⟩, h⟩ => ?_) (fun s t hI hA _ _ => ⟨hI, hA⟩)
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hq)]
  rcases h q hq with rfl | ⟨ts, rfl⟩ <;> rfl

/-- Whoever reads an endpoint reads each thread that may be queued at it. -/
theorem xbl_EpPeer.xst_read {aag : PASX L} {y e : ObjRef} (h : xbl_EpPeer aag y e) (he : aag.canRead e) : aag.canRead y := by
  obtain ⟨a, ha, hm⟩ := h
  rcases ha with rfl | rfl | rfl
  · exact .epSenders he hm
  · exact .epCallers he hm
  · exact .epReceivers he hm

/-- The head receiver is the same in both runs. -/
theorem xst_head_unique {aag : PASX L} {l : L} {e : ObjRef} (he : aag.canRead e) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {d d' : ObjRef} {q q' : List ObjRef}
    (hq : s.kheap e = some (.endpoint (.recvEP (d :: q)))) (hq' : t.kheap e = some (.endpoint (.recvEP (d' :: q')))) :
    d = d' := by
  have e1 := xix_kheap_eq hI hA (Or.inl he)
  rw [hq, hq'] at e1
  exact (by simpa using e1 : _ ∧ _).1

/-- A receiver with no Reply object, `xbl_EpPeer`: at most one choice of `d`. -/
def XstPartA (aag : PASX L) (p e : ObjRef) (g : Bool) (σ : State DetExt) : Prop :=
  ∃ d, XspRecvHead p e d g none σ ∧ xbl_EpPeer aag d e

/-- A receiver linked to a Reply object. -/
def XstPartB (aag : PASX L) (p e : ObjRef) (g : Bool) (σ : State DetExt) : Prop :=
  ∃ i : ObjRef × ObjRef, XspCallHead p e i.1 i.2 g σ ∧ xbl_EpPeer aag i.1 e

theorem xst_partA_rr {aag : PASX L} {l : L} {p e : ObjRef} {g : Bool} (he : aag.canRead e)
    {f : NonDet (State DetExt) Unit} (h : ∀ d, aag.canRead d → ReadsRespectsX aag l (XspRecvHead p e d g none) f) :
    ReadsRespectsX aag l (XstPartA aag p e g) f := by
  refine ReadsRespectsX.xst_ex (P := fun d σ => XspRecvHead p e d g none σ ∧ xbl_EpPeer aag d e) (fun d => ?_) ?_
  · by_cases hd : aag.canRead d
    · exact (h d hd).xst_of_agree (fun _ x => x.1) (fun _ _ => rfl)
    · intro s t hI hA hs; exact (hd (hs.2.xst_read he)).elim
  · rintro s t hI hA d d' ⟨hs, -⟩ ⟨ht, -⟩
    obtain ⟨q, hq⟩ := hs.ep
    obtain ⟨q', hq'⟩ := ht.ep
    exact xst_head_unique he hI hA hq hq'

theorem xst_partB_rr {aag : PASX L} {l : L} {p e : ObjRef} {g : Bool} (he : aag.canRead e)
    {f : NonDet (State DetExt) Unit} (h : ∀ d r, aag.canRead d → ReadsRespectsX aag l (XspCallHead p e d r g) f) :
    ReadsRespectsX aag l (XstPartB aag p e g) f := by
  refine ReadsRespectsX.xst_ex (P := fun (i : ObjRef × ObjRef) σ => XspCallHead p e i.1 i.2 g σ ∧ xbl_EpPeer aag i.1 e) (fun i => ?_) ?_
  · by_cases hd : aag.canRead i.1
    · exact (h i.1 i.2 hd).xst_of_agree (fun _ x => x.1) (fun _ _ => rfl)
    · intro s t hI hA hs; exact (hd (hs.2.xst_read he)).elim
  · rintro s t hI hA ⟨d, r⟩ ⟨d', r'⟩ ⟨hs, pe⟩ ⟨ht, -⟩
    obtain ⟨q, hq⟩ := hs.ep
    obtain ⟨q', hq'⟩ := ht.ep
    have dd : d = d' := xst_head_unique he hI hA hq hq'
    subst dd
    have e2 := xix_kheap_eq hI hA (Or.inl (pe.xst_read he))
    obtain ⟨-, xs, xr, -, hkr, -⟩ := hs.xfer
    obtain ⟨-, xs', xr', -, hkr', -⟩ := ht.xfer
    rw [hkr, hkr'] at e2
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at e2
    subst e2
    obtain ⟨⟨pl, h1⟩, -⟩ := hs.dest _ hkr
    obtain ⟨⟨pl', h2⟩, -⟩ := ht.dest _ hkr'
    rw [h1] at h2
    injection h2 with _ h3 _
    exact congrArg (fun r => (d, r)) (Option.some.inj h3)

/-- The partner branches of `sendIpc block call … cg cgr p e`. -/
def XstPartnerPre (aag : PASX L) (p e : ObjRef) (call cg cgr : Bool) (σ : State DetExt) : Prop :=
  match call, (cg || cgr) with
  | false, _ => XstPartA aag p e cg σ
  | true, true => XstPartB aag p e cg σ
  | true, false => XstPartA aag p e false σ ∨ XstPartB aag p e false σ

theorem xst_partA_has {aag : PASX L} {p e : ObjRef} {g : Bool} {σ : State DetExt} (h : XstPartA aag p e g σ) : XstHasRecv e σ := by
  obtain ⟨d, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨d, q, hq⟩

theorem xst_partB_has {aag : PASX L} {p e : ObjRef} {g : Bool} {σ : State DetExt} (h : XstPartB aag p e g σ) : XstHasRecv e σ := by
  obtain ⟨i, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩

theorem xst_partner_has {aag : PASX L} {p e : ObjRef} {call cg cgr : Bool} {σ : State DetExt}
    (h : XstPartnerPre aag p e call cg cgr σ) : XstHasRecv e σ := by
  cases call <;> cases cg <;> cases cgr <;> simp only [XstPartnerPre, Bool.false_or, Bool.true_or, Bool.or_false] at h
  all_goals first
    | exact xst_partA_has h
    | exact xst_partB_has h
    | exact h.elim xst_partA_has xst_partB_has

/-- A Call without Grant / GrantReply to a waiting receiver, linked to a Reply object or not. `canDonate` is not used: the sender
goes inactive. -/
theorem xst_partnerAB_rr (aag : PASX L) (l : L) (block : Bool) (badge : Badge) (cd : Bool) (p e : ObjRef)
    (hp : aag.canRead p) (he : aag.canRead e) :
    ReadsRespectsX aag l (fun σ => XstPartA aag p e false σ ∨ XstPartB aag p e false σ)
      (sendIpc (Z := DetExt) block true badge false false cd p e) := by
  have L3 : ReadsRespectsX aag l (XstPartA aag p e false) (sendIpc (Z := DetExt) block true badge false false cd p e) :=
    xst_partA_rr he fun d _ => xng_sendIpc_plain_rr aag l p e d hp block badge
  have L4 : ReadsRespectsX aag l (XstPartB aag p e false) (sendIpc (Z := DetExt) block true badge false false cd p e) :=
    xst_partB_rr he fun d r _ => xng_sendIpc_linked_rr aag l p e d r hp block badge
  refine L3.xst_or L4 ?_ ?_
  · rintro s t hI hA ⟨d, hs, -⟩ ⟨i, ht, pe⟩
    obtain ⟨q, hq⟩ := hs.ep
    obtain ⟨q', hq'⟩ := ht.ep
    have dd := xst_head_unique he hI hA hq hq'
    subst dd
    have e2 := xix_kheap_eq hI hA (Or.inl (pe.xst_read he))
    obtain ⟨-, xs, xr, -, hkr, -⟩ := hs.xfer
    obtain ⟨-, xs', xr', -, hkr', -⟩ := ht.xfer
    rw [hkr, hkr'] at e2
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at e2
    subst e2
    obtain ⟨pl, h1⟩ := (hs.dest _ hkr).1
    obtain ⟨⟨pl', h2⟩, -⟩ := ht.dest _ hkr'
    rw [h1] at h2
    injection h2 with _ h3 _
    exact absurd h3 (by simp)
  · rintro s t hI hA ⟨i, hs, pe⟩ ⟨d, ht, -⟩
    obtain ⟨q, hq⟩ := hs.ep
    obtain ⟨q', hq'⟩ := ht.ep
    have dd := xst_head_unique he hI hA hq hq'
    subst dd
    have e2 := xix_kheap_eq hI hA (Or.inl (pe.xst_read he))
    obtain ⟨-, xs, xr, -, hkr, -⟩ := hs.xfer
    obtain ⟨-, xs', xr', -, hkr', -⟩ := ht.xfer
    rw [hkr, hkr'] at e2
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at e2
    subst e2
    obtain ⟨⟨pl, h1⟩, -⟩ := hs.dest _ hkr
    obtain ⟨⟨pl', h2⟩, -⟩ := ht.dest _ hkr'
    rw [h1] at h2
    injection h2 with _ h3 _
    exact absurd h3 (by simp)

theorem xst_partner_rr (aag : PASX L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (hp : aag.canRead p) (he : aag.canRead e) :
    ReadsRespectsX aag l (XstPartnerPre aag p e call cg cgr) (sendIpc (Z := DetExt) block call badge cg cgr false p e) := by
  have L1 : ∀ g : Bool, ReadsRespectsX aag l (XstPartA aag p e g) (sendIpc (Z := DetExt) block false badge g cgr false p e) := fun g =>
    xst_partA_rr he fun d _ => xsp_sendIpc_plain_rr aag l p e d hp block badge g cgr
  have L2 : ∀ g : Bool, (g = true ∨ cgr = true) →
      ReadsRespectsX aag l (XstPartB aag p e g) (sendIpc (Z := DetExt) block true badge g cgr false p e) := fun g hg =>
    xst_partB_rr he fun d r _ => xsp_sendIpc_call_rr aag l p e d r hp block badge g cgr hg
  have L34 := xst_partnerAB_rr aag l block badge false p e hp he
  cases call <;> cases cg <;> cases cgr
  · exact L1 false
  · exact L1 false
  · exact L1 true
  · exact L1 true
  · exact L34
  · exact L2 false (Or.inr rfl)
  · exact L2 true (Or.inl rfl)
  · exact L2 true (Or.inl rfl)

/-- No receiver at the endpoint: a blocking Send waits, a non-blocking one is dropped. -/
abbrev XstNoPartnerPre (aag : PASX L) (p e : ObjRef) (block : Bool) (σ : State DetExt) : Prop :=
  (block = true ∧ xbl_EpWaitPre aag p e σ ∧ XstNoReceiver e σ) ∨ (block = false ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ XstNoReceiver e σ)

theorem XstNoPartnerPre.noRecv {aag : PASX L} {p e : ObjRef} {block : Bool} {σ : State DetExt} (h : XstNoPartnerPre aag p e block σ) :
    XstNoReceiver e σ := h.elim (fun h => h.2.2) (fun h => h.2.2)

/-- `canDonate` plays no role without a receiver. -/
theorem xst_noPartner_rr (aag : PASX L) (l : L) (block call : Bool) (badge : Badge) (cg cgr cd : Bool) (p e : ObjRef) :
    ReadsRespectsX aag l (XstNoPartnerPre aag p e block) (sendIpc (Z := DetExt) block call badge cg cgr cd p e) := by
  cases block
  · refine (xst_nb_rr aag l call badge cg cgr cd p e).xst_of_agree ?_ (fun _ _ => rfl)
    rintro σ (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact h
  · refine (xst_block_rr aag l call badge cg cgr cd p e).xst_of_agree ?_ (fun _ _ => rfl)
    rintro σ (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h (by decide)

/-- The covered branches of `sendIpc block call … cg cgr p e`. -/
def XstSendPre (aag : PASX L) (p e : ObjRef) (block call cg cgr : Bool) (σ : State DetExt) : Prop :=
  XstPartnerPre aag p e call cg cgr σ ∨ XstNoPartnerPre aag p e block σ

/-- **`sendIpc`, stitched, with the no-grant arms: respects reads** (no `hg`). -/
theorem xst_sendIpc_rr (aag : PASX L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (hp : aag.canRead p) (he : aag.canRead e) :
    ReadsRespectsX aag l (XstSendPre aag p e block call cg cgr) (sendIpc (Z := DetExt) block call badge cg cgr false p e) :=
  (xst_partner_rr aag l block call badge cg cgr p e hp he).xst_or (xst_noPartner_rr aag l block call badge cg cgr false p e)
    (fun s t hI hA hs ht => xst_has_not_no he hI hA (xst_partner_has hs) ht.noRecv)
    (fun s t hI hA hs ht => xst_no_not_has he hI hA hs.noRecv (xst_partner_has ht))

end

end Fl4Proofs.P4
