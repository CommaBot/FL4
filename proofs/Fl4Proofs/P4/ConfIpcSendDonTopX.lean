/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: `sendIpc` with `canDonate = true`, stitched** (port of the A64
`ConfSendDonTop`): `xdt_sendIpc_rr`. Donating partner branches (plain Send, Call), the Call without Grant (ignores `canDonate`),
and no receiver. The donated context is named by the sender's (readable) TCB, so it is the same in both runs. Scope: the fields of
`XsdHead` / `XcdHead` and readability of the donated context (`PasRefined` gives it from the sender); no `NoSwitch` and no
sporadic premise. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcSendTopX
import Fl4Proofs.P4.ConfIpcSendDonateX4

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The sender's context is the one its (readable) TCB names: the same in both runs. -/
theorem xdt_owns_unique {aag : PASX L} {l : L} {p e d : ObjRef} {g : Bool} {r r' : Option ObjRef} {sc sc' : ObjRef} {s t : State DetExt}
    (hp : aag.canRead p) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hs : XspRecvHead p e d g r s) (ht : XspRecvHead p e d g r' t)
    (os : ∀ x, s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc)
    (ot : ∀ x, t.kheap p = some (.tcb x) → x.tcbSchedContext = some sc') : sc = sc' := by
  obtain ⟨-, xs, -, hks, -⟩ := hs.xfer
  obtain ⟨-, xt, -, hkt, -⟩ := ht.xfer
  have c := xix_kheap_eq hI hA (Or.inl hp)
  rw [hks, hkt] at c
  have e : xs = xt := by simpa using c
  subst e
  exact Option.some.inj ((os xs hks).symm.trans (ot xs hkt))

/-- A receiver `d` with no Reply object, to which the sender `p` donates its context `sc`. -/
def XdtPart (aag : PASX L) (p e : ObjRef) (g : Bool) (σ : State DetExt) : Prop :=
  ∃ i : ObjRef × ObjRef, XsdHead aag p e i.1 g i.2 σ ∧ xbl_EpPeer aag i.1 e ∧ aag.canRead i.2

/-- A receiver `d` linked to a Reply object `r`, to which the sender `p` donates its context `sc`. -/
def XdtPartCall (aag : PASX L) (p e : ObjRef) (g : Bool) (σ : State DetExt) : Prop :=
  ∃ i : ObjRef × ObjRef × ObjRef, XcdHead aag p e i.1 i.2.1 g i.2.2 σ ∧ xbl_EpPeer aag i.1 e ∧ aag.canRead i.2.2

theorem xdt_part_rr {aag : PASX L} {l : L} {p e : ObjRef} {g : Bool} (hp : aag.canRead p) (he : aag.canRead e)
    {f : NonDet (State DetExt) Unit} (h : ∀ d sc, aag.canRead d → aag.canRead sc → ReadsRespectsX aag l (XsdHead aag p e d g sc) f) :
    ReadsRespectsX aag l (XdtPart aag p e g) f := by
  refine ReadsRespectsX.xst_ex (P := fun (i : ObjRef × ObjRef) σ => XsdHead aag p e i.1 g i.2 σ ∧ xbl_EpPeer aag i.1 e ∧ aag.canRead i.2) (fun i => ?_) ?_
  · by_cases hd : aag.canRead i.1 ∧ aag.canRead i.2
    · exact (h i.1 i.2 hd.1 hd.2).xst_of_agree (fun _ x => x.1) (fun _ _ => rfl)
    · intro s t hI hA hs; exact (hd ⟨hs.2.1.xst_read he, hs.2.2⟩).elim
  · rintro s t hI hA ⟨d, sc⟩ ⟨d', sc'⟩ ⟨hs, -⟩ ⟨ht, -⟩
    obtain ⟨q, hq⟩ := hs.ep
    obtain ⟨q', hq'⟩ := ht.ep
    have dd : d = d' := xst_head_unique he hI hA hq hq'
    subst dd
    exact congrArg (fun c => (d, c)) (xdt_owns_unique hp hI hA hs.toXspRecvHead ht.toXspRecvHead hs.owns ht.owns)

theorem xdt_partCall_rr {aag : PASX L} {l : L} {p e : ObjRef} {g : Bool} (hp : aag.canRead p) (he : aag.canRead e)
    {f : NonDet (State DetExt) Unit} (h : ∀ d r sc, aag.canRead d → aag.canRead sc → ReadsRespectsX aag l (XcdHead aag p e d r g sc) f) :
    ReadsRespectsX aag l (XdtPartCall aag p e g) f := by
  refine ReadsRespectsX.xst_ex (P := fun (i : ObjRef × ObjRef × ObjRef) σ => XcdHead aag p e i.1 i.2.1 g i.2.2 σ ∧ xbl_EpPeer aag i.1 e ∧ aag.canRead i.2.2)
    (fun i => ?_) ?_
  · by_cases hd : aag.canRead i.1 ∧ aag.canRead i.2.2
    · exact (h i.1 i.2.1 i.2.2 hd.1 hd.2).xst_of_agree (fun _ x => x.1) (fun _ _ => rfl)
    · intro s t hI hA hs; exact (hd ⟨hs.2.1.xst_read he, hs.2.2⟩).elim
  · rintro s t hI hA ⟨d, r, sc⟩ ⟨d', r', sc'⟩ ⟨hs, pe, -⟩ ⟨ht, -, -⟩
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
    have hr : r = r' := Option.some.inj h3
    subst hr
    have hsc := xdt_owns_unique hp hI hA hs.toXspRecvHead ht.toXspRecvHead hs.owns ht.owns
    exact congrArg (fun c => (d, r, c)) hsc

/-- The partner branches of `sendIpc block call … cg cgr true p e`. -/
def XdtPartnerPre (aag : PASX L) (p e : ObjRef) (call cg cgr : Bool) (σ : State DetExt) : Prop :=
  match call, (cg || cgr) with
  | false, _ => XdtPart aag p e cg σ
  | true, true => XdtPartCall aag p e cg σ
  | true, false => XstPartA aag p e false σ ∨ XstPartB aag p e false σ

theorem xdt_partner_has {aag : PASX L} {p e : ObjRef} {call cg cgr : Bool} {σ : State DetExt}
    (h : XdtPartnerPre aag p e call cg cgr σ) : XstHasRecv e σ := by
  cases call <;> cases cg <;> cases cgr <;> simp only [XdtPartnerPre, Bool.false_or, Bool.true_or, Bool.or_false] at h
  all_goals first
    | (obtain ⟨i, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩)
    | exact h.elim xst_partA_has xst_partB_has

theorem xdt_partner_rr (aag : PASX L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (hp : aag.canRead p) (he : aag.canRead e) :
    ReadsRespectsX aag l (XdtPartnerPre aag p e call cg cgr) (sendIpc (Z := DetExt) block call badge cg cgr true p e) := by
  have L1 : ∀ g : Bool, ReadsRespectsX aag l (XdtPart aag p e g) (sendIpc (Z := DetExt) block false badge g cgr true p e) := fun g =>
    xdt_part_rr hp he fun d sc hd hsc => xsd_sendIpc_donate_rr aag l p e d sc hp hd hsc block badge g cgr
  have L2 : ∀ g : Bool, (g = true ∨ cgr = true) →
      ReadsRespectsX aag l (XdtPartCall aag p e g) (sendIpc (Z := DetExt) block true badge g cgr true p e) := fun g hg =>
    xdt_partCall_rr hp he fun d r sc hd hsc => xcd_sendIpc_calldon_rr aag l p e d r sc hp hd hsc block badge g cgr hg
  have L34 := xst_partnerAB_rr aag l block badge true p e hp he
  cases call <;> cases cg <;> cases cgr
  · exact L1 false
  · exact L1 false
  · exact L1 true
  · exact L1 true
  · exact L34
  · exact L2 false (Or.inr rfl)
  · exact L2 true (Or.inl rfl)
  · exact L2 true (Or.inl rfl)

/-- The covered branches of `sendIpc block call … cg cgr true p e`. -/
def XdtSendPre (aag : PASX L) (p e : ObjRef) (block call cg cgr : Bool) (σ : State DetExt) : Prop :=
  XdtPartnerPre aag p e call cg cgr σ ∨ XstNoPartnerPre aag p e block σ

/-- **`sendIpc` with `canDonate = true`, stitched, respects reads**: the donating partner branches, the Call without Grant, and
no receiver. -/
theorem xdt_sendIpc_rr (aag : PASX L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (hp : aag.canRead p) (he : aag.canRead e) :
    ReadsRespectsX aag l (XdtSendPre aag p e block call cg cgr) (sendIpc (Z := DetExt) block call badge cg cgr true p e) :=
  (xdt_partner_rr aag l block call badge cg cgr p e hp he).xst_or (xst_noPartner_rr aag l block call badge cg cgr true p e)
    (fun s t hI hA hs ht => xst_has_not_no he hI hA (xdt_partner_has hs) ht.noRecv)
    (fun s t hI hA hs ht => xst_no_not_has he hI hA hs.noRecv (xdt_partner_has ht))

end

end Fl4Proofs.P4
