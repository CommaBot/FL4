/-
P4 (DESIGN.md §9), confidentiality **C3b, `sendIpc` with `canDonate = true`, stitched** (donation round 2): the partner branches of
`ConfSendTop` with the sender's context donated (`ConfSendDonate`, `ConfCallDonate`), the Call without Grant / GrantReply (which
ignores `canDonate`: `ConfNoGrant`), and the no-receiver branches (`noPartner_rr`). The branch is read off the endpoint and the
sender's own TCB (both readable), so it is the same in both runs.

The donated context of a run is named by the sender's TCB (readable, hence the same in both runs), so the choice `∃ sc` is
unique; the receiver and the Reply object are unique as in `partA_rr` / `partB_rr`.

**Scope preconditions** are the fields of `DonHead` / `DonCallHead` ([S] `NoSwitch`, non-sporadic context (to be removed by
`ConfRefill` (deferred)); `FreshStack` is removed: a non-empty reply stack is handled, with the context readable; the removal line of `NoSwitch` is not yet set). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSendTop
import Fl4ProofsA64.P4.ConfCallDonate

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- The sender's context is the one its (readable) TCB names: the same in both runs. -/
theorem owns_unique {aag : PASA L} {l : L} {p e d : ObjRef} {g : Bool} {r r' : Option ObjRef} {sc sc' : ObjRef} {s t : State Z}
    (hp : aag.canRead p) (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : RecvHead p e d g r s) (ht : RecvHead p e d g r' t)
    (os : ∀ x, s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc)
    (ot : ∀ x, t.kheap p = some (.tcb x) → x.tcbSchedContext = some sc') : sc = sc' := by
  obtain ⟨-, xs, -, hks, -⟩ := hs.xfer
  obtain ⟨-, xt, -, hkt, -⟩ := ht.xfer
  have c := kheap_eq_of_obs hI hA (Or.inl hp)
  rw [hks, hkt] at c
  have e : xs = xt := by simpa using c
  subst e
  exact Option.some.inj ((os xs hks).symm.trans (ot xs hkt))

/-- A receiver `d` with no Reply object, to which the sender `p` donates its context `sc`. -/
def PartDon (aag : PASA L) (p e : ObjRef) (g : Bool) (σ : State Z) : Prop :=
  ∃ i : ObjRef × ObjRef, DonHead p e i.1 g i.2 σ ∧ EpPeer aag i.1 e

/-- A receiver `d` linked to a Reply object `r`, to which the sender `p` donates its context `sc`. -/
def PartCallDon (aag : PASA L) (p e : ObjRef) (g : Bool) (σ : State Z) : Prop :=
  ∃ i : ObjRef × ObjRef × ObjRef, DonCallHead p e i.1 i.2.1 g i.2.2 σ ∧ EpPeer aag i.1 e ∧ aag.canRead i.2.2

theorem partDon_rr {aag : PASA L} {l : L} {p e : ObjRef} {g : Bool} (hp : aag.canRead p) (he : aag.canRead e)
    {f : NonDet (State Z) Unit} (h : ∀ d sc, aag.canRead d → ReadsRespects aag l (DonHead p e d g sc) f) :
    ReadsRespects aag l (PartDon aag p e g) f := by
  refine ReadsRespects.ex (P := fun (i : ObjRef × ObjRef) σ => DonHead p e i.1 g i.2 σ ∧ EpPeer aag i.1 e) (fun i => ?_) ?_
  · by_cases hd : aag.canRead i.1
    · exact (h i.1 i.2 hd).of_agree (fun _ x => x.1) (fun _ _ => rfl)
    · intro s t hI hA hs; exact (hd (hs.2.read he)).elim
  · rintro s t hI hA ⟨d, sc⟩ ⟨d', sc'⟩ ⟨hs, -⟩ ⟨ht, -⟩
    obtain ⟨q, hq⟩ := hs.ep
    obtain ⟨q', hq'⟩ := ht.ep
    have dd : d = d' := recvhead_unique he hI hA hq hq'
    subst dd
    exact congrArg (fun c => (d, c)) (owns_unique hp hI hA hs.toRecvHead ht.toRecvHead hs.owns ht.owns)

theorem partCallDon_rr {aag : PASA L} {l : L} {p e : ObjRef} {g : Bool} (hp : aag.canRead p) (he : aag.canRead e)
    {f : NonDet (State Z) Unit} (h : ∀ d r sc, aag.canRead d → aag.canRead sc → ReadsRespects aag l (DonCallHead p e d r g sc) f) :
    ReadsRespects aag l (PartCallDon aag p e g) f := by
  refine ReadsRespects.ex (P := fun (i : ObjRef × ObjRef × ObjRef) σ => DonCallHead p e i.1 i.2.1 g i.2.2 σ ∧ EpPeer aag i.1 e ∧ aag.canRead i.2.2)
    (fun i => ?_) ?_
  · by_cases hd : aag.canRead i.1 ∧ aag.canRead i.2.2
    · exact (h i.1 i.2.1 i.2.2 hd.1 hd.2).of_agree (fun _ x => x.1) (fun _ _ => rfl)
    · intro s t hI hA hs; exact (hd ⟨hs.2.1.read he, hs.2.2⟩).elim
  · rintro s t hI hA ⟨d, r, sc⟩ ⟨d', r', sc'⟩ ⟨hs, pe, -⟩ ⟨ht, -, -⟩
    obtain ⟨q, hq⟩ := hs.ep
    obtain ⟨q', hq'⟩ := ht.ep
    have dd : d = d' := recvhead_unique he hI hA hq hq'
    subst dd
    have e2 := kheap_eq_of_obs hI hA (Or.inl (pe.read he))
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
    have hsc := owns_unique hp hI hA hs.toRecvHead ht.toRecvHead hs.owns ht.owns
    exact congrArg (fun c => (d, r, c)) hsc

/-- The partner branches of `sendIpc block call … cg cgr true p e`. -/
def PartnerPreD (aag : PASA L) (p e : ObjRef) (call cg cgr : Bool) (σ : State Z) : Prop :=
  match call, (cg || cgr) with
  | false, _ => PartDon aag p e cg σ
  | true, true => PartCallDon aag p e cg σ
  | true, false => PartA aag p e false σ ∨ PartB aag p e false σ

theorem partnerD_hasRecv {aag : PASA L} {p e : ObjRef} {call cg cgr : Bool} {σ : State Z}
    (h : PartnerPreD aag p e call cg cgr σ) : HasRecv e σ := by
  cases call <;> cases cg <;> cases cgr <;> simp only [PartnerPreD, Bool.false_or, Bool.true_or, Bool.or_false] at h
  all_goals first
    | (obtain ⟨i, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩)
    | exact h.elim partA_hasRecv partB_hasRecv

theorem partnerD_rr (aag : PASA L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (hp : aag.canRead p) (he : aag.canRead e) :
    ReadsRespects aag l (PartnerPreD aag p e call cg cgr) (sendIpc (Z := Z) block call badge cg cgr true p e) := by
  have L1 : ∀ g : Bool, ReadsRespects aag l (PartDon aag p e g) (sendIpc (Z := Z) block false badge g cgr true p e) := fun g =>
    partDon_rr hp he fun d sc hd => sendIpc_donate_reads_respects aag l p e d sc hp hd block badge g cgr
  have L2 : ∀ g : Bool, (g = true ∨ cgr = true) →
      ReadsRespects aag l (PartCallDon aag p e g) (sendIpc (Z := Z) block true badge g cgr true p e) := fun g hg =>
    partCallDon_rr hp he fun d r sc hd hsc => sendIpc_calldon_reads_respects aag l p e d r sc hp hd hsc block badge g cgr hg
  have L34 := partnerAB_rr (Z := Z) aag l block badge true p e hp he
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
def SendDonPre (aag : PASA L) (p e : ObjRef) (block call cg cgr : Bool) (σ : State Z) : Prop :=
  PartnerPreD aag p e call cg cgr σ ∨ NoPartnerPre aag p e block σ

/-- **`sendIpc` with `canDonate = true`, stitched, respects reads**: the donating partner branches, the Call without Grant, and
no receiver. -/
theorem sendIpc_don_reads_respects (aag : PASA L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (hp : aag.canRead p) (he : aag.canRead e) :
    ReadsRespects aag l (SendDonPre aag p e block call cg cgr) (sendIpc (Z := Z) block call badge cg cgr true p e) :=
  (partnerD_rr aag l block call badge cg cgr p e hp he).or (noPartner_rr aag l block call badge cg cgr true p e)
    (fun s t hI hA hs ht => hasRecv_not_noReceiver he hI hA (partnerD_hasRecv hs) ht.noReceiver)
    (fun s t hI hA hs ht => noReceiver_not_hasRecv he hI hA hs.noReceiver (partnerD_hasRecv ht))

end

end Fl4ProofsA64.P4
