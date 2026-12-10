/-
P4 (DESIGN.md §9), confidentiality **C3b, the stitched `sendIpc`** (l4v `send_ipc_reads_respects`): the whole function, on every
state where it takes one of the branches proved so far, as one `ReadsRespects` theorem. The branch is read off the endpoint, which
the caller observes (`canRead e`), so it is the same in both runs.

Branches covered (`SendPre`): a plain Send, a Call with Grant or GrantReply, and a Call without either (the sender goes
inactive), to a waiting receiver (`P4/ConfSendPartner`, `P4/ConfNoGrant`); a blocking Send / Call, or a non-blocking one, on an
endpoint with no receiver (`P4/ConfIpcNoPartner`).

**Scope preconditions** (each is a named hypothesis or a field of the predicates, to be removed by the line named):
* `canDonate = false`: scheduling-context donation to the receiver. Removed by the donation / return line (C3d).
* the partner branch is the register-only transfer (`TransferRegsPre`: no IPC buffers, no extra caps, sender without a fault), the
  receiver has no scheduling context. Removed by the full-transfer line (C3e) and the donation line (C3d).
* plain partner: the receiver's Reply object is `none` (a plain Send to a receiver that has one is the C3d line); a Call's receiver
  is linked to a Reply object, or has none and the Call has neither Grant nor GrantReply.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSendPartner
import Fl4ProofsA64.P4.ConfNoGrant
import Fl4ProofsA64.P4.ConfIpcNoPartner

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- Two preconditions the runs cannot be split across: `ReadsRespects` of the union. -/
theorem ReadsRespects.or {α : Type} {aag : PASA L} {l : L} {P Q : State Z → Prop} {f : NonDet (State Z) α}
    (hP : ReadsRespects aag l P f) (hQ : ReadsRespects aag l Q f)
    (hPQ : ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → P s → Q t → False)
    (hQP : ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → Q s → P t → False) :
    ReadsRespects aag l (fun σ => P σ ∨ Q σ) f := by
  intro s t hI hA hs ht x hx y hy
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact hP s t hI hA hs ht x hx y hy
  · exact (hPQ s t hI hA hs ht).elim
  · exact (hQP s t hI hA hs ht).elim
  · exact hQ s t hI hA hs ht x hx y hy

/-- A precondition indexed by a choice that is the same in both runs. -/
theorem ReadsRespects.ex {α ι : Type} {aag : PASA L} {l : L} {P : ι → State Z → Prop} {f : NonDet (State Z) α}
    (h : ∀ i, ReadsRespects aag l (P i) f)
    (u : ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → ∀ i j, P i s → P j t → i = j) :
    ReadsRespects aag l (fun σ => ∃ i, P i σ) f := by
  intro s t hI hA ⟨i, hs⟩ ⟨j, ht⟩ x hx y hy
  obtain rfl := u s t hI hA i j hs ht
  exact h i s t hI hA hs ht x hx y hy

/-- The endpoint at `e` has a receiver at the head of its queue. -/
def HasRecv (e : ObjRef) (σ : State Z) : Prop := ∃ d q, σ.kheap e = some (.endpoint (.recvEP (d :: q)))

theorem hasRecv_not_noReceiver {aag : PASA L} {l : L} {e : ObjRef} (he : aag.canRead e) {s t : State Z}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : HasRecv e s) (ht : NoReceiver e t) : False := by
  obtain ⟨d, q, hq⟩ := hs
  have := kheap_eq_of_obs hI hA (Or.inl he)
  rw [hq] at this
  rcases ht _ this.symm with h | ⟨ts, h⟩ <;> cases h

theorem noReceiver_not_hasRecv {aag : PASA L} {l : L} {e : ObjRef} (he : aag.canRead e) {s t : State Z}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : NoReceiver e s) (ht : HasRecv e t) : False := by
  obtain ⟨d, q, hq⟩ := ht
  have := kheap_eq_of_obs hI hA (Or.inl he)
  rw [hq] at this
  rcases hs _ this with h | ⟨ts, h⟩ <;> cases h

/-- A non-blocking `sendIpc` on an endpoint with no receiver does nothing. -/
theorem sendIpc_nb_reads_respects (aag : PASA L) (l : L) (call : Bool) (badge : Badge) (cg cgr cd : Bool) (p e : ObjRef) :
    ReadsRespects aag l (fun σ : State Z => (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoReceiver e σ)
      (sendIpc (Z := Z) false call badge cg cgr cd p e) := by
  refine ReadsRespects.of_outcome_unit aag l id (fun σ ⟨⟨q, hq⟩, h⟩ => ?_) (fun s t hI hA _ _ => ⟨hI, hA⟩)
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hq)]
  rcases h q hq with rfl | ⟨ts, rfl⟩ <;> rfl

/-- Whoever reads an endpoint reads each thread that may be queued at it. -/
theorem EpPeer.read {aag : PASA L} {y e : ObjRef} (h : EpPeer aag y e) (he : aag.canRead e) : aag.canRead y := by
  obtain ⟨a, ha, hm⟩ := h
  rcases ha with rfl | rfl | rfl
  · exact .epSenders he hm
  · exact .epCallers he hm
  · exact .epReceivers he hm

/-- The head receiver is the same in both runs. -/
theorem recvhead_unique {aag : PASA L} {l : L} {e : ObjRef} (he : aag.canRead e) {s t : State Z}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {d d' : ObjRef} {q q' : List ObjRef}
    (hq : s.kheap e = some (.endpoint (.recvEP (d :: q)))) (hq' : t.kheap e = some (.endpoint (.recvEP (d' :: q')))) :
    d = d' := by
  have e1 := kheap_eq_of_obs hI hA (Or.inl he)
  rw [hq, hq'] at e1
  exact (by simpa using e1 : _ ∧ _).1

/-- A receiver with no Reply object, `EpPeer`: at most one choice of `d`. -/
def PartA (aag : PASA L) (p e : ObjRef) (g : Bool) (σ : State Z) : Prop :=
  ∃ d, RecvHead p e d g none σ ∧ EpPeer aag d e

/-- A receiver linked to a Reply object. -/
def PartB (aag : PASA L) (p e : ObjRef) (g : Bool) (σ : State Z) : Prop :=
  ∃ i : ObjRef × ObjRef, CallHead p e i.1 i.2 g σ ∧ EpPeer aag i.1 e

theorem partA_rr {aag : PASA L} {l : L} {p e : ObjRef} {g : Bool} (he : aag.canRead e)
    {f : NonDet (State Z) Unit} (h : ∀ d, aag.canRead d → ReadsRespects aag l (RecvHead p e d g none) f) :
    ReadsRespects aag l (PartA aag p e g) f := by
  refine ReadsRespects.ex (P := fun d σ => RecvHead p e d g none σ ∧ EpPeer aag d e) (fun d => ?_) ?_
  · by_cases hd : aag.canRead d
    · exact (h d hd).of_agree (fun _ x => x.1) (fun _ _ => rfl)
    · intro s t hI hA hs; exact (hd (hs.2.read he)).elim
  · rintro s t hI hA d d' ⟨hs, -⟩ ⟨ht, -⟩
    obtain ⟨q, hq⟩ := hs.ep
    obtain ⟨q', hq'⟩ := ht.ep
    exact recvhead_unique he hI hA hq hq'

theorem partB_rr {aag : PASA L} {l : L} {p e : ObjRef} {g : Bool} (he : aag.canRead e)
    {f : NonDet (State Z) Unit} (h : ∀ d r, aag.canRead d → ReadsRespects aag l (CallHead p e d r g) f) :
    ReadsRespects aag l (PartB aag p e g) f := by
  refine ReadsRespects.ex (P := fun (i : ObjRef × ObjRef) σ => CallHead p e i.1 i.2 g σ ∧ EpPeer aag i.1 e) (fun i => ?_) ?_
  · by_cases hd : aag.canRead i.1
    · exact (h i.1 i.2 hd).of_agree (fun _ x => x.1) (fun _ _ => rfl)
    · intro s t hI hA hs; exact (hd (hs.2.read he)).elim
  · rintro s t hI hA ⟨d, r⟩ ⟨d', r'⟩ ⟨hs, pe⟩ ⟨ht, -⟩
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
    exact congrArg (fun r => (d, r)) (Option.some.inj h3)

/-- The partner branches of `sendIpc block call … cg cgr p e`. -/
def PartnerPre (aag : PASA L) (p e : ObjRef) (call cg cgr : Bool) (σ : State Z) : Prop :=
  match call, (cg || cgr) with
  | false, _ => PartA aag p e cg σ
  | true, true => PartB aag p e cg σ
  | true, false => PartA aag p e false σ ∨ PartB aag p e false σ

theorem partA_hasRecv {aag : PASA L} {p e : ObjRef} {g : Bool} {σ : State Z} (h : PartA aag p e g σ) : HasRecv e σ := by
  obtain ⟨d, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨d, q, hq⟩

theorem partB_hasRecv {aag : PASA L} {p e : ObjRef} {g : Bool} {σ : State Z} (h : PartB aag p e g σ) : HasRecv e σ := by
  obtain ⟨i, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩

theorem partner_hasRecv {aag : PASA L} {p e : ObjRef} {call cg cgr : Bool} {σ : State Z}
    (h : PartnerPre aag p e call cg cgr σ) : HasRecv e σ := by
  cases call <;> cases cg <;> cases cgr <;> simp only [PartnerPre, Bool.false_or, Bool.true_or, Bool.or_false] at h
  all_goals first
    | exact partA_hasRecv h
    | exact partB_hasRecv h
    | exact h.elim partA_hasRecv partB_hasRecv

/-- A Call without Grant / GrantReply to a waiting receiver, linked to a Reply object or not. `canDonate` is not used: the sender
goes inactive. -/
theorem partnerAB_rr (aag : PASA L) (l : L) (block : Bool) (badge : Badge) (cd : Bool) (p e : ObjRef)
    (hp : aag.canRead p) (he : aag.canRead e) :
    ReadsRespects aag l (fun σ => PartA aag p e false σ ∨ PartB aag p e false σ)
      (sendIpc (Z := Z) block true badge false false cd p e) := by
  have L3 : ReadsRespects aag l (PartA aag p e false) (sendIpc (Z := Z) block true badge false false cd p e) :=
    partA_rr he fun d _ => sendIpc_nogrant_plain_reads_respects aag l p e d hp block badge
  have L4 : ReadsRespects aag l (PartB aag p e false) (sendIpc (Z := Z) block true badge false false cd p e) :=
    partB_rr he fun d r _ => sendIpc_nogrant_linked_reads_respects aag l p e d r hp block badge
  refine L3.or L4 ?_ ?_
  · rintro s t hI hA ⟨d, hs, -⟩ ⟨i, ht, pe⟩
    obtain ⟨q, hq⟩ := hs.ep
    obtain ⟨q', hq'⟩ := ht.ep
    have dd := recvhead_unique he hI hA hq hq'
    subst dd
    have e2 := kheap_eq_of_obs hI hA (Or.inl (pe.read he))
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
    have dd := recvhead_unique he hI hA hq hq'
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
    exact absurd h3 (by simp)

theorem partner_rr (aag : PASA L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (hp : aag.canRead p) (he : aag.canRead e) :
    ReadsRespects aag l (PartnerPre aag p e call cg cgr) (sendIpc (Z := Z) block call badge cg cgr false p e) := by
  have L1 : ∀ g : Bool, ReadsRespects aag l (PartA aag p e g) (sendIpc (Z := Z) block false badge g cgr false p e) := fun g =>
    partA_rr he fun d _ => sendIpc_plain_reads_respects aag l p e d hp block badge g cgr
  have L2 : ∀ g : Bool, (g = true ∨ cgr = true) →
      ReadsRespects aag l (PartB aag p e g) (sendIpc (Z := Z) block true badge g cgr false p e) := fun g hg =>
    partB_rr he fun d r _ => sendIpc_call_reads_respects aag l p e d r hp block badge g cgr hg
  have L34 := partnerAB_rr (Z := Z) aag l block badge false p e hp he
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
abbrev NoPartnerPre (aag : PASA L) (p e : ObjRef) (block : Bool) (σ : State Z) : Prop :=
  (block = true ∧ EpWaitPre aag p e σ ∧ NoReceiver e σ) ∨ (block = false ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoReceiver e σ)

theorem NoPartnerPre.noReceiver {aag : PASA L} {p e : ObjRef} {block : Bool} {σ : State Z} (h : NoPartnerPre aag p e block σ) :
    NoReceiver e σ := h.elim (fun h => h.2.2) (fun h => h.2.2)

/-- `canDonate` plays no role without a receiver. -/
theorem noPartner_rr (aag : PASA L) (l : L) (block call : Bool) (badge : Badge) (cg cgr cd : Bool) (p e : ObjRef) :
    ReadsRespects aag l (NoPartnerPre aag p e block) (sendIpc (Z := Z) block call badge cg cgr cd p e) := by
  cases block
  · refine (sendIpc_nb_reads_respects aag l call badge cg cgr cd p e).of_agree ?_ (fun _ _ => rfl)
    rintro σ (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact h
  · refine (sendIpc_noReceiver_reads_respects aag l call badge cg cgr cd p e).of_agree ?_ (fun _ _ => rfl)
    rintro σ (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h (by decide)

/-- The covered branches of `sendIpc block call … cg cgr p e`. -/
def SendPre (aag : PASA L) (p e : ObjRef) (block call cg cgr : Bool) (σ : State Z) : Prop :=
  PartnerPre aag p e call cg cgr σ ∨ NoPartnerPre aag p e block σ

/-- **`sendIpc`, stitched, with the no-grant arms: respects reads** (no `hg`). -/
theorem sendIpc_reads_respects (aag : PASA L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (hp : aag.canRead p) (he : aag.canRead e) :
    ReadsRespects aag l (SendPre aag p e block call cg cgr) (sendIpc (Z := Z) block call badge cg cgr false p e) :=
  (partner_rr aag l block call badge cg cgr p e hp he).or (noPartner_rr aag l block call badge cg cgr false p e)
    (fun s t hI hA hs ht => hasRecv_not_noReceiver he hI hA (partner_hasRecv hs) ht.noReceiver)
    (fun s t hI hA hs ht => noReceiver_not_hasRecv he hI hA hs.noReceiver (partner_hasRecv ht))

end

end Fl4ProofsA64.P4
