/-
P4 (DESIGN.md §9), confidentiality **C3b, the stitched `sendIpc`** (l4v `send_ipc_reads_respects`): the whole function, on every
state where it takes one of the branches proved so far, as one `ReadsRespects` theorem. The branch is read off the endpoint, which
the caller observes (`canRead e`), so it is the same in both runs.

Branches covered (`SendPre`): a plain Send or a Call (with Grant or GrantReply) to a waiting receiver (`P4/ConfSendPartner`); a
blocking Send / Call, or a non-blocking one, on an endpoint with no receiver (`P4/ConfIpcNoPartner`).

**Scope preconditions** (each is a named hypothesis of the theorem, to be removed by the line named):
* `NoDonate` (`canDonate = false`): scheduling-context donation to the receiver. Removed by the donation / return line (C3d).
* `RegsOnly`: the partner branch is the register-only transfer (`TransferRegsPre`: no IPC buffers, no extra caps, sender without
  a fault), the receiver has no scheduling context. Removed by the full-transfer line (C3e) and the donation line (C3d).
* plain partner: the receiver's Reply object is `none`; a plain Send to a receiver that has one (`replyUnlinkTcb`) is the C3d line.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSendPartner
import Fl4ProofsA64.P4.ConfIpcNoPartner

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- Two preconditions the runs cannot be split across: `ReadsRespects` of the union. -/
theorem ReadsRespects.or {α : Type} {aag : PASA L} {l : L} {P Q : State Unit → Prop} {f : NonDet (State Unit) α}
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
theorem ReadsRespects.ex {α ι : Type} {aag : PASA L} {l : L} {P : ι → State Unit → Prop} {f : NonDet (State Unit) α}
    (h : ∀ i, ReadsRespects aag l (P i) f)
    (u : ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → ∀ i j, P i s → P j t → i = j) :
    ReadsRespects aag l (fun σ => ∃ i, P i σ) f := by
  intro s t hI hA ⟨i, hs⟩ ⟨j, ht⟩ x hx y hy
  obtain rfl := u s t hI hA i j hs ht
  exact h i s t hI hA hs ht x hx y hy

/-- The endpoint at `e` has a receiver at the head of its queue. -/
def HasRecv (e : ObjRef) (σ : State Unit) : Prop := ∃ d q, σ.kheap e = some (.endpoint (.recvEP (d :: q)))

theorem hasRecv_not_noReceiver {aag : PASA L} {l : L} {e : ObjRef} (he : aag.canRead e) {s t : State Unit}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : HasRecv e s) (ht : NoReceiver e t) : False := by
  obtain ⟨d, q, hq⟩ := hs
  have := kheap_eq_of_obs hI hA (Or.inl he)
  rw [hq] at this
  rcases ht _ this.symm with h | ⟨ts, h⟩ <;> cases h

theorem noReceiver_not_hasRecv {aag : PASA L} {l : L} {e : ObjRef} (he : aag.canRead e) {s t : State Unit}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : NoReceiver e s) (ht : HasRecv e t) : False := by
  obtain ⟨d, q, hq⟩ := ht
  have := kheap_eq_of_obs hI hA (Or.inl he)
  rw [hq] at this
  rcases hs _ this with h | ⟨ts, h⟩ <;> cases h

/-- A non-blocking `sendIpc` on an endpoint with no receiver does nothing. -/
theorem sendIpc_nb_reads_respects (aag : PASA L) (l : L) (call : Bool) (badge : Badge) (cg cgr cd : Bool) (p e : ObjRef) :
    ReadsRespects aag l (fun σ : State Unit => (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoReceiver e σ)
      (sendIpc false call badge cg cgr cd p e) := by
  refine ReadsRespects.of_outcome_unit aag l id (fun σ ⟨⟨q, hq⟩, h⟩ => ?_) (fun s t hI hA _ _ => ⟨hI, hA⟩)
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hq)]
  rcases h q hq with rfl | ⟨ts, rfl⟩ <;> rfl

/-- The branches of `sendIpc block call … cg … p e` covered, with `block` and `call` fixed. -/
def SendPre (aag : PASA L) (p e : ObjRef) (block call cg : Bool) (σ : State Unit) : Prop :=
  ((call = false ∧ ∃ d, RecvHead p e d cg none σ) ∨ (call = true ∧ ∃ d r, CallHead p e d r cg σ ∧ EpPeer aag d e)) ∨
  ((block = true ∧ EpWaitPre aag p e σ ∧ NoReceiver e σ) ∨
    (block = false ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoReceiver e σ))

theorem sendPre_partner_recv {aag : PASA L} {p e : ObjRef} {block call cg : Bool} {σ : State Unit}
    (h : (call = false ∧ ∃ d, RecvHead p e d cg none σ) ∨ (call = true ∧ ∃ d r, CallHead p e d r cg σ ∧ EpPeer aag d e)) :
    HasRecv e σ := by
  rcases h with ⟨-, d, h⟩ | ⟨-, d, r, h, -⟩
  · obtain ⟨q, hq⟩ := h.ep; exact ⟨d, q, hq⟩
  · obtain ⟨q, hq⟩ := h.ep; exact ⟨d, q, hq⟩

/-- **`sendIpc`, stitched: respects reads** on the covered branches. `NoDonate` and `RegsOnly` are the scope preconditions in the
file docstring. -/
theorem sendIpc_reads_respects (aag : PASA L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (hp : aag.canRead p) (he : aag.canRead e) (hg : call = true → cg = true ∨ cgr = true) :
    ReadsRespects aag l (SendPre aag p e block call cg) (sendIpc block call badge cg cgr false p e) := by
  have hpart : ReadsRespects aag l
      (fun σ : State Unit => (call = false ∧ ∃ d, RecvHead p e d cg none σ) ∨
        (call = true ∧ ∃ d r, CallHead p e d r cg σ ∧ EpPeer aag d e)) (sendIpc block call badge cg cgr false p e) := by
    cases call
    · refine (ReadsRespects.ex (ι := ObjRef) (P := fun d σ => RecvHead p e d cg none σ)
        (fun d => sendIpc_plain_reads_respects aag l p e d hp block badge cg cgr) ?_).of_agree ?_ (fun _ _ => rfl)
      · intro s t hI hA d d' hs ht
        obtain ⟨q, hq⟩ := hs.ep
        obtain ⟨q', hq'⟩ := ht.ep
        have := kheap_eq_of_obs hI hA (Or.inl he)
        rw [hq, hq'] at this
        exact (by simpa using this : _ ∧ _).1
      · rintro σ (⟨-, d, h⟩ | ⟨h, -⟩)
        · exact ⟨d, h⟩
        · exact absurd h (by decide)
    · refine (ReadsRespects.ex (ι := ObjRef × ObjRef) (P := fun i σ => CallHead p e i.1 i.2 cg σ ∧ EpPeer aag i.1 e)
        (fun i => (sendIpc_call_reads_respects aag l p e i.1 i.2 hp block badge cg cgr (hg rfl)).of_agree
          (fun _ h => h.1) (fun _ _ => rfl)) ?_).of_agree ?_ (fun _ _ => rfl)
      · rintro s t hI hA ⟨d, r⟩ ⟨d', r'⟩ ⟨hs, pe⟩ ⟨ht, pe'⟩
        obtain ⟨q, hq⟩ := hs.ep
        obtain ⟨q', hq'⟩ := ht.ep
        have e1 := kheap_eq_of_obs hI hA (Or.inl he)
        rw [hq, hq'] at e1
        have dd : d = d' := (by simpa using e1 : _ ∧ _).1
        subst dd
        have e2 := kheap_eq_of_obs hI hA (pe.obs (Or.inl he))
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
      · rintro σ (⟨h, -⟩ | ⟨-, d, r, h, pe⟩)
        · exact absurd h (by decide)
        · exact ⟨(d, r), h, pe⟩
  have hnop : ReadsRespects aag l
      (fun σ : State Unit => (block = true ∧ EpWaitPre aag p e σ ∧ NoReceiver e σ) ∨
        (block = false ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoReceiver e σ)) (sendIpc block call badge cg cgr false p e) := by
    cases block
    · refine (sendIpc_nb_reads_respects aag l call badge cg cgr false p e).of_agree ?_ (fun _ _ => rfl)
      rintro σ (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact h
    · refine (sendIpc_noReceiver_reads_respects aag l call badge cg cgr false p e).of_agree ?_ (fun _ _ => rfl)
      rintro σ (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h (by decide)
  refine hpart.or hnop ?_ ?_
  · rintro s t hI hA hs (⟨-, -, ht⟩ | ⟨-, -, ht⟩) <;> exact hasRecv_not_noReceiver he hI hA (sendPre_partner_recv hs) ht
  · rintro s t hI hA (⟨-, -, hs⟩ | ⟨-, -, hs⟩) ht <;> exact noReceiver_not_hasRecv he hI hA hs (sendPre_partner_recv ht)

end

end Fl4ProofsA64.P4
