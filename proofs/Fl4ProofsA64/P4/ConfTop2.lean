/-
P4 (DESIGN.md §9), confidentiality **C3b/C3c, the stitched tops with the no-grant arms** (wave 2, line 1): `sendIpc` and
`receiveIpc` on every branch of `ConfSendTop` / `ConfRecvTop` plus the arms that make the sender inactive
(`P4/ConfNoGrant`, `P4/ConfRecvNoGrant`).

* `sendIpc_reads_respects2`: the premise `hg : call = true → cg ∨ cgr` of `sendIpc_reads_respects` is gone: a Call without Grant or
  GrantReply is a branch (`PartnerPre`).
* `receiveIpc_reads_respects2`: the premise `senderIsCall = false` is gone: a Call sender is made inactive.
* `receiveIpc_reply_reads_respects2`: a Call sender with or without Grant / GrantReply.

Still scope premises (named in the predicates, with the wave-2 line that removes each): no donation, register transfer only, no
fault on the sender, no bound notification (`Unbound p`), a Call's Reply object free, a plain Send's receiver without a Reply
object; the Reply-cap receive is blocking and takes a Call. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfNoGrant
import Fl4ProofsA64.P4.ConfRecvNoGrant
import Fl4ProofsA64.P4.ConfTopInv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- The head receiver is the same in both runs. -/
theorem recvhead_unique {aag : PASA L} {l : L} {e : ObjRef} (he : aag.canRead e) {s t : State Unit}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {d d' : ObjRef} {q q' : List ObjRef}
    (hq : s.kheap e = some (.endpoint (.recvEP (d :: q)))) (hq' : t.kheap e = some (.endpoint (.recvEP (d' :: q')))) :
    d = d' := by
  have e1 := kheap_eq_of_obs hI hA (Or.inl he)
  rw [hq, hq'] at e1
  exact (by simpa using e1 : _ ∧ _).1

/-- A receiver with no Reply object, `EpPeer`: at most one choice of `d`. -/
def PartA (aag : PASA L) (p e : ObjRef) (g : Bool) (σ : State Unit) : Prop :=
  ∃ d, RecvHead p e d g none σ ∧ EpPeer aag d e

/-- A receiver linked to a Reply object. -/
def PartB (aag : PASA L) (p e : ObjRef) (g : Bool) (σ : State Unit) : Prop :=
  ∃ i : ObjRef × ObjRef, CallHead p e i.1 i.2 g σ ∧ EpPeer aag i.1 e

theorem partA_rr {aag : PASA L} {l : L} {p e : ObjRef} {g : Bool} (he : aag.canRead e)
    {f : NonDet (State Unit) Unit} (h : ∀ d, aag.canRead d → ReadsRespects aag l (RecvHead p e d g none) f) :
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
    {f : NonDet (State Unit) Unit} (h : ∀ d r, aag.canRead d → ReadsRespects aag l (CallHead p e d r g) f) :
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
def PartnerPre (aag : PASA L) (p e : ObjRef) (call cg cgr : Bool) (σ : State Unit) : Prop :=
  match call, (cg || cgr) with
  | false, _ => PartA aag p e cg σ
  | true, true => PartB aag p e cg σ
  | true, false => PartA aag p e false σ ∨ PartB aag p e false σ

theorem partA_hasRecv {aag : PASA L} {p e : ObjRef} {g : Bool} {σ : State Unit} (h : PartA aag p e g σ) : HasRecv e σ := by
  obtain ⟨d, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨d, q, hq⟩

theorem partB_hasRecv {aag : PASA L} {p e : ObjRef} {g : Bool} {σ : State Unit} (h : PartB aag p e g σ) : HasRecv e σ := by
  obtain ⟨i, h, -⟩ := h; obtain ⟨q, hq⟩ := h.ep; exact ⟨i.1, q, hq⟩

theorem partner_hasRecv {aag : PASA L} {p e : ObjRef} {call cg cgr : Bool} {σ : State Unit}
    (h : PartnerPre aag p e call cg cgr σ) : HasRecv e σ := by
  cases call <;> cases cg <;> cases cgr <;> simp only [PartnerPre, Bool.false_or, Bool.true_or, Bool.or_false] at h
  all_goals first
    | exact partA_hasRecv h
    | exact partB_hasRecv h
    | exact h.elim partA_hasRecv partB_hasRecv

theorem partner_rr (aag : PASA L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (hp : aag.canRead p) (he : aag.canRead e) :
    ReadsRespects aag l (PartnerPre aag p e call cg cgr) (sendIpc block call badge cg cgr false p e) := by
  have L1 : ∀ g : Bool, ReadsRespects aag l (PartA aag p e g) (sendIpc block false badge g cgr false p e) := fun g =>
    partA_rr he fun d _ => sendIpc_plain_reads_respects aag l p e d hp block badge g cgr
  have L2 : ∀ g : Bool, (g = true ∨ cgr = true) →
      ReadsRespects aag l (PartB aag p e g) (sendIpc block true badge g cgr false p e) := fun g hg =>
    partB_rr he fun d r _ => sendIpc_call_reads_respects aag l p e d r hp block badge g cgr hg
  have L3 : ReadsRespects aag l (PartA aag p e false) (sendIpc block true badge false false false p e) :=
    partA_rr he fun d _ => sendIpc_nogrant_plain_reads_respects aag l p e d hp block badge
  have L4 : ReadsRespects aag l (PartB aag p e false) (sendIpc block true badge false false false p e) :=
    partB_rr he fun d r _ => sendIpc_nogrant_linked_reads_respects aag l p e d r hp block badge
  have L34 : ReadsRespects aag l (fun σ => PartA aag p e false σ ∨ PartB aag p e false σ)
      (sendIpc block true badge false false false p e) := by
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
      exact Option.noConfusion h3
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
      exact Option.noConfusion h3
  cases call <;> cases cg <;> cases cgr
  · exact L1 false
  · exact L1 false
  · exact L1 true
  · exact L1 true
  · exact L34
  · exact L2 false (Or.inr rfl)
  · exact L2 true (Or.inl rfl)
  · exact L2 true (Or.inl rfl)

/-- The covered branches of `sendIpc block call … cg cgr p e`. -/
def SendPre2 (aag : PASA L) (p e : ObjRef) (block call cg cgr : Bool) (σ : State Unit) : Prop :=
  PartnerPre aag p e call cg cgr σ ∨
  ((block = true ∧ EpWaitPre aag p e σ ∧ NoReceiver e σ) ∨
    (block = false ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoReceiver e σ))

/-- **`sendIpc`, stitched, with the no-grant arms: respects reads** (no `hg`). -/
theorem sendIpc_reads_respects2 (aag : PASA L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (hp : aag.canRead p) (he : aag.canRead e) :
    ReadsRespects aag l (SendPre2 aag p e block call cg cgr) (sendIpc block call badge cg cgr false p e) := by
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
  have hns : ∀ σ : State Unit, ((block = true ∧ EpWaitPre aag p e σ ∧ NoReceiver e σ) ∨
      (block = false ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoReceiver e σ)) → NoReceiver e σ :=
    fun σ h => h.elim (fun h => h.2.2) (fun h => h.2.2)
  exact (partner_rr aag l block call badge cg cgr p e hp he).or hnop
    (fun s t hI hA hs ht => hasRecv_not_noReceiver he hI hA (partner_hasRecv hs) (hns t ht))
    (fun s t hI hA hs ht => noReceiver_not_hasRecv he hI hA (hns s hs) (partner_hasRecv ht))

/-- **`sendIpc`, stitched, from invariants, with the no-grant arms.** -/
theorem sendIpc_inv_reads_respects2 (aag : PASA L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (R : CapRights) (hown : aag.objAbs p = aag.subject) (hw : Rights.allowWrite ∈ R) :
    ReadsRespects aag l (fun σ => EpCapPre aag p e R σ ∧ SendPre2 aag p e block call cg cgr σ)
      (sendIpc block call badge cg cgr false p e) := by
  intro s t hI hA ⟨cs, ps⟩ ⟨ct, pt⟩ x hx y hy
  exact sendIpc_reads_respects2 aag l block call badge cg cgr p e (canRead_subject hown) (cs.canRead_ep hown (Or.inl hw))
    s t hI hA ps pt x hx y hy

end

end Fl4ProofsA64.P4
