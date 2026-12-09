/-
P4 (DESIGN.md §9), confidentiality **C3b/C3c, `EpPeer` derived**: the no-partner theorems of `P4/ConfIpcNoPartner` with their
queue-side policy condition replaced by invariants. `PasRefined` gives the edge of a queued thread from its blocked state
(`tcbStToAuth`); `AcInvQcapA.epCap` says the queued threads of an endpoint named by a cap are blocked on it; the entering
thread's own edge comes from the cap, held at its label, with the right the operation needs. `EpCapPre.of_lookup` gets that
precondition from `FinK''` and the cap lookup. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfIpcNoPartner
import Fl4ProofsA64.P4.AcFinKpp
import Fl4ProofsA64.P4.AcLookupS3b

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- A thread blocked sending or receiving on `e` is a peer of `e` in a policy that refines the state. -/
theorem EpPeer.of_blocked {aag : PASA L} {σ : State Z} (hp : PasRefined aag σ) {u e : ObjRef} {x : Tcb} {q : Endpoint}
    (hk : σ.kheap u = some (.tcb x)) (hq : EpQueuedSt q e x.tcbState) : EpPeer aag u e := by
  have st : tcbStates σ u = some x.tcbState := by simp [tcbStates, Fl4ProofsA64.P4.tcbOf, hk]
  cases q with
  | idleEP => exact hq.elim
  | sendEP _ =>
    obtain ⟨d, hd⟩ := hq
    exact ⟨.syncSend, Or.inl rfl, hp.objs _ _ _ (.threadSt u e _ .syncSend st (by rw [hd]; exact Or.inl rfl))⟩
  | recvEP _ =>
    obtain ⟨r, d, hd⟩ := hq
    exact ⟨.receive, Or.inr (Or.inr rfl), hp.objs _ _ _ (.threadSt u e _ .receive st (by rw [hd]; exact Or.inl rfl))⟩

/-- Thread `p` operates on endpoint `e` through a cap with rights `R` held at its label, in a refined state. -/
structure EpCapPre (aag : PASA L) (p e : ObjRef) (R : CapRights) (σ : State Z) : Prop where
  refined : PasRefined aag σ
  inv : AcInvQcapA σ
  cap : ∃ sl b, capsOfState σ sl = some (.endpointCap e b R) ∧ HolderOkA σ sl.1 ∧ aag.objAbs sl.1 = aag.objAbs p
  thread : ∃ x, σ.kheap p = some (.tcb x)

theorem EpCapPre.waitPre {aag : PASA L} {p e : ObjRef} {R : CapRights} {σ : State Z} (h : EpCapPre aag p e R σ)
    (hR : Rights.allowWrite ∈ R ∨ Rights.allowRead ∈ R) : EpWaitPre aag p e σ := by
  obtain ⟨sl, b, hc, hh, hl⟩ := h.cap
  have edge : ∀ a, a ∈ capRightsToAuth R true → (aag.objAbs p, a, aag.objAbs e) ∈ aag.policy := fun a ha =>
    hl ▸ h.refined.objs _ _ _ (.caps sl _ e a hc (by simp [objRefsAc, objRefs]) ha)
  obtain ⟨q, hq, hm⟩ := h.inv.epCap sl e b R hh hc
  refine ⟨h.thread, ?_, q, hq, fun u hu => ?_⟩
  · rcases hR with hw | hr
    · exact ⟨.syncSend, Or.inl rfl, edge _ (Or.inr (Or.inr (Or.inl ⟨rfl, hw, rfl⟩)))⟩
    · exact ⟨.receive, Or.inr (Or.inr rfl), edge _ (Or.inr (Or.inl ⟨rfl, hr⟩))⟩
  · obtain ⟨x, hx, hs⟩ := hm u hu
    exact ⟨⟨x, hx⟩, EpPeer.of_blocked h.refined hx hs⟩

/-- **How a syscall gets `EpCapPre`**: from the entry invariants (`PasRefined`, `AcInvQcapA`) and the run of the cap lookup of a
thread of the subject. `HolderOkA` and the cap's label are results of the lookup, not premises. -/
theorem EpCapPre.of_lookup {aag : PASA L} {σ s' : State Z} (hp : PasRefined aag σ) (hk : AcInvQcapA σ) {p e : ObjRef}
    (hown : aag.objAbs p = aag.subject) (ht : ∃ x, σ.kheap p = some (.tcb x)) {cptr : CapRef} {slot : CslotPtr}
    {badge : Badge} {R : CapRights}
    (h : (Except.ok (.endpointCap e badge R, slot), s') ∈
      ((lookupCapAndSlot p cptr : LFMonad Z (Cap × CslotPtr)) σ).1) : s' = σ ∧ EpCapPre aag p e R σ := by
  obtain ⟨es, hl, hc, hh⟩ := lookupCapAndSlot_owned hp hown h
  exact ⟨es, hp, hk, ⟨slot, badge, hc, hh, hl.trans hown.symm⟩, ht⟩

/-- **Blocking `sendIpc` with no receiver**, invariants in place of `EpPeer`. -/
theorem sendIpc_noReceiver_inv (aag : PASA L) (l : L) (call : Bool) (badge : Badge) (cg cgr cd : Bool) (p e : ObjRef)
    (R : CapRights) (hw : Rights.allowWrite ∈ R) :
    ReadsRespects aag l (fun σ : State Z => EpCapPre aag p e R σ ∧ NoReceiver e σ)
      (sendIpc (Z := Z) true call badge cg cgr cd p e) :=
  (sendIpc_noReceiver_reads_respects aag l call badge cg cgr cd p e).of_agree
    (fun _ h => ⟨h.1.waitPre (Or.inl hw), h.2⟩) (fun _ _ => rfl)

/-- **`receiveIpc` with no sender and no Reply cap**, invariants in place of `EpPeer`. -/
theorem receiveIpc_noSender_inv (aag : PASA L) (l : L) (p e : ObjRef) (badge : Badge) (R : CapRights)
    (hr : Rights.allowRead ∈ R) :
    ReadsRespects aag l (fun σ : State Z => EpCapPre aag p e R σ ∧ NoSender e σ ∧ NtfnQuiet p σ)
      (receiveIpc p (.endpointCap e badge R) true .nullCap) :=
  (receiveIpc_noSender_reads_respects aag l p e badge R).of_agree
    (fun _ h => ⟨h.1.waitPre (Or.inr hr), h.2⟩) (fun _ _ => rfl)

/-- **`receiveIpc` with no sender and a free Reply object**, invariants in place of `EpPeer`. -/
theorem receiveIpc_noSender_reply_inv (aag : PASA L) (l : L) (p e r : ObjRef) (badge : Badge) (R : CapRights)
    (hr : Rights.allowRead ∈ R) {rc : Cap} (hrc : ∃ m, rc = .replyCap r m) :
    ReadsRespects aag l (fun σ : State Z => EpCapPre aag p e R σ ∧ (∃ y, σ.kheap r = some (.reply y)) ∧
        NoSender e σ ∧ NtfnQuiet p σ ∧ ReplyFree r σ) (receiveIpc p (.endpointCap e badge R) true rc) :=
  (receiveIpc_noSender_reply_reads_respects aag l p e r badge R hrc).of_agree
    (fun _ h => ⟨⟨h.1.waitPre (Or.inr hr), h.2.1⟩, h.2.2⟩) (fun _ _ => rfl)

end

end Fl4ProofsA64.P4
