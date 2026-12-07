/-
P4 (DESIGN.md §9), confidentiality **C3b/C3c, the stitched tops from invariants**: `canRead e` and `canRead p` are not premises.
The subject's thread `p` holds an endpoint cap on `e` with the right the operation needs (`EpCapPre`, from `EpCapPre.of_lookup`:
`PasRefined`, `FinK''` and the cap lookup); `PasRefined` gives the policy edge `(label p, syncSend / receive, label e)`, and the
`ep` rule of `SubjectReads` (`reads_ep`: `syncSend` or `receive`) makes `e` readable. A Call has `allowWrite` too, so it is a
`syncSend` edge as well. The right is a hypothesis (`hw` / `hr`): the syscall decode checks it before it calls `sendIpc` /
`receiveIpc`. `hown` says `p` is a thread of the subject.

* `sendIpc_inv_reads_respects`, `receiveIpc_inv_reads_respects`, `receiveIpc_reply_inv_reads_respects`;
The tops' premises are shown satisfiable together, on states of the unified witness family, in `P4/ConfWitVar`.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfRecvTop
import Fl4ProofsA64.P4.ConfIpcInv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- The endpoint a subject thread holds a send or receive cap on is readable. -/
theorem EpCapPre.canRead_ep {aag : PASA L} {p e : ObjRef} {R : CapRights} {σ : State Unit} (h : EpCapPre aag p e R σ)
    (hown : aag.objAbs p = aag.subject) (hR : Rights.allowWrite ∈ R ∨ Rights.allowRead ∈ R) : aag.canRead e := by
  obtain ⟨sl, b, hc, hh, hl⟩ := h.cap
  have edge : ∀ a, a ∈ capRightsToAuth R true → (aag.subject, a, aag.objAbs e) ∈ aag.policy := fun a ha =>
    hown ▸ hl ▸ h.refined.objs _ _ _ (.caps sl _ e a hc (by simp [objRefsAc, objRefs]) ha)
  rcases hR with hw | hr
  · exact .ep (edge _ (Or.inr (Or.inr (Or.inl ⟨rfl, hw, rfl⟩)))) (Or.inl rfl)
  · exact .ep (edge _ (Or.inr (Or.inl ⟨rfl, hr⟩))) (Or.inr rfl)

/-- The bound-notification edge comes from `PasRefined`: a TCB bound to `n` has a `receive` edge to it (`sbta_bounds`). -/
theorem boundEdge_of_refined {aag : PASA L} {σ : State Unit} (hp : PasRefined aag σ) {p e n : ObjRef}
    (h : BoundActive p e n σ) : BoundEdge aag p n := by
  obtain ⟨x, hx, hb, -⟩ := h.thread
  exact hp.objs _ _ _ (.bound p n .receive ⟨x, by simp [Fl4ProofsA64.P4.tcbOf, hx], hb⟩ (Or.inl rfl))

/-- **`sendIpc`, stitched, from invariants, with the no-grant arms.** -/
theorem sendIpc_inv_reads_respects (aag : PASA L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (R : CapRights) (hown : aag.objAbs p = aag.subject) (hw : Rights.allowWrite ∈ R) :
    ReadsRespects aag l (fun σ => EpCapPre aag p e R σ ∧ SendPre aag p e block call cg cgr σ)
      (sendIpc block call badge cg cgr false p e) := by
  intro s t hI hA ⟨cs, ps⟩ ⟨ct, pt⟩ x hx y hy
  exact sendIpc_reads_respects aag l block call badge cg cgr p e (canRead_subject hown) (cs.canRead_ep hown (Or.inl hw))
    s t hI hA ps pt x hx y hy


theorem receiveIpc_inv_reads_respects (aag : PASA L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef)
    (hown : aag.objAbs p = aag.subject) (hr : Rights.allowRead ∈ R) :
    ReadsRespects aag l (fun σ => EpCapPre aag p e R σ ∧ RecvPre aag p e block σ)
      (receiveIpc p (.endpointCap e badge R) block .nullCap : SMonad Unit Unit) := by
  intro s t hI hA ⟨cs, ps⟩ ⟨ct, pt⟩ x hx y hy
  exact receiveIpc_reads_respects aag l block badge R p e hown (cs.canRead_ep hown (Or.inr hr)) s t hI hA ps pt x hx y hy

theorem receiveIpc_reply_inv_reads_respects (aag : PASA L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef)
    (hown : aag.objAbs p = aag.subject) (hr : Rights.allowRead ∈ R) :
    ReadsRespects aag l (fun σ => EpCapPre aag p e R σ ∧ RecvReplyPre aag p e r σ)
      (receiveIpc p (.endpointCap e badge R) true (.replyCap r m) : SMonad Unit Unit) := by
  intro s t hI hA ⟨cs, ps⟩ ⟨ct, pt⟩ x hx y hy
  exact receiveIpc_reply_reads_respects aag l badge R m p e r hown (cs.canRead_ep hown (Or.inr hr)) s t hI hA ps pt x hx y hy


/-! ### The tops' premises hold together at both states of the pair -/

end

end Fl4ProofsA64.P4
