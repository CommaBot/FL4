/-
P4 (DESIGN.md §9), confidentiality **C3b/C3c, the stitched tops from invariants**: `canRead e` and `canRead p` are not premises.
The subject's thread `p` holds an endpoint cap on `e` with the right the operation needs (`EpCapPre`, from `EpCapPre.of_lookup`:
`PasRefined`, `FinK''` and the cap lookup); `PasRefined` gives the policy edge `(label p, syncSend / receive, label e)`, and the
`ep` rule of `SubjectReads` (`reads_ep`: `syncSend` or `receive`) makes `e` readable. A Call has `allowWrite` too, so it is a
`syncSend` edge as well. The right is a hypothesis (`hw` / `hr`): the syscall decode checks it before it calls `sendIpc` /
`receiveIpc`. `hown` says `p` is a thread of the subject.

* `sendIpc_inv_reads_respects`, `receiveIpc_inv_reads_respects`, `receiveIpc_reply_inv_reads_respects`;
The tops' premises are shown satisfiable together, on states of the unified witness family, in `P4/ConfWitVar`. The `_inv_` tops assume
no policy edges: `EpPeer` and `BoundEdge` come from `PasRefined` (`EpPeer.of_blocked`, `boundEdge_of_refined`).
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfRecvTop
import Fl4ProofsA64.P4.ConfIpcInv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- The endpoint a subject thread holds a send or receive cap on is readable. -/
theorem EpCapPre.canRead_ep {aag : PASA L} {p e : ObjRef} {R : CapRights} {σ : State Z} (h : EpCapPre aag p e R σ)
    (hown : aag.objAbs p = aag.subject) (hR : Rights.allowWrite ∈ R ∨ Rights.allowRead ∈ R) : aag.canRead e := by
  obtain ⟨sl, b, hc, hh, hl⟩ := h.cap
  have edge : ∀ a, a ∈ capRightsToAuth R true → (aag.subject, a, aag.objAbs e) ∈ aag.policy := fun a ha =>
    hown ▸ hl ▸ h.refined.objs _ _ _ (.caps sl _ e a hc (by simp [objRefsAc, objRefs]) ha)
  rcases hR with hw | hr
  · exact .ep (edge _ (Or.inr (Or.inr (Or.inl ⟨rfl, hw, rfl⟩)))) (Or.inl rfl)
  · exact .ep (edge _ (Or.inr (Or.inl ⟨rfl, hr⟩))) (Or.inr rfl)

/-- The bound-notification edge comes from `PasRefined`: a TCB bound to `n` has a `receive` edge to it (`sbta_bounds`). -/
theorem boundEdge_of_refined {aag : PASA L} {σ : State Z} (hp : PasRefined aag σ) {p e n : ObjRef}
    (h : BoundActive p e n σ) : BoundEdge aag p n := by
  obtain ⟨x, hx, hb, -⟩ := h.thread
  exact hp.objs _ _ _ (.bound p n .receive ⟨x, by simp [Fl4ProofsA64.P4.tcbOf, hx], hb⟩ (Or.inl rfl))

/-! ### The branch predicates without policy edges

The raw tops carry `EpPeer` (a queued thread has the `syncSend` / `receive` edge to the endpoint) and `BoundEdge` (a bound thread has
the `receive` edge to its notification). From `PasRefined` both are consequences of the state: a thread blocked on `e` has the edge
(`EpPeer.of_blocked`, the policy's `threadSt` rule), a thread bound to `n` has it (`boundEdge_of_refined`, the `bound` rule), and the
thread's own `EpWaitPre` comes from its endpoint cap (`EpCapPre.waitPre`). So the invariant-form tops assume `EpCapPre` and the
state facts only. -/

/-- `PartnerPre` without the edges. -/
def PartnerPreI (p e : ObjRef) (call cg cgr : Bool) (σ : State Z) : Prop :=
  match call, (cg || cgr) with
  | false, _ => ∃ d, RecvHead p e d cg none σ
  | true, true => ∃ i : ObjRef × ObjRef, CallHead p e i.1 i.2 cg σ
  | true, false => (∃ d, RecvHead p e d false none σ) ∨ ∃ i : ObjRef × ObjRef, CallHead p e i.1 i.2 false σ

def SendPreI (p e : ObjRef) (block call cg cgr : Bool) (σ : State Z) : Prop :=
  PartnerPreI p e call cg cgr σ ∨
  ((block = true ∧ NoReceiver e σ) ∨ (block = false ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoReceiver e σ))

theorem recv_peer {aag : PASA L} {σ : State Z} (hp : PasRefined aag σ) {p e d : ObjRef} {g : Bool} {r : Option ObjRef}
    (h : RecvHead p e d g r σ) : EpPeer aag d e := by
  obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
  obtain ⟨⟨pl, hst⟩, -⟩ := h.dest xr hkr
  exact EpPeer.of_blocked hp hkr (q := .recvEP []) (by rw [hst]; exact ⟨_, _, rfl⟩)

theorem send_peer {aag : PASA L} {σ : State Z} (hp : PasRefined aag σ) {p e d : ObjRef} {pl : SenderPayload}
    (h : SendHead p e d pl σ) : EpPeer aag d e := by
  obtain ⟨-, xs, -, hks, -⟩ := h.xfer
  exact EpPeer.of_blocked hp hks (q := .sendEP []) (by rw [(h.sender xs hks).1]; exact ⟨_, rfl⟩)

theorem partnerPre_of_I {aag : PASA L} {σ : State Z} (hp : PasRefined aag σ) {p e : ObjRef} {call cg cgr : Bool}
    (h : PartnerPreI p e call cg cgr σ) : PartnerPre aag p e call cg cgr σ := by
  have a : ∀ g, (∃ d, RecvHead p e d g none σ) → PartA aag p e g σ := fun g ⟨d, h⟩ => ⟨d, h, recv_peer hp h⟩
  have b : ∀ g, (∃ i : ObjRef × ObjRef, CallHead p e i.1 i.2 g σ) → PartB aag p e g σ :=
    fun g ⟨i, h⟩ => ⟨i, h, recv_peer hp h.toRecvHead⟩
  cases call <;> cases cg <;> cases cgr <;> simp only [PartnerPre, PartnerPreI, Bool.false_or, Bool.true_or, Bool.or_false] at h ⊢ <;>
    first | exact a _ h | exact b _ h | exact h.imp (a _) (b _)

theorem sendPre_of_I {aag : PASA L} {σ : State Z} {p e : ObjRef} {R : CapRights} (c : EpCapPre aag p e R σ)
    (hw : Rights.allowWrite ∈ R) {block call cg cgr : Bool} (h : SendPreI p e block call cg cgr σ) :
    SendPre aag p e block call cg cgr σ :=
  h.imp (partnerPre_of_I c.refined) (fun h => h.imp (fun ⟨hb, hn⟩ => ⟨hb, c.waitPre (Or.inl hw), hn⟩) id)

/-- **`sendIpc`, stitched, from invariants, with the no-grant arms.** The premises are `EpCapPre` and facts of the state. -/
theorem sendIpc_inv_reads_respects (aag : PASA L) (l : L) (block call : Bool) (badge : Badge) (cg cgr : Bool) (p e : ObjRef)
    (R : CapRights) (hown : aag.objAbs p = aag.subject) (hw : Rights.allowWrite ∈ R) :
    ReadsRespects aag l (fun σ => EpCapPre aag p e R σ ∧ SendPreI p e block call cg cgr σ)
      (sendIpc (Z := Z) block call badge cg cgr false p e) := by
  intro s t hI hA ⟨cs, ps⟩ ⟨ct, pt⟩ x hx y hy
  exact sendIpc_reads_respects aag l block call badge cg cgr p e (canRead_subject hown) (cs.canRead_ep hown (Or.inl hw))
    s t hI hA (sendPre_of_I cs hw ps) (sendPre_of_I ct hw pt) x hx y hy

/-- `RecvPre` without the edges. -/
def RecvPreI (p e : ObjRef) (block : Bool) (σ : State Z) : Prop :=
  ((∃ i : ObjRef × Fl4SpecA64.SenderPayload, SendHead p e i.1 i.2 σ) ∨
    ((block = true ∧ NoSender e σ ∧ NtfnQuiet p σ) ∨
      (block = false ∧ (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧ NoSender e σ ∧
        NtfnQuiet p σ))) ∨
  ∃ n, BoundActive p e n σ

theorem recvPre_of_I {aag : PASA L} {σ : State Z} {p e : ObjRef} {R : CapRights} (c : EpCapPre aag p e R σ)
    (hr : Rights.allowRead ∈ R) {block : Bool} (h : RecvPreI p e block σ) : RecvPre aag p e block σ := by
  rcases h with (⟨i, hs⟩ | ⟨hb, hn, hq⟩ | hnb) | ⟨n, hb⟩
  · exact Or.inl (Or.inl ⟨i, hs, send_peer c.refined hs⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨hb, c.waitPre (Or.inr hr), hn, hq⟩))
  · exact Or.inl (Or.inr (Or.inr hnb))
  · exact Or.inr ⟨n, hb, boundEdge_of_refined c.refined hb⟩

theorem receiveIpc_inv_reads_respects (aag : PASA L) (l : L) (block : Bool) (badge : Badge) (R : CapRights) (p e : ObjRef)
    (hown : aag.objAbs p = aag.subject) (hr : Rights.allowRead ∈ R) :
    ReadsRespects aag l (fun σ => EpCapPre aag p e R σ ∧ RecvPreI p e block σ)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) block .nullCap : SMonad Z Unit) := by
  intro s t hI hA ⟨cs, ps⟩ ⟨ct, pt⟩ x hx y hy
  exact receiveIpc_reads_respects aag l block badge R p e hown (cs.canRead_ep hown (Or.inr hr)) s t hI hA
    (recvPre_of_I cs hr ps) (recvPre_of_I ct hr pt) x hx y hy

/-- `RecvReplyPre` without the edges. -/
def RecvReplyPreI (p e r : ObjRef) (σ : State Z) : Prop :=
  ((∃ i : ObjRef × Fl4SpecA64.SenderPayload, CallWait p e i.1 r i.2 σ ∧ i.2.senderIsCall = true) ∨
    (NoSender e σ ∧ NtfnQuiet p σ ∧ ReplyFree r σ ∧ ∃ y, σ.kheap r = some (.reply y))) ∨
  ∃ n, BoundActive p e n σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none

theorem recvReplyPre_of_I {aag : PASA L} {σ : State Z} {p e r : ObjRef} {R : CapRights} (c : EpCapPre aag p e R σ)
    (hr : Rights.allowRead ∈ R) (h : RecvReplyPreI p e r σ) : RecvReplyPre aag p e r σ := by
  rcases h with (⟨i, hs, hc⟩ | ⟨hn, hq, hf, y, hy⟩) | ⟨n, hb, hrep⟩
  · exact Or.inl (Or.inl ⟨i, hs, hc, send_peer c.refined hs.toSendHeadG⟩)
  · exact Or.inl (Or.inr ⟨⟨c.waitPre (Or.inr hr), y, hy⟩, hn, hq, hf⟩)
  · exact Or.inr ⟨n, ⟨hb, boundEdge_of_refined c.refined hb⟩, hrep⟩

theorem receiveIpc_reply_inv_reads_respects (aag : PASA L) (l : L) (badge : Badge) (R m : CapRights) (p e r : ObjRef)
    (hown : aag.objAbs p = aag.subject) (hr : Rights.allowRead ∈ R) :
    ReadsRespects aag l (fun σ => EpCapPre aag p e R σ ∧ RecvReplyPreI p e r σ)
      (receiveIpc (Z := Z) p (.endpointCap e badge R) true (.replyCap r m) : SMonad Z Unit) := by
  intro s t hI hA ⟨cs, ps⟩ ⟨ct, pt⟩ x hx y hy
  exact receiveIpc_reply_reads_respects aag l badge R m p e r hown (cs.canRead_ep hown (Or.inr hr)) s t hI hA
    (recvReplyPre_of_I cs hr ps) (recvReplyPre_of_I ct hr pt) x hx y hy

end

end Fl4ProofsA64.P4
