/-
P4 (DESIGN.md §9), S3a-T, AArch64: **the Reply invocation with the timeout fault its caller may get** (the tops).

* A Grant reply cap: the caller is the subject, so its timeout fault is the subject's own send; every state of the
  handler endpoint is covered (`fl4DoReplyTransfer_grant_inv_t`, needs `VfhSpecA`).
* No grant: the caller is not the subject. Every state of the handler endpoint is covered: no waiting receiver (β1,
  `fl4HandleTimeout_blocked`) and a waiting receiver (β2, `fl4HandleTimeout_waiting`). No [J]/[P]/[W] premises beyond
  `VfhSpecA`.
-/
import Fl4ProofsA64.P4.AcIpcEntry

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ : State Unit}

/-- The timeout facts of a thread of a state with the IPC invariant and `VfhSpecA`. -/
theorem TmoFacts.ofInv (I : IpcInvA σ) (hv : VfhSpecA σ) {c : ObjRef} {tc : Tcb} (htc : σ.kheap c = some (.tcb tc)) :
    TmoFacts σ tc tc.tcbFault := by
  intro _
  refine ⟨(hv c tc htc).2, fun ref badge rights hcap' dest q hep => ?_⟩
  have hh : HolderOkA σ (getTcbTimeoutHandlerPtr c).1 := Or.inl ⟨tc, htc⟩
  have hc3 : capsOfState σ (getTcbTimeoutHandlerPtr c) = some (.endpointCap ref badge rights) := by
    rw [capsOfState_timeout htc, hcap']
  obtain ⟨td, reply, pl, hd, hst⟩ := I.recvHead hh hc3 hep
  obtain ⟨hal', hnw'⟩ := I.buf hd
  exact ⟨reply, td, pl, hd, hst, hal', hnw'⟩

/-- **Reply by the current thread through a Reply cap it holds, no grant**. -/
theorem fl4DoReplyTransfer_inv_t (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ)
    {r c : ObjRef} {rsl : CslotPtr} {rr : CapRights} (hv : VfhSpecA σ) (hcap : capsOfState σ rsl = some (.replyCap r rr))
    (hholder : aag.objAbs rsl.1 = aag.subject) (hown : aag.objAbs σ.curThread = aag.subject)
    {ro : Reply} (hr : σ.kheap r = some (.reply ro)) (hrt : ro.replyTcb = some c)
    {tc : Tcb} (htc : σ.kheap c = some (.tcb tc))
    {x : Unit × State Unit} (h : x ∈ ((fl4DoReplyTransfer σ.curThread r false : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨hal, hnw⟩ := I.buf htc
  have hrep : (aag.subject, .reply, aag.objAbs c) ∈ aag.policy := by
    rw [← hholder]
    exact hp.objs _ _ _ (.replyCapTcb rsl r c .reply ⟨rr, hcap, Or.inl rfl, ro, hr, hrt⟩)
  refine fl4DoReplyTransfer_noGrant_t hm hp (c := c) (tc := tc) ?_ (TmoFacts.ofInv I hv htc) h
  exact
  { own := hown
    rOwn := (hp.replyCapLabel rsl r rr hcap).symm.trans hholder
    reply := hrep
    rcv := htc
    link := ⟨ro, hr, hrt⟩
    remove := fun sc _ => I.removeHyp r sc
    al := hal
    nw := hnw }

/-- **The Reply invocation** through a Reply cap the subject holds, with the timeout fault the caller may get. -/
theorem fl4DoReplyTransfer_cap_t (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ)
    (hv : VfhSpecA σ) {r c : ObjRef} {rsl : CslotPtr} {rr : CapRights}
    (hcap : capsOfState σ rsl = some (.replyCap r rr))
    (hholder : aag.objAbs rsl.1 = aag.subject) (hown : aag.objAbs σ.curThread = aag.subject)
    {ro : Reply} (hr : σ.kheap r = some (.reply ro)) (hrt : ro.replyTcb = some c)
    {tc : Tcb} (htc : σ.kheap c = some (.tcb tc))
    {x : Unit × State Unit}
    (h : x ∈ ((fl4DoReplyTransfer σ.curThread r (decide (Rights.allowGrant ∈ rr)) : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  by_cases hg : Rights.allowGrant ∈ rr
  · rw [decide_eq_true hg] at h
    exact fl4DoReplyTransfer_grant_inv_t hm hp I hv hcap hg hholder hown hr hrt htc h
  · rw [decide_eq_false hg] at h
    exact fl4DoReplyTransfer_inv_t hm hp I hv hcap hholder hown hr hrt htc h

end

end Fl4ProofsA64.P4
