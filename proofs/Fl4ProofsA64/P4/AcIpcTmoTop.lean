/-
P4 (DESIGN.md §9), S3a-T, AArch64: **the Reply invocation with the timeout fault its caller may get** (the tops).

* A Grant reply cap: the caller is the subject, so its timeout fault is the subject's own send; every state of the
  handler endpoint is covered (`fl4DoReplyTransfer_grant_inv_t`, needs `VfhSpecA`).
* No grant: the caller is not the subject. Covered when the handler endpoint has no waiting receiver at entry (β1,
  `TmoSide`); a waiting receiver (β2) is the open case (`## β2 handoff` in the S3a notes), so `fl4DoReplyTransfer_cap_t`
  keeps that hypothesis. No [J]/[P]/[W] premises beyond `VfhSpecA`.
-/
import Fl4ProofsA64.P4.AcIpcEntry

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ : State Unit}

/-- **Reply by the current thread through a Reply cap it holds, no grant**: no timeout fault follows, or it goes to a
handler endpoint without a waiting receiver. -/
theorem fl4DoReplyTransfer_inv_t (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ)
    {r c : ObjRef} {rsl : CslotPtr} {rr : CapRights} (hcap : capsOfState σ rsl = some (.replyCap r rr))
    (hholder : aag.objAbs rsl.1 = aag.subject) (hown : aag.objAbs σ.curThread = aag.subject)
    {ro : Reply} (hr : σ.kheap r = some (.reply ro)) (hrt : ro.replyTcb = some c)
    {tc : Tcb} (htc : σ.kheap c = some (.tcb tc))
    (hT : ¬(isEpCap tc.tcbTimeoutHandler = true) ∨ tc.tcbFault.elim false isTimeoutFault = true ∨ TmoSide σ tc)
    {x : Unit × State Unit} (h : x ∈ ((fl4DoReplyTransfer σ.curThread r false : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨hal, hnw⟩ := I.buf htc
  have hrep : (aag.subject, .reply, aag.objAbs c) ∈ aag.policy := by
    rw [← hholder]
    exact hp.objs _ _ _ (.replyCapTcb rsl r c .reply ⟨rr, hcap, Or.inl rfl, ro, hr, hrt⟩)
  refine fl4DoReplyTransfer_noGrant_t hm hp (c := c) (tc := tc) ?_ hT h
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
    (hT : Rights.allowGrant ∉ rr →
      ¬(isEpCap tc.tcbTimeoutHandler = true) ∨ tc.tcbFault.elim false isTimeoutFault = true ∨ TmoSide σ tc)
    {x : Unit × State Unit}
    (h : x ∈ ((fl4DoReplyTransfer σ.curThread r (decide (Rights.allowGrant ∈ rr)) : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  by_cases hg : Rights.allowGrant ∈ rr
  · rw [decide_eq_true hg] at h
    exact fl4DoReplyTransfer_grant_inv_t hm hp I hv hcap hg hholder hown hr hrt htc h
  · rw [decide_eq_false hg] at h
    exact fl4DoReplyTransfer_inv_t hm hp I hcap hholder hown hr hrt htc (hT hg) h

end

end Fl4ProofsA64.P4
