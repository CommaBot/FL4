/-
P4 (DESIGN.md §9), S2f, AArch64: **the final reply-cap arm** of `fl4FinaliseCap` at `FinK''`: the Reply object `r`
(the subject's, G2) names a thread `tp` that is `blockedOnReply r` (`replyRemove`: G3 on the context, `replySetSc`,
`tcbSc` / `tcbScReclaim` for the donated context, `tcbReply` / `tcbInactiveFault` for the caller) or receiving with `r`
reserved (`cancelIpc`: the thread is the subject's, G2). The loop invariant gives which of the two it is
(`AcInvQcapA.replyCap`). No premise beyond `aag.mayEditReadyQueues`.
-/
import Fl4ProofsA64.P4.AcFinReply
import Fl4ProofsA64.P4.AcFinKpp

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- **The final reply-cap arm** at `FinK''`. -/
theorem replyArm_finK'' (hm : aag.mayEditReadyQueues) (r : ObjRef) (rr : CapRights) :
    FinalArm aag FinK'' (.replyCap r rr) := by
  intro σ slot hp hk hh hc ho _ x hx
  have K' := finaliseCap_K'' hk hh hc (fun _ e => by cases e) hx
  have hown : aag.objAbs r = aag.subject := (hp.replyCapLabel slot r rr hc).symm.trans ho
  obtain ⟨z0, hz0, hlink⟩ := hk.k.replyCap slot r rr hh hc
  have hx' : x ∈ ((finaliseCap (.replyCap r rr) true : SMonad Unit (Cap × Cap)) σ).1 := hx
  unfold finaliseCap NonDet.liftM at hx'
  obtain ⟨⟨u, s⟩, h1, g⟩ := bind_mem hx'
  have e := pure_mem g
  subst e
  unfold NonDet.when at h1
  rw [if_pos rfl] at h1
  obtain ⟨⟨tptr, s1⟩, a1, a2⟩ := bind_mem h1
  unfold getReplyTcb NonDet.liftM at a1
  obtain ⟨y1, hy1, h1b⟩ := a1
  obtain ⟨hk1, e1⟩ := getReply_finMem hy1
  have e1' : (tptr, s1) = (y1.1.replyTcb, y1.2) := h1b
  have es1 : s1 = σ := by rw [(Prod.mk.inj e1').2, e1]
  have hrt : tptr = y1.1.replyTcb := (Prod.mk.inj e1').1
  have hzy : z0 = y1.1 := by rw [hz0] at hk1; exact KernelObject.reply.inj (Option.some.inj hk1)
  rw [es1] at a2
  suffices hIP : Integrity aag σ s ∧ PasRefined aag s from
    ⟨hIP.1, hIP.2, K', Or.inl rfl, CapPolicyOk.nullCap _ _, CleanupOk.null⟩
  cases tptr with
  | none =>
    have e2 : (u, s) = ((), σ) := a2
    rw [(Prod.mk.inj e2).2]
    exact ⟨Integrity.refl _ _, hp⟩
  | some tp =>
    have htp : y1.1.replyTcb = some tp := hrt.symm
    have hrep : (aag.subject, Auth.reply, aag.objAbs tp) ∈ aag.policy := by
      have := hp.objs _ _ _ (.replyTcb r tp ⟨y1.1, hk1, htp⟩)
      rwa [hown] at this
    obtain ⟨⟨st, s2⟩, b1, b2⟩ := bind_mem a2
    unfold getThreadState at b1
    obtain ⟨tc, htc, e3⟩ := threadGet_memF b1
    have es2 : s2 = σ := (Prod.mk.inj e3).2
    have est : st = tc.tcbState := (Prod.mk.inj e3).1
    rw [es2, est] at b2
    obtain ⟨xt, hxt, hstate⟩ := hlink tp (hzy ▸ htp)
    have heq : xt = tc := by rw [htc] at hxt; exact (KernelObject.tcb.inj (Option.some.inj hxt)).symm
    rw [heq] at hstate
    have hto : tcbOf σ tp = some tc := by unfold tcbOf; rw [htc]
    have hstσ : tcbStates σ tp = some tc.tcbState := by unfold tcbStates; rw [hto]; rfl
    rcases hstate with hs1 | ⟨ep, d, hs2⟩
    · rw [hs1] at b2
      exact replyRemove_fin hm hp hown hrep (Or.inl (hs1 ▸ hstσ)) b2
    · rw [hs2] at b2
      exact cancelIpcRecv_fin hp (by rw [hp.recvReplyLabel tp tc ep r d htc hs2, hown]) hown hrep
        (hs2 ▸ hstσ) b2

end

end Fl4ProofsA64.P4
