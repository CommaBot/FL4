/-
P4 (DESIGN.md §9), S2f, x86 X2 Batch 2: **the CNode arm of `performInvocation`**: an authorised `invokeCnode` keeps `Integrity` and `PasRefined`
(l4v `invoke_cnode_integrity` / `invoke_cnode_pas_refined`): insert / move / rotate from `AcCsInv.invokeCnode_step`, revoke / delete from
`fl4CapRevoke_fin` / `fl4CapDelete_fin` (which keep `K` too: `FinPost`; `FinPost.toPIV` is the projection for the `PIV` assembly), and
`cancelBadgedSends`.

The decode is read-only and its output is `CnodeAuthOk` (`decodeCnodeInvocation_auth`): the slots are the subject's and every written cap is
authority-derived; the revoke / delete / cancel target slot is the subject's, and the cancel cap is a full endpoint cap in it.

**`[W] CancelBadgedOk`**: `cancelBadgedSends` keeps `Integrity` and `PasRefined` for an endpoint the subject may `reset`. The A64 proof
(`AcCancelBadgedS3b`) needs `K` to say that every member of a `sendEP` queue is `blockedOnSend`; x86's `EpQueuedSt` was weakened to `epBlocked st = some p`
(`AcInvQA`), so a `blockedOnReceive` member cannot be excluded and `removeAndRestartBadgedThread` (which does no reply unlink) cannot be shown to keep `K`.
Premise `hhold`: a cap the subject holds sits in a TCB or a well-formed CNode (`HolderOkA`; `AcInvA`'s invariant).
-/
import Fl4Proofs.P4.AcCsDecodeInv
import Fl4Proofs.P4.AcCsInv
import Fl4Proofs.P4.AcFinArms
import Fl4Proofs.P4.AcFinInvQ

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

theorem FinPost.toPIV {K : State Unit → Prop} {σ σ' : State Unit} (h : FinPost aag K σ σ') :
    Integrity aag σ σ' ∧ PasRefined aag σ' := ⟨h.1, h.2.1⟩

/-- **[W]** `cancelBadgedSends` of an endpoint the subject may `reset` keeps `Integrity` and `PasRefined`. -/
def CancelBadgedOk (aag : PASX L) : Prop :=
  ∀ (σ : State Unit) (p : ObjRef) (badge : Badge), aag.mayEditReadyQueues → PasRefined aag σ → FinK σ → NamedEp σ p →
    (aag.subject, Auth.reset, aag.objAbs p) ∈ aag.policy →
    ∀ x ∈ ((cancelBadgedSends p badge : SMonad Unit Unit) σ).1, Integrity aag σ x.2 ∧ PasRefined aag x.2

theorem invokeCnode_arm (hr : FinRest aag FinK) (ha : ArchFinOk aag FinK) (hS : FinStable aag FinK) (hc : CancelBadgedOk aag)
    (hm : aag.mayEditReadyQueues) {σ : State Unit} (hp : PasRefined aag σ) (hk : FinK σ)
    (hhold : ∀ s : CslotPtr, aag.objAbs s.1 = aag.subject → ∀ c, capsOfState σ s = some c → HolderOkA σ s.1)
    {i : CnodeInvocation} (hauth : CnodeAuthOk aag σ i) {y : Except Unit Unit × State Unit}
    (h : y ∈ ((invokeCnode i : PMonad Unit Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  cases i with
  | insertCall c s d => exact invokeCnode_step hp hauth h
  | moveCall c s d => exact invokeCnode_step hp hauth h
  | rotateCall c1 c2 s1 s2 s3 => exact invokeCnode_step hp hauth h
  | revokeCall d => exact (fl4CapRevoke_fin hr ha hS hp hk hauth h).toPIV
  | deleteCall d => exact (fl4CapDelete_fin hr ha hS hp hk hauth h).toPIV
  | cancelBadgedSendsCall c =>
    obtain ⟨s, hown, hcs, hrt⟩ := hauth
    cases c <;> try (simp [hasCancelSendRights] at hrt; done)
    rename_i ep b R
    unfold invokeCnode withoutPreemption at h
    obtain ⟨a, s1, h1, e⟩ := liftE_mem h
    rw [e]
    have hreset : (aag.subject, Auth.reset, aag.objAbs ep) ∈ aag.policy := by
      have := hp.objs _ _ _ (.caps s _ ep .reset hcs (by simp [objRefsAc, objRefs]) (Or.inl rfl))
      rwa [hown] at this
    unfold NonDet.when at h1
    split at h1
    · exact hc σ ep b hm hp hk ⟨b, R, s, hhold s hown _ hcs, hcs⟩ hreset _ h1
    · have e1 : (a, s1) = ((), σ) := h1
      rw [(Prod.mk.inj e1).2]
      exact ⟨Integrity.refl _ _, hp⟩

end

end Fl4Proofs.P4
