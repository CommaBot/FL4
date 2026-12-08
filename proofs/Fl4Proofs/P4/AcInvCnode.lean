/-
P4 (DESIGN.md §9), S2f, x86 X2 Batch 2: **the CNode arm of `performInvocation`**: an authorised `invokeCnode` keeps `Integrity` and `PasRefined`
(l4v `invoke_cnode_integrity` / `invoke_cnode_pas_refined`): insert / move / rotate from `AcCsInv.invokeCnode_step`, revoke / delete from
`fl4CapRevoke_fin` / `fl4CapDelete_fin` (which keep `K` too: `FinPost`; `FinPost.toPIV` is the projection for the `PIV` assembly), and
`cancelBadgedSends`.

The decode is read-only and its output is `CnodeAuthOk` (`decodeCnodeInvocation_auth`): the slots are the subject's and every written cap is
authority-derived; the revoke / delete / cancel target slot is the subject's, and the cancel cap is a full endpoint cap in it.

**`cancelBadgedSends`** is `cancelBadgedSends_step` (`AcCancelBadged`): the endpoint the subject may `reset` keeps `Integrity` and `PasRefined`, under the
queue-direction invariant `EpDirA` (`hdir`: `IpcInvA.dir`, from the entry layer; kept by `removeBadged_keeps_EpDirA`, `AcEpDirKeep`).
Premise `hhold`: a cap the subject holds sits in a TCB or a well-formed CNode (`HolderOkA`; `AcInvA`'s invariant).
-/
import Fl4Proofs.P4.AcCsDecodeInv
import Fl4Proofs.P4.AcCsInv
import Fl4Proofs.P4.AcFinArms
import Fl4Proofs.P4.AcFinInvQ
import Fl4Proofs.P4.AcCancelBadged
import Fl4Proofs.P4.AcIpcCarry

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

theorem FinPost.toPIV {K : State Unit → Prop} {σ σ' : State Unit} (h : FinPost aag K σ σ') :
    Integrity aag σ σ' ∧ PasRefined aag σ' := ⟨h.1, h.2.1⟩

theorem invokeCnode_arm (hr : FinRest aag FinK) (ha : ArchFinOk aag FinK) (hS : FinStable aag FinK)
    (hm : aag.mayEditReadyQueues) {σ : State Unit} (hp : PasRefined aag σ) (hk : FinK σ) (hdir : EpDirA σ)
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
    · exact cancelBadgedSends_step hm hp hreset hk ⟨b, R, s, hhold s hown _ hcs, hcs⟩ hdir h1
    · have e1 : (a, s1) = ((), σ) := h1
      rw [(Prod.mk.inj e1).2]
      exact ⟨Integrity.refl _ _, hp⟩


theorem CnodeAuth.of_caps {σ σp : State Unit} (h : capsOfState σp = capsOfState σ) {i : CnodeInvocation}
    (ha : CnodeAuth aag σ i) : CnodeAuth aag σp i := by
  cases ha with
  | insert cap src dest hs hd hder =>
    obtain ⟨sc, hsc, hdv⟩ := hder
    exact .insert cap src dest hs hd ⟨sc, by rw [h]; exact hsc, hdv⟩
  | move cap src dest hs hd hder =>
    obtain ⟨sc, hsc, hdv⟩ := hder
    exact .move cap src dest hs hd ⟨sc, by rw [h]; exact hsc, hdv⟩
  | rotate cap1 cap2 s1 s2 s3 h1 h2 h3 hc1 hc2 hne =>
    obtain ⟨c1, e1, d1⟩ := hc1
    obtain ⟨c2, e2, d2⟩ := hc2
    exact .rotate cap1 cap2 s1 s2 s3 h1 h2 h3 ⟨c1, by rw [h]; exact e1, d1⟩ ⟨c2, by rw [h]; exact e2, d2⟩ hne

theorem CnodeAuthOk.of_caps {σ σp : State Unit} (h : capsOfState σp = capsOfState σ) {i : CnodeInvocation}
    (ha : CnodeAuthOk aag σ i) : CnodeAuthOk aag σp i := by
  cases i with
  | insertCall c s d => exact CnodeAuth.of_caps h ha
  | moveCall c s d => exact CnodeAuth.of_caps h ha
  | rotateCall c1 c2 s1 s2 s3 => exact CnodeAuth.of_caps h ha
  | revokeCall d => exact ha
  | deleteCall d => exact ha
  | cancelBadgedSendsCall c =>
    obtain ⟨s, hown, hcs, hrt⟩ := ha
    exact ⟨s, hown, by rw [h]; exact hcs, hrt⟩

/-- **The CNode arm, decode at `σ`, perform at `σp`**: `decodeCnodeInvocation` is read-only and its output is `CnodeAuthOk` at `σ`, which `Carry`
moves to `σp` (the caps are kept); the perform premises (`FinK`, `EpDirA`, `HolderOkA`) are those of the state the perform runs in. -/
theorem cnode_decode_perform (hr : FinRest aag FinK) (ha : ArchFinOk aag FinK) (hS : FinStable aag FinK)
    (hm : aag.mayEditReadyQueues) {σ s' σp : State Unit} {t0 : ObjRef} (C : Carry t0 σ σp) (hp : PasRefined aag σ)
    (hpp : PasRefined aag σp) (hk : FinK σp) (hdir : EpDirA σp)
    (hhold : ∀ s : CslotPtr, aag.objAbs s.1 = aag.subject → ∀ c, capsOfState σp s = some c → HolderOkA σp s.1)
    {label : Data} {args : List Data} {cap : Cap} {excaps : List Cap}
    (hcap : ∀ o r g, cap = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (hex : ∀ c ∈ excaps, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState σ ptr = some c)
    {i : CnodeInvocation}
    (hdec : (Except.ok i, s') ∈ ((decodeCnodeInvocation label args cap excaps : SEMonad Unit CnodeInvocation) σ).1)
    {y : Except Unit Unit × State Unit} (hperf : y ∈ ((invokeCnode i : PMonad Unit Unit) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, hauth⟩ := decodeCnodeInvocation_auth hp hcap hex hdec
  exact invokeCnode_arm hr ha hS hm hpp hk hdir hhold (hauth.of_caps C.caps) hperf

end

end Fl4Proofs.P4
