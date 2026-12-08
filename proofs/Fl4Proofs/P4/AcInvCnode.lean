/-
P4 (DESIGN.md §9), S2f, x86 X2 Batch 2: **CNode arm helpers**: `FinPost.toPIV` (the `PIV` projection of the final arms' result) and
`CnodeAuth.of_caps` / `CnodeAuthOk.of_caps` (the decode's authorisation moves to a state with the same caps). The arm itself is `decPost_cnode`
(`AcArmRestAll`).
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

end

end Fl4Proofs.P4
