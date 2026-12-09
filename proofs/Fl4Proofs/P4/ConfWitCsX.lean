/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1c, the CNode witnesses**: the premises of `invokeCnode_rr` are satisfiable.
On the witness pair `σX 0` / `σX 1` (and `σXi`): `CdtLab` holds on both sides (no CDT edge), the slots `(xwp_t1, tcbCnodeIndex 0 / 1 / 2)` of
the subject's thread are observed and share a label, so `CnodeRR` holds for an insert, a move and a rotate between them, and
`ReadsEquivX` / `AffectsEquivX` for `lo` hold (`xwe_Joint`). So `invokeCnode_rr` is not vacuous in its hypotheses. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCsInvX
import Fl4Proofs.P4.ConfWitEquivX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

def xwc_slot (n : Nat) : CslotPtr := (xwp_t1, tcbCnodeIndex n)

theorem xwc_lab (n : Nat) : wAagSX.objAbs (xwc_slot n).1 = ExL.lo := xwp_lo (p := xwp_t1) (by decide)

theorem xwc_read (n : Nat) : wAagSX.canRead (xwc_slot n).1 := xwp_read (p := xwp_t1) (by decide)

theorem xwc_cdtLab {s : State DetExt} (h : s.cdt = fun _ => none) : CdtLab wAagSX s := fun x p hx => by
  rw [h] at hx; cases hx

theorem xwc_cdtLab_X (q : Priority) : CdtLab wAagSX (σX (Z := DetExt) q) ∧ CdtLab wAagSX (σXi (Z := DetExt) q) :=
  ⟨xwc_cdtLab rfl, xwc_cdtLab rfl⟩

theorem xwc_rr (c1 c2 : Cap) : CnodeRR wAagSX (.insertCall c1 (xwc_slot 0) (xwc_slot 1)) ∧
    CnodeRR wAagSX (.moveCall c1 (xwc_slot 0) (xwc_slot 1)) ∧
    CnodeRR wAagSX (.rotateCall c1 c2 (xwc_slot 0) (xwc_slot 1) (xwc_slot 2)) :=
  ⟨.insert _ _ _ (xwc_read 0) (xwc_read 1) ((xwc_lab 0).trans (xwc_lab 1).symm),
   .move _ _ _ (xwc_read 0) (xwc_read 1) ((xwc_lab 0).trans (xwc_lab 1).symm),
   .rotate _ _ _ _ _ (xwc_read 0) (xwc_read 1) (xwc_read 2) ((xwc_lab 0).trans (xwc_lab 1).symm)
     ((xwc_lab 1).trans (xwc_lab 2).symm)⟩

/-- **The hypotheses of `invokeCnode_rr` hold on the witness pairs.** -/
theorem xwc_witness : (xwe_Joint (σX 0) (σX 1) ∧ CdtLab wAagSX (σX (Z := DetExt) 0) ∧ CdtLab wAagSX (σX (Z := DetExt) 1)) ∧
    (xwe_Joint (σXi 0) (σXi 1) ∧ CdtLab wAagSX (σXi (Z := DetExt) 0) ∧ CdtLab wAagSX (σXi (Z := DetExt) 1)) :=
  ⟨⟨xwe_witness.2.2.1, (xwc_cdtLab_X 0).1, (xwc_cdtLab_X 1).1⟩,
   ⟨xwe_witness.2.2.2, (xwc_cdtLab_X 0).2, (xwc_cdtLab_X 1).2⟩⟩

end

end Fl4Proofs.P4
