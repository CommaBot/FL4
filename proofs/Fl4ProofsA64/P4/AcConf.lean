/-
P4 (DESIGN.md §9), **confidentiality C0, AArch64 instance**: `Fl4AcBase/ConfPolicy` (the policy-level `SubjectReads` /
`SubjectAffects`, `PolicyWfNI`, `NIConfig`) at `Fl4SpecA64`'s state, plus the statements of the state-level separation
invariants that confidentiality (C1+) assumes. Statements only for the invariants: their preservation is C3/C4 work.

* `GuardedPasDomain` — l4v `guarded_pas_domain` (`proof/infoflow`, `PasUpdates.thy`): the running thread's label belongs to
  the current domain's labels.
* `DomainSepInv` — **FL4 reading** of l4v `domain_sep_inv` (only its capability clause here: no domain cap unless the
  policy lets the subject change domains; l4v's IRQ-masking components arrive with the interrupt stage C4).
* `cdt_same_label` — covers **only** the derivation-edge part of l4v `silc_inv` (FL4 has no silc label): with `PasRefined` and
  `PolicyWfNI`, a derivation edge of the CDT never crosses labels (`StateObjsToPolicy.cdt` gives a `control` edge; `control` stays
  within a label). **Not covered: cross-label finality** (`isFinalCap'` scans every slot, so whether a cap is the last one can depend
  on another label's slots): an open obligation for the cap-delete stage (C4).

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.AcDefs
import Fl4AcBase.ConfPolicy

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64

variable {L Z : Type}

/-- l4v `guarded_pas_domain`: a non-idle running thread's label is a label of the current domain. -/
def GuardedPasDomain (aag : PASA L) (σ : State Z) : Prop :=
  σ.curThread ≠ σ.idleThread → aag.objAbs σ.curThread ∈ aag.domainAbs σ.curDomain

/-- **FL4 reading of l4v `domain_sep_inv`** (capability clause): no `DomainCap` is held unless the subject may change domains. -/
def DomainSepInv (aag : PASA L) (σ : State Z) : Prop :=
  ¬ aag.mayChangeDomains → ∀ p cap, capsOfState σ p = some cap → cap ≠ .domainCap

/-- A CDT derivation edge stays inside one label (the derivation-edge part of l4v `silc_inv`; finality is not covered). -/
theorem cdt_same_label {aag : PASA L} {σ : State Z} (hp : PasRefined aag σ) (hn : PolicyWfNI aag)
    {slot slot' : CslotPtr} (h : σ.cdt slot' = some slot) : aag.objAbs slot.1 = aag.objAbs slot'.1 :=
  hn.control_same (Or.inl ⟨slot.1, rfl⟩) (hp.objs slot.1 .control slot'.1 (StateObjsToPolicy.cdt slot slot' h))

end Fl4ProofsA64.P4
