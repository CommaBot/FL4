/-
P4 (DESIGN.md §9), S2c, x86 (row c8′): **the domain premise of `invokeDomain` from `mayChangeDomains`**.

`invokeDomain_piv` (`P4/AcDom`) takes `aag.subject ∈ aag.domainAbs d` as a policy premise. After the S0-delta pass the policy
flag `aag.mayChangeDomains` (Architect ruling Q1, same shape as `maySendIrqs`) carries it: `PolicyWf`'s twelfth clause is
`aag.mayChangeDomains → ∀ d, aag.subject ∈ aag.domainAbs d`. `invokeDomain_of_mayChange` is `invokeDomain_piv` with that premise
discharged. No premises beyond `hwf` (`PolicyWf` holds in every `PasRefined` state), `mayChangeDomains` and `hmq`.
-/
import Fl4Proofs.P4.AcDom

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- The subject belongs to every domain when it may change domains. -/
theorem PolicyWf.subject_mem_domainAbs (hwf : aag.PolicyWf) (hm : aag.mayChangeDomains) (d : Domain) :
    aag.subject ∈ aag.domainAbs d :=
  hwf.2.2.2.2.2.2.2.2.2.2.2.1 hm d

/-- **`invokeDomain` keeps `Integrity ∧ PasRefined`**, the domain premise discharged by `mayChangeDomains`. -/
theorem invokeDomain_of_mayChange [FpuBankP] (hmq : aag.mayEditReadyQueues) (hwf : aag.PolicyWf) (hm : aag.mayChangeDomains)
    (di : DomainInvocation)
    (hSet : ∀ t d, di = .invokeDomainSet t d →
      aag.objAbs t = aag.subject) :
    PIV aag (invokeDomain di : SMonad Z Unit) :=
  invokeDomain_piv hmq di fun t d h =>
    ⟨hSet t d h, PolicyWf.subject_mem_domainAbs hwf hm d⟩

end

end Fl4Proofs.P4
