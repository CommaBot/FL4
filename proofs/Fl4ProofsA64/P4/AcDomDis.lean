/-
P4 (DESIGN.md §9), S2c, AArch64 (row c8′): **the domain premise of `invokeDomain` from `mayChangeDomains`**.

`invokeDomain_piv` (`P4/AcDom`) takes `aag.subject ∈ aag.domainAbs d` as a policy premise. After the S0-delta pass the policy
flag `aag.mayChangeDomains` (Architect ruling Q1, same shape as `maySendIrqs`) carries it: `PolicyWf`'s twelfth clause is
`aag.mayChangeDomains → ∀ d, aag.subject ∈ aag.domainAbs d`. `invokeDomain_of_mayChange` is `invokeDomain_piv` with that premise
discharged. No premises beyond `hwf` (`PolicyWf` holds in every `PasRefined` state), `mayChangeDomains` and `hmq`.
-/
import Fl4ProofsA64.P4.AcDom

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- The subject belongs to every domain when it may change domains. -/
theorem PolicyWf.subject_mem_domainAbs (hwf : aag.PolicyWf) (hm : aag.mayChangeDomains) (d : Domain) :
    aag.subject ∈ aag.domainAbs d :=
  hwf.2.2.2.2.2.2.2.2.2.2.2.1 hm d

/-- **`invokeDomain` keeps `Integrity ∧ PasRefined`**, the domain premise discharged by `mayChangeDomains`. -/
theorem invokeDomain_of_mayChange (hmq : aag.mayEditReadyQueues) (hwf : aag.PolicyWf) (hm : aag.mayChangeDomains)
    (di : DomainInvocation)
    (hSet : ∀ t d, di = .invokeDomainSet t d →
      aag.objAbs t = aag.subject ∧ PIV aag (vcpuFlushIfCurrent t : SMonad Z Unit)) :
    PIV aag (invokeDomain di : SMonad Z Unit) :=
  invokeDomain_piv hmq di fun t d h =>
    ⟨(hSet t d h).1, PolicyWf.subject_mem_domainAbs hwf hm d, (hSet t d h).2⟩

end

end Fl4ProofsA64.P4
