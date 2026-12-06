/-
P4 (DESIGN.md §9), S3a, AArch64: **IPC transfer, part 0 — the `grant` gate (Architect ruling O4).** Cap transfer
(`transferCaps`) is reached only through `doNormalTransfer`'s `grant` guard (`Fl4SpecA64/Ipc.lean`, l4v `do_normal_transfer`),
so it is not a spec bug that `transferCaps` has no `canGrant` test of its own. What integrity needs is the consequence of
`PolicyWf` clause 3: a subject holding `grant` over an endpoint whose receiver label `r` receives on it controls `r`, and
`control` is confined to the subject itself (clause 1), hence **the receiver of a granted transfer is a subject**.
No premises.
-/
import Fl4ProofsA64.P4.AcNeg

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- The subject's `grant` over an endpoint a label receives on makes that label the subject. -/
theorem PolicyWf.grant_receiver_subject (hw : aag.PolicyWf) {ep : ObjRef} {r : L}
    (hg : aag.hasAuthTo {aag.subject} .grant ep) (hr : (r, .receive, aag.objAbs ep) ∈ aag.policy) :
    r = aag.subject := by
  obtain ⟨s, hs, hgs⟩ := hg
  have hs' : s = aag.subject := hs
  rw [hs'] at hgs
  exact (hw.1 r (hw.2.2.1 aag.subject r _ hgs hr).1).symm

/-- A receiver blocked on `ep` has the `receive` edge to `ep` (`sbta_ts`), so under the subject's `grant` it is a subject. -/
theorem PolicyWf.grant_blocked_receiver_subject (hw : aag.PolicyWf) {ep : ObjRef} {r : L}
    (hg : aag.hasAuthTo {aag.subject} .grant ep) (hr : (r, .receive, aag.objAbs ep) ∈ aag.policy) :
    r ∈ ({aag.subject} : Set L) :=
  PolicyWf.grant_receiver_subject hw hg hr

end

end Fl4ProofsA64.P4
