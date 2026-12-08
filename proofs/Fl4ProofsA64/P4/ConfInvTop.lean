/-
P4 (DESIGN.md §9), confidentiality **C4, `perform_invocation`: the arms on `State DetExt`** (l4v `perform_invocation_reads_respects`, `invoke_cnode_reads_respects`).

`ConfInvTop` collects the invoke-side arms proved at `DetExt` into one statement per arm shape. **`invokeCnode_rr`** is the full `invoke_cnode`: Insert/Move/Rotate (`invokeCnodeSimple_rr`), Delete
(`capDelete_rr`) and Revoke (`capRevoke_rr`), under the recursive-delete context `RdCtx` ([W]/[P] premises as in `ConfInvRecDel`). The badged-send cancel (`cancelBadgedSendsCall`) is a declared limit
(a scheduler loop like `cancelAllIpc`, not covered): the precondition `CnodeOk` excludes it.
-/
import Fl4ProofsA64.P4.ConfInvRevoke
import Fl4ProofsA64.P4.ConfInvCNode

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The invocations of `invoke_cnode` that are covered, and the ownership of their slots (the decode gives it: `lookupSlotForCnodeOp` of an owned root). -/
def CnodeOk (aag : PASA L) : CnodeInvocation → Prop
  | .revokeCall d => aag.objAbs d.1 = aag.subject
  | .deleteCall d => aag.objAbs d.1 = aag.subject
  | .insertCall c src dest => SimpleCn aag (.insertCall c src dest)
  | .moveCall c src dest => SimpleCn aag (.moveCall c src dest)
  | .rotateCall c1 c2 s1 s2 s3 => SimpleCn aag (.rotateCall c1 c2 s1 s2 s3)
  | .cancelBadgedSendsCall _ => False

/-- **`invoke_cnode` respects the equivalence** (l4v `invoke_cnode_reads_respects`), except the badged-send cancel (declared limit). -/
theorem invokeCnode_rr (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) {s t : State DetExt} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (ps : PasRefined aag s) (pt : PasRefined aag t) (ks : K s) (kt : K t) (cs : CdtLab aag s) (ct : CdtLab aag t)
    {i : CnodeInvocation} (hi : CnodeOk aag i) {x y : Except Unit Unit × State DetExt} (hx : x ∈ ((invokeCnode i : PMonad DetExt Unit) s).1)
    (hy : y ∈ ((invokeCnode i : PMonad DetExt Unit) t).1) : x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  cases i with
  | revokeCall d =>
    exact capRevoke_rr ctx { rd := hI, af := hA, ps := ps, pt := pt, ks := ks, kt := kt, pre := hi } hx hy
  | deleteCall d =>
    exact capDelete_rr ctx { rd := hI, af := hA, ps := ps, pt := pt, ks := ks, kt := kt, pre := hi } hx hy
  | cancelBadgedSendsCall c => exact hi.elim
  | insertCall c src dest => exact invokeCnodeSimple_rr aag l hI hA (i := .insertCall c src dest) cs ct hi hx hy
  | moveCall c src dest => exact invokeCnodeSimple_rr aag l hI hA (i := .moveCall c src dest) cs ct hi hx hy
  | rotateCall c1 c2 s1 s2 s3 => exact invokeCnodeSimple_rr aag l hI hA (i := .rotateCall c1 c2 s1 s2 s3) cs ct hi hx hy

end

end Fl4ProofsA64.P4
