/-
P4 (DESIGN.md §9), S2f, x86: **no frame cap in a spec slot has a wrapping range**
(`FrameNoWrapA`), and its non-vacuity at `w1`. The fact is `CapWfA`'s `SpNoOvA` of the related Rust cap (as
`AcInvUtA`'s `UtValid` for Untyped caps); `AcInvA.capOk` does not state it for frames. No new premise: `JStage3EntryA`
with `J5 := J5A st`.
-/
import Fl4Proofs.P4.AcInvA

namespace Fl4Proofs.P4

open Fl4Spec
open Classical

/-- No frame cap in a slot has a range that wraps the address space. -/
def FrameNoWrapA {Z : Type} (σ : State Z) : Prop :=
  ∀ (sl : CslotPtr) (dev : Bool) (p : ObjRef) R mt sz md, HolderOkA σ sl.1 →
    capsOfState σ sl = some (.archObjectCap (.pageCap dev p R mt sz md)) → p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64

end Fl4Proofs.P4
