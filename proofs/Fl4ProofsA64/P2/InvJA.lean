/-
# P2 (line P2-A64I, generation 3): the P2-only stand-ins of the Delete arm's chain-state facts

AArch64 only (hand-written). x86_64's Delete-arm dischargers (`P2/InvSeen.lean`, `P2/InvBlk.lean`, `P2/InvMove.lean`)
are stated at `Pre := SlJAt K ∧ InvQL …`; `SlJAt` is x86_64's P3 bundle (`P2/SlJEnt.lean`). Of it they use only the
layout facts `regionOK`, `userOK`, `ioLayA` and the [J] `hz : ∀ K s, SlJAt K s → 0 ∉ K.slots`. As ruled for stage 1b (keep
x86_64's SlJAt-derived facts as named [J] premises, P2-A64S's `SlAccJ.rbuf` precedent), the AArch64 copies are
generated with `SlJAt` replaced by:

* [J] **`InvJA K s`**: those four layout facts (at the top they are the path's constant premises `hK`, `hU`, `hLA`,
  `hz`, `inv_localPathG3`, so `InvJA` adds no assumption there).

And, with x86_64's text (no AArch64 delta), the small definitions the chain needs from x86_64 files that are not
ported (P3-side glue there):

* `IoQ` (x86_64 `P2/SlJStLocStart.lean`), `InvQ` (x86_64 `P2/InvLP.lean`, left out of gen 2's `InvLP` cut);
* `lbl_del_ne_copy`, `lbl_del_ne_mint` (x86_64 `P3/StPostInvAcc.lean`; their paragraph there also holds the
  `X86PageMap` facts, which have no AArch64 counterpart).

No existing statement changes.
-/
import Fl4ProofsA64.P2.InvLP
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

theorem lbl_del_ne_copy : fl4_abi.label.CNodeDelete ≠ fl4_abi.label.CNodeCopy := by
  unfold fl4_abi.label.CNodeDelete fl4_abi.label.CNodeCopy; decide
theorem lbl_del_ne_mint : fl4_abi.label.CNodeDelete ≠ fl4_abi.label.CNodeMint := by
  unfold fl4_abi.label.CNodeDelete fl4_abi.label.CNodeMint; decide

end Fl4ProofsA64.P1

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.OwnMap

/-- [J] (a64) **The layout facts of x86_64's `SlJAt K s` that the Delete arm's dischargers use** (module docstring):
the region / user / layout-alignment facts of `K`, and that `0` is no capability slot. On x86_64 they are P3 consequences of the bundle
(`SlJAt.regionOK` / `userOK` / `ioLayA`); here they are the path's premises. -/
structure InvJA {S : Type} {st : machine.Store S} [L : LawfulStore st] (K : KLayout) (s : S) : Prop where
  regionOK : RegionOK K
  userOK : E2E.UserOK K
  ioLayA : IoLayA K
  /-- x86_64's separate [J] `hz : ∀ K s, SlJAt K s → 0 ∉ K.slots` (the null slot address is no capability slot). -/
  slots0 : (0#u64) ∉ K.slots

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- (x86_64 `P2/SlJStLocStart.lean`, stpost gen 11) **The canonical `Q` of the I/O port path**: the path's entry facts
`IoPre` at the layout's typed heap, and the affinity words of the memory parameter `m`. -/
def IoQ (Cs Ω Sg Ac : Set U64) (K : KLayout) (m : U64 → U64) (s : S) : Prop :=
  IoPre st K K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s ∧
    ∀ d, K.heap d = some .tcb → m (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)

variable (st) in
/-- (x86_64 `P2/InvLP.lean`) **The canonical `Q` of the frame-cap invocation path**: the I/O port's entry facts
(`IoQ`), the plan (`InvPlanD`), the arm (`InvArm`), and the plan's locks held by the glue. -/
def InvQ (Cs Ω Sg Ac : Set U64) (Locks : S → U64 → Prop) (p : localinv.Plan) (K : KLayout)
    (m : U64 → U64) (s : S) : Prop :=
  IoQ st Cs Ω Sg Ac K m s ∧ InvPlanD st p s ∧ InvArm st p s ∧
    ∀ (i : Nat) (x : U64), i < p.n.val → p.locks.val[i]? = some x → Locks s x

/-- (x86_64 `P2/InvDec.lean`, with `InvJA` for `SlJAt`) **The plan's seen words are readable** at `InvJA K ∧ Q K m`:
every word `still_holds` reads is in `IoRS`. -/
def InvSeenRS (st : machine.Store S) [L : LawfulStore st] (Locks : S → U64 → Prop) (p : localinv.Plan)
    (Q : KLayout → (U64 → U64) → S → Prop) : Prop :=
  ∀ K m s, InvJA (L := L) K s → Q K m s → ∀ x, SeenW p x → IoRS (st := st) K Locks s x

end

end Fl4ProofsA64.P2.PathObl
