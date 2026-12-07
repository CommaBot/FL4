/-
P4 (DESIGN.md §9), S2-0, x86: **`AcInvA`, the spec-only state invariant the CSpace / Untyped / TCB integrity proofs
(S2) read**, on top of `PasRefined` (`P4/AcDefs`). It is *not* l4v's `einvs`: only the facts S2's arguments use (the
Step-0 report `a64p8-p4s2-step0.md` §3), each of which `P4/AcInvBridgeA` derives from `JStage3EntryA`.

| field | what S2 uses it for | l4v |
|---|---|---|
| `sinv` | the current thread is a TCB, queues hold TCBs, idle / SC facts (`is_subject`, `guarded_pas_domain` side) | `cur_tcb`, `valid_ready_qs`, `valid_idle`, ... (core) |
| `cdtSlot` | CDT keys and values are slots of CNodes / TCBs of the heap: the ancestry `CdtDesc` of `IntegrityCdt` only walks real slots | `valid_mdb`'s `mdb_cte_at` |
| `cdtOrig` | every CDT parent is an original cap (re-parenting on delete keeps `CdtAllowed`) | `valid_mdb`'s `ut_revocable` / originality part |
| `origSlot` | an original cap's slot is a slot of the heap | (x86 `JKern.orig`) |
| `nullOrig` | a null slot is not original | `valid_nullcaps` |
| `capOk` | a cap in a slot of a well-formed CNode / TCB names an object of its kind (CNode cap → CNode of its radix, `0 < r < 64`, guard `< 64` bits; thread cap → TCB; Untyped / Frame range does not wrap) | `valid_caps` (the part `lookupSlotForThread` and the Untyped footprint read) |

**What is not here (and why).** `wellFormedCnodeN` for *every* CNode object is *not* a field: `JStage3EntryA` only gives it
for the typed-heap CNodes (`StateRelA.cnode`) and `FinCovA.cnode` takes it as a hypothesis, so a malformed spec CNode is
not excluded; every field below is therefore stated for slots of well-formed CNodes (`HolderOkA`). `valid_objs`,
`untyped_mdb`, `descendants_inc`, `sym_refs` are not used by the S2 arguments (labels of retyped ranges come from the
`untyped` policy edge, children of a subject's slot from the `cdt` edge: Step-0 §3).

**[J-x86-bridge]** The fields are not yet derived on x86: `AcInvBridgeX` (not written; Step-0 `handoff/x86-acinv-bridge-step0.md`) will derive them
from x86 P3's entry record (`JEntryAt`, `EntryJ`, `SInvXV`). Until then top-level theorems take `AcInvA σ m n` as a hypothesis. `m` and `n` are unused
on x86 (kept so existing users need no change); `sinv` is `SInvXV σ`.
-/
import Fl4Proofs.P4.AcDefs
import Fl4Proofs.P3.SInvXV
import Fl4Proofs.P3.StateRel

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {Z : Type}

/-- The number of CNode slots of a TCB in the spec (x86: `P3.tcbSlots`). -/
abbrev fl4TcbSlotCount : Nat := Fl4Proofs.P3.tcbSlots

/-- A slot of a CNode (its full radix) or of a TCB (one of its `fl4TcbSlotCount` slots) of the heap. -/
def SpecSlotA (σ : State Z) (sl : CslotPtr) : Prop :=
  (∃ r cs, σ.kheap sl.1 = some (.cnode r cs) ∧ sl.2.length = r) ∨
  (∃ t, σ.kheap sl.1 = some (.tcb t) ∧ ∃ i, i < fl4TcbSlotCount ∧ sl.2 = tcbCnodeIndex i)

/-- The object holding slot `p` is a TCB or a well-formed CNode (so `capsOfState` reads real slots there). -/
def HolderOkA (σ : State Z) (p : ObjRef) : Prop :=
  (∃ t, σ.kheap p = some (.tcb t)) ∨ ∃ r cs, σ.kheap p = some (.cnode r cs) ∧ wellFormedCnodeN r cs

/-- A cap's guard has fewer than 64 bits and its radix lies in `1 .. 63`: the CNode cap shapes FL4 builds
(`CapWfA`'s `r < 64 ∧ gs < 64`, `CapValidA`'s `r ≠ 0`). -/
def CnodeCapShape (r : Nat) (g : List Bool) : Prop := 0 < r ∧ r < 64 ∧ g.length < 64

/-- The cap names an object of its kind in the heap, and its address range does not wrap (`CapWfA`'s `SpNoOvA`). -/
def SpecCapOkA (σ : State Z) : Cap → Prop
  | .cnodeCap p r g => CnodeCapShape r g ∧ ∃ cs, σ.kheap p = some (.cnode r cs)
  | .threadCap p => ∃ t, σ.kheap p = some (.tcb t)
  | .untypedCap _ p bits _ => p ≤ p + ((1 : BitVec 64) <<< bits) - 1
  | _ => True

/-- **The spec-only invariant of the S2 integrity proofs** (module docstring). -/
structure AcInvA (σ : State Unit) (m : McState) (n : Nat) : Prop where
  sinv : Fl4Proofs.P3.SInvR.G4.SInvXV σ
  cdtSlot : ∀ sl q, σ.cdt sl = some q → SpecSlotA σ sl ∧ SpecSlotA σ q
  cdtOrig : ∀ sl q, σ.cdt sl = some q → σ.isOriginalCap q = true
  origSlot : ∀ sl, σ.isOriginalCap sl = true → SpecSlotA σ sl
  nullOrig : ∀ sl, HolderOkA σ sl.1 → capsOfState σ sl = some .nullCap → σ.isOriginalCap sl = false
  capOk : ∀ sl cap, HolderOkA σ sl.1 → capsOfState σ sl = some cap → SpecCapOkA σ cap

end

end Fl4Proofs.P4
