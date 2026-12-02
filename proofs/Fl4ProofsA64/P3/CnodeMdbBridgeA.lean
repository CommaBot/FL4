/-
P3 (aarch64, Stage-3 ledger): the CNode line's named MDB premises from the A64 P1-MDB invariants.

* `IrqRunA.ofP1`: `IrqRunA` from P1's (same two clauses; `Fl4ProofsA64.P1.…IrqRunA`).
* `ParentAdjA.ofP1`, `ParentAdjA.ofMdbInv`: `ParentAdjA` from P1's, or from `MdbInvA`.
* `DelInvA.ofP1`: `DelInvA` (with `ZOKA`) from `DelInvP1` over `OS`, for typed slots in `OS`.

l4v `valid_irq_handlers` is P1's `HandlersActiveA` (no P3 premise restates it).
New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.CnodeRevokeA
import Fl4ProofsA64.P1.MdbInvA
import Fl4ProofsA64.P1.MdbIrqInvA
import Fl4ProofsA64.P1.MdbDelInvA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3

open Fl4ProofsA64.P1

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem IrqRunA.ofP1 {G : List (List U64)} {s : S} (h : Fl4ProofsA64.P1.W7.R.ST.IrqRunA st G s) :
    IrqRunA st G s :=
  ⟨h.one, h.chunk⟩

theorem ParentAdjA.ofP1 {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (h : Fl4ProofsA64.P1.W7.R.ST.ParentAdjA st G par s) : ParentAdjA st G par s :=
  h

theorem ParentAdjA.ofMdbInv {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (h : Fl4ProofsA64.P1.W7.R.ST.MdbInvA st G par s) : ParentAdjA st G par s :=
  ParentAdjA.ofP1 h.parentAdj

theorem DelInvA.ofP1 {th : TypedHeapA} {OS : Set U64} {s : S} (hsub : ∀ y, IsSlotA th y → y ∈ OS)
    (h : Fl4ProofsA64.P1.W7.R.ST.DelInvP1 st (fun p => th p = some .tcb) (fun p r => th p = some (.cnode r)) OS s) :
    DelInvA st th s :=
  fun y hy p zt n e => h y (hsub y hy) p zt n e

end Fl4ProofsA64.P3
