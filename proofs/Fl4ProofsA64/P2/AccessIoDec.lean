-- GENERATED from Fl4Proofs/P2/AccessIoDec.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: guarded-store lemma for `ioport.invocation_ok` (line p2io)

Split from `P2/AccessIo.lean` (elaboration memory).

* `ioport.invocation_ok.guard`, run-relative: the CSpace walk, the found slot,
  the IPC buffer word and slot, register `R10`;
* `ioport.decode.guard` on an I/O port cap, through `decode_ioport_eq` (the arm
  alone, by `rfl`) and the two tails `ioInTail.guard` / `ioOutTail.guard`.
  (Kernel cost: closing `(if false = true then X else Y) = (if … then X' else Y)`
  by `rfl` makes the kernel compare `X` with `X'` argument-wise before it
  reduces `ite`, unfolding the guarded and real stores; rewrite with `if_neg`.)

Premises: none.

AArch64 copy (P2-A64NB): the declarations the NBWait / invocation local paths use; a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessIoWalk
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]

/-- **The I/O port path's two `STATE` values for `t`** (`RESTART`, `RUNNING`) are written
by `gS` as by `st` (`SWr`): on `guard st R W` from `W (stA t)`; on a value-checked store
(`gd`) from its check. -/
def IoSW (gS st : machine.Store S) (t : U64) : Prop :=
  SWr gS st t sched.TS_RESTART ∧ SWr gS st t sched.TS_RUNNING

-- a64: not ported IoSW.of_W

-- a64: not ported zero_lt_nmr

-- a64: not ported one_lt_nmr

-- a64: not ported ioport.invocation_ok.guard

/-! ## `ioport.decode` on an I/O port cap

`ioport.decode` is one 27-arm match on the cap. Unfolding it in a proof puts
every arm (and its auxiliary matcher) in the goal; the kernel then rechecks
those terms at each rewrite step. Instead `decode_ioport_eq` states, by `rfl`,
the I/O port arm alone as `ioArm`, whose two port tails are `ioInTail` /
`ioOutTail`; each is guarded separately. -/

-- a64: not ported ioInTail

-- a64: not ported ioOutTail

-- a64: not ported ioArm

-- a64: not ported decode_ioport_eq

-- a64: not ported ioOutTail.guard

-- a64: not ported ioInTail.guard

-- a64: not ported ioport.decode.guard

end

end Fl4ProofsA64.P2.PathObl
