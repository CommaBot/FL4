-- GENERATED from Fl4Proofs/P2/IoOnceC.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: `E2E.Once` of `ioport.invocation_ok`'s tree and its continuation (line hpzg, gen 3)

`io_inv_once`: from the post-prefix state, with `IoMidR` for a read set `Rd` without user words, the tree of
`ioport.invocation_ok` followed by a continuation `K` reads each racy word once, from the empty touched set:
the CTable root slot is in `Rd`; the walk is `rab_loop_once`; a found slot (`bits_left = 0`) is read once, and
unless it holds an I/O port cap (then it is in `Rd`, `IoMidR.hIo`) the check answers `false`, whose
continuation `K false` reads nothing racy (`hK0`); an I/O port cap is followed by reads in `Rd` (the IPC buffer
word and slot, register `R10`) and `K true` from the empty touched set (`hK1`). A slot read that ends the walk
with `bits_left ≠ 0` is followed by `K false` alone.

No premises.

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.OnceWalk  -- a64: x86_64 P2.VmOnce
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.E2E (Once)

theorem ite_ret {X : Type} {c : Prop} [Decidable c] (x y : X) :
    (if c then SProg.ret x else SProg.ret y) = SProg.ret (if c then x else y) := by
  split <;> rfl

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A} {Rd User : U64 → Prop}

-- a64: not ported io_inv_once

end

end Fl4ProofsA64.P2.PathObl
