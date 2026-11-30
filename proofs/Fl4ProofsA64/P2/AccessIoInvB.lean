-- GENERATED from Fl4Proofs/P2/AccessIoInv.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: guarded-store lemma for `handle_invocation` on the I/O port run (line p2io)

`syscall.handle_ioport_local` runs `handle_invocation` only after
`ioport.invocation_ok` passed at the same state, with no extra caps. That run
is narrow: the CSpace lookup finds an I/O port cap, the extra-cap lookup reads
nothing, and `ioport.decode` cannot fail (it repeats `invocation_ok`'s checks
on the same words), so `reply_error` (which writes the user IPC buffer) is
never entered.

* `inv_true`: what a passing `invocation_ok` fixes (the found slot, the cap,
  the buffer, the length, the port size and direction, the `allowed` check);
* `decode_inv_ioport_eq`: `decode_invocation` on an I/O port cap is
  `ioport.decode` (by `rfl`, the 27-arm match not unfolded in a proof);
* `ioArm_fst`: under `inv_true`'s facts the decode answers `Ok`;
* `ioArm_keep`: the decode's writes keep `IoRd` / `NodeSt` / `ActDisj`;
* `extra_zero_ok`: no extra caps: the lookup answers `Ok`;
* `syscall.handle_invocation.guard_io`, run-relative: the guarded run ends as
  the real one, and answers `Ok`; `syscall.after_invocation.guard_ok`.

Premises: none.

AArch64 copy (P2-A64I gen 3, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` marks a declaration left out (the chain-state
members); the prefix writes `NEXT_IP - 4`; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.AccessIoDec
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]

-- a64: not ported ioLen

-- a64: not ported inv_true

-- a64: not ported decode_inv_ioport_eq

-- a64: not ported ioInTail_fst

-- a64: not ported ioOutTail_fst

-- a64: not ported branch_ok_unit

-- a64: not ported ioArm_fst

-- a64: not ported IoK

-- a64: not ported ioInTail_keep

-- a64: not ported ioOutTail_keep

-- a64: not ported ioArm_keep

-- a64: not ported extra_zero_ok

-- a64: not ported syscall.handle_invocation.guard_io

/-- `after_invocation` of an `Ok` invocation: no access, on any store. -/
theorem syscall.after_invocation.ok_eq {A : Type} (m : machine.Store S) (ar : machine.Arch A) (s : S) (a : A) :
    syscall.after_invocation m ar s a (.Ok ()) = ok (true, s, a) := rfl

end

end Fl4ProofsA64.P2.PathObl
