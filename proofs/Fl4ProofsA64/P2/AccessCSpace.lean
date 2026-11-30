-- GENERATED from Fl4Proofs/P2/AccessCSpace.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: guarded-store lemmas for the CSpace and message helpers (line p2io)

For `PathObl.acc` (`P2/PathObl.lean`): a run of a callee on `PathObl.guard st R W`
ends as on `st`, given that the words the run reads are in `R` and the words
it writes are in `W`. The callees here branch on what they read, so the
lemmas are stated **run-relative**: from `h : f st … = ok y` and hypotheses
naming only the words that run reads (conditioned on the values `st` returns),
`f gS … = ok y`. Leaves come from `P2/AccessLeaf.lean`.

* tools: `tr_bind` / `tr_ite` (transfer an `= ok y` equation along a bind or an
  `if` whose condition and continuation agree), `msg.buf_get.guard`
  (registers, refills and the scheduler checks: `P2/AccessSched.lean`, line p2sl);
* `rab_body.guard`, `rab_loop.guard`, `rab.guard`: the CSpace walk
  (`resolve_address_bits`, fuel induction as P1's `rab_loop_congr`) reads the
  slot words of the CNode-valued slots it walks through (`hRc`, closed under a
  predicate `C` on CNode pointers) and of the slot it returns (`hRf`);
* `lookup_slot.guard`: the CTable root slot and the walk;
* `lookup_ipc_buffer.guard`: the `IPC_BUFFER` word and the buffer slot;
* `syscall_arg.guard`, `lookup_extra_caps.guard_zero` (no extra caps: no
  access), `msg_info.guard`.

Premises: none.

AArch64 copy (P2-A64NB): the declarations the NBWait / invocation local paths use; a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessSched
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section tools

-- a64: not ported tr_bind

-- a64: not ported tr_bind_same

-- a64: not ported tr_ite

end tools

section leaf
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]

-- a64: not ported msg.buf_get.guard

-- a64: not ported msg.msg_info.guard

-- a64: not ported msg_register_ok

-- a64: not ported msg.syscall_arg.guard

/-! ## The CSpace walk -/

-- a64: not ported rab_body.guard

/-- The walk's step on a non-CNode cap touches no store. -/
theorem rab_body_nonCN (st st' : machine.Store S) (s : S) (cptr : U64) (cap : capability.Cap) (n fuel : U64)
    (hc : ∀ p r gs g, cap ≠ .CNode p r gs g) :
    cspace.resolve_address_bits_loop.body st' s cptr cap n fuel =
      cspace.resolve_address_bits_loop.body st s cptr cap n fuel := by
  cases cap <;> first | rfl | exact absurd rfl (hc _ _ _ _)

-- a64: not ported rab_loop.guard

-- a64: not ported rab.guard

-- a64: not ported ctable_slot_ok

-- a64: not ported cspace.lookup_slot.guard

/-! ## IPC buffer, extra caps -/

-- a64: not ported buffer_slot_ok

-- a64: not ported msg.lookup_ipc_buffer.guard

-- a64: not ported ipc.lookup_extra_caps.guard_zero

end leaf

end Fl4ProofsA64.P2.PathObl
