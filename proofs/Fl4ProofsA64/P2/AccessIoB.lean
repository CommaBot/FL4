-- GENERATED from Fl4Proofs/P2/AccessIo.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: guarded-store lemmas for the I/O port invocation (line p2io)

As `P2/AccessCSpace.lean` / `P2/AccessSched.lean`, for `PathObl.acc` of
`handle_ioport_local`: on `guard st R W` a callee answers as on `st`, given
the words it reads and writes. Hypotheses are stated at the callee's entry
state with P1's addresses (`stA`, `scA`, `maxA`, `inqA`, `regA`, node words);
a hypothesis may name a word a given run does not touch.

* thread state: `sched.is_runnable`, `sporadic.sc_active`,
  `sched.is_schedulable`, `sched.schedule_tcb` (the node's `CUR_THREAD` and
  `SCHED_ACTION`), `sched.set_thread_state`;
* replies: `msg.set_msg_info`, `msg.set_mr` (message register 0),
  `msg.reply_success_empty`, `msg.syscall_arg` below `N_MSG_REGISTERS`;
* `IoRd` / `NodeSt` / `ActDisj`: the current thread's and node words the
  I/O port arm touches, kept by its writes (`sts_keep`, `IoRd.wr_reg`);
  `ioport.decode.guard` and `ioport.invocation_ok.guard` are in
  `P2/AccessIoDec.lean`.

Premises: none.

AArch64 copy (P2-A64I gen 3, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` marks a declaration left out (the chain-state
members); the prefix writes `NEXT_IP - 4`; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.AccessVcpu  -- a64: `set_thread_state.guardV`
import Fl4ProofsA64.P2.AccessCSpace
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W] [L : LawfulStore st]

-- a64: not ported state_ok'

-- a64: not ported set_state_ok'

-- a64: not ported set_reg_ok'

-- a64: not ported nd_wr

-- a64: not ported tcb_wr_other

-- a64: not ported reg_wr_sc

-- a64: not ported st_wr_sc

-- a64: not ported sched.is_runnable.guard

-- a64: not ported sporadic.sc_active.guard

-- a64: not ported sched.is_schedulable.guard

-- a64: not ported NodeSt

-- a64: not ported NodeSt.wr

-- a64: not ported sched.schedule_tcb.guard

-- a64: not ported sched.set_thread_state.guardV

theorem sched.set_thread_state.guard (s : S) (t : obj.Tcb) (v : U64) (hn : NodeSt (L := L) R W s)
    (hw : W (stA t)) (h1 : R (stA t)) (h2 : R (scA t))
    (h3 : R (maxA (L.mem (L.wr s (stA t) v) (scA t)))) (h4 : R (inqA t)) :
    sched.set_thread_state gS s t v = sched.set_thread_state st s t v :=
  sched.set_thread_state.guardV s t v hn (SWr.of_W hw) h1 h2 h3 h4

/-! ## Replies -/

-- a64: not ported msg.set_msg_info.guard

-- a64: not ported n_msg_regs

-- a64: not ported msg_register_zero

-- a64: not ported msg_register_one

-- a64: not ported msg.set_mr.guard0

-- a64: not ported msg.reply_success_empty.guard

-- a64: not ported msg.syscall_arg.guard_lt

/-! ## `ioport.decode` -/

-- a64: not ported IoRd

-- a64: not ported IoRd.wr_st

-- a64: not ported IoRd.wr_reg

-- a64: not ported lt384

-- a64: not ported sts_io

-- a64: not ported sts_keep

-- a64: not ported set_mr0_ok

-- a64: not ported ActDisj

-- a64: not ported ActDisj.wr


end

end Fl4ProofsA64.P2.PathObl
