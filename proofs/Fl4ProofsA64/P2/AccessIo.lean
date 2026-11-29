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

AArch64 copy (P2-A64NB): the declarations the NBWait / invocation local paths use; a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessCSpace
import Fl4ProofsA64.P2.AccessVcpu  -- a64: `nd_wr`, `NodeSt`
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W] [L : LawfulStore st]

theorem state_ok' (s : S) (t : U64) : obj.Tcb.state st t s = ok (L.mem s (stA t)) := by
  unfold obj.Tcb.state stA; simp only [lift, bind_ok, L.read_eq]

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

-- a64: not ported sched.set_thread_state.guard

/-! ## Replies -/

-- a64: not ported msg.set_msg_info.guard

-- a64: not ported n_msg_regs

-- a64: not ported msg_register_zero

-- a64: not ported msg_register_one

-- a64: not ported msg.set_mr.guard0

-- a64: not ported msg.reply_success_empty.guard

-- a64: not ported msg.syscall_arg.guard_lt

/-! ## `ioport.decode` -/

/-- The current thread's words `ioport.decode` reads and writes. -/
structure IoRd (R W : U64 → Prop) (s : S) (t : U64) : Prop where
  tcb : TcbAddr t
  regR : ∀ r : U64, r.val < 384 → R (regA t r)
  regW : ∀ r : U64, r.val < 384 → W (regA t r)
  stR : R (stA t)
  sc : R (scA t)
  max : R (maxA (L.mem s (scA t)))
  inq : R (inqA t)
  ib : R (core.num.U64.wrapping_add t 3512#u64)
  bs : ∀ sl, obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok sl → R sl ∧ R (core.num.U64.wrapping_add sl 8#u64)

-- a64: not ported IoRd.wr_st

-- a64: not ported IoRd.wr_reg

-- a64: not ported lt384

-- a64: not ported sts_io

-- a64: not ported sts_keep

-- a64: not ported set_mr0_ok

/-- The action word is not the SC word, at every state with the same node. -/
abbrev ActDisj (s : S) (t : U64) : Prop :=
  Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ∧ L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION ≠ scA t

-- a64: not ported ActDisj.wr


end

end Fl4ProofsA64.P2.PathObl
