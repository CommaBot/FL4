-- GENERATED from Fl4Proofs/P2/AccessIoOwn.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: the I/O port path's accesses against the ownership map (line p2io)

`PathObl`'s `acc`, `read_own`, `write_own`, `aligned` for
`syscall.handle_ioport_local`.

* `IoRS` / `IoWS`: the maximal sets (the aligned words a path on this core may
  read / write by `OwnMap.own` at the entry state; user memory left out of
  `IoRS`, the path reads none); `IoDS`: what a declined run writes (`FAULT_IP`,
  the core's `CUR_TIME` and `CONSUMED`);
* `IoLay`: the layout facts, `IoPre`: the entry facts;
* `own_*`: the owner of each word class; `IoPre.ent`: `AccessIoEnt`'s entry
  facts for these sets; `io_acc`: **`PathObl.acc`**.

Premises (fields of `IoLay`, `IoPre`):
* `IoLay` [J]: regions of the layout (`RegionOK`'s kind: nodes, capability
  slots, TCBs, SCs, the kernel-global area and user memory are disjoint; the kernel-global field `ks` covers the
  aligned words of the first 256 bytes of the block since line iolay; P3 bundle states give all of it,
  `SlJAt.ioLay` in P2/E2EVFl4W9.lean);
* `IoPre.bxi`, `csc`, `hcsc`: P1's `EntryInv` / `DecPre` at the entry;
* `IoPre.run` [P]: the current thread is `RUNNING` or `RESTART`
  (`AccessIoEnt`);
* `IoPre.curAff`, `cscCore`, `affSc` [J]: `P2/InvAff.lean`'s (1), (3), (2) (line
  par/p2j: `OwnJ.curAff`, `EntryInv.cur_sc_core`, `OwnJ.affSc`);
* `IoPre.tmc` [J]: the earliest timer is armed, in this core's tree (P1's
  `TimerRB`, DESIGN "Timer ownership");
* `IoPre.walk`, `IoPre.fin` [J]: the CSpace walk's slots are capability slots outside
  the other objects (P1's `CnOff`).

AArch64 copy (P2-A64I): `IoPre.ioWr` only (P2-A64NB's `AccessIoOwn` cut leaves it out); a line
`-- a64: not ported` marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessIoOwn
import Fl4ProofsA64.P2.AccessIoEnt
import Fl4ProofsA64.P2.OwnMap
import Fl4ProofsA64.P2.PathBridge
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4Proofs.P2.Serial (Owner)
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region GateField TimerField GField tcbOwner TcbSlot NullOrFrame
  slotOwner treeCore)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S} {K : KLayout} {m : U64 → U64}
variable {Locks : S → U64 → Prop}

-- a64: not ported IoLay

/-! ## Owners -/

-- a64: not ported own_node

-- a64: not ported own_tcbw

-- a64: not ported own_tcb_gate

-- a64: not ported fld_state

-- a64: not ported own_tcb_home

-- a64: not ported own_sc

-- a64: not ported own_sc16

-- a64: not ported own_slot_gate

-- a64: not ported own_none

/-! ## Cap tags -/

-- a64: not ported decode_tag

-- a64: not ported cap_not_nof

/-! ## The sets and the entry facts -/

-- a64: not ported IoRS

-- a64: not ported IoWS

-- a64: not ported IoDS

-- a64: not ported IoPre

-- a64: not ported IoWr

section
variable (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
include P

-- a64: not ported IoPre.tp, IoPre.cT, IoPre.tA, IoPre.np

-- a64: not ported IoPre.region_kernel

-- a64: not ported IoPre.inNode

-- a64: not ported IoPre.nd

-- a64: not ported IoPre.home

-- a64: not ported IoPre.gate

-- a64: not ported IoPre.reg

-- a64: not ported IoPre.stw

-- a64: not ported IoPre.scacc

-- a64: not ported IoPre.slot

-- a64: not ported IoPre.ksw

-- a64: not ported IoPre.td

-- a64: not ported IoPre.rs

-- a64: not ported IoPre.cscS

-- a64: not ported IoPre.cscacc

-- a64: not ported IoPre.cscwf

theorem IoPre.ioWr : IoWr st (IoWS (st := st) K Locks s) Z s :=
  ⟨fun o h1 h2 => (P.nd o h1 h2).2, fun r hr => (P.reg hr).2, P.cscacc.wr, P.cscacc.cons⟩

-- a64: not ported IoPre.iacc

-- a64: not ported IoPre.ent

-- a64: not ported IoPre.mid

end

/-! ## `acc` -/

-- a64: not ported io_consumed_ok

-- a64: not ported ioTail_inv

-- a64: not ported flags_ok

-- a64: not ported handle_ioport_inv

-- a64: not ported io_acc

end

end Fl4ProofsA64.P2.PathObl
