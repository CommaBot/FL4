-- GENERATED from Fl4Proofs/P2/FootVm.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (2): write footprints of the page-fault local paths (line p2io)

Footprint lemmas have the shape `∀ w, ¬ Foot s w → read s' w = read s w`
(`P1.WritesIn st s s' Foot`: also the kernel base and the core index are
unchanged), with `Foot s` a predicate on (aligned) words computed from the
entry state `s`, the entry's inputs and the typed-heap sets of the P1
invariants (`T` the TCBs, `Scs` the SCs and `Z` their sizes).

DESIGN.md §7, "What a local path may write, its footprint", made concrete:

* `FootVmCore T Scs Z s`: this core's node state (the 4288 bytes of node
  `L.cpu s`); the TCB objects (4 KiB) of the threads on this core
  (`FootVmTcb`: the current thread, or a TCB of `T` whose `affinity` is this
  core); the SC objects of this core (`FootVmSc`: the current SC, or one
  bound to, or yielded to by, a thread on this core). None of these paths
  writes an IPC buffer (the VM-fault message is four message registers), so
  the buffers are left out.
* `FootVmLocked T s ep r`: the objects the path locks (fl4-sync
  `local_vm_fault` / `local_syscall`): the endpoint `ep` (16 bytes), the reply
  object `r` (32 bytes), and the queue links (`EP_NEXT`, `EP_PREV`) of the
  threads queued on `ep` (`QueueRel` at `s`).

Results here (P2 (2a), the write footprint):

* `vm_local_foot`: `handle_vm_fault_local`, accepted or declined, writes only
  `FootVm T Scs Z s ep r`, with `ep`, `r` the endpoint and reply object
  fl4-sync's `local_vm_fault` locked (`hLk`: the fast path's endpoint and its
  handler's reply object are those). Inputs: `BXI` at `s`, and after the
  entry's `update_timestamp` the facts P1's fast-path analysis takes there
  (`VmFootHyps`, what P3's `JAtZ.vmFaultOK` supplies);
* `rr_vm_local_foot`: `handle_reply_recv_vm_local`, accepted or declined,
  writes only `FootVm T Scs Z s ep rptr` for `found = (rptr, ep)`. Inputs:
  `BXI` at `s`; fl4-sync's check under the lock that the reply has no
  neighbours on a call stack (`hnb`: otherwise `reply_remove` writes the
  neighbours, unlocked); after the prefix, `BXI`, P1's ring-sum bound `RRSum`
  (P1 takes it as `RRSumAt` [J] at its top) and m68's placement `RRPl`
  (`rrPl_ofG`);
* the declines alone: `vm_local_decline_foot` (only the node's timestamp
  words), `rr_vm_local_decline_foot` (and the current thread's `FAULT_IP`);
* tools: `switch_to_foot` / `activate_foot` (the fast paths' tail writes only a
  given `B` holding this core's node, the switched-to thread, the current SC,
  its SC and the SC it yields to), `FootVm.of_agree` (the footprint reads few
  words, so it moves across the prefix), `ObjsOK.one` (P1's object facts for
  one SC, to reuse P1 lemmas stated over an object set with a single SC).

Premises: none.

AArch64 copy (P2-A64NB): the declarations the NBWait / invocation local paths use; a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P1.LocalVcpuKeep  -- a64: x86_64 P1.FastLocalDecline
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-! ## The footprint -/

-- a64: not ported FootVmTcb

-- a64: not ported FootVmSc

-- a64: not ported FootVmCore

-- a64: not ported InObj

-- a64: not ported FootVmEpQ

-- a64: not ported FootVmLocked

-- a64: not ported FootVm

-- a64: not ported FootVmCore.foot

/-! ## Words of the footprint -/

-- a64: not ported footVm_node

-- a64: not ported footVm_tcb

-- a64: not ported footVm_cur

/-- `update_timestamp`'s two words. -/
theorem utW_writes {T : Set U64} {s : S} (hN : NodePlaced st T s (L.cpu s)) (n : U64) :
    WritesIn st s (utW (L := L) s n) (fun b => b = ctA (L := L) s ∨ b = cnA (L := L) s) := by
  obtain ⟨hct, hcn, -⟩ := ct_cn hN
  refine ⟨by unfold utW; simp, by unfold utW; simp, fun b hb hn => ?_⟩
  unfold utW
  rw [mem_wr_ne' hcn hb (fun e => hn (Or.inr e.symm)), mem_wr_ne' hct hb (fun e => hn (Or.inl e.symm))]

-- a64: not ported utW_foot

-- a64: not ported localPre_foot

/-! ## The fast paths' tail -/

-- a64: not ported wi_wr

-- a64: not ported SCW

section tail
variable {A : Type _} {ar : machine.Arch A} {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat}

-- a64: not ported sc_word_in

-- a64: not ported ObjsOK.one

-- a64: not ported activate_foot

-- a64: not ported switch_to_foot

end tail

/-! ## The declined page-fault entries -/

section
variable {A : Type _} {ar : machine.Arch A}

-- a64: not ported vm_local_decline_foot

-- a64: not ported rr_vm_local_decline_foot

end

/-! ## Moving the footprint across writes it does not read -/

-- a64: not ported qrel_agree

-- a64: not ported FootVm.of_agree

-- a64: not ported FootVm.of_utW

/-! ## The VM fault message: registers only -/

section msgs
variable {A : Type _} {ar : machine.Arch A}

-- a64: not ported set_mr_reg

-- a64: not ported set_mrs_fault_vm_reg

end msgs

-- a64: not ported epFast_writes

-- a64: not ported wt

/-! ## The accepted VM fault -/

section acc
variable {A : Type _} {ar : machine.Arch A}

-- a64: not ported VmFootHyps

-- a64: not ported vm_tail_foot

end acc

/-! ## The VM-fault entry beside the gate -/

section top
variable {A : Type _} {ar : machine.Arch A}

-- a64: not ported vm_local_foot

end top


/-! ## The accepted VM-fault ReplyRecv -/

-- a64: not ported tcb_range

section rr
variable {A : Type _} {ar : machine.Arch A}

-- a64: not ported rr_tail_foot

end rr


-- a64: not ported FootVm.of_reg

section rrtop
variable {A : Type _} {ar : machine.Arch A}

-- a64: not ported rr_vm_local_foot

end rrtop

end

end Fl4ProofsA64.P2
