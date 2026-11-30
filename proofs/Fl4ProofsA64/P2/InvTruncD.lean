-- GENERATED from Fl4Proofs/P2/InvTrunc.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line stpost, generation 14): the truncated CNodeDelete (`length < 2`) decode block

A Delete with fewer than two message words is accepted by `localinv.plan`; its decode returns `TruncatedMessage`
without touching the store, and `invRep` replies through `syscall.reply_error`, which (with
`KERNEL_INVOCATION_REPORT_ERROR_IPC = true` and the IPC buffer set) reads and writes the caller's buffer word
`DEBUG_MESSAGE_START + 1`, a **user word**. This module proves the block on any store reading `IoRS s` and the
aligned user words as `st` (`truncAcc`), and `FinOK` after it (`truncFin`), for writes `IoTW t ∪ {aligned user
words}`:

* `UserW K b` (an aligned user word), `KeepU` / `UsrOK` / `KeepU.fin` / `SwOK.frameU` (InvBlkFin's `KeepS` /
  `SlotOK` / `KeepS.fin` / `SwOK.frameE` with user words for slot words), `IoPre.node_notUser`,
  `IoPre.tcb_notUser`, `IoPre.sc_notUser` (user words have region `.none`);
* `cnode_decode_trunc` (no store access), `error_mrs_trunc`, `syscall.reply_error.guard_trunc`, `truncRun` (the st
  run: reply `Ok ()`, `KeepU` from the decode state);
* **`truncAcc`**, **`truncFin`**.

Named premise: [J] `InvBufJ` (the caller's IPC buffer words, when the buffer is set, are aligned user words).
No existing statement changes; no `kernel_entry_reach*` is touched.

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.InvBlkFin
import Fl4ProofsA64.P2.InvBlkFinB  -- a64: `lblD1` / `lblD2` (x86_64 via InvBlkFin)
import Fl4ProofsA64.P2.InvTruncU  -- a64: `UserW` (the section variables)
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region RegionOK GateField TimerField NullOrFrame TcbSlot
  slotOwner)

-- a64: not ported UserW

-- a64: not ported InvBufJ

section keepU
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {s0 x y : S} {t : U64}

-- a64: not ported KeepU

-- a64: not ported UsrOK

-- a64: not ported KeepU.of_keepA

-- a64: not ported KeepU.node

-- a64: not ported KeepU.mem

-- a64: not ported KeepU.nd

-- a64: not ported KeepU.cur

-- a64: not ported KeepU.tcbF

-- a64: not ported KeepU.sched

-- a64: not ported KeepU.keepA

-- a64: not ported KeepU.users

-- a64: not ported KeepU.fin

end keepU

/-! ## `SwOK` across slot writes -/

section frameU
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} [L : LawfulStore st]
variable {K : KLayout} {T Cs Ω : Set U64} {x y : S} {c : U64} {zc : Nat}

section
variable (F : SwOK st T Cs Ω R W x c zc) (w : WritesIn st x y (fun b => IoPW st x b ∨ UserW K b))
  (hn : ∀ o : U64, o.val < 4288 → ¬ UserW K (L.nodeAt x (L.cpu x) o))
  (ht : ∀ t ∈ T, ∀ k : U64, 3328 < k.val → k.val < 4096 → ¬ UserW K (core.num.U64.wrapping_add t k))
  (ho : ∀ b ∈ Ω, ¬ UserW K b)
include F w hn

-- a64: not ported SwOK.nodeU

-- a64: not ported SwOK.tcbU

-- a64: not ported SwOK.omU

-- a64: not ported SwOK.frameU

end

end frameU

/-! ## User words miss the node, the TCB fields and the SC words -/

section regions
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}

-- a64: not ported IoPre.user_none

-- a64: not ported IoPre.node_notUser

-- a64: not ported IoPre.tcb_notUser

-- a64: not ported IoPre.sc_notUser

end regions

/-! ## The run -/

section run
variable {S : Type} {A : Type} (ar : machine.Arch A)

/-- The CNode decode at `CNodeDelete` with fewer than two words: `TruncatedMessage`, no access (any store). -/
theorem cnode_decode_trunc (m : machine.Store S) {x : S} {a : A} {length buf : U64} {cap : capability.Cap}
    {ex : Aeneas.Std.Array obj.Slot 3#usize} (hlen : length < 2#u64) :
    cnode.decode m ar x a fl4_abi.label.CNodeDelete length cap buf ex =
      ok (.Err (.Sys .TruncatedMessage), x, a) := by
  unfold cnode.decode
  rw [if_neg lblD1, if_neg lblD2, if_pos hlen]
  simp only [error.truncated, bind_ok]

-- a64: not ported error_mrs_trunc

-- a64: not ported dbg_idx

end run

section g
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]

-- a64: not ported syscall.reply_error.guard_trunc

end g

section trun
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable {K : KLayout}

-- a64: not ported truncRun

end trun

/-! ## The block on the guarded store, and `FinOK` -/

section blk
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}

-- a64: not ported truncAcc

-- a64: not ported truncFin


end blk

end Fl4ProofsA64.P2.PathObl
