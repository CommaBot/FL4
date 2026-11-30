-- GENERATED from Fl4Proofs/P2/InvCMBuf8.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line slhuf, generation 13): the sender-side IPC buffer premise, 128 words (`InvBufSJ8`)

The Copy / Mint decode reads arguments 4 / 5 (`copied_cap`: `buf + 40`, `buf + 48`) through the buffer the
send-side lookup `msg.lookup_ipc_buffer st s false t` returns (it also accepts a read-only frame,
crates/fl4-core/src/msg.rs l.28). As invj's `InvBufJ8` (receive side), only the 128 buffer words are claimed.

* `InvBufSJ8`, **`invBufSJ8_of`**: proved at every `SlJAt` state from P3 (`JAtZ.xferH`'s `BufCover`: for either
  side, every TCB's buffer words are `Z.B` words; `EPlaced.balign`; `K.user = Z.B`'s addresses, `B.user`), as
  `invBufJ8_of` and `JAtZ.sbufOK`. No premise.

No existing statement changes.

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.InvTrunc8C  -- a64: x86_64 P2.InvTrunc8
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout)

section buf
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- (slhuf gen 13) **The caller's send-side IPC-buffer words are aligned user words**, for the 128 words of the
buffer (`InvBufJ8` for the lookup `msg.lookup_ipc_buffer st s false`). -/
def InvBufSJ8 (K : KLayout) (s : S) : Prop :=
  ∀ b, msg.lookup_ipc_buffer st s false (L.curW s) = ok b → b ≠ 0#u64 → ∀ i : U64, i.val < 128 →
    UserW K (core.num.U64.wrapping_add b (core.num.U64.wrapping_mul i 8#u64))

-- a64: not ported invBufSJ8_of

end buf

end Fl4ProofsA64.P2.PathObl
