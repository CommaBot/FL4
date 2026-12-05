/-
P3 (aarch64, A64-P5 line wit, S1a): **the witness's message registers, as one parameter.**

The root TCB's registers `x0`–`x6` at the witness state were written three times (`witM` on the store words, `witRegs` on the
spec registers, `witRtW` on the `TcbWordsA` view), with `x0` / `x6` the only parameters. `WitMsg` holds the seven registers;
the three views read its fields, so a witness with another invocation (`WitMsg.retype`, `P3/A64WitUtMsgA`) is one more value.
`FAULT_IP` (word 528) stays `NEXT_IP - 4` in every witness.

* `WitMsg.copy`: the CNode Copy message of the Send witness (`x0 = 2`, the root CNode cap; `x6 = 0`).
* `WitMsg.fail`: the receive / combined witnesses' message: the CAP and REPLY cptrs `8192` fail to look up.

No premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitW1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit

/-- **The message registers of the root thread at a witness**: `x0` (CAP), `x1` (message info), `x2`–`x5` (MR0–MR3), `x6`
(REPLY). -/
structure WitMsg where
  (x0 x1 x2 x3 x4 x5 x6 : U64)

/-- The CNode Copy message (the Send witness). -/
abbrev WitMsg.copy : WitMsg := ⟨2#u64, 98437#u64, 1000#u64, 64#u64, 2#u64, 64#u64, 0#u64⟩

/-- The failing-cptr message (the receive and combined witnesses). -/
abbrev WitMsg.fail : WitMsg := ⟨8192#u64, 98437#u64, 1000#u64, 64#u64, 2#u64, 64#u64, 8192#u64⟩

end Fl4ProofsA64.P3.Wit
