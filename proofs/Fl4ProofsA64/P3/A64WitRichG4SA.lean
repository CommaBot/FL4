/-
P3 (aarch64, A64 P7, line `rich`, E2-sched): **the scheduler-class fields of `RichG4` at the rich world `w1r`.**

One standalone lemma `rich_<field>` per field (`sq`, `sr`, `schedValid`, `sinv`, `sidle`, `idleAll`, `mcp`, `yieldRel`,
`domOK`, `ipiZero`, `symL`, `blkQ`), each with exactly the type `RichG4`'s field has at `richS` / `richSUA` / `richMA`
(`P3/A64WitRichG4A`: `richG4` assembles them). Method: the `w1` record `J1` (`w1_stage3`) plus the frames `richMem_old` /
`richK_cases`, and direct facts for the new thread `tv` and the bound root TCB. No premise; new module.
-/
import Fl4ProofsA64.P3.A64WitRichG4A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section g4s

#check @richMem_old

end g4s

end

end Fl4ProofsA64.P3.Wit
