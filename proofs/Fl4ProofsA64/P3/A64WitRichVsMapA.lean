/-
P3 (aarch64, A64 P7, line `rich`, E5b) DRAFT: **`ptMapHi` / `ptMapS2` end-to-end at the rich post-`schedule` state.**

`JSyscallA.ptMapHiA` / `JSyscallA.ptMapS2A` (`Stage3T3ArmPtHiA`, `Stage3T3ArmPtS2A`) instantiated at `rich_syscallA`
(`P3/A64WitRichPostA`; `fin` comes from `J.decodeFinA`, so it is not a binder here).

DRAFT STATUS: every `sorry` below marks a binder still to discharge (page-table reads wait for `A64WitRichVsRdA`).
Not built. Must have 0 sorry before any push.
-/
import Fl4ProofsA64.P3.A64WitRichPostA
import Fl4ProofsA64.P3.A64WitVsArmsA
import Fl4ProofsA64.P3.Stage3T3ArmPtS2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.RP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

/-- The message of the `ptMapHi` witness: invoke root slot `56 + nc` (the unmapped page table) with extra cap
`54 + nc` (the high window); `MR0` = the window address `18446743936270598144`. Registers as in `E9`'s `RichMsgE9`. -/
abbrev RichMsgMapHi : WitMsg := sorry

/-- The message of the `ptMapS2` witness: invoke root slot `56 + nc` with extra cap `53 + nc` (the Stage-2 root);
`MR0 = 2^30`. -/
abbrev RichMsgMapS2 : WitMsg := sorry

-- TODO binders, per arm (from `JSyscallA.ptMapHiA`):
--  hA hM hPl  : [P] arch premises (as `wit_archKeeps`); hfm : A64FrameMasks
--  hnvm       : root TCB state is TS_RUNNING (`rt_stA1`), not RUNNING_VM
--  hTO hEO    : TabOffA / ExtTabOffA over `richWZA` at S2 (record-dependent; `TabOffW1A` analogue)
--  cte hab hcap : slot `rsV (56 + 1)` reads `.PageTable UPn false 0 0` (`capR_split`, `capR_new`)
--  UP hS2 hY  : `UnmPtA`, `UPn ∉ S2PgE`, `UPn ∉ Y` (needs the page-table read helper)
--  hx hx0c h0 : `vspace.extra`, extra cap reads, `syscall_arg`
--  hD hres    : spec decode and the symbolic run of `map_high_page_table` (helper)
--  hcov hext hSC : slot cover
end

end Fl4ProofsA64.P3.Wit.RP
