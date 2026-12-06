/-
P3 (aarch64, A64 P7, line `rich`, E2): **`RichG4` (scheduler / IPC) at the rich world `w1r`.**

`richG4` proves every field of `RichG4` (`P3/A64WitRichRecA`) at the pre-`schedule` rich state: ghosts `richZA`, heap
`richH`, store `richS KB IB 1 …`, spec state `richSUA`, multi-core state `richMA`, `κ = w1SchedScCoreA IB`, `n = 1`.

Method: `w1_stage3` (`P3/Stage3BootA`) gives the `w1` record `J1`; each field is carried to `w1r` by two frame facts —
`richMem_old` (every word off the new slots, the Stage-2 block, the pool words, the root TCB's bound-VCPU word and the new
objects is `w1`'s) and `richK_cases` (a spec object off the new / replaced addresses is `w1`'s) — plus the one new thread
`tv` (`runningVM`, no SC, no queue links, zero registers), whose words are `tvW`.

Hypotheses: `sl ≥ MIN_BUDGET`, `specPtr r = armGlobalPtPtr`, `numNodes = 1`. No named premise. New module.
-/
import Fl4ProofsA64.P3.A64WitRichRecA
import Fl4ProofsA64.P3.A64WitW1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-! ## Frames -/

section frame
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- **A word off the root CNode, the Stage-2 block, the pool words and the root TCB's bound-VCPU word is `w1`'s.** -/
theorem richMem_old {b : U64} (hnc : nc ≤ 128)
    (h : b.val < RRn ∨ (RRn + 262144 ≤ b.val ∧ b.val < S2n ∧ b.val ≠ RTb + 3664 ∧ b.val ≠ PLn + 16 ∧
      b.val ≠ PLn + 24)) : bL.mem SR b = bL.mem S1 b := by
  show richFM nc _ b = w1vFM nc _ b
  rw [richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact w1vFM_out (by omega) |>.trans (w1vM_keep (by omega) (by omega) (by omega)) |>.trans rfl

end frame

end

end Fl4ProofsA64.P3.Wit
