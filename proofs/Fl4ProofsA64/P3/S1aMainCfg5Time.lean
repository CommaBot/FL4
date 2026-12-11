import Fl4ProofsA64.P3.S1aMainRun5

/-!
P3 (aarch64, W36 slot 1): **the clock at the exit of step 5** (`clockStill_y5`): from `MainRun5Post` and the `WClock`
hypothesis of the closed combos, `ClockStill AR1 a y5`, the `hclk` that `main_run_6_of` asks for. `CUR_TIME` at `y5` is
read from the `Main6` record (`MainOld.curTime`).
Premises: the hypotheses only. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

/-- **`ClockStill` at the exit of step 5** (module docstring). -/
theorem clockStill_y5 {r mt sl : U64} {uw : U64 → U64} {Re bits : U64 → Nat} {a : WA} {Pp : Set U64} {H' : Heap}
    {OS1 : Set U64} {q : BS} {aligned nt us win : U64} {g' : S1aG BS} {res : Bool} {s' : BS} {a' a1 a2 : WA} {y2 : BS}
    {a4 : WA} {g3 : S1aG BS} {y3 : BS} {a5 : WA} {q3 : BS} {H3 : Heap} {a6 a7 : WA} {y4 y5 : BS}
    (M : MainRun5Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ClockStill (st := bst) AR1 a y5 := by
  obtain ⟨-, -, -, -, -, M6, -⟩ := M
  refine ⟨{ a with ms := Sched.rawStateA a.ms }, ?_⟩
  have e : bL.mem y5 (bL.nodeA y5 layout.node.CUR_TIME) = wNow := M6.old.curTime
  rw [e]; exact main_now a ha

end

end Fl4ProofsA64.P3.Wit
