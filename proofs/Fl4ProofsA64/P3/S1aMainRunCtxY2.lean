import Fl4ProofsA64.P3.S1aMainOldY2Run

/-!
P3 (aarch64, W36 slot 5, for slot 4): **`RunCtx` of the root thread at `y2`**, the exit of the closed two-step run: the last conjunct of `CfgTwoPost` (the config step's `RunCtx`, `rc_cfg_step`), read off `MainOldY2Post`.
Premises: hypotheses only. No [P]/[S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

theorem runCtx_y2 {Re bits : U64 → Nat} {n : U64} {a : WA} {Pp : Set U64} {H' : Heap} {OS1 : Set U64} {q : BS}
    {aligned nt us win : U64} {g' : S1aG BS} {res : Bool} {s' : BS} {a' a1 a2 : WA} {y2 : BS} {a4 : WA}
    (P : MainOldY2Post r mt sl uw Re bits n a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4) :
    RunCtx bst g'.H.tcbs (bwv RTb) (bwv SCb) (bwv RRb) (bwv IPb) y2 := by
  obtain ⟨c, -⟩ := P
  unfold CfgTwoPost at c
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rc⟩ := c
  exact rc.1

end Fl4ProofsA64.P3.Wit
