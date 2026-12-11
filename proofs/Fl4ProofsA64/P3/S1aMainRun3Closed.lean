import Fl4ProofsA64.P3.S1aMainRun3Y2
import Fl4ProofsA64.P3.S1aMainStep3Y2
import Fl4ProofsA64.P3.S1aMainRunCtxY2

/-!
P3 (aarch64, W36 slot 4): **`main_run_3`: the closed three-step prefix of the main line** (Retype a SchedContext, `SchedControl_ConfigureFlags` on it, Retype a TCB at `UTb + 4096`).

`MainRun3Post` = `MainOldY2Post … ∧ Step3PostG … ∧` the run, the exit state and `MainInv` after step 3. The record after step 3 is pinned by `g3 = tcbG g' H3 q3 TT` (in `Step3PostG`).
Premises: those of `cfg_two_step` only: [P] `OpaqueWA`; [W] `OpaqueUtWA`, `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))
local notation "SL53" => (bwv (RRb + 32 * 53))

/-- **The post-condition of `main_run_3`** (module docstring). -/
def MainRun3Post (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) (n : U64) (a : WA) (Pp : Set U64) (H' : Heap) (OS1 : Set U64)
    (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS) (a' a1 a2 : WA) (y2 : BS) (a4 : WA)
    (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) : Prop :=
  MainOldY2Post r mt sl uw Re bits n a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 ∧
  Step3PostG {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g' g3
    (rcExtra (tcbExt (bwv RRb) mainCf)) (tcbSrc (bwv RRb) mainCf) RT (bwv SCb) (bwv RRb) (bwv IPb) (bwv UTb) 128#u64 TT mainCf
    (usrS4 RT y2 tcbBl tcbRl) y3 a a5 q3 H3 a6 a7 ∧
  S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
    (utG r mt sl uw Re bits Pp) (witSuN 5#u64 7#u64 r wNow mt sl uw) g3 y3 ∧
  S1aExitState bst AR1 g3.H g3.Cs g3.OS g3.Vc g3.Uq g3.Pt g3.Pp g3.Tb g3.Hr g3.Te {bwv KTb} g3.U g3.Lv Re g3.bits (fun _ => 1) n
    (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g3.Ty y3 ∧
  MainInv g3.H (mainBootP TT sl) y3 ∧
  nxA bst y3 (mainSlot (bwv RRb) 53#u64) = mainSlot (bwv RRb) 1001#u64

variable {r mt sl : U64} {uw : U64 → U64}

/-- **Closed** (module docstring). -/
theorem main_run_3 (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS)
      (a' a1 a2 : WA) (y2 : BS) (a4 : WA) (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA),
      MainRun3Post r mt sl uw Re bits n a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 := by
  obtain ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, P⟩ :=
    mainOld_y2 (r := r) (mt := mt) (sl := sl) (uw := uw) O OU U hsl hr Re bits n a ha
  have R := runCtx_y2 P
  obtain ⟨c53, c1001, hSP⟩ := main_step3_y2 O OU U hsl hr ha P
  obtain ⟨hnxW, hnx⟩ := main_step3_nx O OU U hsl hr ha P
  obtain ⟨g3, y3, a5, q3, H3, a6, a7, post, run3, exit3, inv, nx53⟩ := main_run_3_of P R c53 c1001 hnxW hnx hSP hsl ha
  exact ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, P, post, run3, exit3, inv, nx53⟩

end

end Fl4ProofsA64.P3.Wit
