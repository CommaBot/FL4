import Fl4ProofsA64.P3.S1aMainRun6
import Fl4ProofsA64.P3.S1aMainRun67Of

/-!
P3 (aarch64, W36 slot 5): **`main_run_7`: the seven-step main line** (`main_run_6`, then the root thread's `SysYield`).

`MainRun7Post` = `MainRun6Post … ∧` the run and exit state `y` of step 7, `RunCtx0` and `MainEnd` of the new thread, the `syscall` equation that pins `y`
from `z`, and the root thread at `y` (`Running`, queued, alone in the priority-255 ready queue). The proof is `main_run_67_of` on the step-5 exit facts of
`MainRun6Post`; its step-6 exit is `z` (`syscall` is a function).
How to read it: seven steps under the run relation, each taken from the initial clock (every step's `syscall` equation starts from the same arch state `a`; the clock is tied across steps by `ClockStill`).
Values particular to this instance: `n0 = Wit2.ar1_plat.ipa`, `mcp = 255`, `KLv = fun _ => 1`.
Premises: those of `main_run_6`: [P] `OpaqueWA`; [W] `OpaqueUtWA`, `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))

/-- **The post-condition of `main_run_7`** (module docstring); it also bounds the words step 7 writes from `z` to `y` (`Step7W`). -/
def MainRun7Post (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) (a : WA) (Pp : Set U64) (H' : Heap) (OS1 : Set U64)
    (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS) (a' a1 a2 : WA) (y2 : BS) (a4 : WA)
    (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) (y4 y5 z y : BS) : Prop :=
  MainRun6Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z ∧
  S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
    (utG r mt sl uw Re bits Pp) (witSuN 5#u64 7#u64 r wNow mt sl uw) g3 y ∧
  S1aExitState bst AR1 g3.H g3.Cs g3.OS g3.Vc g3.Uq g3.Pt g3.Pp g3.Tb g3.Hr g3.Te {bwv KTb} g3.U g3.Lv Re g3.bits (fun _ => 1)
    Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g3.Ty y ∧
  RunCtx0 bst g3.H.tcbs (mainP7 sl y5).t (mainP7 sl y5).sc (mainP7 sl y5).cp y ∧ MainEnd (mainP7 sl y5).t y ∧
  (∃ (b : Bool) (a8 : WA), syscall.syscall bst AR1 (usrS4 RT z [] []) a fl4_abi.syscall.SysYield false = ok (b, y, a8)) ∧
  bL.mem y (stA RT) = sched.TS_RUNNING ∧ bL.mem y (inqA RT) = sched.Q_QUEUED ∧ Q255Words (st := bst) y (bL.cpu y) RT ∧
  WritesIn bst z y (Step7W (mainP7 sl y5).r (mainP7 sl y5).t (mainP7 sl y5).rsc (mainP7 sl y5).hi (mainP7 sl y5).ti z) ∧
  Step7Vals (mainP7 sl y5).sc (mainP7 sl y5).rsc (mainP7 sl y5).hi (mainP7 sl y5).ti z y

variable {r mt sl : U64} {uw : U64 → U64}

/-- **The seven-step main line**: seven steps under the run relation, each taken from the initial clock; `n0 = Wit2.ar1_plat.ipa`, `mcp = 255`,
`KLv = fun _ => 1` (module docstring). -/
theorem main_run_7 (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (Re bits : U64 → Nat) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS)
      (a' a1 a2 : WA) (y2 : BS) (a4 : WA) (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) (y4 y5 : BS),
      ∃ (z y : BS), MainRun7Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z y := by
  obtain ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, y5, z, M⟩ :=
    main_run_6 (r := r) (mt := mt) (sl := sl) (uw := uw) O OU U hsl hr Re bits a ha
  have M' := M
  obtain ⟨M5, hclk, hSP, hc5, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a6', hsys, -⟩ := M'
  have hcpu : (bL.cpu y5).val < 128 := by rw [hc5]; norm_num
  obtain ⟨z', y, ⟨a9, hsys'⟩, run7, exit7, R0, hend, hy, hroot⟩ :=
    main_run_67_of M5.1.1.1 M5.1.1.2.1 M5.2.1 M5.2.2.1 M5.2.2.2.1 M5.2.2.2.2.2.1 hclk hSP hcpu O hsl
  have e : z = z' := (Prod.mk.inj (Prod.mk.inj (ok_inj_ff (hsys.symm.trans hsys'))).2).1
  subst e
  exact ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, y5,
    z, y, M, run7, exit7, R0, hend, hy, hroot⟩

end

end Fl4ProofsA64.P3.Wit
