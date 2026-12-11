import Fl4ProofsA64.P3.S1aMainRun3Y2
import Fl4ProofsA64.P3.S1aMainSeg7
import Fl4ProofsA64.P3.S1aMainUsr7

/-!
P3 (aarch64, W36 slot 5): **main-line step 7 on the boot parameters** (`main_run_7_of`): `main_step7` with its premises released from the named facts of the earlier steps.

From the step-2 post (`MainOldY2Post`), the step-3 post (`Step3PostG`), the run and exit state of step 6 (`run6`, `exit6`), the step-6 exit facts `R6` (`RunCtx`), `M7` (`Main7`), `hrr` (`RrOk`), `hclk` (`ClockStill`), `hSP` (`SysPlace`, any `extra` / `gslot`),
and the field equations tying the step-7 parameter record `p7` to `mainBootP TT sl` (`r rsc cn sc crg cg cd hA`), the conclusion of `main_step7` follows.
Released inside: `hmin` (from `MIN_BUDGET ≤ sl`, as `p7.hA = sl`), `hcnk` (field equations), `Usr7` (`usr7_of_step3` with the facts of `step3_usr_facts`).
Premises: hypotheses only. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))

variable {r mt sl : U64} {uw : U64 → U64}

local notation "SU" => witSuN 5#u64 7#u64 r wNow mt sl uw

set_option maxHeartbeats 8000000 in
/-- **Main-line step 7 on the boot parameters** (module docstring). -/
theorem main_run_7_of {Re bits : U64 → Nat} {n : U64} {a : WA} {Pp : Set U64} {H' : Heap} {OS1 : Set U64} {q : BS}
    {aligned nt us win : U64} {g' : S1aG BS} {res : Bool} {s' : BS} {a' a1 a2 : WA} {y2 : BS} {a4 : WA}
    {y3 : BS} {a5 : WA} {q3 : BS} {H3 : Heap} {a6 a7 : WA} {g3 : S1aG BS} {z : BS}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64} (p7 : MainP)
    (P : MainOldY2Post r mt sl uw Re bits n a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4)
    (S : Step3PostG {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g' g3
        (rcExtra (tcbExt (bwv RRb) mainCf)) (tcbSrc (bwv RRb) mainCf) RT (bwv SCb) (bwv RRb) (bwv IPb) (bwv UTb) 128#u64 TT mainCf
        (usrS4 RT y2 tcbBl tcbRl) y3 a a5 q3 H3 a6 a7)
    (hr7 : p7.r = RT) (hrsc7 : p7.rsc = bwv SCb) (hcn7 : p7.cn = bwv RRb) (hsc7 : p7.sc = bwv UTb)
    (hcrg : p7.crg = 13#u64) (hcg : p7.cg = 51#u64) (hcd : p7.cd = 0#u64) (hA7 : p7.hA = sl)
    (run6 : S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
      (utG r mt sl uw Re bits Pp) SU g3 z)
    (exit6 : S1aExitState bst AR1 g3.H g3.Cs g3.OS g3.Vc g3.Uq g3.Pt g3.Pp g3.Tb g3.Hr g3.Te {bwv KTb} g3.U g3.Lv Re g3.bits (fun _ => 1) n
      (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g3.Ty z)
    (R6 : RunCtx bst g3.H.tcbs p7.r p7.rsc p7.cn (bwv IPb) z) (M7 : Main7 g3.H p7 z) (hrr : p7.RrOk)
    (aw : WA) (hclk : ClockStill (st := bst) AR1 aw z)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hSP : SysPlace bst g3.H g3.Cs g3.H.frame g3.H.replies g3.H.ntfns g3.OS z extra gslot) :
    ∃ y : BS,
      S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q (utG r mt sl uw Re bits Pp) SU g3 y ∧
      S1aExitState bst AR1 g3.H g3.Cs g3.OS g3.Vc g3.Uq g3.Pt g3.Pp g3.Tb g3.Hr g3.Te {bwv KTb} g3.U g3.Lv Re g3.bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g3.Ty y ∧
      RunCtx0 bst g3.H.tcbs p7.t p7.sc p7.cp y ∧ MainEnd p7.t y ∧
      (∃ (b : Bool) (a' : WA), syscall.syscall bst AR1 (usrS4 p7.r z [] []) aw fl4_abi.syscall.SysYield false = ok (b, y, a')) ∧
      bL.mem y (stA p7.r) = sched.TS_RUNNING ∧ bL.mem y (inqA p7.r) = sched.Q_QUEUED ∧ Q255Words (st := bst) y (bL.cpu y) p7.r ∧
      WritesIn bst z y (Step7W p7.r p7.t p7.rsc p7.hi p7.ti z) ∧ Step7Vals p7.sc p7.rsc p7.hi p7.ti z y := by
  have hmin : ∀ mb : U64, mb.bv = Fl4SpecA64.MIN_BUDGET → mb.val ≤ p7.hA.val := by
    intro mb hm
    rw [hA7]
    have h : mb.bv ≤ sl.bv := by rw [hm]; exact hsl
    exact h
  have hcnk : p7.crg = 13#u64 ∧ p7.cg = 51#u64 ∧ p7.cd = 0#u64 := ⟨hcrg, hcg, hcd⟩
  obtain ⟨hg, hOS, -, hIP, hheap, ht⟩ := step3_usr_facts P S
  have R6' : RunCtx bst g3.H.tcbs (bwv RTb) (bwv SCb) (bwv RRb) (bwv IPb) z := by
    rw [hr7, hrsc7, hcn7] at R6; exact R6
  obtain ⟨pg, os⟩ := usr7_of_step3 (sl := sl) hg hOS hIP hheap ht exit6 R6'
  have U : Usr7 g3 p7 z := ⟨pg, fun b hb => os b (by rw [hr7] at hb; exact hb)⟩
  exact main_step7 p7 run6 exit6 R6 M7 hrr aw hclk hmin hcnk hSP U

end

end Fl4ProofsA64.P3.Wit
