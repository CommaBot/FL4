import Fl4ProofsA64.P3.S1aMainRun6Y
import Fl4ProofsA64.P3.S1aMainSeam67Of
import Fl4ProofsA64.P3.S1aMainRun7Y

/-!
P3 (aarch64, W36 slot 5): **main-line steps 6 and 7 on the boot parameters** (`main_run_67_of`):
`main_run_6_of`, then the seam `main_seam67_of`, then `main_run_7_of`.

The premises are those of `main_run_6_of` (the step-2 and step-3 posts, `run5` / `exit5` / `R5`, `M6`, `hclk`, `hSP`, `hcpu`, `O` / `hsl`);
`SysPlace` at the exit of step 6, which step 7 reads, is the one `main_run_6_of` returns.
The step-7 clock is released inside (`ClockStill.of_curTime`: step 6 does not write `CUR_TIME`); it is the initial `a`.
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

/-- **Main-line steps 6 and 7 on the boot parameters** (module docstring). -/
theorem main_run_67_of {Re bits : U64 → Nat} {a : WA} {Pp : Set U64} {H' : Heap} {OS1 : Set U64} {q : BS}
    {aligned nt us win : U64} {g' : S1aG BS} {res : Bool} {s' : BS} {a' a1 a2 : WA} {y2 : BS} {a4 : WA}
    (P : MainOldY2Post r mt sl uw Re bits Wit2.ar1_plat.ipa a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4)
    {g3 : S1aG BS} {y3 : BS} {a5 : WA} {q3 : BS} {H3 : Heap} {a6 a7 : WA}
    (S : Step3PostG {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g' g3
      (rcExtra (tcbExt (bwv RRb) mainCf)) (tcbSrc (bwv RRb) mainCf) RT (bwv SCb) (bwv RRb) (bwv IPb) (bwv UTb) 128#u64 TT mainCf
      (usrS4 RT y2 tcbBl tcbRl) y3 a a5 q3 H3 a6 a7)
    {y5 : BS}
    (run5 : S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
      (utG r mt sl uw Re bits Pp) SU g3 y5)
    (exit5 : S1aExitState bst AR1 g3.H g3.Cs g3.OS g3.Vc g3.Uq g3.Pt g3.Pp g3.Tb g3.Hr g3.Te {bwv KTb} g3.U g3.Lv Re g3.bits
      (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g3.Ty y5)
    (R5 : RunCtx bst g3.H.tcbs (mainBootP TT sl).r (mainBootP TT sl).rsc (mainBootP TT sl).cn (bwv IPb) y5)
    (M6 : Main6 g3.H (mainP7 sl y5) y5)
    (hclk : ClockStill (st := bst) AR1 a y5)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64}
    (hSP : SysPlace bst g3.H g3.Cs g3.H.frame g3.H.replies g3.H.ntfns g3.OS y5 extra gslot)
    (hcpu : (bL.cpu y5).val < 128) (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) :
    ∃ (z y : BS),
      (∃ a6' : WA, syscall.syscall bst AR1 (usrS4 RT y5 [] (rl6 main6Ip main6Sp)) a fl4_abi.syscall.SysSend false = ok (false, z, a6')) ∧
      S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (utG r mt sl uw Re bits Pp) SU g3 y ∧
      S1aExitState bst AR1 g3.H g3.Cs g3.OS g3.Vc g3.Uq g3.Pt g3.Pp g3.Tb g3.Hr g3.Te {bwv KTb} g3.U g3.Lv Re g3.bits
        (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g3.Ty y ∧
      RunCtx0 bst g3.H.tcbs (mainP7 sl y5).t (mainP7 sl y5).sc (mainP7 sl y5).cp y ∧ MainEnd (mainP7 sl y5).t y ∧
      (∃ (b : Bool) (a8 : WA), syscall.syscall bst AR1 (usrS4 RT z [] []) a fl4_abi.syscall.SysYield false = ok (b, y, a8)) ∧
      bL.mem y (stA RT) = sched.TS_RUNNING ∧ bL.mem y (inqA RT) = sched.Q_QUEUED ∧ Q255Words (st := bst) y (bL.cpu y) RT ∧
      WritesIn bst z y (Step7W (mainP7 sl y5).r (mainP7 sl y5).t (mainP7 sl y5).rsc (mainP7 sl y5).hi (mainP7 sl y5).ti z) ∧
      Step7Vals (mainP7 sl y5).sc (mainP7 sl y5).rsc (mainP7 sl y5).hi (mainP7 sl y5).ti z y := by
  obtain ⟨z, run6, exit6, R6, qw, zst, zinq, -, -, -, zcons, fΩ, fT, fN, W, a6', hsys, hSPz, -⟩ :=
    main_run_6_of P S run5 exit5 R5 M6 hclk hSP hcpu O hsl
  obtain ⟨M7, hr7, hrsc7, hcn7, hsc7, hcrg, hcg, hcd, hA7, hrr⟩ := main_seam67_of exit5 M6 W qw zst zinq zcons fΩ fT fN
  have hct : bL.mem z (bL.nodeA z layout.node.CUR_TIME) = bL.mem y5 (bL.nodeA y5 layout.node.CUR_TIME) := by
    unfold LawfulStore.nodeA
    rw [W.2.1, nodeAt_of_ksb W.1]
    exact fN layout.node.CUR_TIME (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
      (by simp [W6NOff, layout.node.CUR_TIME])
  obtain ⟨y, run7, exit7, R0, hend, hy, hroot⟩ := main_run_7_of (mainP7 sl y5) P S hr7 hrsc7 hcn7 hsc7 hcrg hcg hcd hA7
    run6 exit6 R6 M7 hrr a (hclk.of_curTime hct) hsl hSPz
  exact ⟨z, y, ⟨a6', hsys⟩, run7, exit7, R0, hend, hy, hroot⟩

end

end Fl4ProofsA64.P3.Wit
