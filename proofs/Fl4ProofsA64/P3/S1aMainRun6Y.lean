import Fl4ProofsA64.P3.S1aMainSeg6
import Fl4ProofsA64.P3.S1aMainRun3Y2
import Fl4ProofsA64.P3.S1aMainUsr7
import Fl4ProofsA64.P3.S1aMainConsts
import Fl4ProofsA64.P3.S1aMainSysSeam

/-!
P3 (aarch64, W36 slot 1): **main-line step 6 on the boot parameters** (`main_run_6_of`): `main_step6` at
`p := (mainBootP TT sl).withV ((mainBootP TT sl).v56 y5)`, from the facts at the exit of step 5.

Proved inside: `hP` (`Wit2.ar1_plat`), `hrdy` (`t0 = now` at the boot positions), `hbud` (`MIN_BUDGET ≤ sl` and
`MIN_BUDGET ≤ 20000`) and `Usr6` (from the step-3 record). The facts at `y5` supplied by the sibling leaves are
hypotheses here: the run (`run5`), the exit state (`exit5`), `RunCtx` (`R5`), `Main6` (`M6`), `ClockStill` (`hclk`) and
`SysPlace` (`hSP`).
The conclusion also carries `SysPlace` at the step-6 exit `z`, with the same `extra gslot` (`wrResW_os`, `sysPlace_noOS`);
`hcpu` (the current core's index is below `128`) is the premise this needs.
Premises: the hypotheses above; [P] `Wit2.OpaqueWA` (`O`); `MIN_BUDGET ≤ sl` (`hsl`). No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))
local notation "wa" => core.num.U64.wrapping_add

/-- The instruction pointer step 6 gives the new thread. -/
def main6Ip : U64 := 4194304#u64

/-- The stack pointer step 6 gives the new thread. -/
def main6Sp : U64 := 8388608#u64

variable {r mt sl : U64} {uw : U64 → U64}

local notation "SU" => witSuN 5#u64 7#u64 r wNow mt sl uw

/-- **Main-line step 6 on the boot parameters** (module docstring). -/
theorem main_run_6_of {Re bits : U64 → Nat} {a : WA} {Pp : Set U64} {H' : Heap} {OS1 : Set U64} {q : BS}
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
    (M6 : Main6 g3.H ((mainBootP TT sl).withV ((mainBootP TT sl).v56 y5)) y5)
    (hclk : ClockStill (st := bst) AR1 a y5)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64}
    (hSP : SysPlace bst g3.H g3.Cs g3.H.frame g3.H.replies g3.H.ntfns g3.OS y5 extra gslot)
    (hcpu : (bL.cpu y5).val < 128) (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) :
    let p := (mainBootP TT sl).withV ((mainBootP TT sl).v56 y5)
    ∃ z : BS,
      S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (utG r mt sl uw Re bits Pp) SU g3 z ∧
      S1aExitState bst AR1 g3.H g3.Cs g3.OS g3.Vc g3.Uq g3.Pt g3.Pp g3.Tb g3.Hr g3.Te {bwv KTb} g3.U g3.Lv Re g3.bits
        (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g3.Ty z ∧
      RunCtx bst g3.H.tcbs p.r p.rsc p.cn (bwv IPb) z ∧
      Q255Words (st := bst) z (bL.cpu y5) p.t ∧
      bL.mem z (stA p.t) = sched.TS_RESTART ∧ bL.mem z (inqA p.t) = sched.Q_QUEUED ∧
      bL.mem z (wa p.t 528#u64) = main6Ip ∧ bL.mem z (wa p.t 512#u64) = main6Ip ∧ bL.mem z (wa p.t 504#u64) = main6Sp ∧
      bL.mem z (bL.nodeAt y5 (bL.cpu y5) layout.node.CONSUMED) = 0#u64 ∧
      (∀ b ∈ g3.H.omega, bL.mem z b = bL.mem y5 b) ∧
      (∀ u, (u = p.r ∨ u = p.t) → ∀ K : U64, K.val % 8 = 0 → K.val < 4096 → ¬ W6Off K.val →
        bL.mem z (wa u K) = bL.mem y5 (wa u K)) ∧
      (∀ o : U64, o.val < 136 → o.val % 8 = 0 → ¬ W6NOff o.val →
        bL.mem z (bL.nodeAt y5 (bL.cpu y5) o) = bL.mem y5 (bL.nodeAt y5 (bL.cpu y5) o)) ∧
      WritesIn bst y5 z (fun b => UsrAW [] (rl6 main6Ip main6Sp) p.r b ∨
        WrResW bst (rcPre (usrS4 p.r y5 [] (rl6 main6Ip main6Sp)) p.r) p.r p.t b) ∧
      ∃ a' : WA, syscall.syscall bst AR1 (usrS4 p.r y5 [] (rl6 main6Ip main6Sp)) a fl4_abi.syscall.SysSend false = ok (false, z, a') ∧
      SysPlace bst g3.H g3.Cs g3.H.frame g3.H.replies g3.H.ntfns g3.OS z extra gslot ∧
      bL.mem z (faultA p.t) = 0#u64 := by
  intro p
  have hbud : BudArchOK a y5 (fun mb => mb.val ≤ p.hA.val ∧ mb.val ≤ p.a0.val) := by
    intro a1x _ mb hmb
    have h := Wit2.ar1_minBudget a1x
    rw [hmb] at h
    simp only [WP.spec_ok] at h
    refine ⟨?_, minBudget_le_20000 O mb h⟩
    show mb.val ≤ sl.val
    rw [← h] at hsl
    exact BitVec.le_def.1 hsl
  obtain ⟨hg, hOS, -, hIP, hheap, ht⟩ := step3_usr_facts P S
  have U6 := usr6_of_step3 (sl := sl) (ip := main6Ip) (sp := main6Sp) hg hOS hIP hheap ht exit5 R5
  have U : Usr6 g3 p y5 main6Ip main6Sp := { page := U6.page, os := U6.os }
  obtain ⟨z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, w6, ⟨a', hs⟩, ft⟩ :=
    main_step6 p run5 exit5 R5 M6 ⟨Wit2.ar1_plat, rfl⟩ a hclk (Nat.le_refl _) hbud hSP U
  obtain ⟨⟨Ac, Ub, D⟩, -⟩ := exit5
  have kc := usrS4_kc p.r y5 [] (rl6 main6Ip main6Sp)
  have hW := wrResW_os (x := rcPre (usrS4 p.r y5 [] (rl6 main6Ip main6Sp)) p.r) D.ch.del.heap D.ch.col.«case».slot
    D.ch.hks D.ch.sys.ly.ksw kc.1 (by rw [kc.2]; exact hcpu) R5.inT R5.taddr M6.tIn M6.dRsc.tt
  have hW6 : ∀ b, (UsrAW [] (rl6 main6Ip main6Sp) p.r b ∨
      WrResW bst (rcPre (usrS4 p.r y5 [] (rl6 main6Ip main6Sp)) p.r) p.r p.t b) →
      ∀ z ∈ g3.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) := fun b hb => hb.elim (U.os b) (hW b)
  have hSP' := sysPlace_noOS hSP w6 hW6
  exact ⟨z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, w6, a', hs, hSP', ft⟩

end

end Fl4ProofsA64.P3.Wit
