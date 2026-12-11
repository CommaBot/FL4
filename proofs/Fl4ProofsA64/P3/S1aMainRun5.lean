import Fl4ProofsA64.P3.S1aMainRun4
import Fl4ProofsA64.P3.S1aMainSeg45
import Fl4ProofsA64.P3.S1aMainSeam56
import Fl4ProofsA64.P3.S1aMainOsApart
import Fl4ProofsA64.P3.S1aMainConsts

/-!
P3 (aarch64, W36 slot 4): **`main_run_5`: the closed five-step prefix of the main line** (`main_run_4`, then the user step and `TCBConfigure` on the new TCB).

`MainRun5Post` = `MainRun4Post … ∧` the run, the exit state `y5`, `RunCtx`, the write set from `y3`, `Main6` (what step 6 reads, `main_seam56`),
the `syscall` equation that pins `y5` from `y4` and `SysPlace` at `y5`. The run, `y4` and its equation are those of `main_run_4`: `main_step45` is run from the same `y3`, and its own
step-4 exit is `y4` (`syscall` is a function).
Premises: those of `cfg_two_step` only: [P] `OpaqueWA`; [W] `OpaqueUtWA`, `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "wa" => core.num.U64.wrapping_add
local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))
local notation "IP" => (bwv IPb)

variable {r mt sl : U64} {uw : U64 → U64}

/-- **The write set of steps 4 and 5 on the boot parameters**, from the exit state `y3` of step 3 (as `main_step45` states it). -/
def W45 (sl : U64) (y3 : BS) (b : U64) : Prop :=
  (UsrAW (bl4 IP) (rl4 255#u64) RT b ∨
      SspW (rcPre (usrS4 RT y3 (bl4 IP) (rl4 255#u64)) RT) RT TT (mainBootP TT sl).sc 255#u64 b) ∨
    (UsrAW (bl5 IP) rl5 RT b ∨ Cfg5W (mainBootP TT sl) y3 b)

/-- **The post-condition of `main_run_5`** (module docstring). -/
def MainRun5Post (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) (a : WA) (Pp : Set U64) (H' : Heap) (OS1 : Set U64)
    (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS) (a' a1 a2 : WA) (y2 : BS) (a4 : WA)
    (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) (y4 y5 : BS) : Prop :=
  MainRun4Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 ∧
  S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
    (utG r mt sl uw Re bits Pp) (witSuN 5#u64 7#u64 r wNow mt sl uw) g3 y5 ∧
  S1aExitState bst AR1 g3.H g3.Cs g3.OS g3.Vc g3.Uq g3.Pt g3.Pp g3.Tb g3.Hr g3.Te {bwv KTb} g3.U g3.Lv Re g3.bits (fun _ => 1)
    Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g3.Ty y5 ∧
  RunCtx bst g3.H.tcbs RT (bwv SCb) (bwv RRb) IP y5 ∧
  WritesIn bst y3 y5 (W45 sl y3) ∧
  Main6 g3.H ((mainBootP TT sl).withV ((mainBootP TT sl).v56 y5)) y5 ∧
  -- the exit state of step 5 is pinned by its `syscall`
  (∃ a9 : WA, syscall.syscall bst AR1 (usrS4 RT y4 (bl5 IP) rl5) a fl4_abi.syscall.SysSend false = ok (false, y5, a9)) ∧
  -- `SysPlace` at the exit, for step 3's extra cap and source slot (`main_step45`)
  SysPlace bst g3.H g3.Cs g3.H.frame g3.H.replies g3.H.ntfns g3.OS y5 (rcExtra (tcbExt (bwv RRb) mainCf)) (bwv (RRb + 32 * 53))

/-- **Closed** (module docstring). -/
theorem main_run_5 (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS)
      (a' a1 a2 : WA) (y2 : BS) (a4 : WA) (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) (y4 y5 : BS),
      MainRun5Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 := by
  obtain ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, M⟩ :=
    main_run_4 (r := r) (mt := mt) (sl := sl) (uw := uw) O OU U hsl hr Re bits a ha
  have M' := M
  obtain ⟨⟨P, post, run3, exit3, inv, -⟩, -, -, -, -, -, -, -, -, -, -, a8, es4⟩ := M'
  obtain ⟨hOS, hUq, hIP⟩ := usrFacts_y2 P
  obtain ⟨⟨-, -, hwr, R, hp3⟩, -, -, hg3⟩ := post
  have R2 := runCtx_y2 P
  have hk2 : bL.ksb y2 = KB := P.2.2.1
  have hc2 : bL.cpu y2 = 0#u64 := P.2.2.2.1
  have wU : WritesIn bst y2 (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (UsrAW tcbBl tcbRl RT) :=
    usr_writes R2.taddr tcb_bl_al tcb_rl_lt y2
  have hk3 : bL.ksb y3 = KB := hwr.1.trans (wU.1.trans hk2)
  have hc3 : bL.cpu y3 = 0#u64 := hwr.2.1.trans (wU.2.1.trans hc2)
  have vT := vTT
  have ht : UTb + 128 ≤ (TT).val := by rw [vT]; omega
  have U4 : UsrApart g3 (mainBootP TT sl) y3 IP 255#u64 :=
    usrApart_of (g := g') (H' := H3) (q := q3) (t := TT) (sl := sl) (mcp := 255#u64) hg3 hOS hUq hIP hp3.heap.2.2 ht R hk3 hc3
  have V : SspWOS g3 (mainBootP TT sl) y3 IP 255#u64 :=
    sspWOS_of_exit (p := mainBootP TT sl) exit3 R inv (by rw [hc3]; simp)
  have hclk : ClockStill (st := bst) AR1 a y3 := by
    refine ⟨{ a with ms := Sched.rawStateA a.ms }, ?_⟩
    have e : bL.mem y3 (bL.nodeA y3 layout.node.CUR_TIME) = wNow := inv.curTime
    rw [e]; exact main_now a ha
  have hbud : BudArchOK a y3 (fun mb => mb.val ≤ (mainBootP TT sl).hA.val) := by
    intro a1x _ mb hmb
    have h := Wit2.ar1_minBudget a1x
    rw [hmb] at h
    simp only [WP.spec_ok] at h
    show mb.val ≤ sl.val
    rw [← h] at hsl
    exact BitVec.le_def.1 hsl
  have hib : IP ≠ 0#u64 := fun h => by have := congrArg UScalar.val h; rw [vIP] at this; norm_num at this
  have ht0 : (mainBootP TT sl).t ≠ 0#u64 := fun h => by
    have := congrArg UScalar.val h
    change (TT).val = _ at this
    rw [vT] at this
    simp at this
  obtain ⟨⟨w0, w1⟩, hE0, -⟩ := specEx (Fl4ProofsA64.P0.capability.Cap.encode.p0
    (.CNode (mainBootP TT sl).cp (mainBootP TT sl).crg (mainBootP TT sl).cg (mainBootP TT sl).cd))
  obtain ⟨⟨v0, v1⟩, hE1, -⟩ := specEx (Fl4ProofsA64.P0.capability.Cap.encode.p0
    (.Pml4 (mainBootP TT sl).vq true (mainBootP TT sl).vm))
  obtain ⟨y5, run5, exit5, R5, -, hprio, hsct, htcb, hst, ⟨hS0, hS1, -⟩, -, -, -, w, y4', a4', a5', es4', es5, hSPy5⟩ :=
    main_step45 (p := mainBootP TT sl) (ib := IP) (mcp := 255#u64) run3 exit3 R inv (mainBoot_atExit3 TT sl)
      ⟨Wit2.ar1_plat, rfl⟩ a hclk hbud hib ht0 (by simp) hp3.place U4 V hE0 hE1
  have e4 : y4 = y4' := (Prod.mk.inj (Prod.mk.inj (ok_inj_ff (es4.symm.trans es4'))).2).1
  subst e4
  have M6 := main_seam56 (p := mainBootP TT sl) exit3 R inv (mainBoot_atExit3 TT sl) U4.off (fun q hq => (bl4_ipb q hq).1)
    hprio hsct htcb hst hS0 hS1 hE0 (mainBoot_encWf TT sl) w
  exact ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, y5,
    M, run5, exit5, R5, w, M6, ⟨a5', es5⟩, hSPy5⟩

end

end Fl4ProofsA64.P3.Wit
