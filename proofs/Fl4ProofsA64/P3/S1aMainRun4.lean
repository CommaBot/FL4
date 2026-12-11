import Fl4ProofsA64.P3.S1aMainRun3Closed
import Fl4ProofsA64.P3.S1aMainSeg4
import Fl4ProofsA64.P3.S1aMainUsrApart

/-!
P3 (aarch64, W36 slot 4): **`main_run_4`: the closed four-step prefix of the main line** (`main_run_3`, then the user step and `TCBSetSchedParams` on the new TCB, `main_step4`).

`MainRun4Post` = `MainRun3Post … ∧` the run, the exit state, `RunCtx`, the write set, the words step 4 sets and the `syscall` equation that pins `y4`. The run is taken at `n0 = ar1_plat.ipa`
(the arch's `s2_ipa_bits`) and `mcp = 255` is the register choice.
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

/-- **The arch clock of the first entry reads `wNow`** (any command register). -/
theorem main_now (a : WA) (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    AR1.now a = ok (wNow, { a with ms := Sched.rawStateA a.ms }) := by
  have h1 : Fl4SpecA64.fl4RawCounterOracle (a.ms.timeState + 1) = wTick := by
    have := wit_rawNext (c0 := WitMsg.retypeN 5#u64 7#u64) (mt := mt) (sl := sl) (uw := uw)
    unfold Sched.rawNextA at this
    rw [← ha] at this
    exact this
  show (ok ((⟨Fl4SpecA64.fl4RawCounterOracle (a.ms.timeState + 1)⟩ : U64), { a with ms := Sched.rawStateA a.ms }) :
    Result (U64 × WA)) = _
  rw [h1]; rfl

/-- **The post-condition of `main_run_4`** (module docstring). -/
def MainRun4Post (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) (a : WA) (Pp : Set U64) (H' : Heap) (OS1 : Set U64)
    (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS) (a' a1 a2 : WA) (y2 : BS) (a4 : WA)
    (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) (y4 : BS) : Prop :=
  MainRun3Post r mt sl uw Re bits Wit2.ar1_plat.ipa a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 ∧
  S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
    (utG r mt sl uw Re bits Pp) (witSuN 5#u64 7#u64 r wNow mt sl uw) g3 y4 ∧
  S1aExitState bst AR1 g3.H g3.Cs g3.OS g3.Vc g3.Uq g3.Pt g3.Pp g3.Tb g3.Hr g3.Te {bwv KTb} g3.U g3.Lv Re g3.bits (fun _ => 1)
    Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g3.Ty y4 ∧
  RunCtx bst g3.H.tcbs RT (bwv SCb) (bwv RRb) IP y4 ∧
  WritesIn bst y3 y4 (fun b => UsrAW (bl4 IP) (rl4 255#u64) RT b ∨
    SspW (rcPre (usrS4 RT y3 (bl4 IP) (rl4 255#u64)) RT) RT TT (mainBootP TT sl).sc 255#u64 b) ∧
  bL.mem y4 (wa TT 3440#u64) = 255#u64 ∧ bL.mem y4 (prioA TT) = 255#u64 ∧ bL.mem y4 (scA TT) = (mainBootP TT sl).sc ∧
  bL.mem y4 (scTcbA (mainBootP TT sl).sc) = TT ∧ bL.mem y4 (stA TT) = sched.TS_INACTIVE ∧
  bL.mem y4 (bL.nodeAt y3 (bL.cpu y3) layout.node.CONSUMED) = 0#u64 ∧
  -- the exit state of step 4 is pinned by its `syscall`
  ∃ a8 : WA, syscall.syscall bst AR1 (usrS4 RT y3 (bl4 IP) (rl4 255#u64)) a fl4_abi.syscall.SysSend false = ok (false, y4, a8)

/-- **Closed** (module docstring). -/
theorem main_run_4 (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS)
      (a' a1 a2 : WA) (y2 : BS) (a4 : WA) (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) (y4 : BS),
      MainRun4Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 := by
  obtain ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, M⟩ :=
    main_run_3 (r := r) (mt := mt) (sl := sl) (uw := uw) O OU U hsl hr Re bits Wit2.ar1_plat.ipa a ha
  have M' := M
  obtain ⟨P, post, run3, exit3, inv, -⟩ := M'
  have facts := usrFacts_y2 P
  obtain ⟨hOS, hUq, hIP⟩ := facts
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
  obtain ⟨y4, run4, exit4, R4, w4, e1, e2, e3, e4, e5, e6, es⟩ :=
    main_step4 (p := mainBootP TT sl) (ib := IP) (mcp := 255#u64) run3 exit3 R inv (mainBoot_atExit3 TT sl)
      ⟨Wit2.ar1_plat, rfl⟩ a hclk hbud hib ht0 (by simp) hp3.place U4.page U4.off (fun b h => U4.os b (Or.inl h))
  exact ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4,
    M, run4, exit4, R4, w4, e1, e2, e3, e4, e5, e6, es⟩

end

end Fl4ProofsA64.P3.Wit
