import Fl4ProofsA64.P3.S1aMainRun5
import Fl4ProofsA64.P3.S1aMainRun6Y
import Fl4ProofsA64.P3.S1aMainCfg5Time

/-!
P3 (aarch64, W36 slot 4): **`main_run_6`: the six-step prefix of the main line** (`main_run_5`, then the step-6 `WriteRegisters(resume)` on the new TCB).

`main_run_6` = `main_run_5` followed by `main_run_6_of`, with `hclk` from `clockStill_y5`, `hcpu` from the step-3 exit (`ksb`, `cpu` are kept by steps 4 and 5) and `R5`, `M6` from `MainRun5Post`.
Premises: those of `main_run_5` ([P] `OpaqueWA`; [W] `OpaqueUtWA`, `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock`), plus
[S] `hSP5`: `SysPlace` at the exit `y5` of step 5 for step 3's extra cap and source slot (to be supplied by `cfg_placeG`, S2).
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
local notation "wa" => core.num.U64.wrapping_add

variable {r mt sl : U64} {uw : U64 → U64}

/-- **The `SysPlace` premise** at the step-5 exit, for any run of `main_run_5`. -/
def SysPlace5 (r mt sl : U64) (uw : U64 → U64) : Prop :=
  ∀ (Re bits : U64 → Nat) (a : WA) (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64)
    (g' : S1aG BS) (res : Bool) (s' : BS) (a' a1 a2 : WA) (y2 : BS) (a4 : WA) (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS)
    (H3 : Heap) (a6 a7 : WA) (y4 y5 : BS),
    MainRun5Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 →
    SysPlace bst g3.H g3.Cs g3.H.frame g3.H.replies g3.H.ntfns g3.OS y5 (rcExtra (tcbExt (bwv RRb) mainCf)) SL53

local notation "SU" => witSuN 5#u64 7#u64 r wNow mt sl uw

/-- **The post-condition of `main_run_6`**: `MainRun5Post`, the three exit facts every later step reads at `y5` (`ClockStill`, `SysPlace`
for step 3's extra cap and source slot, the current core `0`) and the step-6 facts at the exit `z`. -/
def MainRun6Post (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) (a : WA) (Pp : Set U64) (H' : Heap) (OS1 : Set U64)
    (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS) (a' a1 a2 : WA) (y2 : BS) (a4 : WA)
    (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) (y4 y5 z : BS) : Prop :=
  MainRun5Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 ∧
  ClockStill (st := bst) AR1 a y5 ∧
  SysPlace bst g3.H g3.Cs g3.H.frame g3.H.replies g3.H.ntfns g3.OS y5 (rcExtra (tcbExt (bwv RRb) mainCf)) SL53 ∧
  bL.cpu y5 = 0#u64 ∧ ClockStill (st := bst) AR1 a z ∧ bL.cpu z = 0#u64 ∧
  (let p := (mainBootP TT sl).withV ((mainBootP TT sl).v56 y5);
  S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
    (utG r mt sl uw Re bits Pp) (witSuN 5#u64 7#u64 r wNow mt sl uw) g3 z ∧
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
  SysPlace bst g3.H g3.Cs g3.H.frame g3.H.replies g3.H.ntfns g3.OS z (rcExtra (tcbExt (bwv RRb) mainCf)) SL53)

/-- **Closed** (module docstring). -/
theorem main_run_6 (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (hSP5 : SysPlace5 r mt sl uw)
    (Re bits : U64 → Nat) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS)
      (a' a1 a2 : WA) (y2 : BS) (a4 : WA) (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) (y4 y5 : BS),
      ∃ z : BS, MainRun6Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z := by
  obtain ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, y5, M⟩ :=
    main_run_5 (r := r) (mt := mt) (sl := sl) (uw := uw) O OU U hsl hr Re bits a ha
  have hclk := clockStill_y5 M ha
  have hSP := hSP5 Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 M
  have P := M.1.1.1
  have post := M.1.1.2.1
  have S := post
  have hwr := post.1.2.2.1
  have run5 := M.2.1
  have exit5 := M.2.2.1
  have R5 := M.2.2.2.1
  have w5 := M.2.2.2.2.1
  have M6 := M.2.2.2.2.2.1
  have R2 := runCtx_y2 P
  have hc2 : bL.cpu y2 = 0#u64 := P.2.2.2.1
  have wU : WritesIn bst y2 (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (UsrAW tcbBl tcbRl RT) :=
    usr_writes R2.taddr tcb_bl_al tcb_rl_lt y2
  have hc3 : bL.cpu y3 = 0#u64 := hwr.2.1.trans (wU.2.1.trans hc2)
  have hc5 : bL.cpu y5 = 0#u64 := w5.2.1.trans hc3
  have hcpu : (bL.cpu y5).val < 128 := by rw [hc5]; norm_num
  obtain ⟨z, h6⟩ := main_run_6_of P S run5 exit5 R5 M6 hclk hSP hcpu O hsl
  have h6c := h6
  obtain ⟨_g1, _g2, _g3, _g4, _g5, _g6, _g7, _g8, _g9, _g10, _g11, _g12, hN, hW, _a', _hs, _hSPz⟩ := h6c
  have hcz : bL.cpu z = 0#u64 := hW.2.1.trans hc5
  have hkz := hW.1
  have eC : bL.curTime z = bL.curTime y5 := by
    show bL.mem z (bL.nodeA z layout.node.CUR_TIME) = bL.mem y5 (bL.nodeA y5 layout.node.CUR_TIME)
    have a1 : bL.nodeA z layout.node.CUR_TIME = bL.nodeAt y5 (bL.cpu y5) layout.node.CUR_TIME := by
      unfold LawfulStore.nodeA; rw [(hcz.trans hc5.symm), nodeAt_of_ksb hkz]
    have a2 : bL.nodeA y5 layout.node.CUR_TIME = bL.nodeAt y5 (bL.cpu y5) layout.node.CUR_TIME := rfl
    rw [a1, a2]
    exact hN _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]) (by unfold W6NOff; simp [layout.node.CUR_TIME])
  have hclkz : ClockStill (st := bst) AR1 a z := ClockStill.of_curTime hclk eC
  exact ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, y5,
    z, M, hclk, hSP, hc5, hclkz, hcz, h6⟩

end

end Fl4ProofsA64.P3.Wit
