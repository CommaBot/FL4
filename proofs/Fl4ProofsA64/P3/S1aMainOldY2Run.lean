import Fl4ProofsA64.P3.S1aMainOldY2

/-!
P3 (aarch64, W36 slot 4): **`mainOld_y2`: `MainOld` holds at the exit `y2` of the closed two-step run** (`cfg_two_step`: Retype a SchedContext, then `SchedControl_ConfigureFlags` on it),
on the boot parameters `mainBootP t sl`, for every choice of the later thread `t`. The conclusion also carries the run, the exit state, the chain, the arch facts `ksb = KB` / `cpu = 0` at `y2`,
and the heap facts step 3 needs (the new SC is the only change; the TCB set is within `{idl, r}`).

**`MainOld.rdy`**: the refill head of the new SC is ready (`time ≤ CUR_TIME`, the `hrdy` premise of step 6) in any state satisfying `MainOld` with `t0 ≤ now`; `mainBootP` has `t0 = now = wNow`.

Premises: those of `cfg_two_step`: [P] `OpaqueWA`; [W] `OpaqueUtWA`, `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock`. `MainOld.rdy`: `t0 ≤ now`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts

/-- **`hrdy` from `MainOld`** (module docstring). -/
theorem MainOld.rdy {H : Heap} {p : MainP} {y : BS} (o : MainOld H p y) (h : p.t0.val ≤ p.now.val) :
    (bL.mem y (rtA p.sc 0#u64)).val ≤ (bL.curTime y).val := by
  rw [o.scR0.1, o.curTime]; exact h

/-- **Step-7 root-SC facts on `MainP`** (S2's `RRSc`): the root SC has two distinct refill slots, its head refill time
is not after `now`, and the tail amount is `0`. -/
def MainP.RrOk (p : MainP) : Prop := p.hi ≠ p.ti ∧ p.hT.val ≤ p.now.val ∧ p.tA = 0#u64

theorem mainBootP_rrOk (t sl : U64) : (mainBootP t sl).RrOk :=
  ⟨show (0#u64 : U64) ≠ 1#u64 by decide, le_refl _, rfl⟩

namespace Wit

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "RT" => (bwv RTb)

variable {r mt sl : U64} {uw : U64 → U64}

set_option maxHeartbeats 4000000 in
/-- **Closed** (module docstring). -/
theorem mainOld_y2 (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (Pp : Set U64) (g' : S1aG BS) (res : _) (s' y2 : BS) (a' a4 : WA),
      syscall.syscall bst AR1 (witSuN 5#u64 7#u64 r wNow mt sl uw) a fl4_abi.syscall.SysSend false = ok (res, s', a') ∧
      syscall.syscall bst AR1 (cfgS4 20#u64 s') a fl4_abi.syscall.SysSend false = ok (false, y2, a4) ∧
      S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (utG r mt sl uw Re bits Pp) (witSuN 5#u64 7#u64 r wNow mt sl uw) g' y2 ∧
      S1aExitState bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.U g'.Lv Re g'.bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g'.Ty y2 ∧
      (∃ (Ac Ub : Set U64), S1aChainD bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq Ub g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.Lv Re g'.bits
        (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) Ac S2Q g'.Ty y2 ∧ bwv UTb ∈ Ac) ∧
      (∀ t : U64, MainOld g'.H (mainBootP t sl) y2) ∧
      bL.ksb y2 = KB ∧ bL.cpu y2 = 0#u64 ∧ g'.OS = w1OS KB IB 1 ∧
      g'.H (bwv UTb) = some (.sc 7#u64) ∧ (∀ x, x ≠ bwv UTb → g'.H x = (utG r mt sl uw Re bits Pp).H x) ∧
      (∀ u ∈ g'.H.tcbs, u = bwv (IB : U64).val ∨ u = RT) := by
  obtain ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, -, -, -, -, -, hker, hscs, -, hframe, -,
    -, -, -, -, -, e, -, -, -, hOS, -, y2, a4, run2, hsys, X, hD, r1, r2, r3, r4, r5, r6, r7, -, r9, r10, cap, hW1, hW2⟩ :=
    cfg_two_step (r := r) (mt := mt) (sl := sl) (uw := uw) O OU U hsl hr Re bits n a ha
  have hk1 : bL.ksb s' = KB := hW1.1.trans rfl
  have hc1 : bL.cpu s' = 0#u64 := hW1.2.1.trans rfl
  have cw := cfg_writes (bud := 20#u64) (y := s') tcbRT
  have hk2 : bL.ksb y2 = KB := hW2.1.trans (cw.1.symm.trans hk1)
  have hc2 : bL.cpu y2 = 0#u64 := hW2.2.1.trans (cw.2.1.symm.trans hc1)
  have hp := y2_heap r mt sl uw (g' := g') hframe hker
  exact ⟨Pp, g', res, s', y2, a', a4, e, hsys, run2, X, hD,
    fun t => mainOld_of_y2 t hk1 hc1 hW1 hW2 hscs hp.1 r1 r2 r3 r4 r5 r6 r7 r9 r10 cap,
    hk2, hc2, hOS, hker, hframe, hp.2⟩

end

end Wit

end Fl4ProofsA64.P3
