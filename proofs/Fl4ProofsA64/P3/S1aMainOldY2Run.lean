import Fl4ProofsA64.P3.S1aCfgTwoPost
import Fl4ProofsA64.P3.S1aMainOldY2

/-!
P3 (aarch64, W36 slot 4): **`mainOld_y2`: `MainOld` holds at the exit `y2` of the closed two-step run** (`cfg_two_step`: Retype a SchedContext, then `SchedControl_ConfigureFlags` on it),
on the boot parameters `mainBootP t sl`, for every choice of the later thread `t`. The conclusion is `MainOldY2Post` = `CfgTwoPost` (the whole conclusion of `cfg_two_step`: the run, the exit state, the chain, the pinned `g'`) `∧` the new facts: `MainOld`, the arch facts `ksb = KB` / `cpu = 0` at `y2`,
and the heap fact step 3 needs (the TCB set is within `{idl, r}`). `Pp` is not pinned (as in `cfg_two_step`).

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

/-- **The post-condition of `mainOld_y2`**: `CfgTwoPost` and the new facts at `y2` (module docstring). -/
def MainOldY2Post (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) (n : U64) (a : WA) (Pp : Set U64) (H' : Heap) (OS1 : Set U64)
    (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS) (a' a1 a2 : WA) (y2 : BS) (a4 : WA) : Prop :=
  CfgTwoPost r mt sl uw Re bits n a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 ∧
  (∀ t : U64, MainOld g'.H (mainBootP t sl) y2) ∧
  bL.ksb y2 = KB ∧ bL.cpu y2 = 0#u64 ∧
  (∀ u ∈ g'.H.tcbs, u = bwv (IB : U64).val ∨ u = RT)

set_option maxHeartbeats 4000000 in
/-- **Closed** (module docstring). -/
theorem mainOld_y2 (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS)
      (a' a1 a2 : WA) (y2 : BS) (a4 : WA),
      MainOldY2Post r mt sl uw Re bits n a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 := by
  obtain ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, post⟩ :=
    cfg_two_step_post (r := r) (mt := mt) (sl := sl) (uw := uw) O OU U hsl hr Re bits n a ha
  have post' := post
  obtain ⟨-, -, -, -, -, hker, hscs, -, hframe, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r1, r2, r3, r4, r5, r6, r7, -, r9, r10, cap, hW1, hW2⟩ := post
  have hk1 : bL.ksb s' = KB := hW1.1.trans rfl
  have hc1 : bL.cpu s' = 0#u64 := hW1.2.1.trans rfl
  have cw := cfg_writes (bud := 20#u64) (y := s') tcbRT
  have hk2 : bL.ksb y2 = KB := hW2.1.trans (cw.1.symm.trans hk1)
  have hc2 : bL.cpu y2 = 0#u64 := hW2.2.1.trans (cw.2.1.symm.trans hc1)
  have hp := y2_heap r mt sl uw (g' := g') hframe hker
  exact ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, post',
    fun t => mainOld_of_y2 t hk1 hc1 hW1 hW2 hscs hp.1 r1 r2 r3 r4 r5 r6 r7 r9 r10 cap,
    hk2, hc2, hp.2⟩

end

end Wit

end Fl4ProofsA64.P3
