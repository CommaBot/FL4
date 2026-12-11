import Fl4ProofsA64.P3.S1aCfgTwo2

/-!
P3 (aarch64, W36 slot 4): **the post-condition of the two-step run as a named predicate** (`CfgTwoPost`): the whole conclusion of `cfg_two_step`, verbatim, of all its witnesses (`y2`, `a4` flattened), and
`cfg_two_step_post : ∃ witnesses, CfgTwoPost …`. Later prefix / closed theorems state their conclusion as `CfgTwoPost … ∧ <new conjuncts>` instead of copying it.

The exit record `g'` is pinned by `g' = { utG … Pp with … }`, `q` by `untyped.decode`; `Pp` is **not pinned** (the chain's `Pp` set, an existential of the Retype witness, as in `cfg_two_step`).

Premises: those of `cfg_two_step`: [P] `OpaqueWA`; [W] `OpaqueUtWA`, `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "RT" => (bwv RTb)
local notation "UW1" => (bwv (IPb + 976))
local notation "UW5" => (bwv (IPb + 40))
local notation "SL16" => (bwv (RRb + 32 * 16))
local notation "SL1000" => (bwv (RRb + 32 * 1000))
local notation "SL53" => (bwv (RRb + 32 * 53))
local notation "wa" => core.num.U64.wrapping_add

/-- **The whole conclusion of `cfg_two_step`**, verbatim (module docstring). It ends with the full run context at the exit
(出口处的完整运行上下文): `RunCtx` of the root thread at `y2`; read `STATE`, `REPROGRAM` and the like from it. -/
def CfgTwoPost (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) (n : U64) (a : WA) (Pp : Set U64) (H' : Heap) (OS1 : Set U64)
    (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS) (a' a1 a2 : WA) (y2 : BS) (a4 : WA) : Prop :=
  nt.val = 5 ∧ us.val = 7 ∧ aligned = bwv UTb ∧ win.val = 1 ∧
  (utG r mt sl uw Re bits Pp).H (bwv UTb) = none ∧ g'.H (bwv UTb) = some (.sc 7) ∧
  bwv UTb ∈ g'.H.scs ∧ g'.H.scBits (bwv UTb) = 7 ∧
  (∀ x, x ≠ bwv UTb → g'.H x = (utG r mt sl uw Re bits Pp).H x) ∧
  g' = { utG r mt sl uw Re bits Pp with
  H := H', OS := s1aRtSlots OS1 false nt us aligned win,
  Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q,
  U := rtUserSet w1U aligned nt us win } ∧
  untyped.decode bst AR1 (witSuN 5#u64 7#u64 r wNow mt sl uw) a1 1#u64 6#u64 (bwv (RRb + 32 * 53))
  (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a2) ∧
  capA bst q (bwv (RRb + 32 * 1000)) = .SchedContext (bwv UTb) 7#u64 ∧ bwv (RRb + 32 * 1000) ∈ g'.OS ∧
  (∀ b : U64, Aligned b → (bwv UTb).val ≤ b.val → b.val < (bwv UTb).val + 2 ^ 7 → bL.mem q b = 0#u64) ∧
  syscall.budget_ok bst AR1 (witSuN 5#u64 7#u64 r wNow mt sl uw) a = ok (true, witSuN 5#u64 7#u64 r wNow mt sl uw, a1) ∧
  syscall.syscall bst AR1 (witSuN 5#u64 7#u64 r wNow mt sl uw) a fl4_abi.syscall.SysSend false = ok (res, s', a') ∧
  S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
  (utG r mt sl uw Re bits Pp) (witSuN 5#u64 7#u64 r wNow mt sl uw) g' s' ∧
  S1aExitState bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.U g'.Lv Re g'.bits (fun _ => 1) n
  (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g'.Ty s' ∧
  (fl4_abi.syscall.SysSend = fl4_abi.syscall.SysSend →
  SysPlace bst g'.H g'.Cs g'.H.frame g'.H.replies g'.H.ntfns g'.OS s' witExtra (bwv (RRb + 32 * 53))) ∧
  g'.OS = w1OS KB IB 1 ∧ res = false ∧
  S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
  (utG r mt sl uw Re bits Pp) (witSuN 5#u64 7#u64 r wNow mt sl uw) g' y2 ∧
  syscall.syscall bst AR1 (cfgS4 20#u64 s') a fl4_abi.syscall.SysSend false = ok (false, y2, a4) ∧
  S1aExitState bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.U g'.Lv Re g'.bits (fun _ => 1) n
  (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g'.Ty y2 ∧
  (∃ (Ac Ub : Set U64), S1aChainD bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq Ub g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.Lv Re g'.bits
  (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) Ac S2Q g'.Ty y2 ∧ bwv UTb ∈ Ac) ∧
  bL.rperiod y2 (bwv UTb) = 0#u64 ∧ bL.rmax y2 (bwv UTb) = 2#u64 ∧ bL.rhead y2 (bwv UTb) = 0#u64 ∧
  bL.rtail y2 (bwv UTb) = 1#u64 ∧
  bL.refill y2 (bwv UTb) 0#u64 = { time := wNow, amount := 20000#u64 } ∧
  bL.refill y2 (bwv UTb) 1#u64 = { time := wNow, amount := 0#u64 } ∧
  bL.mem y2 (scCoreA (bwv UTb)) = bwv 0 ∧ bL.mem y2 (wa (bwv UTb) layout.sc.BADGE) = 0#u64 ∧
  bL.mem y2 (wa (bwv UTb) layout.sc.SPORADIC) = 0#u64 ∧ bL.mem y2 (scTcbA (bwv UTb)) = 0#u64 ∧
  capA bst y2 (bwv (RRb + 32 * 1000)) = .SchedContext (bwv UTb) 7#u64 ∧
  -- the two write sets (step 1 and step 2), for carrying boot words to `y2`
  WritesIn bst (witSuN 5#u64 7#u64 r wNow mt sl uw) s' (ScW (witSuN 5#u64 7#u64 r wNow mt sl uw)) ∧
  WritesIn bst (rcPre (cfgS4 20#u64 s') RT) y2 (fun b => (¬ Outside b (bwv UTb) 7 ∨ b = stA RT) ∨
  SchedResW (rcPre (cfgS4 20#u64 s') RT) b) ∧
  RunCtx bst g'.H.tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) y2 ∧
  Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw)

set_option maxHeartbeats 4000000 in
/-- **Closed** (module docstring). -/
theorem cfg_two_step_post {r mt sl : U64} {uw : U64 → U64} (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS)
      (a' a1 a2 : WA) (y2 : BS) (a4 : WA),
      CfgTwoPost r mt sl uw Re bits n a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 := by
  obtain ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, c19, c20, c21, y2, a4, tail⟩ :=
    cfg_two_step (r := r) (mt := mt) (sl := sl) (uw := uw) O OU U hsl hr Re bits n a ha
  exact ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, tail⟩

end

end Fl4ProofsA64.P3.Wit
