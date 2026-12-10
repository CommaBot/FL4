import Fl4ProofsA64.P3.S1aCfgPreTgt
import Fl4ProofsA64.P3.S1aCfgPreArch
import Fl4ProofsA64.P3.S1aActUtPostSc
import Fl4ProofsA64.P3.S1aActUtScRun
import Fl4ProofsA64.P3.S1aCfgStep

/-!
P3 (aarch64, W36 slot 4): **the closed two-step run: Retype a Scheduling Context, then `SchedControl_ConfigureFlags` on it** (`cfg_two_step`) — the minimum delivery of the W36 main line (steps 1 → 2).

Step 1 (`utRetype_run_sc` / `ut_postSc`, S1): `Untyped_Retype` of the RAM Untyped (root slot 53) into a Scheduling Context of size `2^7`, new cap in root slot `1000`; `g'` the new quantities, `s'` the exit state.
User step (generic: `S1aRunUser`): the root thread writes `IPb + 976 := 1000` (the extra cap's cptr), `IPb + 40 := 0` (flags) and its registers `CAP = 16`, `MSG_INFO = 147589` (label 36), `X2 = X3 = 20` (budget = period = 20 µs), `X4 = X5 = 0`.
Step 2 (`rc_cfg_step`, `S1aStepAny.schedCtl`): `SchedControl_ConfigureFlags` of the new SC: round-robin, no thread, `flags = 0`.
Conclusion: one `S1aRunG` from the Retype witness to the exit state `y2`, `S1aExitState` at `y2`, and the new SC `UTb`: `rperiod = 0`, `rmax = 2`, head 0 / tail 1, refill 0 = `(CUR_TIME, 20000)`, refill 1 = `(CUR_TIME, 0)`, `CORE = 0`, `BADGE = 0`, `SPORADIC = 0`, `scTcb = 0`, and it is in the chain's active set.

Which conjunct pins which existential: `g'`, `Pp H' OS1 q aligned nt us win` by the `g' = { utG … with … }` conjunct and `nt.val = 5 ∧ us.val = 7 ∧ aligned = bwv UTb ∧ win.val = 1`; `s'`, `a'` by the first syscall equation (`syscall … SU a SysSend false = ok (false, s', a')`); `y2`, `a4` by the second syscall equation
(`syscall … (cfgS4 20 s') a3 SysSend false = ok (false, y2, a4)`, where `cfgS4 20 s'` is the state after the user step: the buffer words and registers above, written explicitly by `usrBuf` / `usrReg`); the run by `S1aRunG … SU g' y2`; the activity by `bwv UTb ∈ Ac` with the chain over `y2`.
Premises: [P] `OpaqueWA`; [W] `OpaqueUtWA`, `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock` (as `utRetype_run_sc`); [W] `ClockStill` at the second entry (the arch clock still reads the core's `CUR_TIME` word). No [S].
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
local notation "wa" => core.num.U64.wrapping_add

/-- **The ConfigureFlags message after the user step** (module docstring). -/
theorem cfg_msg {T Ω Sg : Set U64} {bud : U64} {y : BS} (hT : TcbAddr RT) (hO : OSOK T Ω Sg (w1OS KB IB 1))
    (cap16 : capA bst y SL16 = .SchedControl (bwv 0)) (cap1000 : capA bst y SL1000 = .SchedContext (bwv UTb) 7#u64) :
    CfgMsg (rcPre (cfgS4 bud y) RT) RT (bwv RRb) (bwv IPb) 16#u64 SL16 (bwv 0) 1000#u64 SL1000 (bwv UTb) 7#u64 bud 0#u64 0#u64 := by
  have K := cfg_osKeep (bud := bud) (y := y) hT hO
  have m16 : SL16 ∈ w1OS KB IB 1 := Or.inr ⟨16, by norm_num, bwv_val (n := RRb + 32 * 16) (by omega)⟩
  have m1000 : SL1000 ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, bwv_val (n := RRb + 32 * 1000) (by omega)⟩
  have v16 : (SL16).val = RRb + 32 * 16 := bwv_val (by omega)
  have v1000 : (SL1000).val = RRb + 32 * 1000 := bwv_val (by omega)
  refine
    { cptr := cfg_regRd hT (r := layout.reg.CAP) (v := 16#u64) (by simp [cfgRl])
      k16lt := by simp
      s16v := by rw [v16, vRR]; simp
      cap16 := (K.capA m16).trans cap16
      info := cfg_regRd hT (r := layout.reg.MSG_INFO) (v := 147589#u64) (by simp [cfgRl])
      ibne := by intro e; have := congrArg UScalar.val e; rw [vIP] at this; simp at this
      w122 := cfg_w122 hT
      kxlt := by simp
      sav := by rw [v1000, vRR]; simp
      sane := by intro e; have := congrArg UScalar.val e; rw [v1000] at this; simp at this
      capsa := (K.capA m1000).trans cap1000
      mr0 := cfg_regRd hT (r := layout.reg.X2) (v := bud) (by simp [cfgRl])
      mr1 := cfg_regRd hT (r := layout.reg.X3) (v := bud) (by simp [cfgRl])
      mr2 := cfg_regRd hT (r := layout.reg.X4) (v := 0#u64) (by simp [cfgRl])
      mr3 := cfg_regRd hT (r := layout.reg.X5) (v := 0#u64) (by simp [cfgRl])
      mr4 := cfg_w5 hT }

theorem ipb_heap : (HK) (bwv IPb) = some (.other 12) := by
  have hn : ¬ (bwv IPb ∈ ({bwv KTb} : Set U64)) := by
    intro h
    have h' : bwv IPb = bwv KTb := h
    have := congrArg UScalar.val h'
    rw [vIP, bwv_val (n := KTb) (by norm_num)] at this
    norm_num at this
  show (w1H KB IB 1).add (· ∈ ({bwv KTb} : Set U64)) (.other 12) (bwv IPb) = _
  rw [Heap.add_of_not hn]
  exact w1H_pg (j := 98) (by norm_num) (by norm_num) (by norm_num) (by rw [vIP])

theorem cfgBl_AW {b : U64} (h : ∃ p ∈ cfgBl, p.1 = b) : AW b := by
  obtain ⟨p, hp, e⟩ := h
  simp only [cfgBl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Or.inl e.symm
  · exact Or.inr (Or.inl e.symm)

/-- **The boot cap in root slot 16 is `SchedControl 0`.** -/
theorem wit_capSc16 {r mt sl : U64} {uw : U64 → U64} :
    capA bst (witSuN 5#u64 7#u64 r wNow mt sl uw) SL16 = .SchedControl (bwv 0) := by
  rw [capS2_rs (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) (i := 16) (by norm_num)
    (by rw [bwv_val (n := RRb + 32 * 16) (by omega)])]
  rfl

end

end Fl4ProofsA64.P3.Wit
