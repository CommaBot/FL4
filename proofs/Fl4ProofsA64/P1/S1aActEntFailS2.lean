import Fl4ProofsA64.P1.S1aActEntFail
import Fl4ProofsA64.P1.S1aEntryW20S2Run
import Fl4ProofsA64.P1.S1aEntryW22S3Yield
import Fl4ProofsA64.P1.S1aEntryW30S5Ent
import Fl4ProofsA64.P1.S1aEntryW20S2Dec
import Fl4ProofsA64.P1.S1aEntryW21S3Dec
import Fl4ProofsA64.P1.FastRRSync
import Fl4ProofsA64.P3.A64WitRcA

/-!
P1 (aarch64, Wave 36 slot 1): **closed witnesses of a failing `Send`** (`syscall.syscall.invFail.entD`: the decode-`Err` and the lookup-failure branches).

The state is the root-current state with `CAP = 0` and `MSG_INFO = 0` (`WitMsg.nullSend`): cptr `0` resolves to root CNode slot `0`, a `Null` cap,
and `decode_invocation` returns `InvalidCapability`.  **`s2_nullSend_fail`** runs it.  **`s2_lookupFail_fail`**: with `CAP = 8192` (`WitMsg.fail`) the cap
lookup fails (`GuardMismatch`) and the blocking `Send` takes `handle_fault`.  Both instantiate every premise of the entry (`s2c_invFail_run`; `hCs` from
`Cs = bootCs 1`) and run to the exit state with the chain; the final state of the thread is not stated.

The decode-`Err` branch of a failed `Call` (`reply_error`) is witnessed in `S1aActEntFailRun`.
**Not witnessed**: the arch-cap family of `DecStay` [V?]; the extra-cap-lookup failure.

Premises: [P] `Wit2.OpaqueWA`. No `[J]` / `[S]`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

/-- A `Send` on cptr `0` with an empty message. -/
abbrev WitMsg.nullSend : WitMsg := ⟨0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩

variable {r mt sl : U64} {uw : U64 → U64}

local notation "SN" => witSc WitMsg.nullSend r wNow mt sl uw
local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "SL2" => (bwv (RRb + 64))

/-- **The invocation at `SN` fails in the decoder**, for any `blk` / `call`: the lookup succeeds at root CNode slot `0`, whose cap is `Null`. -/
theorem s2_nullSend_invFail (a : WA) {blk call : Bool} :
    cspace.lookup_slot bst SN (bL.curW SN) 0#u64 = ok (.Ok { slot := bwv RRb, bits_left := 0#u64 }) ∧
    obj.Slot.cap bst (bwv RRb) SN = ok .Null ∧
    InvFail bst AR1 SN a blk call := by
  have cur : bL.curW SN = RT := curW2
  have lk : cspace.lookup_slot bst SN RT 0#u64 = ok (.Ok { slot := bwv RRb, bits_left := 0#u64 }) :=
    wit_lookupSlot (c0 := WitMsg.nullSend) (cptr := 0#u64) (by simp) (slot := bwv RRb) (by rw [bwv_val (by omega)]; simp)
  have nul : capA bst SN (bwv RRb) = .Null := by
    rw [capS2_rs (c0 := WitMsg.nullSend) (i := 0) (by omega) (by rw [bwv_val (by omega)])]
    unfold BootWit.capOf
    rw [slotC_lo (by omega)]
    rfl
  have hcap : obj.Slot.cap bst (bwv RRb) SN = ok .Null := by rw [capA_eq, nul]
  refine ⟨by rw [cur]; exact lk, hcap, ?_⟩
  have creg : obj.Tcb.reg bst (bL.curW SN) SN layout.reg.CAP = ok 0#u64 := s2_cap_reg (c0 := WitMsg.nullSend)
  have mi : msg.msg_info bst SN RT = ok { label := 0#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 0#u64 } := by
    have e : layout.reg.MSG_INFO = 1#u64 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
    have v : witRtW WitMsg.nullSend (256 + 8 * (1#u64 : U64).val) = 0#u64 := by simp [witRtW]
    have s12 : (0#u64 : U64) >>> 12#i32 = ok 0#u64 := by rfl
    have s9 : (0#u64 : U64) >>> 9#i32 = ok 0#u64 := by rfl
    have s7 : (0#u64 : U64) >>> 7#i32 = ok 0#u64 := by rfl
    have m1 : (0#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
    have m2 : (0#u64 : U64) &&& 3#u64 = 0#u64 := by rfl
    have m3 : (0#u64 : U64) &&& 127#u64 = 0#u64 := by rfl
    have le : ¬ (0#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by
      simp [fl4_abi.consts.MSG_MAX_LENGTH]
    unfold msg.msg_info
    rw [e, tcb_reg_eqA, bind_ok, wit_regWord _ (by simp), v]
    unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
    rw [s12, bind_ok, s9, bind_ok]
    simp only [lift, bind_ok]
    rw [s7, bind_ok]
    simp only [bind_ok, m1, m2, m3]
    rw [if_neg le]
  obtain ⟨buf, hb, -⟩ := spec_ex_fd (P0.msg.lookup_ipc_buffer.p0 bst SN false RT bL.total)
  refine ⟨0#u64, _, creg, by rw [cur]; exact mi, Or.inr ⟨{ slot := bwv RRb, bits_left := 0#u64 }, .Null, buf,
    by rw [cur]; exact lk, hcap, by rw [cur]; exact hb, Or.inr ?_⟩⟩
  have ds : DecStay .Null := Or.inl trivial
  refine ⟨ipc.NO_EXTRA_CAPS, error.Exc.Sys (error.SysError.InvalidCapability 0#u64), SN, a,
    lookup_extra_caps_zero bst _ _ _ _ rfl, ds, ?_, by simp⟩
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]

/-- **The entry run at `witSc c0`** for any message `c0` whose `Send` / `NBSend` / `Call` fails at every arch state (module docstring). -/
theorem s2c_invFail_run {c0 : WitMsg} (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : Wit2.WClock a (witSAc c0 wNow mt sl uw).machineState)
    {number : Std.I64} {blk call : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true ∧ call = false) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false ∧ call = false) ∨
      (number = fl4_abi.syscall.SysCall ∧ blk = true ∧ call = true))
    (hF : ∀ a1, InvFail bst AR1 (witSc c0 r wNow mt sl uw) a1 blk call) :
      syscall.syscall bst AR1 (witSc c0 r wNow mt sl uw) a number false ⦃ _ s' _ =>
        (S1aStepEnt bst (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ∧
          SchedAct bst s' ∧ CurRun bst s' ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s') ∧
        ∃ Ac' Ub', Ub' ⊆ w1Ub ∧
          S1aChainD bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub Ub' w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv (fun _ => 0)
            (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192) Ac' S2Q
            (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄ := by
  obtain ⟨Ub0, hU0, D⟩ := s2_chainAR1 (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have dp := s2c_decPre (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (cap := capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64) (extra := ipc.NO_EXTRA_CAPS) capOK_rc
    (fun _ _ x hx hne => absurd (noExtra_zero hx) hne)
  have Pz := s2c_sysPlace (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (extra := ipc.NO_EXTRA_CAPS) (slot := SL2) (fun x hx hne => absurd (noExtra_zero hx) hne) sl2_mem
    (rr_capSlotW lay1 (i := 2) (by norm_num) sl2v)
  obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := c0) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  have hCs : ∀ c ∈ bootCs 1, c.val < Fl4SpecA64.fl4A64Platform.numNodes := fun c hc => by rw [O.nodes]; exact hc
  refine WP.spec_mono (syscall.syscall.invFail.entD Wit2.ar1_total a (blk := blk) (call := call) hnum D Pz
    dp.user (fun _ => ⟨dp.act, dp.run, dp.cb.nb, dp.cb.nrp, dp.cb.nq, dp.cb.nr, dp.hcsc⟩) dp.cb.ni dp.nvm
    (fun t ht h => absurd (s2c_runVcpu_zero ht) h) (hp _ (hF a1)) hCs O.nodes) fun x h => ?_
  obtain ⟨_, s', _⟩ := x
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨h1, Ac', Ub', hs', c⟩ := h
  exact ⟨h1, Ac', Ub', hs'.trans hU0, c⟩

/-- **Closed** (the decode-`Err` branch of a failing `Send`): every premise of `syscall.syscall.invFail.entD` at `SN`, run to the exit state with the chain
(module docstring). -/
theorem s2_nullSend_fail (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      InvFail bst AR1 (witSc WitMsg.nullSend r wNow mt sl uw) a true false ∧
      syscall.syscall bst AR1 (witSc WitMsg.nullSend r wNow mt sl uw) a fl4_abi.syscall.SysSend false ⦃ _ s' _ =>
        (S1aStepEnt bst (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ∧
          SchedAct bst s' ∧ CurRun bst s' ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s') ∧
        ∃ Ac' Ub', Ub' ⊆ w1Ub ∧
          S1aChainD bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub Ub' w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv (fun _ => 0)
            (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192) Ac' S2Q
            (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄ := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.nullSend wNow 0#u64 sl uw).machineState
  exact ⟨r, 0#u64, sl, uw, a, (s2_nullSend_invFail a).2.2,
    s2c_invFail_run O hsl hr a ha (Or.inl ⟨rfl, rfl, rfl⟩) fun a1 => (s2_nullSend_invFail a1).2.2⟩

/-- **The invocation at `WitMsg.fail` fails in the cap lookup**: cptr `8192` mismatches the root CNode's guard. -/
theorem s2_lookupFail_invFail (a : WA) :
    cspace.lookup_slot bst (witSc WitMsg.fail r wNow mt sl uw) (bL.curW (witSc WitMsg.fail r wNow mt sl uw)) 8192#u64 =
      ok (.Err (error.LookupFault.GuardMismatch 0#u64 64#u64 51#u64)) ∧
    InvFail bst AR1 (witSc WitMsg.fail r wNow mt sl uw) a true false := by
  have cur : bL.curW (witSc WitMsg.fail r wNow mt sl uw) = bwv RTb := curW2
  have lk := wit_lookupSlot_fail (c0 := WitMsg.fail) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  rw [← cur] at lk
  obtain ⟨info, hi, -⟩ := spec_ex_fd (P0.msg.msg_info.p0 bst (witSc WitMsg.fail r wNow mt sl uw)
    (bL.curW (witSc WitMsg.fail r wNow mt sl uw)) bL.total)
  exact ⟨lk, 8192#u64, info, s2_cap_reg (c0 := WitMsg.fail), hi, Or.inl ⟨_, lk⟩⟩

/-- **Closed** (the lookup-failure branch of a failing `Send`, through `handle_fault`), run to the exit state with the chain (module docstring). -/
theorem s2_lookupFail_fail (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      cspace.lookup_slot bst (witSc WitMsg.fail r wNow mt sl uw) (bL.curW (witSc WitMsg.fail r wNow mt sl uw)) 8192#u64 =
        ok (.Err (error.LookupFault.GuardMismatch 0#u64 64#u64 51#u64)) ∧
      syscall.syscall bst AR1 (witSc WitMsg.fail r wNow mt sl uw) a fl4_abi.syscall.SysSend false ⦃ _ s' _ =>
        (S1aStepEnt bst (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ∧
          SchedAct bst s' ∧ CurRun bst s' ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s') ∧
        ∃ Ac' Ub', Ub' ⊆ w1Ub ∧
          S1aChainD bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub Ub' w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv (fun _ => 0)
            (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192) Ac' S2Q
            (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄ := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.fail wNow 0#u64 sl uw).machineState
  exact ⟨r, 0#u64, sl, uw, a, (s2_lookupFail_invFail a).1,
    s2c_invFail_run O hsl hr a ha (Or.inl ⟨rfl, rfl, rfl⟩) fun a1 => (s2_lookupFail_invFail a1).2⟩

end

end Fl4ProofsA64.P3.Wit
