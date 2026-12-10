import Fl4ProofsA64.P1.S1aActFastS2
import Fl4ProofsA64.P1.S1aActFaultS2

/-!
P3 (aarch64, Wave 35 slot 1): **the `fast = true` `ReplyRecv` entry from `S2`: the DECLINE branch**, where the fast path actually consults the reply candidate.

W34's `s2_yield_fast_decline` declines because `Yield` is not `ReplyRecv`. Here the number is `ReplyRecv`, so `syscall.syscall … true` calls `fastpath.reply_recv`, which reads
`fastpath.reply_caps` of the root thread: **`s2_replyCaps_none` (`reply_caps = ok none`) is what makes it decline** (`s2_rr_decline`: `reply_recv … = ok (false, S2, a1)`,
no trace). The `FastPre` field `rr` (`s2_fastPre_replyRecv`) is proved by the `Yield` witness's `rr` (the field does not mention the number), i.e. by the same
absence of a reply cap: it is vacuous (its premise `reply_caps = ok (some …)` is false), but for `ReplyRecv` the declined hit is the fast path's own decision.

What the general entry (`fast = false`, and the `fast = true` run after the decline: the same `dispatch_syscall` then `finish`) does at `S2` with `ReplyRecv`:

* **first half = a swallowed Null-cap decode error** (`s2_rr_first`): `REPLY` (`x6`) is `0`, which resolves to root CNode slot `0`, a `Null` cap; `decode_invocation` of a `Null` cap
  returns `Err (Sys (InvalidCapability 0))` without touching the state, `handle_invocation` (not a call) turns that into `Ok ()` with the state and arch state unchanged, and
  `after_invocation (Ok ())` is `(true, S2, a1)`;
* **second half = the cap-fault receive** (`s2_rr_recv`, the proof of `s2_recv_shape`'s `recv`, here at the arch state `a1` of the budget prefix): `CAP = 2` resolves to the root CNode cap
  (a CNode cap, not an Endpoint/Notification), so `handle_recv` is `cap_fault_recv`, i.e. `handle_fault` of the root thread with `Fault.Cap 2 true (MissingCapability 0)`; the root thread has no fault handler,
  so it ends `TS_INACTIVE` (`s2_fault_finish`) and nothing is received.

**Results** (`s2_replyRecv_fast_decline`): `FastPre … SysReplyRecv` at `S2`; the budget prefix is the identity (`budget_ok = ok (true, S2, a1)`); `reply_recv` declines; the `fast = true` run equals the
`fast = false` run and equals `handle_fault …` followed by `finish`, ends `(false, s', a')`, with the root thread `TS_INACTIVE` in `s'`.

**What this is not**: a fast-path HIT (there is none at `S2`); a run closed to an `S1aExitState` (`syscall.syscall.replyRecv.entD` needs `RrQG`; not done here); a statement about the idle thread.
The `fast = true` first-half `Err` is a **swallowed error**, not a reply.

Premises: [P] `Wit2.OpaqueWA` (as `s2_yield_closed`), [W] `WitUw uw` (from `witParams_ex`, for the message's extra-cap lookup). No new [J]/[S]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r wNow mt sl uw
local notation "RT" => (bwv RTb)
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64
local notation "FLT" => error.Fault.Cap 2#u64 true (error.LookupFault.MissingCapability 0#u64)

/-- **`FastPre` at `S2` for `ReplyRecv`** (module docstring): `rr` and `trap` are those of the `Yield` witness, `unk` is vacuous (`ReplyRecv` is in range). -/
theorem s2_fastPre_replyRecv (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    FastPre (st := bst) AR1 S2 a fl4_abi.syscall.SysReplyRecv where
  rr := (s2_fastPre_yield O hsl hr a ha).rr
  trap := (s2_fastPre_yield O hsl hr a ha).trap
  unk := by
    intro t nx i1 s1 ht hnx hs1 hf hc hn
    exfalso
    rcases hn with h | h <;> revert h <;>
      simp [fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]

/-- **`fastpath.reply_recv` declines at `S2`, with no trace**: the root thread has no reply candidate (`s2_replyCaps_none`). -/
theorem s2_rr_decline (a1 : WA) : fastpath.reply_recv bst AR1 S2 a1 = ok (false, S2, a1) := by
  unfold fastpath.reply_recv
  rw [cur_thread_ok, curW2, bind_ok, s2_replyCaps_none, bind_ok]

/-- **The first half of `ReplyRecv` at `S2` is a swallowed Null-cap error**: `handle_invocation` on the `REPLY` cptr `0` returns `Ok ()` and leaves `S2` and `a1`. -/
theorem s2_rr_first (U : WitUw uw) (a1 : WA) :
    syscall.handle_invocation bst AR1 S2 a1 false false true true 0#u64 = ok (.Ok (), S2, a1) := by
  have nul : capA bst S2 (bwv RRb) = .Null := by
    rw [capS2_rs (i := 0) (by omega) (by rw [vRR])]
    unfold capOf
    rw [slotC_lo (by omega)]
    simp [fixC]
  have elr : cspace.lookup_slot bst S2 RT 0#u64 = ok (.Ok { slot := bwv RRb, bits_left := 0#u64 }) :=
    wit_lookupSlot (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) (cptr := 0#u64) (by simp)
      (slot := bwv RRb) (by rw [vRR]; simp)
  have einfo := wit_msgInfo (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have ebuf := wit_ipcBuffer (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have eex := wit_extraCaps (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) U
  have ne : bwv IPb ≠ 0#u64 := fun h => by
    have := congrArg UScalar.val h
    rw [bwv_val (n := IPb) (by norm_num)] at this
    revert this
    norm_num
  have long : (5#u64 : U64) > msg.N_MSG_REGISTERS := by simp [msg.N_MSG_REGISTERS]
  have dec : syscall.decode_invocation bst AR1 S2 a1 24#u64 5#u64 (bwv RRb) .Null false false true true (bwv IPb) witExtra =
      ok (.Err (.Sys (.InvalidCapability 0#u64)), S2, a1) := by
    unfold syscall.decode_invocation
    rw [cur_thread_ok, bind_ok]
  unfold syscall.handle_invocation
  rw [cur_thread_ok, curW2, bind_ok, einfo, bind_ok, elr, bind_ok]
  dsimp only
  rw [capA_eq, nul, bind_ok, ebuf, bind_ok, eex, bind_ok]
  dsimp only
  rw [ite_eq_left long, ite_eq_right ne, bind_ok, dec, bind_ok]
  rfl

/-- **The receive half at `S2` is the cap fault**, at any arch state `a1` (the proof of `s2_recv_shape`'s `handle_recv` equation): `CAP = 2` finds the root CNode cap. -/
theorem s2_rr_recv (a1 : WA) : syscall.handle_recv bst AR1 S2 a1 true true = faults.handle_fault bst AR1 S2 a1 RT FLT := by
  have ct : bL.curW S2 = RT := curW2
  have reg : obj.Tcb.reg bst RT S2 layout.reg.CAP = ok 2#u64 := by
    rw [tcb_reg_eqA, wit_capWord]
  have slot : cspace.lookup_slot bst S2 RT 2#u64 = ok (.Ok { slot := bwv (RRb + 64), bits_left := 0#u64 }) :=
    wit_lookupSlot (c0 := WitMsg.copy) (cptr := 2#u64) (by simp) (slot := bwv (RRb + 64))
      (by rw [bwv_val (by omega)]; simp)
  have cap : obj.Slot.cap bst (bwv (RRb + 64)) S2 = ok RC := by
    rw [capA_eq, sl2_cap (c0 := WitMsg.copy)]
  unfold syscall.handle_recv
  rw [cur_thread_ok, ct, bind_ok, reg, bind_ok]
  unfold cspace.lookup_cap
  rw [slot, bind_ok]
  dsimp only
  rw [cap, bind_ok, bind_ok]
  dsimp only
  unfold syscall.cap_fault_recv
  rw [cur_thread_ok, ct, bind_ok]

/-- **`dispatch_syscall` of `ReplyRecv` at `S2`**: the swallowed first half, then the cap-fault receive. -/
theorem s2_rr_dispatch (U : WitUw uw) (a1 : WA) :
    syscall.dispatch_syscall bst AR1 S2 a1 fl4_abi.syscall.SysReplyRecv = faults.handle_fault bst AR1 S2 a1 RT FLT := by
  have reg : obj.Tcb.reg bst RT S2 layout.reg.CAP = ok 2#u64 := by
    rw [tcb_reg_eqA, wit_capWord]
  have x6 : obj.Tcb.reg bst RT S2 layout.reg.REPLY = ok 0#u64 := by
    rw [tcb_reg_eqA]
    have h := wit_regWord (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      layout.reg.REPLY (by simp [layout.reg.REPLY, layout.reg.X6])
    rw [h]
    simp [witRtW, layout.reg.REPLY, layout.reg.X6]
  have eafter : syscall.after_invocation bst AR1 S2 a1 (.Ok ()) = ok (true, S2, a1) := rfl
  unfold syscall.dispatch_syscall
  rw [cur_thread_ok, curW2, bind_ok, reg, bind_ok, x6, bind_ok]
  simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
    fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
    s2_rr_first U a1, eafter, s2_rr_recv a1]

set_option maxHeartbeats 16000000 in
/-- **The `fast = true` `ReplyRecv` run from `S2` is the general run** (module docstring): both are `handle_fault` then `finish`. -/
theorem s2_rr_shape (O : Wit2.OpaqueWA) (U : WitUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    ∃ a1 : WA, syscall.budget_ok bst AR1 S2 a = ok (true, S2, a1) ∧
      (∀ fast : Bool, syscall.syscall bst AR1 S2 a fl4_abi.syscall.SysReplyRecv fast =
        (do
          let (s3, a2) ← faults.handle_fault bst AR1 S2 a1 RT FLT
          let (s4, a3) ← syscall.finish bst AR1 s3 a2
          ok (false, s4, a3))) := by
  obtain ⟨a1, hb, -⟩ := wit_budget_id (c0 := WitMsg.copy) (uw := uw) (mt := mt) (r := r) O hsl hr a ha
  refine ⟨a1, hb, fun fast => ?_⟩
  have fid := wit_faultIP_id (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have flags := s2_flags0 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  unfold syscall.syscall
  rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
  simp only [lift, bind_ok]
  rw [ut_set_regA, bind_ok, fid, flags_ok, bind_ok, curW2, flags]
  have trap : (((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) != 0#u64) = false := by
    have : (0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS = 0#u64 := by
      apply UScalar.eq_of_val_eq; simp
    rw [this]; rfl
  have low : ¬ fl4_abi.syscall.SysReplyRecv < fl4_abi.syscall.SYSCALL_MIN := by
    simp [fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SYSCALL_MIN]
  have high : ¬ fl4_abi.syscall.SysReplyRecv > fl4_abi.syscall.SYSCALL_MAX := by
    simp [fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SYSCALL_MAX]
  cases fast <;>
    simp only [trap, Bool.false_eq_true, ↓reduceIte, ite_eq_right low, ite_eq_right high, hb, bind_ok,
      uncurry_apply_pair, s2_rr_dispatch U a1, s2_rr_decline a1]

/-- **The `fast = true` `ReplyRecv` entry from `S2`: the DECLINE branch** (module docstring). -/
theorem s2_replyRecv_fast_decline (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a a1 : WA),
      FastPre (st := bst) AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysReplyRecv ∧
      fastpath.reply_caps bst (witS r wNow mt sl uw) RT = ok none ∧
      syscall.budget_ok bst AR1 (witS r wNow mt sl uw) a = ok (true, witS r wNow mt sl uw, a1) ∧
      fastpath.reply_recv bst AR1 (witS r wNow mt sl uw) a1 = ok (false, witS r wNow mt sl uw, a1) ∧
      syscall.handle_invocation bst AR1 (witS r wNow mt sl uw) a1 false false true true 0#u64 =
        ok (.Ok (), witS r wNow mt sl uw, a1) ∧
      syscall.handle_recv bst AR1 (witS r wNow mt sl uw) a1 true true =
        faults.handle_fault bst AR1 (witS r wNow mt sl uw) a1 RT
          (error.Fault.Cap 2#u64 true (error.LookupFault.MissingCapability 0#u64)) ∧
      ∃ (s' : BS) (a' : WA),
        syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysReplyRecv true = ok (false, s', a') ∧
        syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysReplyRecv false = ok (false, s', a') ∧
        bL.mem s' (stA RT) = sched.TS_INACTIVE := by
  obtain ⟨sl, uw, hsl, U⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  obtain ⟨a1, hb, shape⟩ := s2_rr_shape (mt := 0#u64) O U hsl hr a ha
  have faulted : syscall.syscall bst AR1 (witS r wNow 0#u64 sl uw) a fl4_abi.syscall.SysReplyRecv true ⦃ b s' _ =>
      b = false ∧ bL.mem s' (stA RT) = sched.TS_INACTIVE ⦄ := by
    rw [shape]
    refine WP.spec_bind (s2_fault_finish (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := 0#u64) (sl := sl)
      (uw := uw) a1 _) ?_
    rintro ⟨s3, a2⟩ h3
    try simp only [WP.uncurry'_pair] at h3 ⊢
    refine WP.spec_bind h3 ?_
    rintro ⟨s4, a3⟩ h4
    exact (WP.spec_ok _).2 ⟨rfl, h4⟩
  obtain ⟨⟨b, s', a'⟩, ev, h⟩ := spec_exists_dut faulted
  try simp only [WP.uncurry'_pair] at h
  obtain ⟨flag, inactive⟩ := h
  subst flag
  refine ⟨r, 0#u64, sl, uw, a, a1, s2_fastPre_replyRecv O hsl hr a ha, s2_replyCaps_none, hb, s2_rr_decline a1,
    s2_rr_first U a1, s2_rr_recv a1, s', a', ev, ?_, inactive⟩
  rw [shape false, ← shape true]
  exact ev

end

end Fl4ProofsA64.P3.Wit
