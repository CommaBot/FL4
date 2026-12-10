import Fl4ProofsA64.P1.S1aEntryW22S5TmoOk
import Fl4ProofsA64.P1.S1aActFlagsSet
import Fl4ProofsA64.P1.QueueBlock
import Fl4ProofsA64.P1.QueueTcbInv

/-!
P1 (aarch64, Wave 36 slot 5): **the `Send`-to-a-`Thread`-cap skeleton of `dispatch_syscall`, generic over the TCB method** (`syscall.dispatch_syscall.tcbSend`).

For the current thread `r` sending (`SysSend`, non-blocking-irrelevant, no call) to a `Thread t` cap: the entry reads (`CAP` register, `MSG_INFO` word, the lookup, the cap, the IPC buffer, the extra caps) are hypotheses; the method is `hdec : tcb.decode … lbl t ctx = ok (Ok (), sD, a)` (any label, any end state `sD`).
Result: `dispatch_syscall … SysSend = ok (wr sD (STATE r) RUNNING, a)`, provided `sD` holds `STATE r = RESTART` and the running write `set_thread_state r RUNNING` is the cheap one (`sched.set_thread_state.curRun`: `r` current, no action, `SC` word `c ≠ 0` with a nonzero `REFILL_MAX`, not in the release queue — as facts at the written state).
Used by `ssp` (SetSchedParams) and `configureT` (Configure). Premises: hypotheses only. Not covered: `Call`, an error from the method, a state other than `RESTART` at the end. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- **A read of an aligned word other than the written one** (`S : Type _`). -/
theorem wr_off {s : S} {a v b : U64} (ha : Aligned a) (hb : Aligned b) (h : b ≠ a) :
    L.mem (L.wr s a v) b = L.mem s b := L.mem_wr_ne ha hb (fun e => h (UScalar.eq_of_val_eq e).symm)

/-- **The written word** (`S : Type _`). -/
theorem wr_on {s : S} {a v : U64} (ha : Aligned a) : L.mem (L.wr s a v) a = v := by
  rw [L.mem_wr _ _ _ _ ha ha, if_pos rfl]

/-- The accessors read the state's words (the `spec`s of the accessors). -/
theorem rd_state (s : S) (t : U64) : obj.Tcb.state st t s = ok (L.mem s (stA t)) :=
  eq_of_spec_fd (obj.Tcb.state.spec (L := L) s t)
end

macro "lbl_neS" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume,
    fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetEPTRoot,
    core.num.U64.MAX, U64.rMax]))

section d
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

set_option maxHeartbeats 4000000 in
/-- **The `Send` skeleton** (module docstring). -/
theorem syscall.dispatch_syscall.tcbSend {s sD : S} (a : A) {r t c cptr buf bl slot lbl len xc : U64}
    {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (hcur : L.curW s = r) (hcap : obj.Tcb.reg st r s layout.reg.CAP = ok cptr)
    (hmi : msg.msg_info st s r = ok { label := lbl, caps_unwrapped := 0#u64, extra_caps := xc, length := len })
    (hl4 : ¬ len > msg.N_MSG_REGISTERS)
    (hlk : cspace.lookup_slot st s r cptr = ok (.Ok { slot := slot, bits_left := bl }))
    (hc : obj.Slot.cap st slot s = ok (.Thread t)) (hbuf : msg.lookup_ipc_buffer st s false r = ok buf)
    (hex : ipc.lookup_extra_caps st s r buf { label := lbl, caps_unwrapped := 0#u64, extra_caps := xc, length := len } = ok (.Ok ex))
    (hdec : tcb.decode st ar s a lbl t { length := len, buf, call := false, slot, extra := ex } = ok (.Ok (), sD, a))
    (hst : L.mem sD (stA r) = sched.TS_RESTART)
    (hcurD : L.curW (L.wr sD (stA r) sched.TS_RUNNING) = r) (hactD : L.actionW (L.wr sD (stA r) sched.TS_RUNNING) = 0#u64)
    (hscD : L.mem (L.wr sD (stA r) sched.TS_RUNNING) (scA r) = c) (hc0 : c ≠ 0#u64)
    (hrmD : L.mem (L.wr sD (stA r) sched.TS_RUNNING) (wa c layout.sc.REFILL_MAX) ≠ 0#u64)
    (hqD : L.mem (L.wr sD (stA r) sched.TS_RUNNING) (inqA r) &&& sched.Q_RELEASE = 0#u64)
    (aSr : Aligned (stA r)) :
    syscall.dispatch_syscall st ar s a fl4_abi.syscall.SysSend = ok (L.wr sD (stA r) sched.TS_RUNNING, a) := by
  have ct : sched.cur_thread st s = ok r := by rw [cur_thread_ok, hcur]
  have rs : sched.set_thread_state st sD r sched.TS_RUNNING = ok (L.wr sD (stA r) sched.TS_RUNNING) :=
    sched.set_thread_state.curRun (c := c) hcurD hactD (Or.inl rfl) (wr_on aSr) hscD hc0 hrmD hqD
  have di : syscall.decode_invocation st ar s a lbl len slot (.Thread t) true false false false buf ex =
      ok (.Ok (), sD, a) := by
    unfold syscall.decode_invocation
    rw [ct, bind_ok]
    simp only [Bool.false_eq_true, if_false]
    exact hdec
  have hi : syscall.handle_invocation st ar s a false true false false cptr =
      ok (.Ok (), L.wr sD (stA r) sched.TS_RUNNING, a) := by
    have state : obj.Tcb.state st r sD = ok sched.TS_RESTART := by rw [rd_state, hst]
    unfold syscall.handle_invocation
    rw [ct, bind_ok, hmi, bind_ok, hlk, bind_ok]
    try simp only
    rw [hc, bind_ok, hbuf, bind_ok, hex, bind_ok]
    try simp only
    rw [if_neg hl4, bind_ok]
    try simp only
    rw [di, bind_ok]
    simp [state, rs]
  have creg : obj.Tcb.reg st r s layout.reg.REPLY = ok (L.mem s (wa (wa r layout.tcb.REGS)
      (core.num.U64.wrapping_mul layout.reg.REPLY 8#u64))) := by
    unfold obj.Tcb.reg; simp only [lift, bind_ok, L.read_eq]
  unfold syscall.dispatch_syscall
  rw [ct, bind_ok, hcap, bind_ok, creg, bind_ok, if_pos rfl, hi, bind_ok]
  have ai : syscall.after_invocation st ar (L.wr sD (stA r) sched.TS_RUNNING) a (core.result.Result.Ok ()) =
      ok (true, L.wr sD (stA r) sched.TS_RUNNING, a) := by
    unfold syscall.after_invocation; rfl
  show (do let (_, s2, a2) ← syscall.after_invocation st ar (L.wr sD (stA r) sched.TS_RUNNING) a (core.result.Result.Ok ()); ok (s2, a2)) = ok (L.wr sD (stA r) sched.TS_RUNNING, a)
  rw [ai, bind_ok]
  first | done | rfl

end d

end Fl4ProofsA64.P1.W7.R.ST
