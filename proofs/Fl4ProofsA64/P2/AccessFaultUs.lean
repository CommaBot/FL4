/-
# P2 (AArch64): the trap arm's fault fast path to the handler running (UnknownSyscall)

AArch64's own text, the UnknownSyscall twin of `faultTail2G.guard_vm` (`P2/AccessVmF.lean`):

* **`faultTail2G.guard_us`**: `faultTail2G` on `gS` for an UnknownSyscall fault, to the handler `Running`
  (`faultTail2G_eq` on the guarded store): the handler's buffer lookup, the fault message
  (`faults.set_mrs_fault.guardU`, `P2/AccessTrapMrs.lean`: the sender's fault words, `FAULT_IP`, registers and
  `FLAGS` read, its `FAULT_W1` written; the handler's registers and buffer written), `MSG_INFO`, `BADGE`, the reply
  object's `TCB`, the two threads' `STATE` words and the sender's `REPLY_OBJ`.

No premises.
-/
import Fl4ProofsA64.P2.AccessTrapMrs
import Fl4ProofsA64.P2.AccessVmF
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)

/-- **`faultTail2G` on `gS` for an UnknownSyscall fault, to the handler `Running`**. -/
theorem faultTail2G.guard_us (X : S) (a : A) (t : obj.Tcb) (ty dest r badge : U64)
    {rb sent : U64} {S6 S7 S8 : S} {mi : msginfo.MessageInfo}
    (hbuf : msg.lookup_ipc_buffer st X true dest = ok rb)
    (hmrs : faults.set_mrs_fault st ar X a t dest rb = ok (sent, S6))
    (hmi : msginfo.MessageInfo.new ty 0#u64 0#u64 sent = ok mi)
    (hS7 : msg.set_msg_info st S6 dest mi = ok S7)
    (hS8 : obj.Tcb.set_reg st dest S7 layout.reg.BADGE badge = ok S8)
    (hib : R (core.num.U64.wrapping_add dest 3512#u64))
    (hbs : ∀ sl, obj.Tcb.slot dest layout.tcb.SLOT_BUFFER = ok sl → R sl ∧ R (core.num.U64.wrapping_add sl 8#u64))
    (hty : L.mem X (faultA t) = fl4_abi.consts.fault.UnknownSyscall)
    (r0 : R (core.num.U64.wrapping_add t 3376#u64)) (r1 : R (core.num.U64.wrapping_add t 3384#u64))
    (r2 : R (core.num.U64.wrapping_add t 3392#u64)) (r3 : R (core.num.U64.wrapping_add t 3400#u64))
    (hfl : R (core.num.U64.wrapping_add t 3456#u64)) (hw1 : W (core.num.U64.wrapping_add t 3392#u64))
    (hsr : Regs R t) (hrw : Regs W dest) (hbw : BufW W rb)
    (hmw : W (regA dest layout.reg.MSG_INFO)) (hbd : W (regA dest layout.reg.BADGE))
    (hrt : W (core.num.U64.wrapping_add r layout.reply.TCB))
    (hsd : ∀ v, (v = sched.TS_INACTIVE ∨ v = sched.TS_RUNNING) → SWr gS st dest v)
    (hst : SWr gS st t sched.TS_BLOCKED_ON_REPLY)
    (hrp : W (core.num.U64.wrapping_add t 3360#u64)) :
    faultTail2G gS ar X a t ty dest r badge =
      faultTail3 gS ar (L.wr (fS13 (L := L) (fS10 (L := L) S8 dest r) t r) (stA dest) sched.TS_RUNNING) a dest := by
  have eR : ∀ Y v, obj.Reply.set_tcb gS r Y v = ok (L.wr Y (rTcbA r) v) := fun Y v => by
    rw [obj.Reply.set_tcb.guard (gS := gS) r Y v hrt]; exact eq_of_spec_fd (obj.Reply.set_tcb.spec (L := L) Y r v)
  have eSi : ∀ Y, obj.Tcb.set_state gS dest Y sched.TS_INACTIVE = ok (L.wr Y (stA dest) sched.TS_INACTIVE) :=
    fun Y => by
      rw [obj.Tcb.set_state.guardV dest Y _ (hsd _ (Or.inl rfl))]
      exact eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) Y dest _)
  have eSr : ∀ Y, obj.Tcb.set_state gS dest Y sched.TS_RUNNING = ok (L.wr Y (stA dest) sched.TS_RUNNING) :=
    fun Y => by
      rw [obj.Tcb.set_state.guardV dest Y _ (hsd _ (Or.inr rfl))]
      exact eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) Y dest _)
  have eSt : ∀ Y, obj.Tcb.set_state gS t Y sched.TS_BLOCKED_ON_REPLY =
      ok (L.wr Y (stA t) sched.TS_BLOCKED_ON_REPLY) := fun Y => by
    rw [obj.Tcb.set_state.guardV t Y _ hst]; exact eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) Y t _)
  have eRo : ∀ Y v, obj.Tcb.set_reply_obj gS t Y v = ok (L.wr Y (replyA t) v) := fun Y v => by
    rw [obj.Tcb.set_reply_obj.guard (gS := gS) t Y v hrp]
    exact eq_of_spec_fd (obj.Tcb.set_reply_obj.wr (L := L) Y t v)
  unfold faultTail2G
  rw [msg.lookup_ipc_buffer.guard (gS := gS) X true dest hib hbs, hbuf, bind_ok,
    faults.set_mrs_fault.guardU (gS := gS) ar X a t dest rb hty r0 r1 r2 r3 hfl hw1 hsr hrw hbw, hmrs]
  simp only [bind_ok, uncurry_apply_pair]
  rw [hmi, bind_ok, msg.set_msg_info.guard (gS := gS) S6 dest mi hmw, hS7, bind_ok,
    obj.Tcb.set_reg.guard (gS := gS) dest S7 _ _ hbd, hS8, bind_ok]
  simp only [eR, eSi, eSr, eSt, eRo, bind_ok]
  unfold faultTail3 fS13 fS10; rfl

end

end Fl4ProofsA64.P2.PathObl
