/-
P3 (AArch64): exact SetFlags word, release, and early reply.
[P] The release branch takes the architecture's local FPU-release
transition; the result in the other branch carries the input arch state.
-/
import Fl4ProofsA64.P3.TcbInvokeDispatchA
import Fl4ProofsA64.P3.EpFaultMoreA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64

noncomputable section

private theorem tcbFlagMaskA : fl4_abi.consts.tcb_flag.MASK = 3#u64 := by
  unfold fl4_abi.consts.tcb_flag.MASK fl4_abi.consts.tcb_flag.FPU_DISABLED
    fl4_abi.consts.tcb_flag.TRAP_SYSCALLS
  decide

/-- Both ABI bits, including TRAP_SYSCALLS, are in the concrete result word. -/
theorem tcbFlagsWord_eqA (old clear set : U64) :
    ((old &&& ~~~clear) ||| (set &&& fl4_abi.consts.tcb_flag.MASK)).bv =
      fl4TcbFlagsWord old.bv clear.bv set.bv := by
  rw [tcbFlagMaskA]
  simp only [UScalar.bv_and, UScalar.bv_or, UScalar.bv_not, fl4TcbFlagsWord]
  rfl

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

/-- The Call reply uses inline MR0, clears the badge and returns length one. -/
def tcbFlagReplyA (st : machine.Store S) [L : LawfulStore st] (s : S) (ct v : U64) : S :=
  L.wr (L.wr (L.wr s (Endp.regA ct layout.reg.X2) v) (Endp.regA ct layout.reg.BADGE) 0#u64)
    (Endp.regA ct layout.reg.MSG_INFO) 1#u64

private theorem flagReplyWords_eqA (s : S) (ct : U64) :
    tcb.reply_words st s ct 1#u64 =
      ok (L.wr (L.wr s (Endp.regA ct layout.reg.BADGE) 0#u64)
        (Endp.regA ct layout.reg.MSG_INFO) 1#u64) := by
  unfold tcb.reply_words
  rw [Endp.set_reg_eqA, bind_ok]
  simp only [msginfo.MessageInfo.new, bind_ok]
  change msg.set_msg_info st _ ct ⟨0#u64, 0#u64, 0#u64, 1#u64⟩ = _
  unfold msg.set_msg_info
  have hword : msginfo.MessageInfo.to_word ⟨0#u64, 0#u64, 0#u64, 1#u64⟩ = ok 1#u64 := by
    apply eq_of_spec_fd
    refine WP.spec_mono (Endp.to_word_specA 0#u64 1#u64 (by decide)) fun x hx => ?_
    apply UScalar.eq_of_val_eq
    simp only [messageInfoToData, BitVec.zero_and, BitVec.zero_shiftLeft, BitVec.zero_or] at hx
    exact congrArg BitVec.toNat hx
  rw [hword, bind_ok, Endp.set_reg_eqA]

private theorem flagReplyReg_eqA (s : S) (ct buf v : U64) :
    msg.set_mr st s ct buf 0#u64 v = ok (1#u64, L.wr s (Endp.regA ct layout.reg.X2) v) := by
  rw [Endp.set_mr_reg _ _ _ _ _ (by decide)]
  change ok (1#u64, L.wr s (Endp.regA ct (Endp.regIdxA (Endp.mrIdx 0))) v) = _
  have hr : Endp.regIdxA (Endp.mrIdx 0) = layout.reg.X2 := by
    unfold Endp.mrIdx Endp.regIdxA layout.reg.X2
    rfl
  rw [hr]

/-- An accepted SetFlags writes the exact shared flags word. Then it
releases FPU ownership if disabled and performs the caller's early return.
The final Running transition is the extracted scheduler operation. -/
theorem tcbSetFlags_exactA {s s1 : S} {a a' : A} {t clear set : U64} {ctx : tcb.Ctx}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ¬ ctx.length < 2#u64) (hr : tcb.restart_caller st s = ok s1)
    (hclear : tcb.arg st s ctx 0#u64 = ok clear)
    (hset : tcb.arg st s ctx 1#u64 = ok set)
    (harch : let new := (L.mem s1 (Endp.tTflA t) &&& ~~~clear) ||| (set &&& fl4_abi.consts.tcb_flag.MASK)
      (if (new &&& fl4_abi.consts.tcb_flag.FPU_DISABLED) != 0#u64 then ar.fpu_release a t else ok a) = ok a') :
    let new : U64 := ⟨fl4TcbFlagsWord (L.mem s1 (Endp.tTflA t)).bv clear.bv set.bv⟩
    let s2 := L.wr s1 (Endp.tTflA t) new
    tcb.decode st ar s a fl4_abi.label.TCBSetFlags t ctx = (do
      let s3 ← if ctx.call then do
          let _ ← msg.lookup_ipc_buffer st s2 true (L.curW s)
          ok (tcbFlagReplyA st s2 (L.curW s) new)
        else ok s2
      let s4 ← sched.set_thread_state st s3 (L.curW s) sched.TS_RUNNING
      ok (.Ok (), s4, a')) := by
  dsimp only
  rw [tcbSetFlags_programA hst]
  let new := (L.mem s1 (Endp.tTflA t) &&& ~~~clear) ||| (set &&& fl4_abi.consts.tcb_flag.MASK)
  have hn : new = ⟨fl4TcbFlagsWord (L.mem s1 (Endp.tTflA t)).bv clear.bv set.bv⟩ := by
    apply UScalar.eq_of_val_eq
    exact congrArg BitVec.toNat (tcbFlagsWord_eqA _ _ _)
  rw [← hn]
  unfold tcb.decode_set_flags
  simp only [if_neg hlen, cur_thread_ok, hclear, hset, bind_ok, hr,
    eq_of_spec_fd (Endp.tcb_flags_eqA _ _), lift,
    eq_of_spec_fd (obj.Tcb.set_flags.wr _ _ _)]
  change (if (new &&& fl4_abi.consts.tcb_flag.FPU_DISABLED) != 0#u64 then _ else _) = _
  have htail (arch : A) :
      (if ctx.call = true then do
        let buf ← msg.lookup_ipc_buffer st (L.wr s1 (Endp.tTflA t) new) true (L.curW s)
        let (len, s3) ← msg.set_mr st (L.wr s1 (Endp.tTflA t) new) (L.curW s) buf 0#u64 new
        let s4 ← tcb.reply_words st s3 (L.curW s) len
        let s5 ← sched.set_thread_state st s4 (L.curW s) sched.TS_RUNNING
        ok ((.Ok () : core.result.Result Unit error.Exc), s5, arch)
      else do
        let s3 ← sched.set_thread_state st (L.wr s1 (Endp.tTflA t) new) (L.curW s) sched.TS_RUNNING
        ok (.Ok (), s3, arch)) =
      (do
        let s3 ← if ctx.call then do
            let _ ← msg.lookup_ipc_buffer st (L.wr s1 (Endp.tTflA t) new) true (L.curW s)
            ok (tcbFlagReplyA st (L.wr s1 (Endp.tTflA t) new) (L.curW s) new)
          else ok (L.wr s1 (Endp.tTflA t) new)
        let s4 ← sched.set_thread_state st s3 (L.curW s) sched.TS_RUNNING
        ok (.Ok (), s4, arch)) := by
    cases ctx.call
    · simp only [Bool.false_eq_true, ite_false, bind_ok]
    · simp only [ite_true, Std.bind_assoc, bind_ok]
      apply congrArg (fun k => msg.lookup_ipc_buffer st (L.wr s1 (Endp.tTflA t) new)
        true (L.curW s) >>= k)
      funext buf
      rw [flagReplyReg_eqA]
      let payload := L.wr (L.wr s1 (Endp.tTflA t) new) (Endp.regA (L.curW s) layout.reg.X2) new
      change Aeneas.Std.bind (ok (1#u64, payload)) (fun r =>
        tcb.reply_words st r.2 (L.curW s) r.1 >>= fun s4 =>
          sched.set_thread_state st s4 (L.curW s) sched.TS_RUNNING >>= fun s5 =>
            ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s5, arch)) = _
      rw [bind_ok, flagReplyWords_eqA]
      change Aeneas.Std.bind
        (ok (L.wr (L.wr payload (Endp.regA (L.curW s) layout.reg.BADGE) 0#u64)
          (Endp.regA (L.curW s) layout.reg.MSG_INFO) 1#u64))
        (fun s4 => sched.set_thread_state st s4 (L.curW s) sched.TS_RUNNING >>= fun s5 =>
          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s5, arch)) = _
      rw [bind_ok] <;> rfl
  change (if (new &&& fl4_abi.consts.tcb_flag.FPU_DISABLED) != 0#u64
    then ar.fpu_release a t else ok a) = ok a' at harch
  by_cases h : ((new &&& fl4_abi.consts.tcb_flag.FPU_DISABLED) != 0#u64) = true
  · rw [if_pos h] at harch ⊢
    rw [harch, bind_ok]
    exact htail _
  · rw [if_neg h] at harch ⊢
    have ha : a' = a := (WP.spec_ok (p := fun x => x = a) a').1
      (harch ▸ (WP.spec_ok _).2 rfl)
    rw [ha]
    exact htail _

end
end
end Fl4ProofsA64.P3
