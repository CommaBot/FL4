/-
# P2 (AArch64): the UnknownSyscall fault message on the guarded store (`trap_extra_mrs`)

AArch64's own text (its `set_mrs_fault` UnknownSyscall arm differs from x86_64's: 12 registers, the fault's `w0`
as message word 12, then `trap_extra_mrs`), generic over any `GRd gS st R` / `GWr gS st W`:

* `faults.trap_extra_mrs_loop.guard`: the sender's registers `X8..X30`, `TPIDR_EL0` read, the receiver's buffer
  words 14..37 written;
* `faults.trap_extra_mrs.guard`: for a nonzero buffer at message length 13 (`TRAP_EXTRA_FIRST`), the sender's
  `FLAGS` read and, if it traps its syscalls, its `FAULT_W1` written (set to 1) before the loop;
* **`faults.set_mrs_fault.guardU`**: x86_64's statement (`P2/AccessFault.lean`) plus the sender's `FLAGS`
  (`hfl`) and the `FAULT_W1` write (`hw1`).

No premises.
-/
import Fl4ProofsA64.P2.AccessFaultU
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]

/-- `trap_extra_mrs`'s loop: the sender's extra registers read, buffer words 14..37 written. -/
theorem faults.trap_extra_mrs_loop.guard (s : S) (snd buf : U64) (i : Usize) (h0 : buf ≠ 0#u64)
    (hsr : Regs R snd) (hbw : BufW W buf) :
    faults.trap_extra_mrs_loop gS s snd buf i = faults.trap_extra_mrs_loop st s snd buf i := by
  unfold faults.trap_extra_mrs_loop
  refine loop_guard_congr (fun _ => True) (fun y => 24 - y.2.val) ?_ (s, i) trivial
  rintro ⟨s1, j⟩ -
  try dsimp only
  unfold faults.trap_extra_mrs_loop.body
  try dsimp only
  simp only [lift, bind_ok]
  refine ⟨?_, ?_⟩
  · split
    · rename_i hj
      have hj' : j.val < 24 := by rw [← trap_extra_msg_len]; simpa using hj
      have hl : j.val < faults.TRAP_EXTRA_MESSAGE.val.length := by
        rw [faults.TRAP_EXTRA_MESSAGE.property]; simpa using hj'
      rw [eq_ok_of_spec (Aeneas.Std.Array.index_usize_spec _ j hl)]
      simp only [bind_ok]
      rw [obj.Tcb.reg.guard snd s1 _ (hsr _ (trap_extra_regs_lt _ (List.getElem_mem _)))]
      refine bind_guard_congr rfl fun v _ => ?_
      rw [msg.buf_set.guard s1 buf _ v (hbw h0 _ (trap_extra_len j hj'))]
    · rfl
  · intro y hy
    split at hy
    · rename_i hj
      have hj' : j.val < 24 := by rw [← trap_extra_msg_len]; simpa using hj
      obtain ⟨r0, -, hy⟩ := bind_eq_ok hy
      obtain ⟨v, -, hy⟩ := bind_eq_ok hy
      obtain ⟨s2, -, hy⟩ := bind_eq_ok hy
      obtain ⟨j2, hj2, hy⟩ := bind_eq_ok hy
      cases ok_inj_ff hy
      refine ⟨trivial, ?_⟩
      obtain ⟨z, hz, hv⟩ := spec_ex_fd (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      rw [hz] at hj2
      cases ok_inj_ff hj2
      simp only
      scalar_tac
    · simp at hy

/-- **`trap_extra_mrs`**: the sender's `FLAGS` read, its `FAULT_W1` written, the extra registers copied. -/
theorem faults.trap_extra_mrs.guard (s : S) (snd buf n : U64)
    (hfl : R (core.num.U64.wrapping_add snd 3456#u64)) (hw1 : W (core.num.U64.wrapping_add snd 3392#u64))
    (hsr : Regs R snd) (hbw : BufW W buf) :
    faults.trap_extra_mrs gS s snd buf n = faults.trap_extra_mrs st s snd buf n := by
  unfold faults.trap_extra_mrs
  split
  · rfl
  rename_i hb0
  split
  · rfl
  rw [obj.Tcb.flags.guard snd s hfl]
  refine bind_guard_congr rfl fun i _ => ?_
  simp only [lift, bind_ok]
  split
  · rfl
  rw [obj.Tcb.set_fault_w1.guard snd s _ hw1]
  refine bind_guard_congr rfl fun s1 _ => ?_
  rw [faults.trap_extra_mrs_loop.guard s1 snd buf 0#usize hb0 hsr hbw]

/-- **The UnknownSyscall fault message** (`ty` read from the sender's `FAULT_TYPE`): x86_64's statement plus the
sender's `FLAGS` word (`hfl`) and its `FAULT_W1` written (`hw1`) by `trap_extra_mrs`. -/
theorem faults.set_mrs_fault.guardU {A : Type} (ar : machine.Arch A) (s : S) (a : A) (snd rcv buf : U64)
    (hty : L.mem s (faultA snd) = fl4_abi.consts.fault.UnknownSyscall)
    (hf0 : R (core.num.U64.wrapping_add snd 3376#u64)) (hf1 : R (core.num.U64.wrapping_add snd 3384#u64))
    (hf2 : R (core.num.U64.wrapping_add snd 3392#u64)) (hf3 : R (core.num.U64.wrapping_add snd 3400#u64))
    (hfl : R (core.num.U64.wrapping_add snd 3456#u64)) (hw1 : W (core.num.U64.wrapping_add snd 3392#u64))
    (hsr : Regs R snd) (hrw : Regs W rcv) (hbw : BufW W buf) :
    faults.set_mrs_fault gS ar s a snd rcv buf = faults.set_mrs_fault st ar s a snd rcv buf := by
  unfold faults.set_mrs_fault
  rw [obj.Tcb.fault_type.guard snd s hf0, fault_type_ok, hty]
  simp only [bind_ok]
  rw [obj.Tcb.fault_w0.guard snd s hf1, obj.Tcb.fault_w1.guard snd s hf2, obj.Tcb.fault_w2.guard snd s hf3,
    obj.Tcb.reg.guard snd s _ (hsr _ (by simp [layout.reg.FAULT_IP]))]
  simp only [us_ne_cap, ↓reduceIte, lift, bind_ok]
  rw [faults.copy_mrs_fault.guard s snd rcv _ buf syscall_message_lt syscall_message_len hsr hrw hbw]
  simp only [msg.set_mr.guard (gS := gS) (st := st) _ rcv buf 12#u64 _ (by simp) hrw hbw,
    faults.trap_extra_mrs.guard (gS := gS) (st := st) _ snd buf _ hfl hw1 hsr hbw]

end

end Fl4ProofsA64.P2.PathObl
