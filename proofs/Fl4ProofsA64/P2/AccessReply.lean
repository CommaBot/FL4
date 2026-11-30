-- GENERATED from Fl4Proofs/P2/AccessReply.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: guarded-store lemmas for the reply half of the ReplyRecv fast path

For the per-path obligation of `P2/PathObl.lean`, stated at each callee's
entry state with address-only hypotheses (they hold at every later state):

* `faults.copy_mrs_fault_reply_loop0.guard`, `loop1.guard`,
  `faults.copy_mrs_fault_reply.guard`: reads of the sender's message
  registers, `IPC_BUFFER` word, buffer slot and buffer words; writes of the
  receiver's registers named by the list;
* `faults.handle_fault_reply.guardU`: the reply to an UnknownSyscall fault
  (the sender's `MSG_INFO`, the receiver's `FAULT_TYPE`, then the copy);
* `obj.Reply.next.guard`, `prev`, `next_is_head`, `set_prev`, `set_next`;
* `ipc.reply_unlink.guard`, `ipc.reply_remove.guardZ`: removing a reply
  object with no neighbours (`NEXT` and `PREV` 0 up to the head bit, as
  fl4-sync's `local_syscall` checks): its `PREV` / `NEXT` / `TCB` words and
  the thread's `set_thread_state`;
* `faults.clear_fault.guard`: the `FAULT_TYPE` word.

Generic over the Arch instance. No premises.

AArch64 copy: the `copy_mrs_fault_reply` / `handle_fault_reply` lemmas are left out (their
AArch64 bodies differ: `SYSCALL_MESSAGE`, `msg_register`, the loop bodies).
-/
import Fl4ProofsA64.P2.AccessTail  -- a64: x86_64 P2.AccessFault
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W] [L : LawfulStore st]

theorem usize_cast_val (j : Usize) : (UScalar.cast .U64 j).val = j.val := by
  have : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := by
    rcases System.Platform.numBits_eq with e | e <;> simp [e]
  have := j.hBounds
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by simp [Usize.size] at *; omega)

-- a64: dropped faults.copy_mrs_fault_reply_loop0.guard (AArch64 body differs)

-- a64: dropped faults.copy_mrs_fault_reply_loop1.guard (AArch64 body differs)

-- a64: dropped RdBuf (AArch64 body differs)

-- a64: dropped faults.copy_mrs_fault_reply.guard (AArch64 body differs)

-- a64: dropped faults.handle_fault_reply.guardU (AArch64 body differs)

/-! ## Reply objects -/

theorem obj.Reply.next.guard (s : S) (r : U64) (h : R (rNextA r)) :
    obj.Reply.next gS r s = obj.Reply.next st r s := by
  unfold obj.Reply.next; rw [obj.Reply.next_raw.guard r s h]

theorem obj.Reply.prev.guard (s : S) (r : U64) (h : R (rPrevA r)) :
    obj.Reply.prev gS r s = obj.Reply.prev st r s := by
  unfold obj.Reply.prev; rw [obj.Reply.prev_raw.guard r s h]

theorem obj.Reply.next_is_head.guard (s : S) (r : U64) (h : R (rNextA r)) :
    obj.Reply.next_is_head gS r s = obj.Reply.next_is_head st r s := by
  unfold obj.Reply.next_is_head; rw [obj.Reply.next_raw.guard r s h]

theorem obj.Reply.set_prev.guard (s : S) (r v : U64) (h : W (rPrevA r)) :
    obj.Reply.set_prev gS r s v = obj.Reply.set_prev st r s v := by
  unfold obj.Reply.set_prev; simp only [lift, bind_ok]; rw [obj.Reply.set_prev_raw.guard r s _ h]

theorem obj.Reply.set_next.guard (s : S) (r v : U64) (b : Bool) (h : W (rNextA r)) :
    obj.Reply.set_next gS r s v b = obj.Reply.set_next st r s v b := by
  unfold obj.Reply.set_next; simp only [lift, bind_ok]
  split <;> rw [obj.Reply.set_next_raw.guard r s _ h]

theorem reply_next_ok (s : S) (r : U64) : obj.Reply.next st r s = ok (L.mem s (rNextA r) &&& ~~~1#u64) := by
  unfold obj.Reply.next obj.Reply.next_raw rNextA; simp only [lift, bind_ok, L.read_eq]

theorem reply_prev_ok (s : S) (r : U64) : obj.Reply.prev st r s = ok (L.mem s (rPrevA r) &&& ~~~1#u64) := by
  unfold obj.Reply.prev obj.Reply.prev_raw rPrevA; simp only [lift, bind_ok, L.read_eq]

theorem ipc.reply_unlink.guardV (s : S) (r t : U64) (hn : NodeSt (L := L) R W s) (hrt : W (rTcbA r))
    (hw : SWr gS st t sched.TS_INACTIVE) (h1 : R (stA t)) (h2 : R (scA t))
    (aT : Aligned (rTcbA r)) (aS : Aligned (stA t))
    (h3 : ∀ X : S, WritesIn st s X (fun b => b = rTcbA r ∨ b = stA t) → R (maxA (L.mem X (scA t))))
    (h4 : R (inqA t)) :
    ipc.reply_unlink gS s r t = ipc.reply_unlink st s r t := by
  unfold ipc.reply_unlink
  rw [obj.Reply.set_tcb.guard r s _ hrt]
  refine bind_guard_congr rfl fun s1 hs1 => ?_
  have e : s1 = L.wr s (rTcbA r) 0#u64 := by
    unfold obj.Reply.set_tcb at hs1; simp only [lift, bind_ok, L.write_eq] at hs1
    exact (ok_inj_ff hs1).symm
  subst e
  exact sched.set_thread_state.guardV _ t _ hn.wr hw h1 h2
    (h3 _ ((writesIn_wr aT).trans (writesIn_wr aS))) h4

/-- **`reply_remove` of a reply object with no neighbours** (`NEXT` and
`PREV` are 0 up to the head bit). -/
theorem ipc.reply_remove.guardZV {A : Type} (ar : machine.Arch A) (s : S) (a : A) (r t : U64)
    (hz : L.mem s (rNextA r) &&& ~~~1#u64 = 0#u64 ∧ L.mem s (rPrevA r) &&& ~~~1#u64 = 0#u64)
    (hrn : R (rNextA r)) (hrp : R (rPrevA r)) (hwn : W (rNextA r)) (hwp : W (rPrevA r))
    (hn : NodeSt (L := L) R W s) (hrt : W (rTcbA r))
    (hw : SWr gS st t sched.TS_INACTIVE) (h1 : R (stA t)) (h2 : R (scA t))
    (aP : Aligned (rPrevA r)) (aN : Aligned (rNextA r)) (aT : Aligned (rTcbA r)) (aS : Aligned (stA t))
    (h3 : ∀ X : S, WritesIn st s X (fun b => b = rPrevA r ∨ b = rNextA r ∨ b = rTcbA r ∨ b = stA t) →
      R (maxA (L.mem X (scA t))))
    (h4 : R (inqA t)) :
    ipc.reply_remove gS ar s a r t = ipc.reply_remove st ar s a r t := by
  unfold ipc.reply_remove
  rw [obj.Reply.next.guard s r hrn, obj.Reply.prev.guard s r hrp, reply_next_ok, reply_prev_ok, hz.1, hz.2]
  simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [obj.Reply.set_prev.guard s r _ hwp]
  refine bind_guard_congr rfl fun s3 hs3 => ?_
  rw [obj.Reply.set_next.guard s3 r _ _ hwn]
  refine bind_guard_congr rfl fun s4 hs4 => ?_
  have hn4 : NodeSt (L := L) R W s4 := by
    unfold obj.Reply.set_prev obj.Reply.set_prev_raw at hs3
    simp only [lift, bind_ok, L.write_eq] at hs3
    cases ok_inj_ff hs3
    unfold obj.Reply.set_next obj.Reply.set_next_raw at hs4
    simp only [lift, bind_ok, L.write_eq, Bool.false_eq_true, ↓reduceIte] at hs4
    cases ok_inj_ff hs4
    exact hn.wr.wr
  have hw4 : WritesIn st s s4 (fun b => b = rPrevA r ∨ b = rNextA r) := by
    unfold obj.Reply.set_prev obj.Reply.set_prev_raw at hs3
    simp only [lift, bind_ok, L.write_eq] at hs3
    cases ok_inj_ff hs3
    unfold obj.Reply.set_next obj.Reply.set_next_raw at hs4
    simp only [lift, bind_ok, L.write_eq, Bool.false_eq_true, ↓reduceIte] at hs4
    cases ok_inj_ff hs4
    exact (writesIn_wr aP).trans (writesIn_wr aN)
  rw [ipc.reply_unlink.guardV s4 r t hn4 hrt hw h1 h2 aT aS (fun X hX => h3 X ((hw4.trans hX).mono fun b hb => by
    rcases hb with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h)))) h4]

theorem ipc.reply_unlink.guard (s : S) (r t : U64) (hn : NodeSt (L := L) R W s) (hrt : W (rTcbA r))
    (hw : W (stA t)) (h1 : R (stA t)) (h2 : R (scA t))
    (aT : Aligned (rTcbA r)) (aS : Aligned (stA t))
    (h3 : ∀ X : S, WritesIn st s X (fun b => b = rTcbA r ∨ b = stA t) → R (maxA (L.mem X (scA t))))
    (h4 : R (inqA t)) :
    ipc.reply_unlink gS s r t = ipc.reply_unlink st s r t :=
  ipc.reply_unlink.guardV s r t hn hrt (SWr.of_W hw) h1 h2 aT aS h3 h4

theorem ipc.reply_remove.guardZ {A : Type} (ar : machine.Arch A) (s : S) (a : A) (r t : U64)
    (hz : L.mem s (rNextA r) &&& ~~~1#u64 = 0#u64 ∧ L.mem s (rPrevA r) &&& ~~~1#u64 = 0#u64)
    (hrn : R (rNextA r)) (hrp : R (rPrevA r)) (hwn : W (rNextA r)) (hwp : W (rPrevA r))
    (hn : NodeSt (L := L) R W s) (hrt : W (rTcbA r))
    (hw : W (stA t)) (h1 : R (stA t)) (h2 : R (scA t))
    (aP : Aligned (rPrevA r)) (aN : Aligned (rNextA r)) (aT : Aligned (rTcbA r)) (aS : Aligned (stA t))
    (h3 : ∀ X : S, WritesIn st s X (fun b => b = rPrevA r ∨ b = rNextA r ∨ b = rTcbA r ∨ b = stA t) →
      R (maxA (L.mem X (scA t))))
    (h4 : R (inqA t)) :
    ipc.reply_remove gS ar s a r t = ipc.reply_remove st ar s a r t :=
  ipc.reply_remove.guardZV ar s a r t hz hrn hrp hwn hwp hn hrt (SWr.of_W hw) h1 h2 aP aN aT aS h3 h4

theorem faults.clear_fault.guard (s : S) (t : U64) (h : W (core.num.U64.wrapping_add t 3376#u64)) :
    faults.clear_fault gS s t = faults.clear_fault st s t := by
  unfold faults.clear_fault
  exact obj.Tcb.set_fault_type.guard t s _ h

end

end Fl4ProofsA64.P2.PathObl
