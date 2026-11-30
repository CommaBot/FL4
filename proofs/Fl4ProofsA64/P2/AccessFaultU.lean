-- GENERATED from Fl4Proofs/P2/AccessFault.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: guarded-store lemmas for the fault message of the fault fast path

For the per-path obligation of `P2/PathObl.lean`, stated at each callee's
entry state with address-only hypotheses (they hold at every later state):

* `faults.set_fault.guardU`: an UnknownSyscall fault writes the thread's
  four fault words;
* `msg.buf_set.guard`, `msg.set_mr.guard`: a message register (receiver's
  register, or an IPC-buffer word below 128);
* `faults.copy_mrs_fault_loop0.guard`, `loop1.guard`, `copy_mrs_fault.guard`:
  reads of the sender's registers named by the list, writes of the
  receiver's message registers and buffer words;
* `faults.set_mrs_fault.guardU`: the UnknownSyscall message (sender's fault
  words and registers read, receiver's registers and buffer written).

Generic over the Arch instance. No premises.

AArch64 copy (P2-A64S, `P2/AccessFaultU.lean`): the register / buffer copies only; a declaration marked
`-- a64: dropped` is AArch64's elsewhere (`P2/AccessReplyU.lean`, `P2/AccessFault.lean`) or differs
(`set_mrs_fault.guardU`: `P2/AccessTrapMrs.lean`; `xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessReplyU  -- a64: x86_64 P2.AccessTail
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W] [L : LawfulStore st]

-- a64: dropped Regs (AArch64 body differs)

-- a64: dropped BufW (AArch64 body differs)

theorem regs_of {P : U64 → Prop} {t : U64} (hT : TcbAddr t)
    (h : ∀ K : U64, 256 ≤ K.val → K.val < 3328 → P (core.num.U64.wrapping_add t K)) : Regs P t := by
  intro r hr
  obtain ⟨K, hK, e⟩ := regA_eq hT hr
  rw [e]; exact h K (by omega) (by omega)

-- a64: dropped faults.set_fault.guardU (AArch64 body differs)

theorem msg.buf_set.guard (s : S) (buf i v : U64)
    (h : W (core.num.U64.wrapping_add buf (core.num.U64.wrapping_mul i 8#u64))) :
    msg.buf_set gS s buf i v = msg.buf_set st s buf i v := by
  unfold msg.buf_set
  simp only [lift, bind_ok]
  exact gst_write h

theorem msg.set_mr.guard (s : S) (t buf i v : U64) (hi : i.val < 127) (hrw : Regs W t) (hbw : BufW W buf) :
    msg.set_mr gS s t buf i v = msg.set_mr st s t buf i v := by
  unfold msg.set_mr
  split
  · refine bind_guard_congr rfl fun rg hrg => ?_
    rw [obj.Tcb.set_reg.guard t s rg v (hrw rg (post_of_ok (msg.msg_register.lt _) hrg))]
  · split
    · rename_i h0
      simp only [lift, bind_ok]
      have hix : (core.num.U64.wrapping_add i 1#u64).val < 128 := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      rw [msg.buf_set.guard s buf _ v (hbw (by simpa using h0) _ hix)]
    · rfl

theorem faults.copy_mrs_fault_loop0.guard (s : S) (snd rcv : U64) (regs : Slice U64) (i : Usize)
    (hreg : ∀ r ∈ regs.val, r.val < 384) (hsr : Regs R snd) (hrw : Regs W rcv) :
    faults.copy_mrs_fault_loop0 gS s snd rcv regs i =
      faults.copy_mrs_fault_loop0 st s snd rcv regs i := by
  unfold faults.copy_mrs_fault_loop0
  refine loop_guard_congr (fun _ => True) (fun y => (Slice.len regs).val - y.2.val) ?_ (s, i) trivial
  rintro ⟨s1, j⟩ -
  try dsimp only
  unfold faults.copy_mrs_fault_loop0.body
  try dsimp only
  refine ⟨?_, ?_⟩
  · split
    · rename_i hj
      have hj' : j.val < regs.length := by simpa using hj
      simp only [lift, bind_ok]
      split
      · rw [eq_ok_of_spec (Slice.index_usize_spec regs j hj')]
        simp only [bind_ok]
        rw [obj.Tcb.reg.guard snd s1 _ (hsr _ (hreg _ (List.getElem_mem _)))]
        refine bind_guard_congr rfl fun v _ => ?_
        refine bind_guard_congr rfl fun rg hrg => ?_
        rw [obj.Tcb.set_reg.guard rcv s1 rg v (hrw rg (post_of_ok (msg.msg_register.lt _) hrg))]
      · rfl
    · rfl
  · intro y hy
    split at hy
    · rename_i hj
      have hj' : j.val < regs.length := by simpa using hj
      simp only [lift, bind_ok] at hy
      split at hy
      · obtain ⟨r0, -, hy⟩ := bind_eq_ok hy
        obtain ⟨v, -, hy⟩ := bind_eq_ok hy
        obtain ⟨rg, -, hy⟩ := bind_eq_ok hy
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
    · simp at hy

theorem faults.copy_mrs_fault_loop1.guard (s : S) (snd : U64) (regs : Slice U64) (buf : U64) (i : Usize)
    (hreg : ∀ r ∈ regs.val, r.val < 384) (hl : (Slice.len regs).val < 127) (h0 : buf ≠ 0#u64)
    (hsr : Regs R snd) (hbw : BufW W buf) :
    faults.copy_mrs_fault_loop1 gS s snd regs buf i =
      faults.copy_mrs_fault_loop1 st s snd regs buf i := by
  unfold faults.copy_mrs_fault_loop1
  refine loop_guard_congr (fun _ => True) (fun y => (Slice.len regs).val - y.2.val) ?_ (s, i) trivial
  rintro ⟨s1, j⟩ -
  try dsimp only
  unfold faults.copy_mrs_fault_loop1.body
  try dsimp only
  refine ⟨?_, ?_⟩
  · split
    · rename_i hj
      have hj' : j.val < regs.length := by simpa using hj
      have hj'' : j.val < (Slice.len regs).val := by simpa using hj
      rw [eq_ok_of_spec (Slice.index_usize_spec regs j hj')]
      simp only [bind_ok]
      rw [obj.Tcb.reg.guard snd s1 _ (hsr _ (hreg _ (List.getElem_mem _)))]
      refine bind_guard_congr rfl fun v _ => ?_
      simp only [lift, bind_ok]
      have hc : (UScalar.cast .U64 j).val = j.val := by
        have : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := by
          rcases System.Platform.numBits_eq with e | e <;> simp [e]
        have := j.hBounds
        simp only [UScalar.cast_val_eq, UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (by simp [Usize.size] at *; omega)
      have hix : (core.num.U64.wrapping_add (UScalar.cast .U64 j) 1#u64).val < 128 := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, hc]; omega
      rw [msg.buf_set.guard s1 buf _ v (hbw h0 _ hix)]
    · rfl
  · intro y hy
    split at hy
    · rename_i hj
      obtain ⟨r0, -, hy⟩ := bind_eq_ok hy
      obtain ⟨v, -, hy⟩ := bind_eq_ok hy
      simp only [lift, bind_ok] at hy
      obtain ⟨s2, -, hy⟩ := bind_eq_ok hy
      obtain ⟨j2, hj2, hy⟩ := bind_eq_ok hy
      cases ok_inj_ff hy
      refine ⟨trivial, ?_⟩
      have hj'' : j.val < (Slice.len regs).val := by simpa using hj
      obtain ⟨z, hz, hv⟩ := spec_ex_fd (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      rw [hz] at hj2
      cases ok_inj_ff hj2
      simp only
      scalar_tac
    · simp at hy

theorem faults.copy_mrs_fault.guard (s : S) (snd rcv : U64) (regs : Slice U64) (buf : U64)
    (hreg : ∀ r ∈ regs.val, r.val < 384) (hl : (Slice.len regs).val < 127)
    (hsr : Regs R snd) (hrw : Regs W rcv) (hbw : BufW W buf) :
    faults.copy_mrs_fault gS s snd rcv regs buf =
      faults.copy_mrs_fault st s snd rcv regs buf := by
  unfold faults.copy_mrs_fault
  rw [faults.copy_mrs_fault_loop0.guard s snd rcv regs _ hreg hsr hrw]
  refine bind_guard_congr rfl fun p _ => ?_
  obtain ⟨s1, i⟩ := p
  simp only [Aeneas.Std.uncurry_apply_pair]
  split
  · rename_i hne
    exact faults.copy_mrs_fault_loop1.guard s1 snd regs buf i hreg hl (by simpa using hne) hsr hbw
  · rfl

-- a64: dropped syscall_message_lt (AArch64 body differs)

-- a64: dropped syscall_message_len (AArch64 body differs)

-- a64: dropped faults.set_mrs_fault.guardU (AArch64 body differs)

end

end Fl4ProofsA64.P2.PathObl
