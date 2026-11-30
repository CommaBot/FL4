/-
# P2 (AArch64): guarded-store lemmas for the UnknownSyscall fault reply (`trap_extra_reply`)

AArch64's own text: the reply-copy lemmas x86_64's `P2/AccessReply.lean` has and the generated AArch64
`P2/AccessReply.lean` leaves out (the AArch64 bodies differ). Stated at each callee's entry state with
address-only hypotheses, generic over any `GRd gS st R` / `GWr gS st W`:

* `Regs P t` (every register word of `t`, `t + 256 + 8 r` for `r < 384`), `BufW P buf` (the 128 words of a
  nonzero buffer), `RdBuf R t` (the words `lookup_ipc_buffer t` reads: `IPC_BUFFER` and the buffer slot): x86_64's
  definitions (`P2/AccessFault.lean`, `P2/AccessReply.lean`), the same statements;
* `msg.buf_get.guard`; `regs.sanitise_for_tcb.guard` (AArch64: reads the thread's `VCPU` word, offset 3664, to
  sanitise `SPSR_EL1`);
* `faults.copy_mrs_fault_reply_loop0.guard`, `loop1.guard`, `faults.copy_mrs_fault_reply.guard`: x86_64's, plus
  the receiver's `VCPU` word (`hvc`: both loops sanitise through `sanitise_for_tcb`);
* `faults.trap_extra_reply_loop.guard`, **`faults.trap_extra_reply.guard`** (AArch64 only): a full-length reply
  (`len ≥ TRAP_FULL_LENGTH`) to a trapped syscall (the receiver's `FAULT_W1` nonzero) copies the sender's buffer
  words 14..37 into the receiver's `X8..X30`, `TPIDR_EL0`;
* **`faults.handle_fault_reply.guardU`**: the reply to an UnknownSyscall fault: the sender's `MSG_INFO`, the
  receiver's `FAULT_TYPE`, then `copy_mrs_fault_reply` and `trap_extra_reply` (whose entry state is the copy's end,
  `faults.copy_mrs_fault_reply.rg`: only the receiver's registers written, so `hbw` covers it).

No premises.
-/
import Fl4ProofsA64.P2.AccessVmRR
import Fl4ProofsA64.P1.QueueIpcFoot
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

/-- Every register word of `t` (x86_64 `P2/AccessFault.lean`). -/
def Regs (P : U64 → Prop) (t : U64) : Prop := ∀ r : U64, r.val < 384 → P (regA t r)

/-- The 128 words of a nonzero buffer (x86_64 `P2/AccessFault.lean`). -/
def BufW (P : U64 → Prop) (buf : U64) : Prop :=
  buf ≠ 0#u64 → ∀ i : U64, i.val < 128 → P (core.num.U64.wrapping_add buf (core.num.U64.wrapping_mul i 8#u64))

/-- The words `lookup_ipc_buffer t` reads: `IPC_BUFFER` and the buffer slot (x86_64 `P2/AccessReply.lean`). -/
def RdBuf (R : U64 → Prop) (t : U64) : Prop :=
  ∃ sl, obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok sl ∧ R (core.num.U64.wrapping_add t 3512#u64) ∧ R sl ∧
    R (core.num.U64.wrapping_add sl 8#u64)

theorem syscall_message_lt : ∀ r ∈ (Array.to_slice faults.SYSCALL_MESSAGE).val, r.val < 384 := by
  simp [faults.SYSCALL_MESSAGE, Aeneas.Std.Array.make, Aeneas.Std.Array.to_slice, layout.reg.X0, layout.reg.X1,
    layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5, layout.reg.X6, layout.reg.X7, layout.reg.FAULT_IP,
    layout.reg.SP_EL0, layout.reg.ELR_EL1, layout.reg.SPSR_EL1]

theorem syscall_message_len : (Slice.len (Array.to_slice faults.SYSCALL_MESSAGE)).val < 127 := by
  simp [faults.SYSCALL_MESSAGE, Aeneas.Std.Array.make, Aeneas.Std.Array.to_slice]

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]

theorem msg.buf_get.guard (s : S) (buf i : U64)
    (h : R (core.num.U64.wrapping_add buf (core.num.U64.wrapping_mul i 8#u64))) :
    msg.buf_get gS s buf i = msg.buf_get st s buf i := by
  unfold msg.buf_get
  simp only [lift, bind_ok]
  exact gst_read_of h rfl

/-- `sanitise_for_tcb t r v` reads `t`'s `VCPU` word (only for `SPSR_EL1`). -/
theorem regs.sanitise_for_tcb.guard (s : S) (t r v : U64) (h : R (core.num.U64.wrapping_add t 3664#u64)) :
    regs.sanitise_for_tcb gS s t r v = regs.sanitise_for_tcb st s t r v := by
  unfold regs.sanitise_for_tcb
  split
  · rw [vcpu.bound.guard s t h]
  · rfl

theorem faults.copy_mrs_fault_reply_loop0.guard (s : S) (snd rcv : U64) (regs : Slice U64) (n i : Usize)
    (hreg : ∀ r ∈ regs.val, r.val < 384) (hsr : Regs R snd) (hrw : Regs W rcv)
    (hvc : R (core.num.U64.wrapping_add rcv 3664#u64)) :
    faults.copy_mrs_fault_reply_loop0 gS s snd rcv regs n i =
      faults.copy_mrs_fault_reply_loop0 st s snd rcv regs n i := by
  unfold faults.copy_mrs_fault_reply_loop0
  refine loop_guard_congr (fun _ => True) (fun y => (Slice.len regs).val - y.2.val) ?_ (s, i) trivial
  rintro ⟨s1, j⟩ -
  try dsimp only
  unfold faults.copy_mrs_fault_reply_loop0.body
  try dsimp only
  refine ⟨?_, ?_⟩
  · split
    · split
      · rename_i _ hj
        have hj' : j.val < regs.length := by simpa using hj
        simp only [lift, bind_ok]
        split
        · rw [eq_ok_of_spec (Slice.index_usize_spec regs j hj')]
          simp only [bind_ok]
          refine bind_guard_congr rfl fun rg hrg => ?_
          rw [obj.Tcb.reg.guard snd s1 _ (hsr rg (post_of_ok (msg.msg_register.lt _) hrg))]
          refine bind_guard_congr rfl fun v _ => ?_
          rw [Fl4ProofsA64.P2.PathObl.regs.sanitise_for_tcb.guard s1 rcv _ v hvc]
          refine bind_guard_congr rfl fun v' _ => ?_
          rw [obj.Tcb.set_reg.guard rcv s1 _ v' (hrw _ (hreg _ (List.getElem_mem _)))]
        · rfl
      · rfl
    · rfl
  · intro y hy
    split at hy
    · split at hy
      · rename_i _ hj
        have hj'' : j.val < (Slice.len regs).val := by simpa using hj
        simp only [lift, bind_ok] at hy
        split at hy
        · obtain ⟨r0, -, hy⟩ := bind_eq_ok hy
          obtain ⟨rg, -, hy⟩ := bind_eq_ok hy
          obtain ⟨v, -, hy⟩ := bind_eq_ok hy
          obtain ⟨v', -, hy⟩ := bind_eq_ok hy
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
    · simp at hy

theorem faults.copy_mrs_fault_reply_loop1.guard (s : S) (rcv : U64) (regs : Slice U64) (n i : Usize)
    (buf : U64) (hreg : ∀ r ∈ regs.val, r.val < 384) (hl : (Slice.len regs).val < 127) (h0 : buf ≠ 0#u64)
    (hbr : BufW R buf) (hrw : Regs W rcv) (hvc : R (core.num.U64.wrapping_add rcv 3664#u64)) :
    faults.copy_mrs_fault_reply_loop1 gS s rcv regs n i buf =
      faults.copy_mrs_fault_reply_loop1 st s rcv regs n i buf := by
  unfold faults.copy_mrs_fault_reply_loop1
  refine loop_guard_congr (fun _ => True) (fun y => (Slice.len regs).val - y.2.val) ?_ (s, i) trivial
  rintro ⟨s1, j⟩ -
  try dsimp only
  unfold faults.copy_mrs_fault_reply_loop1.body
  try dsimp only
  refine ⟨?_, ?_⟩
  · split
    · split
      · rename_i _ hj
        have hj' : j.val < regs.length := by simpa using hj
        have hj'' : j.val < (Slice.len regs).val := by simpa using hj
        rw [eq_ok_of_spec (Slice.index_usize_spec regs j hj')]
        simp only [bind_ok, lift]
        have hix : (core.num.U64.wrapping_add (UScalar.cast .U64 j) 1#u64).val < 128 := by
          simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, usize_cast_val]; omega
        rw [msg.buf_get.guard s1 buf _ (hbr h0 _ hix)]
        refine bind_guard_congr rfl fun v _ => ?_
        rw [Fl4ProofsA64.P2.PathObl.regs.sanitise_for_tcb.guard s1 rcv _ v hvc]
        refine bind_guard_congr rfl fun v' _ => ?_
        rw [obj.Tcb.set_reg.guard rcv s1 _ v' (hrw _ (hreg _ (List.getElem_mem _)))]
      · rfl
    · rfl
  · intro y hy
    split at hy
    · split at hy
      · rename_i _ hj
        have hj'' : j.val < (Slice.len regs).val := by simpa using hj
        obtain ⟨r0, -, hy⟩ := bind_eq_ok hy
        simp only [lift, bind_ok] at hy
        obtain ⟨v, -, hy⟩ := bind_eq_ok hy
        obtain ⟨v', -, hy⟩ := bind_eq_ok hy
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

/-- `lookup_ipc_buffer` on `gS` from `RdBuf`. -/
theorem msg.lookup_ipc_buffer.guardB (s : S) (rcv : Bool) (t : U64) (hb : RdBuf R t) :
    msg.lookup_ipc_buffer gS s rcv t = msg.lookup_ipc_buffer st s rcv t := by
  obtain ⟨sl, hsl, h1, h2, h3⟩ := hb
  refine msg.lookup_ipc_buffer.guard s rcv t h1 fun sl' e => ?_
  rw [hsl] at e
  cases ok_inj_ff e
  exact ⟨h2, h3⟩

/-- **`copy_mrs_fault_reply`**: `hbw` holds the words of every buffer `lookup_ipc_buffer` may return for the
sender (x86_64's statement plus the receiver's `VCPU` word `hvc`). -/
theorem faults.copy_mrs_fault_reply.guard (s : S) (snd rcv : U64) (regs : Slice U64) (len : U64)
    (hreg : ∀ r ∈ regs.val, r.val < 384) (hl : (Slice.len regs).val < 127)
    (hsr : Regs R snd) (hrw : Regs W rcv) (hb : RdBuf R snd)
    (hrc : TcbAddr rcv) (hvc : R (core.num.U64.wrapping_add rcv 3664#u64))
    (hbw : ∀ X : S, WritesIn st s X (XferRegW ({rcv} : Set U64) ∅) →
      ∀ buf, msg.lookup_ipc_buffer st X false snd = ok buf → BufW R buf) :
    faults.copy_mrs_fault_reply gS s snd rcv regs len =
      faults.copy_mrs_fault_reply st s snd rcv regs len := by
  unfold faults.copy_mrs_fault_reply
  refine bind_guard_congr rfl fun _ _ => ?_
  refine bind_guard_congr rfl fun n _ => ?_
  rw [faults.copy_mrs_fault_reply_loop0.guard s snd rcv regs n _ hreg hsr hrw hvc]
  refine bind_guard_congr rfl fun p hp => ?_
  have hw1 : WritesIn st s p.1 (XferRegW ({rcv} : Set U64) ∅) := by
    have hTd : TcbPlaced ({rcv} : Set U64) := fun y hy => by rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hrc
    have := faults.copy_mrs_fault_reply_loop0.rg (st := st) (L := L) (T := ({rcv} : Set U64)) (s0 := s) hTd
      (Set.mem_singleton _) hreg (WritesIn.refl _ _) (snd := snd) (n := n) (i := 0#usize)
    rw [hp, WP.spec_ok] at this; exact this
  obtain ⟨s1, i⟩ := p
  simp only [Aeneas.Std.uncurry_apply_pair]
  split
  · rw [msg.lookup_ipc_buffer.guardB s1 false snd hb]
    refine bind_guard_congr rfl fun buf hbuf => ?_
    split
    · rename_i hne
      exact faults.copy_mrs_fault_reply_loop1.guard s1 rcv regs n i buf hreg hl (by simpa using hne)
        (hbw s1 hw1 buf hbuf) hrw hvc
    · rfl
  · rfl

theorem trap_extra_len (j : Usize) (hj : j.val < 24) :
    (core.num.U64.wrapping_add (core.num.U64.wrapping_add faults.TRAP_EXTRA_FIRST (UScalar.cast .U64 j))
      1#u64).val < 128 := by
  unfold faults.TRAP_EXTRA_FIRST
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, usize_cast_val]; omega

theorem trap_extra_msg_len : (Slice.len (Array.to_slice faults.TRAP_EXTRA_MESSAGE)).val = 24 := by simp

/-- `trap_extra_reply`'s loop: the sender's buffer words 14..37 read, the receiver's registers written. -/
theorem faults.trap_extra_reply_loop.guard (s : S) (rcv buf : U64) (i : Usize) (h0 : buf ≠ 0#u64)
    (hbr : BufW R buf) (hrw : Regs W rcv) (hvc : R (core.num.U64.wrapping_add rcv 3664#u64)) :
    faults.trap_extra_reply_loop gS s rcv buf i = faults.trap_extra_reply_loop st s rcv buf i := by
  unfold faults.trap_extra_reply_loop
  refine loop_guard_congr (fun _ => True) (fun y => 24 - y.2.val) ?_ (s, i) trivial
  rintro ⟨s1, j⟩ -
  try dsimp only
  unfold faults.trap_extra_reply_loop.body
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
      rw [msg.buf_get.guard s1 buf _ (hbr h0 _ (trap_extra_len j hj'))]
      refine bind_guard_congr rfl fun v _ => ?_
      rw [Fl4ProofsA64.P2.PathObl.regs.sanitise_for_tcb.guard s1 rcv _ v hvc]
      refine bind_guard_congr rfl fun v' _ => ?_
      rw [obj.Tcb.set_reg.guard rcv s1 _ v' (hrw _ (trap_extra_regs_lt _ (List.getElem_mem _)))]
    · rfl
  · intro y hy
    split at hy
    · rename_i hj
      have hj' : j.val < 24 := by rw [← trap_extra_msg_len]; simpa using hj
      obtain ⟨r0, -, hy⟩ := bind_eq_ok hy
      obtain ⟨v, -, hy⟩ := bind_eq_ok hy
      obtain ⟨v', -, hy⟩ := bind_eq_ok hy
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

/-- **`trap_extra_reply`**: the receiver's `FAULT_W1`, the sender's buffer lookup and (for a full-length reply
to a trapped syscall) the buffer words, the receiver's registers written. -/
theorem faults.trap_extra_reply.guard (s : S) (snd rcv len : U64)
    (hw1 : R (core.num.U64.wrapping_add rcv 3392#u64)) (hb : RdBuf R snd) (hrw : Regs W rcv)
    (hvc : R (core.num.U64.wrapping_add rcv 3664#u64))
    (hbw : ∀ buf, msg.lookup_ipc_buffer st s false snd = ok buf → BufW R buf) :
    faults.trap_extra_reply gS s snd rcv len = faults.trap_extra_reply st s snd rcv len := by
  unfold faults.trap_extra_reply
  refine bind_guard_congr rfl fun n _ => ?_
  split
  · rfl
  rw [obj.Tcb.fault_w1.guard rcv s hw1]
  refine bind_guard_congr rfl fun w _ => ?_
  split
  · rfl
  rw [msg.lookup_ipc_buffer.guardB s false snd hb]
  refine bind_guard_congr rfl fun buf hbuf => ?_
  split
  · rfl
  rename_i hne
  exact faults.trap_extra_reply_loop.guard s rcv buf 0#usize hne (hbw buf hbuf) hrw hvc

theorem us_ne_cap : fl4_abi.consts.fault.UnknownSyscall ≠ fl4_abi.consts.fault.CapFault := by
  unfold fl4_abi.consts.fault.UnknownSyscall fl4_abi.consts.fault.CapFault; decide

/-- **`handle_fault_reply`** to an UnknownSyscall fault (`ty` read from the receiver's `FAULT_TYPE`): x86_64's
statement plus the receiver's `FAULT_W1` (`hw1`) and `VCPU` (`hvc`) words (AArch64's `trap_extra_reply`). -/
theorem faults.handle_fault_reply.guardU {A : Type} (ar : machine.Arch A) (s : S) (a : A) (rcv snd : U64)
    (hty : L.mem s (faultA rcv) = fl4_abi.consts.fault.UnknownSyscall)
    (hmi : R (regA snd layout.reg.MSG_INFO)) (hft : R (core.num.U64.wrapping_add rcv 3376#u64))
    (hsr : Regs R snd) (hrw : Regs W rcv) (hb : RdBuf R snd)
    (hrc : TcbAddr rcv) (hw1 : R (core.num.U64.wrapping_add rcv 3392#u64))
    (hvc : R (core.num.U64.wrapping_add rcv 3664#u64))
    (hbw : ∀ X : S, WritesIn st s X (XferRegW ({rcv} : Set U64) ∅) →
      ∀ buf, msg.lookup_ipc_buffer st X false snd = ok buf → BufW R buf) :
    faults.handle_fault_reply gS ar s a rcv snd =
      faults.handle_fault_reply st ar s a rcv snd := by
  unfold faults.handle_fault_reply
  rw [msg.msg_info.guard s snd hmi]
  refine bind_guard_congr rfl fun tag _ => ?_
  rw [obj.Tcb.fault_type.guard rcv s hft, fault_type_ok, hty]
  simp only [bind_ok, us_ne_cap, ↓reduceIte, lift]
  rw [faults.copy_mrs_fault_reply.guard s snd rcv _ _ syscall_message_lt syscall_message_len hsr hrw hb hrc hvc hbw]
  refine bind_guard_congr rfl fun s2 hs2 => ?_
  have hTd : TcbPlaced ({rcv} : Set U64) := fun y hy => by rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hrc
  have hw2 : WritesIn st s s2 (XferRegW ({rcv} : Set U64) ∅) := by
    have := faults.copy_mrs_fault_reply.rg (st := st) (L := L) (T := ({rcv} : Set U64)) (s := s) (snd := snd)
      (len := tag.length) hTd (Set.mem_singleton _) syscall_message_lt
    rw [hs2, WP.spec_ok] at this; exact this
  rw [faults.trap_extra_reply.guard s2 snd rcv _ hw1 hb hrw hvc (hbw s2 hw2)]

end

end Fl4ProofsA64.P2.PathObl
