/-
# P2 (AArch64): the trap arm's fault fast path, its writes before the tail (UnknownSyscall)

AArch64's own text, the UnknownSyscall twin of `P2/AccessVmTail.lean`'s first half. An UnknownSyscall fault's
`set_mrs_fault` writes, besides the handler's registers, the handler's IPC buffer (`copy_mrs_fault`'s words past
the four message registers, the 13th word `w0`, `trap_extra_mrs`'s words 14..37) and the sender's `FAULT_W1`:

* `UsW snd rcv buf`: those words; `BufWd buf`: a word of a nonzero buffer;
* `setReg_us`, `bufSet_us`, `setMr_us`, `copyMrsFaultLoop0_us` / `Loop1_us`, `copyMrsFault_us`,
  `trapExtraMrsLoop_us`, `trapExtraMrs_us`, **`setMrsUs_us`**: each write stays in `UsW` (the buffer's words
  aligned, `BufW Aligned`);
* `sbA_eq`;
* `UsMid14`: the state the trap arm's fast path reaches with the handler `Running` (`VmMid14` with the fault
  `UnknownSyscall n` and the message label `UnknownSyscall`);
* `MidWU`: `MidW` and the handler's buffer words (the sender's `FAULT_W1` is already a `MidW` word);
* **`usMid14_wi`**: `WritesIn st X1 s14 (MidWU …)` for every `UsMid14` run, the handler's buffer (looked up at
  `X1`: the lookup's three words are kept by `set_fault` and the dequeue) aligned.

No premises.
-/
import Fl4ProofsA64.P2.AccessVmTail
import Fl4ProofsA64.P2.AccessFaultUs
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A word of the nonzero buffer `buf` (one of its 128 words). -/
def BufWd (buf b : U64) : Prop :=
  buf ≠ 0#u64 ∧ ∃ i : U64, i.val < 128 ∧ b = core.num.U64.wrapping_add buf (core.num.U64.wrapping_mul i 8#u64)

/-- The words an UnknownSyscall `set_mrs_fault` from `snd` to `rcv` with buffer `buf` writes. -/
def UsW (snd rcv buf b : U64) : Prop :=
  RegW rcv b ∨ b = core.num.U64.wrapping_add snd 3392#u64 ∨ BufWd buf b

theorem us_trans {s1 s2 s3 : S} {snd rcv buf : U64} (h1 : WritesIn st s1 s2 (UsW snd rcv buf))
    (h2 : WritesIn st s2 s3 (UsW snd rcv buf)) : WritesIn st s1 s3 (UsW snd rcv buf) :=
  (h1.trans h2).mono fun _ hb => hb.elim id id

theorem setReg_us {s0 s : S} {snd rcv buf r v : U64} (hr : TcbAddr rcv) (hrl : r.val < 384)
    (h : WritesIn st s0 s (UsW snd rcv buf)) :
    obj.Tcb.set_reg st rcv s r v ⦃ s' => WritesIn st s0 s' (UsW snd rcv buf) ⦄ :=
  WP.spec_mono (obj.Tcb.set_reg.wrK s rcv r v hr hrl) fun s' ⟨K, hK, e⟩ => by
    subst e
    exact us_trans h ((writesIn_wr (field_aligned hr (by omega) (by omega))).mono fun b e =>
      Or.inl ⟨K, by omega, by omega, e⟩)

theorem bufSet_us {s0 s : S} {snd rcv buf i v : U64} (hba : BufW Aligned buf) (h0 : buf ≠ 0#u64)
    (hi : i.val < 128) (h : WritesIn st s0 s (UsW snd rcv buf)) :
    msg.buf_set st s buf i v ⦃ s' => WritesIn st s0 s' (UsW snd rcv buf) ⦄ := by
  unfold msg.buf_set
  simp only [lift, bind_ok]
  refine WP.spec_mono (LawfulStore.write_spec s _ v) fun s' e => ?_
  subst e
  exact us_trans h ((writesIn_wr (hba h0 i hi)).mono fun b e => Or.inr (Or.inr ⟨h0, i, hi, e⟩))

theorem setMr_us {s0 s : S} {snd rcv buf i v : U64} (hr : TcbAddr rcv) (hba : BufW Aligned buf)
    (hi : i.val < 127) (h : WritesIn st s0 s (UsW snd rcv buf)) :
    msg.set_mr st s rcv buf i v ⦃ r => WritesIn st s0 r.2 (UsW snd rcv buf) ⦄ := by
  unfold msg.set_mr
  split
  · refine WP.spec_bind (msg.msg_register.lt i) fun r hr' => ?_
    refine WP.spec_bind (setReg_us (v := v) hr hr' h) fun s1 h1 => ?_
    try simp only [lift, bind_ok]
    exact (WP.spec_ok _).2 h1
  · split
    · rename_i hne
      have h0 : buf ≠ 0#u64 := by simpa using hne
      simp only [lift, bind_ok]
      have hi1 : (core.num.U64.wrapping_add i 1#u64).val < 128 := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      refine WP.spec_bind (bufSet_us (v := v) hba h0 hi1 h) fun s1 h1 => ?_
      exact (WP.spec_ok _).2 h1
    · exact (WP.spec_ok _).2 h

theorem copyMrsFaultLoop0_us {s0 s : S} {snd rcv buf : U64} {regs : Slice U64} {i : Usize} (hr : TcbAddr rcv)
    (h : WritesIn st s0 s (UsW snd rcv buf)) :
    faults.copy_mrs_fault_loop0 st s snd rcv regs i ⦃ r => WritesIn st s0 r.1 (UsW snd rcv buf) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold faults.copy_mrs_fault_loop0
  apply loop.spec_decr_nat (measure := fun y => (Slice.len regs).val - y.2.val)
    (inv := fun y => WritesIn st s0 y.1 (UsW snd rcv buf))
  · rintro ⟨s1, j⟩ h1
    simp only at h1
    dsimp only
    unfold faults.copy_mrs_fault_loop0.body
    dsimp only
    split
    · rename_i hj
      have hj' : j.val < (Slice.len regs).val := by simpa using hj
      simp only [lift, bind_ok]
      split
      · step with Aeneas.Std.Slice.index_usize_spec as ⟨r0, _⟩
        refine WP.spec_bind (P0.obj.Tcb.reg.p0 st snd s1 r0 hS) fun v _ => ?_
        refine WP.spec_bind (msg.msg_register.lt _) fun rg hrg => ?_
        refine WP.spec_bind (setReg_us (v := v) hr hrg h1) fun s2 h2 => ?_
        step as ⟨j2, hj2⟩
        exact ⟨h2, by omega⟩
      · exact (WP.spec_ok _).2 h1
    · exact (WP.spec_ok _).2 h1
  · exact h

theorem copyMrsFaultLoop1_us {s0 s : S} {snd rcv buf : U64} {regs : Slice U64} {i : Usize}
    (hba : BufW Aligned buf) (h0 : buf ≠ 0#u64) (hl : (Slice.len regs).val < 127)
    (h : WritesIn st s0 s (UsW snd rcv buf)) :
    faults.copy_mrs_fault_loop1 st s snd regs buf i ⦃ s' => WritesIn st s0 s' (UsW snd rcv buf) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold faults.copy_mrs_fault_loop1
  apply loop.spec_decr_nat (measure := fun y => (Slice.len regs).val - y.2.val)
    (inv := fun y => WritesIn st s0 y.1 (UsW snd rcv buf))
  · rintro ⟨s1, j⟩ h1
    simp only at h1
    dsimp only
    unfold faults.copy_mrs_fault_loop1.body
    dsimp only
    split
    · rename_i hj
      have hj' : j.val < (Slice.len regs).val := by simpa using hj
      step with Aeneas.Std.Slice.index_usize_spec as ⟨r0, _⟩
      refine WP.spec_bind (P0.obj.Tcb.reg.p0 st snd s1 r0 hS) fun v _ => ?_
      simp only [lift, bind_ok]
      have hc : (UScalar.cast .U64 j).val = j.val := by
        have : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := by
          rcases System.Platform.numBits_eq with e | e <;> simp [e]
        have := j.hBounds
        simp only [UScalar.cast_val_eq, UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (by simp [Usize.size] at *; omega)
      have hix : (core.num.U64.wrapping_add (UScalar.cast .U64 j) 1#u64).val < 128 := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, hc]; omega
      refine WP.spec_bind (bufSet_us (v := v) hba h0 hix h1) fun s2 h2 => ?_
      step as ⟨j2, hj2⟩
      exact ⟨h2, by omega⟩
    · exact (WP.spec_ok _).2 h1
  · exact h

theorem copyMrsFault_us {s0 s : S} {snd rcv buf : U64} {regs : Slice U64} (hr : TcbAddr rcv)
    (hba : BufW Aligned buf) (hl : (Slice.len regs).val < 127) (h : WritesIn st s0 s (UsW snd rcv buf)) :
    faults.copy_mrs_fault st s snd rcv regs buf ⦃ s' => WritesIn st s0 s' (UsW snd rcv buf) ⦄ := by
  unfold faults.copy_mrs_fault
  refine WP.spec_bind (copyMrsFaultLoop0_us (snd := snd) (regs := regs) (i := 0#usize) hr h) ?_
  rintro ⟨s1, i⟩ h1
  simp only at h1
  try simp only [WP.uncurry'_pair]
  split
  · rename_i hne
    exact copyMrsFaultLoop1_us hba (by simpa using hne) hl h1
  · exact (WP.spec_ok _).2 h1

theorem trapExtraMrsLoop_us {s0 s : S} {snd rcv buf : U64} {i : Usize} (hba : BufW Aligned buf)
    (h0 : buf ≠ 0#u64) (h : WritesIn st s0 s (UsW snd rcv buf)) :
    faults.trap_extra_mrs_loop st s snd buf i ⦃ s' => WritesIn st s0 s' (UsW snd rcv buf) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold faults.trap_extra_mrs_loop
  apply loop.spec_decr_nat (measure := fun y => 24 - y.2.val)
    (inv := fun y => WritesIn st s0 y.1 (UsW snd rcv buf))
  · rintro ⟨s1, j⟩ h1
    simp only at h1
    dsimp only
    unfold faults.trap_extra_mrs_loop.body
    have hl24 : (Slice.len (Array.to_slice faults.TRAP_EXTRA_MESSAGE)).val = 24 := by simp
    simp only [lift, bind_ok]
    split
    · rename_i hj
      have hj' : j.val < 24 := by rw [← hl24]; simpa using hj
      have hl : j.val < faults.TRAP_EXTRA_MESSAGE.val.length := by
        rw [faults.TRAP_EXTRA_MESSAGE.property]; simpa using hj'
      refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec _ j hl) fun r0 _ => ?_
      refine WP.spec_bind (P0.obj.Tcb.reg.p0 st snd s1 r0 hS) fun v _ => ?_
      try simp only [lift, bind_ok]
      have hc : (UScalar.cast .U64 j).val = j.val := by
        have : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := by
          rcases System.Platform.numBits_eq with e | e <;> simp [e]
        have := j.hBounds
        simp only [UScalar.cast_val_eq, UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (by simp [Usize.size] at *; omega)
      have hix : (core.num.U64.wrapping_add (core.num.U64.wrapping_add faults.TRAP_EXTRA_FIRST
          (UScalar.cast .U64 j)) 1#u64).val < 128 := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, hc, faults.TRAP_EXTRA_FIRST]; omega
      refine WP.spec_bind (bufSet_us (v := v) hba h0 hix h1) fun s2 h2 => ?_
      step as ⟨j2, hj2⟩
      exact ⟨h2, by omega⟩
    · exact (WP.spec_ok _).2 h1
  · exact h

theorem trapExtraMrs_us {s0 s : S} {snd rcv buf n : U64} (hs : TcbAddr snd) (hba : BufW Aligned buf)
    (h : WritesIn st s0 s (UsW snd rcv buf)) :
    faults.trap_extra_mrs st s snd buf n ⦃ r => WritesIn st s0 r.2 (UsW snd rcv buf) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold faults.trap_extra_mrs
  split
  · exact (WP.spec_ok _).2 h
  rename_i h0
  split
  · exact (WP.spec_ok _).2 h
  refine WP.spec_bind (P0.obj.Tcb.flags.p0 st snd s hS) fun fl _ => ?_
  simp only [lift, bind_ok]
  split
  · exact (WP.spec_ok _).2 h
  refine WP.spec_bind (obj.Tcb.set_fault_w1.wr s snd 1#u64) fun s1 e1 => ?_
  subst e1
  have h1 : WritesIn st s0 (L.wr s (core.num.U64.wrapping_add snd 3392#u64) 1#u64) (UsW snd rcv buf) :=
    us_trans h ((writesIn_wr (field_aligned hs (by simp) (by simp))).mono fun b e => Or.inr (Or.inl e))
  refine WP.spec_bind (trapExtraMrsLoop_us (i := 0#usize) hba h0 h1) fun s2 h2 => ?_
  exact WP.spec_bind P0.faults.TRAP_FULL_LENGTH.p0 fun _ _ => (WP.spec_ok _).2 h2

/-- **An UnknownSyscall `set_mrs_fault` writes only `UsW`**: the receiver's registers, the sender's `FAULT_W1`,
the receiver's buffer words. -/
theorem setMrsUs_us {A : Type} {ar : machine.Arch A} {s : S} {a : A} {snd rcv buf : U64} (hs : TcbAddr snd)
    (hr : TcbAddr rcv) (hba : BufW Aligned buf)
    (hty : L.mem s (faultA snd) = fl4_abi.consts.fault.UnknownSyscall) :
    faults.set_mrs_fault st ar s a snd rcv buf ⦃ r => WritesIn st s r.2 (UsW snd rcv buf) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold faults.set_mrs_fault
  rw [fault_type_ok, hty]
  simp only [bind_ok]
  refine WP.spec_bind (P0.obj.Tcb.fault_w0.p0 st snd s hS) fun w0 _ => ?_
  refine WP.spec_bind (P0.obj.Tcb.fault_w1.p0 st snd s hS) fun w1 _ => ?_
  refine WP.spec_bind (P0.obj.Tcb.fault_w2.p0 st snd s hS) fun w2 _ => ?_
  refine WP.spec_bind (P0.obj.Tcb.reg.p0 st snd s _ hS) fun pc _ => ?_
  simp only [us_ne_cap, ↓reduceIte, lift, bind_ok]
  refine WP.spec_bind (copyMrsFault_us (snd := snd) hr hba (by simp [faults.SYSCALL_MESSAGE])
    (WritesIn.refl s _)) fun s2 h2 => ?_
  refine WP.spec_bind (setMr_us (v := w0) hr hba (by simp) h2) ?_
  rintro ⟨n, s3⟩ h3
  simp only at h3
  try simp only [WP.uncurry'_pair]
  exact trapExtraMrs_us hs hba h3

theorem sbA_eq (d : U64) : sbA d = core.num.U64.wrapping_add d 64#u64 := by
  unfold sbA; congr 1
  apply UScalar.eq_of_val_eq
  simp [core.num.U64.wrapping_mul_val_eq, layout.tcb.SLOT_BUFFER, layout.cte.SIZE, U64.size_def, U64.numBits]

variable {A : Type}

variable (st) in
/-- **The state the trap arm's fast path reaches with the handler `Running`** (`VmMid14` for the fault
`UnknownSyscall n`). -/
def UsMid14 (ar : machine.Arch A) (X1 : S) (a1 : A) (t n ptr badge d rr : U64) (s14 : S) : Prop :=
  ∃ s2 rb sent S6 S7 S8 mi, faults.set_fault st X1 t (error.Fault.UnknownSyscall n) = ok s2 ∧
    msg.lookup_ipc_buffer st (epFast (L := L) s2 ptr d) true d = ok rb ∧
    faults.set_mrs_fault st ar (epFast (L := L) s2 ptr d) a1 t d rb = ok (sent, S6) ∧
    msginfo.MessageInfo.new fl4_abi.consts.fault.UnknownSyscall 0#u64 0#u64 sent = ok mi ∧
    msg.set_msg_info st S6 d mi = ok S7 ∧ obj.Tcb.set_reg st d S7 layout.reg.BADGE badge = ok S8 ∧
    s14 = L.wr (fS13 (L := L) (fS10 (L := L) S8 d rr) t rr) (stA d) sched.TS_RUNNING

/-- **The words the trap arm's fast path writes before its tail**: `MidW` and the handler's buffer words. -/
def MidWU (q : Prop) (t ptr d nx rr rb b : U64) : Prop := MidW q t ptr d nx rr b ∨ BufWd rb b

variable {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **`set_fault` and the dequeue** of the trap arm: their words (`set_fault`'s four of `t`, the dequeue's), the
handler's buffer lookup and `t`'s fault type at the dequeue's state. -/
theorem usDeq {X1 : S} {t n ptr d : U64}
    (ht : TcbAddr t) (hd : TcbAddr d) (ah : Aligned (epHeadA ptr)) (aT : Aligned (epTSA ptr))
    (nh : ∀ y, (y = t ∨ y = d) → ∀ K : U64, K.val < 4096 → epHeadA ptr ≠ core.num.U64.wrapping_add y K)
    (nt : ∀ y, (y = t ∨ y = d) → ∀ K : U64, K.val < 4096 → epTSA ptr ≠ core.num.U64.wrapping_add y K)
    (hnx : (L.epQ X1 ptr).end ≠ d → TcbAddr (L.mem X1 (nextA .Ep d))) :
    msg.lookup_ipc_buffer st (epFast (L := L) (sfW (L := L) X1 t n) ptr d) true d =
      msg.lookup_ipc_buffer st X1 true d ∧
    L.mem (epFast (L := L) (sfW (L := L) X1 t n) ptr d) (faultA t) = fl4_abi.consts.fault.UnknownSyscall ∧
    WritesIn st X1 (epFast (L := L) (sfW (L := L) X1 t n) ptr d) (fun b =>
      (b = faultA t ∨ b = core.num.U64.wrapping_add t 3384#u64 ∨ b = core.num.U64.wrapping_add t 3392#u64 ∨
        b = core.num.U64.wrapping_add t 3400#u64) ∨
      (b = epHeadA ptr ∨ b = epTSA ptr ∨ b = nextA .Ep d ∨ b = prevA .Ep d ∨
        ((L.epQ X1 ptr).end ≠ d ∧ b = prevA .Ep (L.mem X1 (nextA .Ep d))))) := by
  rw [sfW_eq_sfG]
  generalize hX2 : sfG (L := L) X1 t fl4_abi.consts.fault.UnknownSyscall n 0#u64 0#u64 = X2
  have hfA : Aligned (faultA t) := field_aligned (K := 3376#u64) ht (by simp) (by simp)
  -- `set_fault`
  have w1 : WritesIn st X1 X2 (fun b => b = faultA t ∨ b = core.num.U64.wrapping_add t 3384#u64 ∨
      b = core.num.U64.wrapping_add t 3392#u64 ∨ b = core.num.U64.wrapping_add t 3400#u64) := by
    rw [← hX2]; unfold sfG
    exact ((((writesIn_wr hfA).trans (writesIn_wr (field_aligned ht (by simp) (by simp)))).trans
      (writesIn_wr (field_aligned ht (by simp) (by simp)))).trans
      (writesIn_wr (field_aligned ht (by simp) (by simp)))).mono fun b hb => by
        rcases hb with ((h | h) | h) | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  have k2 : ∀ b, Aligned b → (∀ K : U64, K.val < 4096 → b ≠ core.num.U64.wrapping_add t K) →
      L.mem X2 b = L.mem X1 b := fun b hb hne => w1.mem_eq hb (by
    rintro (e | e | e | e) <;> exact hne _ (by simp) e)
  have eQ : L.epQ X2 ptr = L.epQ X1 ptr := by
    unfold LawfulStore.epQ; rw [k2 _ ah (nh t (Or.inl rfl)), k2 _ aT (nt t (Or.inl rfl))]
  have nT : ∀ y, TcbAddr y → ∀ K' : U64, K'.val < 4096 → (K'.val < 3376 ∨ 3400 < K'.val) →
      ∀ K : U64, K.val < 4096 → (K.val = 3376 ∨ K.val = 3384 ∨ K.val = 3392 ∨ K.val = 3400) →
      core.num.U64.wrapping_add y K' ≠ core.num.U64.wrapping_add t K :=
    fun y hy K' h1 h3 K hK hk => field_ne hy ht h1 hK (fun _ => by omega)
  have kd1 : ∀ K' : U64, K'.val < 4096 → K'.val % 8 = 0 → (K'.val < 3376 ∨ 3400 < K'.val) →
      L.mem X2 (core.num.U64.wrapping_add d K') = L.mem X1 (core.num.U64.wrapping_add d K') :=
    fun K' hK h8 hr => w1.mem_eq (field_aligned hd hK h8) (by
      rintro (e | e | e | e)
      · exact nT d hd K' hK hr 3376#u64 (by simp) (by simp) e
      · exact nT d hd K' hK hr 3384#u64 (by simp) (by simp) e
      · exact nT d hd K' hK hr 3392#u64 (by simp) (by simp) e
      · exact nT d hd K' hK hr 3400#u64 (by simp) (by simp) e)
  have eNx : L.mem X2 (nextA .Ep d) = L.mem X1 (nextA .Ep d) :=
    kd1 3496#u64 (by simp) (by simp) (Or.inr (by simp))
  have hnx2 : (L.epQ X2 ptr).end ≠ d → TcbAddr (L.mem X2 (nextA .Ep d)) := by
    rw [eQ, eNx]; exact hnx
  -- the dequeue
  have w2 : WritesIn st X2 (epFast (L := L) X2 ptr d) (fun b => b = epHeadA ptr ∨ b = epTSA ptr ∨
      b = nextA .Ep d ∨ b = prevA .Ep d ∨
      ((L.epQ X2 ptr).end ≠ d ∧ b = prevA .Ep (L.mem X2 (nextA .Ep d)))) := by
    refine ⟨?_, ?_, fun b hb hn => epFast_keep hb ah aT (nextEp_aligned hd) (prevEp_aligned hd)
      (fun h => prevEp_aligned (hnx2 h)) (fun e => hn (Or.inl e)) (fun e => hn (Or.inr (Or.inl e)))
      (fun e => hn (Or.inr (Or.inr (Or.inl e)))) (fun e => hn (Or.inr (Or.inr (Or.inr (Or.inl e)))))
      (fun hq e => hn (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq, e⟩)))))⟩
    · unfold epFast epW; dsimp only; simp only [L.ksb_wr]; split <;> simp only [L.ksb_wr]
    · unfold epFast epW; dsimp only; simp only [L.cpu_wr]; split <;> simp only [L.cpu_wr]
  rw [eNx, eQ] at w2
  -- the dequeue keeps `d`'s words other than its endpoint links
  have kd2 : ∀ K' : U64, K'.val < 4096 → K'.val % 8 = 0 → K'.val ≠ 3496 → K'.val ≠ 3504 →
      L.mem (epFast (L := L) X2 ptr d) (core.num.U64.wrapping_add d K') =
        L.mem X2 (core.num.U64.wrapping_add d K') := fun K' hK h8 n1 n2 =>
    w2.mem_eq (field_aligned hd hK h8) (by
      rintro (e | e | e | e | e)
      · exact nh d (Or.inr rfl) K' hK e.symm
      · exact nt d (Or.inr rfl) K' hK e.symm
      · exact field_ne hd hd (K1 := K') (K2 := 3496#u64) hK (by simp) (fun _ => by simpa using n1) e
      · exact field_ne hd hd (K1 := K') (K2 := 3504#u64) hK (by simp) (fun _ => by simpa using n2) e
      · exact field_ne hd (hnx e.1) (K1 := K') (K2 := 3504#u64) hK (by simp) (fun _ => by simpa using n2) e.2)
  -- the buffer lookup is the lookup at `X1`
  have elk : msg.lookup_ipc_buffer st (epFast (L := L) X2 ptr d) true d = msg.lookup_ipc_buffer st X1 true d := by
    have h64 : core.num.U64.wrapping_add (sbA d) 8#u64 = core.num.U64.wrapping_add d 72#u64 := by
      rw [sbA_eq]; exact wadd_wadd hd (by simp) (by simp) (by simp)
    refine lookup_buf_agreeB true ?_ ?_ ?_
    · show L.mem _ (core.num.U64.wrapping_add d 3512#u64) = L.mem _ (core.num.U64.wrapping_add d 3512#u64)
      rw [kd2 3512#u64 (by simp) (by simp) (by simp) (by simp),
        kd1 3512#u64 (by simp) (by simp) (Or.inr (by simp))]
    · rw [sbA_eq, kd2 64#u64 (by simp) (by simp) (by simp) (by simp),
        kd1 64#u64 (by simp) (by simp) (Or.inl (by simp))]
    · rw [h64, kd2 72#u64 (by simp) (by simp) (by simp) (by simp),
        kd1 72#u64 (by simp) (by simp) (Or.inl (by simp))]
  -- the fault type at the dequeue's state
  have hty : L.mem (epFast (L := L) X2 ptr d) (faultA t) = fl4_abi.consts.fault.UnknownSyscall := by
    rw [w2.mem_eq hfA ?_, ← hX2, sfG_fault ht]
    rintro (e | e | e | e | e)
    · exact nh t (Or.inl rfl) 3376#u64 (by simp) e.symm
    · exact nt t (Or.inl rfl) 3376#u64 (by simp) e.symm
    · exact field_ne ht hd (K1 := 3376#u64) (K2 := 3496#u64) (by simp) (by simp) (fun _ => by simp) e
    · exact field_ne ht hd (K1 := 3376#u64) (K2 := 3504#u64) (by simp) (by simp) (fun _ => by simp) e
    · exact field_ne ht (hnx e.1) (K1 := 3376#u64) (K2 := 3504#u64) (by simp) (by simp) (fun _ => by simp) e.2
  exact ⟨elk, hty, w1.trans w2⟩

set_option maxHeartbeats 2000000 in
/-- **`UsMid14` writes only `MidWU`** (`vmMid14_wi`'s twin): with the handler's buffer `rb` (its lookup at `X1`)
aligned, and the endpoint's two words off the TCBs `t` and `d`. -/
theorem usMid14_wi {X1 s14 : S} {a1 : A} {t n ptr badge d rr : U64}
    (ht : TcbAddr t) (hd : TcbAddr d) (ah : Aligned (epHeadA ptr)) (aT : Aligned (epTSA ptr))
    (ar0 : Aligned (rTcbA rr))
    (nh : ∀ y, (y = t ∨ y = d) → ∀ K : U64, K.val < 4096 → epHeadA ptr ≠ core.num.U64.wrapping_add y K)
    (nt : ∀ y, (y = t ∨ y = d) → ∀ K : U64, K.val < 4096 → epTSA ptr ≠ core.num.U64.wrapping_add y K)
    (hnx : (L.epQ X1 ptr).end ≠ d → TcbAddr (L.mem X1 (nextA .Ep d)))
    (hba : ∀ rb, msg.lookup_ipc_buffer st X1 true d = ok rb → BufW Aligned rb)
    (hM : UsMid14 st ar X1 a1 t n ptr badge d rr s14) :
    ∃ rb, msg.lookup_ipc_buffer st X1 true d = ok rb ∧
      WritesIn st X1 s14 (MidWU ((L.epQ X1 ptr).end ≠ d) t ptr d (L.mem X1 (nextA .Ep d)) rr rb) := by
  obtain ⟨s2, rb, sent, S6, S7, S8, mi, h1, hlk, h3, -, h5, h6, rfl⟩ := hM
  rw [set_fault_us] at h1
  have e2 := ok_inj_ff h1
  subst e2
  obtain ⟨elk, hty, w12⟩ := usDeq (n := n) ht hd ah aT nh nt hnx
  rw [elk] at hlk
  refine ⟨rb, hlk, ?_⟩
  have hba' := hba rb hlk
  -- the handler's message, then the reply and state words
  have w3 : WritesIn st (epFast (L := L) (sfW (L := L) X1 t n) ptr d) S6 (UsW t d rb) := post_of_ok (setMrsUs_us ht hd hba' hty) h3
  have w4 := setMsgInfo_wi hd h5
  have w5 := setReg_wi hd (by simp [layout.reg.BADGE]) h6
  have aSd : Aligned (stA d) := by rw [stA_eq]; exact field_aligned hd (by simp) (by simp)
  have aSt : Aligned (stA t) := by rw [stA_eq]; exact field_aligned ht (by simp) (by simp)
  have aRt : Aligned (replyA t) := by unfold replyA; exact field_aligned ht (by simp) (by simp)
  have w6 : WritesIn st S8 (L.wr (fS13 (L := L) (fS10 (L := L) S8 d rr) t rr) (stA d) sched.TS_RUNNING)
      (fun b => b = rTcbA rr ∨ b = stA d ∨ b = stA t ∨ b = replyA t) := by
    unfold fS13 fS10
    exact ((((((writesIn_wr ar0).trans (writesIn_wr aSd)).trans (writesIn_wr ar0)).trans
      (writesIn_wr aSt)).trans (writesIn_wr aRt)).trans (writesIn_wr aSd)).mono fun b hb => by
        rcases hb with ((((h | h) | h) | h) | h) | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h)),
          Or.inr (Or.inl h)]
  refine ((((w12.trans w3).trans w4).trans w5).trans w6).mono fun b hb => ?_
  rcases hb with ((((h | h) | h) | h) | h) | h
  · rcases h with rfl | rfl | rfl | rfl <;> simp only [MidWU, MidW, eq_self_iff_true, true_or, or_true]
  · rcases h with rfl | rfl | rfl | rfl | ⟨hq, rfl⟩
    rotate_left 4
    · simp only [MidWU, MidW]
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, trivial⟩)))))))))
    all_goals simp only [MidWU, MidW, eq_self_iff_true, true_or, or_true]
  · rcases h with h | rfl | h
    · simp only [MidWU, MidW, h, true_or, or_true]
    · simp only [MidWU, MidW, eq_self_iff_true, true_or, or_true]
    · exact Or.inr h
  · simp only [MidWU, MidW, h, true_or, or_true]
  · simp only [MidWU, MidW, h, true_or, or_true]
  · rcases h with rfl | rfl | rfl | rfl <;> simp only [MidWU, MidW, eq_self_iff_true, true_or, or_true]

end

end Fl4ProofsA64.P2.PathObl
