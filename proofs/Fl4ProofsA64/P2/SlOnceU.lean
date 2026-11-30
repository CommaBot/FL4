/-
# P2 (P2-A64S gen 6, AArch64): `Once` through the UnknownSyscall fault reply's buffer loops

AArch64's own text for x86_64 `SlOnceL`'s `loop1_once_iter` / `hfr_once`: AArch64's `handle_fault_reply` to an
UnknownSyscall fault copies the replier's message registers and IPC-buffer words 1..12
(`copy_mrs_fault_reply_loop1`) and then, for a full-length reply to a trapped syscall, the buffer words 14..37
(`trap_extra_reply_loop`); both loop bodies call `sanitise_for_tcb`, which reads the receiver's `VCPU` word (a
gate word, guarded). The buffer words are user words, racy whatever the read set: each is read once. The second
buffer lookup returns the first one's buffer, since only the receiver's registers are written in between and the
receiver is not the replier (`lookup_keepU`); the two loops' index ranges are disjoint (`l1W_xW`).

* `loop1_once_iterU`: x86_64's `loop1_once_iter` with the `sanitise_for_tcb` read and a set `Ex` of words the
  continuation still reads (the touched set never meets it).
* `xW`, `xW_val`, `xW_ne`, `l1W_xW`, `XRd`, `xloop_once_iter`: the second loop.
* `lookup_keepU`, `ter_once` (`trap_extra_reply`), **`hfr_once`** (x86_64's statement plus the receiver's
  `FAULT_W1` / `VCPU` words and the replier `t ≠ u`).

No premises.
-/
import Fl4ProofsA64.P2.SlOnceL
import Fl4ProofsA64.P1.LocalInv
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.E2E (Once)

/-! ## The second loop's words -/

/-- The word iteration `j` of `trap_extra_reply_loop` reads (`msg.buf_get buf (TRAP_EXTRA_FIRST + j + 1)`). -/
def xW (buf : U64) (j : Usize) : U64 :=
  core.num.U64.wrapping_add buf (core.num.U64.wrapping_mul
    (core.num.U64.wrapping_add (core.num.U64.wrapping_add faults.TRAP_EXTRA_FIRST (UScalar.cast .U64 j)) 1#u64) 8#u64)

theorem xW_val (buf : U64) (j : Usize) (hj : j.val < 24) :
    (xW buf j).val = (buf.val + 8 * (j.val + 14)) % 2 ^ 64 := by
  have h1 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add faults.TRAP_EXTRA_FIRST (UScalar.cast .U64 j))
      1#u64).val = j.val + 14 := by
    unfold faults.TRAP_EXTRA_FIRST
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, usize_cast_val]; omega
  have h2 : (core.num.U64.wrapping_mul (core.num.U64.wrapping_add (core.num.U64.wrapping_add faults.TRAP_EXTRA_FIRST
      (UScalar.cast .U64 j)) 1#u64) 8#u64).val = 8 * (j.val + 14) := by
    rw [core.num.U64.wrapping_mul_val_eq, h1]
    simp [U64.size_def, U64.numBits] <;> omega
  unfold xW
  rw [core.num.U64.wrapping_add_val_eq, h2]
  simp [U64.size_def, U64.numBits]

theorem xW_ne (buf : U64) {i j : Usize} (hi : i.val < 24) (hj : j.val < 24) (h : i.val ≠ j.val) :
    xW buf i ≠ xW buf j := by
  intro e
  have e' := congrArg UScalar.val e
  rw [xW_val buf i hi, xW_val buf j hj] at e'
  have hb := buf.hBounds
  simp only [U64.size_def, U64.numBits, UScalarTy.numBits] at hb
  omega

/-- The first loop's words (indices `1..12`) are not the second's (`14..37`). -/
theorem l1W_xW (buf : U64) {i j : Usize} (hi : i.val < 12) (hj : j.val < 24) : l1W buf i ≠ xW buf j := by
  intro e
  have e' := congrArg UScalar.val e
  rw [l1W_val buf i (by omega), xW_val buf j hj] at e'
  have hb := buf.hBounds
  simp only [U64.size_def, U64.numBits, UScalarTy.numBits] at hb
  omega

/-- The words the second loop still reads from index `i`. -/
def XRd (buf : U64) (i : Usize) (q : U64) : Prop :=
  ∃ j : Usize, i.val ≤ j.val ∧ j.val < 24 ∧ q = xW buf j

section loop
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A} {Rd User : U64 → Prop}

/-- **The first loop reads each buffer word once** (x86_64's `loop1_once_iter`; AArch64: the body's
`sanitise_for_tcb` reads the receiver's `VCPU` word on `R0`, and the continuation is asked `Once` only for touched
sets off `Ex`, which the loop's words avoid). -/
theorem loop1_once_iterU {Y : Type} {R0 : U64 → Prop} (hR0 : ∀ q, R0 q → Rd q ∧ ¬ User q)
    (rcv : U64) (regs : Slice U64) (n : Usize) (buf : U64)
    (hreg : ∀ r ∈ regs.val, r.val < 384) (hn : n.val ≤ (Slice.len regs).val)
    (hl : (Slice.len regs).val < 127)
    (hrw : ∀ r : U64, r.val < 384 → ¬ User (regA rcv r)) (hvc : R0 (core.num.U64.wrapping_add rcv 3664#u64))
    (Ex : U64 → Prop) (hEx : ∀ j : Usize, j.val < n.val → ¬ Ex (l1W buf j))
    (P : S → A → Prop)
    (hP : ∀ s a r v s', P s a → r.val < 384 → st.write s (regA rcv r) v = ok s' → P s' a)
    (k : Unit → SProg Y) {r' : Y × S × A}
    (hk : ∀ s1 a1, P s1 a1 → interp st ar (k ()) s1 a1 = ok r' →
      ∀ Wd' T', (∀ q ∈ T', ¬ Ex q) → Once st ar Rd User Wd' T' (k ()) s1 a1) :
    ∀ (m : Nat) (i : Usize) (s : S) (a : A) (Wd T : Set U64),
      (∀ q ∈ T, ¬ L1Rd buf i n q ∧ ¬ Ex q) → P s a →
      interp st ar ((SProg.iter (fun x => R.faults.copy_mrs_fault_reply_loop1.body rcv regs n buf x) m i).sbind k)
        s a = ok r' →
      Once st ar Rd User Wd T
        ((SProg.iter (fun x => R.faults.copy_mrs_fault_reply_loop1.body rcv regs n buf x) m i).sbind k) s a
  | 0, i, s, a, Wd, T, _, _, _ => by simp only [SProg.iter, SProg.sbind, Once]
  | m + 1, i, s, a, Wd, T, hT, hPs, h => by
    rw [SProg.iter, SProg.sbind_assoc] at h ⊢
    generalize hI : SProg.iter (fun x => R.faults.copy_mrs_fault_reply_loop1.body rcv regs n buf x) m = I at h ⊢
    unfold R.faults.copy_mrs_fault_reply_loop1.body at h ⊢
    by_cases h1 : i < n
    swap
    · rw [if_neg h1] at h ⊢
      simp only [SProg.pure_eq_ret, SProg.sbind] at h ⊢
      exact hk s a hPs h Wd T fun q hq => (hT q hq).2
    rw [if_pos h1] at h ⊢
    by_cases h2 : i < Slice.len regs
    swap
    · simp only [if_neg h2] at h ⊢
      simp only [SProg.pure_eq_ret, SProg.sbind] at h ⊢
      exact hk s a hPs h Wd T fun q hq => (hT q hq).2
    simp only [if_pos h2] at h ⊢
    unfold R.msg.buf_get R.obj.Tcb.set_reg at h ⊢
    simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, SProg.sbind_assoc, SProg.sbind, SProg.read,
      SProg.write] at h ⊢
    refine once_liftR h (fun r hr h => ?_)
    have hj' : i.val < regs.length := by
      have := h2; simp only [Slice.len, UScalar.lt_equiv] at this ⊢; simpa using this
    have hrv : r.val < 384 := by
      rw [eq_ok_of_spec (Slice.index_usize_spec regs i hj')] at hr
      cases ok_inj_ff hr
      exact hreg _ (List.getElem_mem _)
    have hiv : i.val < n.val := by scalar_tac
    have hil : i.val < 127 := by omega
    simp only [Once]
    refine ⟨fun _ hq => (hT _ hq).1 ⟨i, le_refl _, hiv, rfl⟩, fun v hv => ?_⟩
    simp only [interp] at h
    obtain ⟨v', hv', h⟩ := bok.mp h
    rw [hv] at hv'
    cases ok_inj_ff hv'
    -- a64: `sanitise_for_tcb` (the receiver's `VCPU` word, on `R0`)
    refine once_gstep (W0 := fun _ => False) hR0 (fun _ h => h.elim) (R.regs.sanitise_for_tcb_nz _ _ _) h
      (fun r1 e1 => ?_) (fun r1 e1 hk' Wd' _ => ?_)
    · rw [R.regs.sanitise_for_tcb_eq] at e1 ⊢
      rw [Fl4ProofsA64.P2.PathObl.regs.sanitise_for_tcb.guard (gS := PathObl.guard st R0 (fun _ => False)) s rcv r v hvc]
      exact e1
    rw [R.regs.sanitise_for_tcb_eq] at e1
    obtain ⟨i4, -, rfl⟩ := bind_shape e1
    replace h := hk'
    dsimp only at h ⊢
    simp only [SProg.sbind, Once]
    intro s' hs'
    simp only [interp] at h
    obtain ⟨s'', hs'', h⟩ := bok.mp h
    rw [hs'] at hs''
    cases ok_inj_ff hs''
    have hu : ¬ User (regA rcv r) := hrw r hrv
    have hu' : ¬ User (core.num.U64.wrapping_add (core.num.U64.wrapping_add rcv layout.tcb.REGS)
        (core.num.U64.wrapping_mul r 8#u64)) := hu
    rw [if_neg hu', if_neg hu']
    refine once_liftR h (fun i5 hi5 h => ?_)
    obtain ⟨z, hz, hzv⟩ := spec_ex_fd (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hz] at hi5
    have ez : i5 = z := (ok_inj_ff hi5).symm
    have hzv' : i5.val = i.val + 1 := by rw [ez, hzv]; simp
    try simp only [SProg.sbind] at h ⊢
    rw [← hI] at h ⊢
    refine loop1_once_iterU hR0 rcv regs n buf hreg hn hl hrw hvc Ex hEx P hP k hk m i5 s' a _ _ ?_
      (hP s a r i4 s' hPs hrv hs') h
    intro q hq
    unfold E2E.tch at hq
    split at hq
    · rcases hq with e | hq
      · subst e
        exact ⟨fun ⟨j, hj1, hj2, e⟩ => l1W_ne buf (by omega) hil (by omega) e.symm, hEx i hiv⟩
      · exact ⟨fun ⟨j, hj1, hj2, e⟩ => (hT _ hq).1 ⟨j, by omega, hj2, e⟩, (hT _ hq).2⟩
    · exact ⟨fun ⟨j, hj1, hj2, e⟩ => (hT _ hq).1 ⟨j, by omega, hj2, e⟩, (hT _ hq).2⟩

/-- **The second loop reads each buffer word once** (by the iteration budget, as `loop1_once_iterU`). -/
theorem xloop_once_iter {Y : Type} {R0 : U64 → Prop} (hR0 : ∀ q, R0 q → Rd q ∧ ¬ User q)
    (rcv : U64) (buf : U64)
    (hrw : ∀ r : U64, r.val < 384 → ¬ User (regA rcv r)) (hvc : R0 (core.num.U64.wrapping_add rcv 3664#u64))
    (P : S → A → Prop)
    (hP : ∀ s a r v s', P s a → r.val < 384 → st.write s (regA rcv r) v = ok s' → P s' a)
    (k : Unit → SProg Y) {r' : Y × S × A}
    (hk : ∀ s1 a1, P s1 a1 → interp st ar (k ()) s1 a1 = ok r' → ∀ Wd' T', Once st ar Rd User Wd' T' (k ()) s1 a1) :
    ∀ (m : Nat) (i : Usize) (s : S) (a : A) (Wd T : Set U64),
      (∀ q ∈ T, ¬ XRd buf i q) → P s a →
      interp st ar ((SProg.iter (fun x => R.faults.trap_extra_reply_loop.body rcv buf x) m i).sbind k) s a = ok r' →
      Once st ar Rd User Wd T ((SProg.iter (fun x => R.faults.trap_extra_reply_loop.body rcv buf x) m i).sbind k) s a
  | 0, i, s, a, Wd, T, _, _, _ => by simp only [SProg.iter, SProg.sbind, Once]
  | m + 1, i, s, a, Wd, T, hT, hPs, h => by
    rw [SProg.iter, SProg.sbind_assoc] at h ⊢
    generalize hI : SProg.iter (fun x => R.faults.trap_extra_reply_loop.body rcv buf x) m = I at h ⊢
    unfold R.faults.trap_extra_reply_loop.body at h ⊢
    simp only [SProg.pure_eq_ret, SProg.sbind] at h ⊢
    refine once_ite h (fun h1 h => ?_) (fun _ h => ?_)
    swap
    · simp only [SProg.pure_eq_ret, SProg.sbind] at h ⊢
      exact hk s a hPs h Wd T
    unfold R.msg.buf_get R.obj.Tcb.set_reg at h ⊢
    simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, SProg.sbind_assoc, SProg.sbind, SProg.read,
      SProg.write] at h ⊢
    have hj24 : i.val < 24 := by rw [← trap_extra_msg_len]; simpa using h1
    refine once_liftR h (fun r hr h => ?_)
    have hrv : r.val < 384 := by
      have hl : i.val < faults.TRAP_EXTRA_MESSAGE.val.length := by
        rw [faults.TRAP_EXTRA_MESSAGE.property]; simpa using hj24
      rw [eq_ok_of_spec (Aeneas.Std.Array.index_usize_spec _ i hl)] at hr
      cases ok_inj_ff hr
      exact trap_extra_regs_lt _ (List.getElem_mem _)
    simp only [Once]
    refine ⟨fun _ hq => hT _ hq ⟨i, le_refl _, hj24, rfl⟩, fun v hv => ?_⟩
    simp only [interp] at h
    obtain ⟨v', hv', h⟩ := bok.mp h
    rw [hv] at hv'
    cases ok_inj_ff hv'
    refine once_gstep (W0 := fun _ => False) hR0 (fun _ h => h.elim) (R.regs.sanitise_for_tcb_nz _ _ _) h
      (fun r1 e1 => ?_) (fun r1 e1 hk' Wd' _ => ?_)
    · rw [R.regs.sanitise_for_tcb_eq] at e1 ⊢
      rw [Fl4ProofsA64.P2.PathObl.regs.sanitise_for_tcb.guard (gS := PathObl.guard st R0 (fun _ => False)) s rcv r v hvc]
      exact e1
    rw [R.regs.sanitise_for_tcb_eq] at e1
    obtain ⟨i5, -, rfl⟩ := bind_shape e1
    replace h := hk'
    dsimp only at h ⊢
    simp only [SProg.sbind, Once]
    intro s' hs'
    simp only [interp] at h
    obtain ⟨s'', hs'', h⟩ := bok.mp h
    rw [hs'] at hs''
    cases ok_inj_ff hs''
    have hu : ¬ User (regA rcv r) := hrw r hrv
    have hu' : ¬ User (core.num.U64.wrapping_add (core.num.U64.wrapping_add rcv layout.tcb.REGS)
        (core.num.U64.wrapping_mul r 8#u64)) := hu
    rw [if_neg hu', if_neg hu']
    refine once_liftR h (fun i6 hi6 h => ?_)
    obtain ⟨z, hz, hzv⟩ := spec_ex_fd (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hz] at hi6
    have ez : i6 = z := (ok_inj_ff hi6).symm
    have hzv' : i6.val = i.val + 1 := by rw [ez, hzv]; simp
    try simp only [SProg.sbind] at h ⊢
    rw [← hI] at h ⊢
    refine xloop_once_iter hR0 rcv buf hrw hvc P hP k hk m i6 s' a _ _ ?_ (hP s a r i5 s' hPs hrv hs') h
    intro q hq hR
    obtain ⟨j, hj1, hj2, rfl⟩ := hR
    unfold E2E.tch at hq
    split at hq
    · rcases hq with e | hq
      · exact xW_ne buf (by omega) hj24 (by omega) e
      · exact hT _ hq ⟨j, by omega, hj2, rfl⟩
    · exact hT _ hq ⟨j, by omega, hj2, rfl⟩

end loop

/-! ## `handle_fault_reply` to an UnknownSyscall fault -/

section hfr
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A} {Rd User : U64 → Prop}

/-- The replier's buffer lookup is kept by writes of the receiver's registers (`lookup_buf_keep`). -/
theorem lookup_keepU {u t : U64} (hu : TcbAddr u) (htc : TcbAddr t) (hut : u ≠ t) {X s1 : S} (b : Bool)
    (hW : WritesIn st X s1 (XferRegW ({u} : Set U64) ∅)) :
    msg.lookup_ipc_buffer st s1 b t = msg.lookup_ipc_buffer st X b t :=
  lookup_buf_keep htc b fun K h1 h2 _ => hW.mem_eq (field_aligned htc h1 h2) (by
    rintro (⟨y, hy, K', -, hK', -, e⟩ | hb)
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact field_ne htc hu h1 (by omega) (fun e => absurd e.symm hut) e
    · exact hb.elim)

set_option maxHeartbeats 4000000 in
/-- **`Once` through `trap_extra_reply`**: the receiver's `FAULT_W1` and the replier's buffer lookup on `R0`, the
buffer words by `xloop_once_iter`, from a touched set off the words the loop reads at the lookup's buffer. -/
theorem ter_once {Y : Type} {R0 : U64 → Prop} (hR0 : ∀ q, R0 q → Rd q ∧ ¬ User q) {u t : U64}
    (hrw : ∀ r : U64, r.val < 384 → ¬ User (regA u r)) (hw1 : R0 (core.num.U64.wrapping_add u 3392#u64))
    (hvc : R0 (core.num.U64.wrapping_add u 3664#u64)) (hb : RdBuf R0 t) (len : U64)
    {X : S} {a : A} (K : Unit → SProg Y) {r' : Y × S × A}
    (h : interp st ar ((R.faults.trap_extra_reply t u len).sbind K) X a = ok r')
    (P : S → A → Prop) (hP0 : P X a)
    (hP : ∀ s a r v s', P s a → r.val < 384 → st.write s (regA u r) v = ok s' → P s' a)
    (hK : ∀ s1 a1, P s1 a1 → interp st ar (K ()) s1 a1 = ok r' → ∀ Wd' T', Once st ar Rd User Wd' T' (K ()) s1 a1)
    (Wd T : Set U64) (hT : ∀ b, msg.lookup_ipc_buffer st X false t = ok b → ∀ q ∈ T, ¬ XRd b 0#usize q) :
    Once st ar Rd User Wd T ((R.faults.trap_extra_reply t u len).sbind K) X a := by
  have hW0 : ∀ q, (fun _ => False) q → ¬ User q := fun _ h => h.elim
  unfold R.faults.trap_extra_reply at h ⊢
  simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, SProg.sbind_assoc] at h ⊢
  refine once_liftR h (fun i _ h => ?_)
  refine once_ite h (fun _ h => ?_) (fun _ h => ?_)
  · simp only [SProg.sbind] at h ⊢
    exact hK X a hP0 h Wd T
  simp only [SProg.sbind_assoc] at h ⊢
  -- FAULT_W1
  refine once_gstep (W0 := fun _ => False) hR0 hW0 (R.obj.Tcb.fault_w1_nz _) h (fun r e1 => ?_)
    (fun r e1 hk Wd1 _ => ?_)
  · rw [R.obj.Tcb.fault_w1_eq] at e1 ⊢
    rw [obj.Tcb.fault_w1.guard (gS := PathObl.guard st R0 (fun _ => False)) u X hw1]
    exact e1
  replace h := hk
  rw [R.obj.Tcb.fault_w1_eq] at e1
  obtain ⟨w, -, rfl⟩ := bind_shape e1
  dsimp only at h ⊢
  refine once_ite h (fun _ h => ?_) (fun _ h => ?_)
  · simp only [SProg.sbind] at h ⊢
    exact hK X a hP0 h Wd1 T
  simp only [SProg.sbind_assoc] at h ⊢
  -- the buffer
  refine once_gstep (W0 := fun _ => False) hR0 hW0 (R.msg.lookup_ipc_buffer_nz _ _) h (fun r e1 => ?_)
    (fun r e1 hk Wd2 _ => ?_)
  · rw [R.msg.lookup_ipc_buffer_eq] at e1 ⊢
    rw [msg.lookup_ipc_buffer.guardB (gS := PathObl.guard st R0 (fun _ => False)) X false t hb]
    exact e1
  replace h := hk
  rw [R.msg.lookup_ipc_buffer_eq] at e1
  obtain ⟨buf, ebuf, rfl⟩ := bind_shape e1
  dsimp only at h ⊢
  refine once_ite h (fun _ h => ?_) (fun _ h => ?_)
  · simp only [SProg.sbind] at h ⊢
    exact hK X a hP0 h Wd2 T
  unfold R.faults.trap_extra_reply_loop at h ⊢
  exact xloop_once_iter hR0 u buf hrw hvc P hP K hK _ 0#usize X a Wd2 T (hT buf ebuf) hP0 h

set_option maxHeartbeats 4000000 in
/-- **`Once` through the reply to an UnknownSyscall fault** (x86_64's `hfr_once`; AArch64: the receiver's
`FAULT_W1` (`hw1`) and `VCPU` (`hvc`) words on `R0`, the replier `t` a TCB other than `u`; module docstring). -/
theorem hfr_once {Y : Type} {R0 : U64 → Prop} (hR0 : ∀ q, R0 q → Rd q ∧ ¬ User q)
    {u t : U64} (hu : TcbAddr u) (htc : TcbAddr t) (hut : u ≠ t)
    (hrw : ∀ r : U64, r.val < 384 → ¬ User (regA u r))
    (hmi : R0 (regA t layout.reg.MSG_INFO)) (hft : R0 (core.num.U64.wrapping_add u 3376#u64))
    (hsr : Regs R0 t) (hb : RdBuf R0 t) (hw1 : R0 (core.num.U64.wrapping_add u 3392#u64))
    (hvc : R0 (core.num.U64.wrapping_add u 3664#u64))
    {X : S} {a : A} (hty : L.mem X (faultA u) = fl4_abi.consts.fault.UnknownSyscall)
    (K : Bool → SProg Y) {r' : Y × S × A}
    (h : interp st ar ((R.faults.handle_fault_reply u t).sbind K) X a = ok r')
    (hK : ∀ s1 b, WritesIn st X s1 (XferRegW ({u} : Set U64) ∅) → interp st ar (K b) s1 a = ok r' →
      ∀ Wd' T', Once st ar Rd User Wd' T' (K b) s1 a)
    (Wd : Set U64) : Once st ar Rd User Wd ∅ ((R.faults.handle_fault_reply u t).sbind K) X a := by
  have hW0 : ∀ q, (fun q => ¬ User q) q → ¬ User q := fun _ h => h
  have hrw' : Regs (fun q => ¬ User q) u := fun r hr => hrw r hr
  have hTu : TcbPlaced ({u} : Set U64) := fun y hy => by rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hu
  let P : S → A → Prop := fun s1 a1 => WritesIn st X s1 (XferRegW ({u} : Set U64) ∅) ∧ a1 = a
  have hP : ∀ s1 a1 r v s', P s1 a1 → r.val < 384 → st.write s1 (regA u r) v = ok s' → P s' a1 := by
    rintro s1 a1 r v s' ⟨hW, rfl⟩ hr hw
    rw [L.write_eq] at hw
    cases ok_inj_ff hw
    obtain ⟨Ko, hKo, e⟩ := regA_eq hu hr
    refine ⟨hW.trans1 ((writesIn_wr (by rw [e]; exact field_aligned hu (by omega) (by omega))).mono
      fun b hb' => ?_), rfl⟩
    rw [hb', e]
    exact Or.inl ⟨u, rfl, Ko, by omega, by omega, by omega, rfl⟩
  unfold R.faults.handle_fault_reply at h ⊢
  simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, SProg.sbind_assoc] at h ⊢
  -- msg_info
  refine once_gstep (W0 := fun q => ¬ User q) hR0 hW0 (R.msg.msg_info_nz _) h (fun r h1 => ?_)
    (fun r h1 hk Wd _ => ?_)
  · rw [R.msg.msg_info_eq] at h1 ⊢
    rw [msg.msg_info.guard (gS := PathObl.guard st R0 (fun q => ¬ User q)) X t hmi]
    exact h1
  replace h := hk
  rw [R.msg.msg_info_eq] at h1
  obtain ⟨tag, -, rfl⟩ := bind_shape h1
  dsimp only at h ⊢
  -- fault_type
  refine once_gstep (W0 := fun q => ¬ User q) hR0 hW0 (R.obj.Tcb.fault_type_nz _) h (fun r h1 => ?_)
    (fun r h1 hk Wd _ => ?_)
  · rw [R.obj.Tcb.fault_type_eq] at h1 ⊢
    rw [obj.Tcb.fault_type.guard (gS := PathObl.guard st R0 (fun q => ¬ User q)) u X hft]
    exact h1
  replace h := hk
  rw [R.obj.Tcb.fault_type_eq] at h1
  obtain ⟨ty, ety, rfl⟩ := bind_shape h1
  dsimp only at h ⊢
  rw [fault_type_ok, hty] at ety
  cases ok_inj_ff ety
  rw [if_neg us_ne_cap, if_pos rfl] at h ⊢
  simp only [SProg.sbind] at h ⊢
  -- the end: `trap_extra_reply` from a state the register writes reach, the touched set off its words
  have tail : ∀ (s1 : S) (Wd1 T1 : Set U64), P s1 a →
      (∀ b, msg.lookup_ipc_buffer st s1 false t = ok b → ∀ q ∈ T1, ¬ XRd b 0#usize q) →
      interp st ar ((R.faults.trap_extra_reply t u tag.length).sbind fun _ => K (decide (tag.label = 0#u64))) s1 a
        = ok r' →
      Once st ar Rd User Wd1 T1 ((R.faults.trap_extra_reply t u tag.length).sbind
        fun _ => K (decide (tag.label = 0#u64))) s1 a := by
    intro s1 Wd1 T1 hP1 hT1 h'
    exact ter_once hR0 hrw hw1 hvc hb _ _ h' P hP1 hP (fun s2 a2 ⟨hW, e⟩ h'' Wd' T' => by
      subst e; exact hK s2 _ hW h'' Wd' T') Wd1 T1 hT1
  -- copy_mrs_fault_reply
  unfold R.faults.copy_mrs_fault_reply at h ⊢
  simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, SProg.sbind_assoc, SProg.sbind] at h ⊢
  -- the count `n`
  refine once_gstep (W0 := fun q => ¬ User q) hR0 hW0 (by unfold SProg.blk; split <;> trivial) h
    (fun r h1 => ?_) (fun r h1 hk Wd _ => ?_)
  · unfold SProg.blk at h1 ⊢
    split_ifs at h1 ⊢ <;> (simp only [interp] at h1 ⊢; exact h1)
  replace h := hk
  obtain ⟨n, X1, a1⟩ := r
  have hn : n.val ≤ (Slice.len (Array.to_slice faults.SYSCALL_MESSAGE)).val ∧ X1 = X ∧ a1 = a := by
    unfold SProg.blk at h1
    split at h1
    · simp only [interp, ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      refine ⟨?_, rfl, rfl⟩
      rename_i hlt
      have := hlt
      simp only [UScalar.lt_equiv] at this
      have e : (UScalar.cast .Usize tag.length).val = tag.length.val := by
        have := syscall_message_len
        simp only [UScalar.cast_val_eq, UScalarTy.numBits] at *
        rcases System.Platform.numBits_eq with e | e <;> simp only [e] at * <;> scalar_tac
      rw [e]
      have e2 := usize_cast_val (Slice.len (Array.to_slice faults.SYSCALL_MESSAGE))
      omega
    · simp only [interp, ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      exact ⟨le_refl _, rfl, rfl⟩
  obtain ⟨hn, h2, h3⟩ := hn
  subst X1
  subst a1
  dsimp only at h ⊢
  -- loop 0 (registers)
  refine once_gstep (W0 := fun q => ¬ User q) hR0 hW0 (R.faults.copy_mrs_fault_reply_loop0_nz _ _ _ _ _) h
    (fun r h1 => ?_) (fun r h1 hk Wd _ => ?_)
  · rw [R.faults.copy_mrs_fault_reply_loop0_eq] at h1 ⊢
    rw [faults.copy_mrs_fault_reply_loop0.guard (gS := PathObl.guard st R0 (fun q => ¬ User q)) X t u _ n _
      syscall_message_lt hsr hrw' hvc]
    exact h1
  replace h := hk
  rw [R.faults.copy_mrs_fault_reply_loop0_eq] at h1
  obtain ⟨⟨X2, i2⟩, e0, rfl⟩ := bind_shape h1
  dsimp only at h ⊢
  have w02 : WritesIn st X X2 (XferRegW ({u} : Set U64) ∅) := by
    have := faults.copy_mrs_fault_reply_loop0.rg (st := st) (L := L) (T := ({u} : Set U64)) (s0 := X) hTu
      (Set.mem_singleton _) syscall_message_lt (WritesIn.refl _ _) (snd := t) (n := n) (i := 0#usize)
    rw [e0, WP.spec_ok] at this; exact this
  refine once_ite h (fun hlt h => ?_) (fun _ h => ?_)
  swap
  · simp only [SProg.sbind] at h ⊢
    exact tail X2 Wd ∅ ⟨w02, rfl⟩ (fun _ _ q hq => absurd hq (Set.notMem_empty _)) h
  -- the buffer
  rw [SProg.sbind_assoc] at h ⊢
  refine once_gstep (W0 := fun q => ¬ User q) hR0 hW0 (R.msg.lookup_ipc_buffer_nz _ _) h
    (fun r h1 => ?_) (fun r h1 hk Wd _ => ?_)
  · rw [R.msg.lookup_ipc_buffer_eq] at h1 ⊢
    rw [msg.lookup_ipc_buffer.guardB (gS := PathObl.guard st R0 (fun q => ¬ User q)) X2 false t hb]
    exact h1
  replace h := hk
  rw [R.msg.lookup_ipc_buffer_eq] at h1
  obtain ⟨buf, ebuf, rfl⟩ := bind_shape h1
  dsimp only at h ⊢
  refine once_ite h (fun hne h => ?_) (fun _ h => ?_)
  swap
  · simp only [SProg.sbind] at h ⊢
    exact tail X2 Wd ∅ ⟨w02, rfl⟩ (fun _ _ q hq => absurd hq (Set.notMem_empty _)) h
  -- loop 1 (the buffer words), then the second loop off its words
  have eb : ∀ s1, P s1 a → msg.lookup_ipc_buffer st s1 false t = ok buf := fun s1 hP1 => by
    rw [lookup_keepU hu htc hut false hP1.1, ← lookup_keepU hu htc hut false w02, ebuf]
  try rw [SProg.sbind_assoc] at h ⊢
  unfold R.faults.copy_mrs_fault_reply_loop1 at h ⊢
  refine loop1_once_iterU hR0 u _ n buf syscall_message_lt hn syscall_message_len hrw hvc (XRd buf 0#usize)
    (fun j hj hx => by
      obtain ⟨j', -, hj', e⟩ := hx
      have hn12 : n.val ≤ 12 := by
        simpa [faults.SYSCALL_MESSAGE, Aeneas.Std.Array.make, Aeneas.Std.Array.to_slice] using hn
      exact l1W_xW buf (i := j) (j := j') (by omega) hj' e) P hP _ ?_ _ i2 X2 a Wd ∅
    (fun _ hq => absurd hq (Set.notMem_empty _)) ⟨w02, rfl⟩ h
  rintro s1 a1 ⟨hW, rfl⟩ h' Wd' T' hT'
  exact tail s1 Wd' T' ⟨hW, rfl⟩ (fun b hb' => by rw [eb s1 ⟨hW, rfl⟩] at hb'; cases ok_inj_ff hb'; exact hT') h'

end hfr

end Fl4ProofsA64.P2.PathObl
