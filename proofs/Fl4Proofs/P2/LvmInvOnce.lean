/-
# P2 (localvm, line P2-LVM gen 6): `ReadOnce` of the VCPU state invocations, the two racy sites

The accepted VCPU state invocations read user words in two places (gen 5): `X86VCPUWriteRegisters`' loop over the IPC
buffer, and `syscall.reply_error`'s buffer word `DEBUG_MESSAGE_START + 1` on every `Sys` error reply. Here those two
parts of the `OnceTree` walk (the walk from the root to `vcpu.decode` and the assembly into `ReadOnce`: gen 7,
`P2/LvmInvOnceT.lean`).

The error reply:

* `mrW b j`: the buffer word `msg.set_mr _ b j` writes (`j ≥ N_MSG_REGISTERS`); **`once_setmr`**: `Once` through one
  `set_mr` (a register on the guard, or that buffer word), the continuation from any touched set holding the
  word written;
* **`once_errmrs`**: `Once` through `syscall.error_mrs t b e` for every error `e`: register MRs, and for a lookup
  failure the message word 4 (`mrW b 4`), the continuation from `{mrW b 4}`;
* **`once_vpostE`**: `Once` through `vinvPost`'s `Sys` error arm (`InvCMDecOnce.once_replyErrG` with
  `once_errmrs`: the buffer word `DEBUG_MESSAGE_START + 1 = 7` is not `mrW b 4`).

`X86VCPUWriteRegisters` with `length ≥ 15`:

* `mrW_val` / `mrW_ne` (distinct buffer words for distinct indices below 127); **`once_sarg`**: `Once` through one
  `syscall_arg` (a register on the guard, or the buffer word `mrW b i` not touched before);
* **`loop0_once_iter`**: `Once` through `vcpu.decode_loop0` (the 15 message words, the `REGS` writes on the guard),
  as `SlOnceL.loop1_once_iter`;
* **`once_decWR`**: `Once` through `R.vcpu.decode` at that label: the common prefix on the guard (`DecH0`), the loop,
  `RAX`, `set_thread_state`; the continuation from every touched set.

No premises.
-/
import Fl4Proofs.P2.InvCMDecOnce
import Fl4Proofs.P2.AccessLvmInvA
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2.PathObl
open fl4_core Fl4Proofs.P1 Fl4Proofs.P0.Consts
open Fl4Proofs.P2.E2E (Once)

section err
open Classical
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A} {Rd User : U64 → Prop}

/-- The buffer word `msg.set_mr _ b j _` writes when `j` is past the message registers. -/
def mrW (b j : U64) : U64 :=
  core.num.U64.wrapping_add b (core.num.U64.wrapping_mul (core.num.U64.wrapping_add j 1#u64) 8#u64)

/-- **`Once` through one `set_mr`**: a register (on the guard) or the buffer word `mrW b j`; the continuation from
any touched set `T'` holding `T` and, past the registers, that word. -/
theorem once_setmr {Z : Type} {R0 W0 : U64 → Prop} (hR0 : ∀ q, R0 q → Rd q ∧ ¬ User q)
    (hW0 : ∀ q, W0 q → ¬ User q) {t b j val : U64} (hrw : Regs W0 t) {k : U64 → SProg Z} {x : S} {a : A}
    {Wd T T' : Set U64} (hT : T ⊆ T') (hq : ¬ j < msg.N_MSG_REGISTERS → mrW b j ∈ T')
    {r1 : Z × S × A} {r0 : U64 × S × A}
    (h : interp st ar ((R.msg.set_mr t b j val).sbind k) x a = ok r1)
    (hd : interp st ar (R.msg.set_mr t b j val) x a = ok r0)
    (hk : interp st ar (k r0.1) r0.2.1 r0.2.2 = ok r1 → ∀ Wd', Once st ar Rd User Wd' T' (k r0.1) r0.2.1 r0.2.2) :
    Once st ar Rd User Wd T ((R.msg.set_mr t b j val).sbind k) x a := by
  have hd' : interp st ar ((R.msg.set_mr t b j val).sbind SProg.ret) x a = ok r0 := by
    rw [SProg.sbind_ret]; exact hd
  clear hd
  unfold R.msg.set_mr at h hd' ⊢
  simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, SProg.sbind_assoc, SProg.sbind] at h hd' ⊢
  by_cases hj : j < msg.N_MSG_REGISTERS
  · rw [if_pos hj] at h hd' ⊢
    simp only [SProg.sbind_assoc] at h hd' ⊢
    refine once_liftR h (fun i1 ei1 h => ?_)
    have hd1 := hd_liftR hd' ei1
    refine once_gstep hR0 hW0 (R.obj.Tcb.set_reg_nz _ _ _) h (fun r h1 => ?_) (fun r h1 hk2 Wd' _ => ?_)
    · rw [R.obj.Tcb.set_reg_eq] at h1 ⊢
      rw [obj.Tcb.set_reg.guard (gS := PathObl.guard st R0 W0) t x _ _
        (hrw _ (post_of_ok (msg.msg_register.lt _) ei1))]
      exact h1
    have hd2 := hd_step hd1 h1
    rw [R.obj.Tcb.set_reg_eq] at h1
    obtain ⟨x', -, rfl⟩ := bind_shape h1
    dsimp only at hk2 hd2 ⊢
    simp only [SProg.sbind, interp_ret'] at hd2 hk2 ⊢
    cases ok_inj_ff hd2
    exact once_mono _ _ _ _ _ _ _ (hk hk2 Wd') subset_rfl hT
  · rw [if_neg hj] at h hd' ⊢
    by_cases hb : (b != 0#u64) = true
    · rw [if_pos hb] at h hd' ⊢
      simp only [SProg.sbind_assoc] at h hd' ⊢
      unfold R.msg.buf_set at h hd' ⊢
      simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, SProg.write, SProg.sbind] at h hd' ⊢
      simp only [Once]
      intro s' hs'
      simp only [interp] at h hd'
      obtain ⟨s'', hs'', h⟩ := bok.mp h
      obtain ⟨s3, hs3, hd'⟩ := bok.mp hd'
      rw [hs'] at hs'' hs3
      cases ok_inj_ff hs''
      cases ok_inj_ff hs3
      try simp only [SProg.sbind, interp_ret'] at hd' h ⊢
      cases ok_inj_ff hd'
      have K := hk h
      by_cases hu : User (core.num.U64.wrapping_add b
        (core.num.U64.wrapping_mul (core.num.U64.wrapping_add j 1#u64) 8#u64))
      · rw [if_pos hu, if_pos hu]
        exact once_mono _ _ _ _ _ _ _ (K _) subset_rfl (Set.insert_subset (hq hj) hT)
      · rw [if_neg hu, if_neg hu]
        exact once_mono _ _ _ _ _ _ _ (K _) subset_rfl hT
    · rw [if_neg hb] at h hd' ⊢
      simp only [SProg.sbind, interp_ret'] at hd' h ⊢
      cases ok_inj_ff hd'
      exact once_mono _ _ _ _ _ _ _ (hk h Wd) subset_rfl hT

theorem nmr_lt {j : U64} (h : j.val < 4) : j < msg.N_MSG_REGISTERS := by
  rw [n_msg_regs]; scalar_tac

set_option maxHeartbeats 4000000 in
/-- **`Once` through `syscall.error_mrs t b e`** (module docstring): from the empty touched set, the continuation from
`{mrW b 4}`. -/
theorem once_errmrs {Z : Type} {R0 W0 : U64 → Prop} (hR0 : ∀ q, R0 q → Rd q ∧ ¬ User q)
    (hW0 : ∀ q, W0 q → ¬ User q) {t : U64} (hrw : Regs W0 t) (b : U64) (e : error.SysError) {x1 : S} {a1 : A}
    {k : U64 → SProg Z} {Wd1 : Set U64} {r1 : Z × S × A} {r0 : U64 × S × A}
    (h : interp st ar ((R.syscall.error_mrs t b e).sbind k) x1 a1 = ok r1)
    (hd : interp st ar (R.syscall.error_mrs t b e) x1 a1 = ok r0)
    (hk : interp st ar (k r0.1) r0.2.1 r0.2.2 = ok r1 →
      ∀ Wd', Once st ar Rd User Wd' {mrW b 4#u64} (k r0.1) r0.2.1 r0.2.2) :
    Once st ar Rd User Wd1 ∅ ((R.syscall.error_mrs t b e).sbind k) x1 a1 := by
  have e0 : ∀ j : U64, j.val < 4 → ¬ ¬ j < msg.N_MSG_REGISTERS := fun j hj h => h (nmr_lt hj)
  have z : (∅ : Set U64) ⊆ {mrW b 4#u64} := Set.empty_subset _
  -- one register `set_mr` followed by a continuation
  have one : ∀ {Y : Type} (j v : U64) (hj : j.val < 4) {f : U64 → SProg Y} {g : U64 → SProg U64} {x : S} {a : A}
      {T : Set U64} {ry : Y × S × A} {rg : U64 × S × A},
      T ⊆ {mrW b 4#u64} → interp st ar ((R.msg.set_mr t b j v).sbind f) x a = ok ry →
      interp st ar ((R.msg.set_mr t b j v).sbind g) x a = ok rg →
      (∀ r : U64 × S × A, interp st ar (f r.1) r.2.1 r.2.2 = ok ry → interp st ar (g r.1) r.2.1 r.2.2 = ok rg →
        ∀ Wd', Once st ar Rd User Wd' {mrW b 4#u64} (f r.1) r.2.1 r.2.2) →
      ∀ Wd, Once st ar Rd User Wd T ((R.msg.set_mr t b j v).sbind f) x a := by
    intro Y j v hj f g x a T ry rg hT h hg hf Wd
    obtain ⟨r, hr, hr2⟩ := bind_eq_ok' ((interp_sbind _ _ _ _ _ _).symm.trans h)
    obtain ⟨r', hr', hg2⟩ := bind_eq_ok' ((interp_sbind _ _ _ _ _ _).symm.trans hg)
    rw [hr] at hr'
    cases ok_inj_ff hr'
    exact once_setmr hR0 hW0 hrw hT (fun hn => absurd hn (e0 j hj)) h hr (fun h2 Wd' => hf r h2 hg2 Wd')
  -- the last `set_mr` of the error words
  have last : ∀ (j v : U64) {x : S} {a : A} {T : Set U64}, (j.val < 4 ∨ j = 4#u64) → T ⊆ {mrW b 4#u64} →
      interp st ar ((R.msg.set_mr t b j v).sbind k) x a = ok r1 →
      interp st ar (R.msg.set_mr t b j v) x a = ok r0 →
      ∀ Wd, Once st ar Rd User Wd T ((R.msg.set_mr t b j v).sbind k) x a := by
    intro j v x a T hj hT h hd Wd
    refine once_setmr hR0 hW0 hrw hT (fun hn => ?_) h hd hk
    rcases hj with hj | rfl
    · exact absurd (nmr_lt hj) hn
    · exact Set.mem_singleton _
  have w1 : ∀ c : U64, c.val < 3 → (core.num.U64.wrapping_add 1#u64 c).val < 4 := fun c hc => by
    rw [core.num.U64.wrapping_add_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have w3 : core.num.U64.wrapping_add 1#u64 3#u64 = 4#u64 := by
    first | rfl | decide | (apply UScalar.eq_of_val_eq; rw [core.num.U64.wrapping_add_val_eq]; simp)
  -- the lookup failure's words, from message word 1
  have lkf : ∀ (lf : error.LookupFault) {x : S} {a : A} {T : Set U64}, T ⊆ {mrW b 4#u64} →
      interp st ar ((R.faults.set_mrs_lookup_failure_at t b lf 1#u64).sbind k) x a = ok r1 →
      interp st ar (R.faults.set_mrs_lookup_failure_at t b lf 1#u64) x a = ok r0 →
      ∀ Wd, Once st ar Rd User Wd T ((R.faults.set_mrs_lookup_failure_at t b lf 1#u64).sbind k) x a := by
    intro lf x a T hT h hd Wd
    unfold R.faults.set_mrs_lookup_failure_at R.faults.set_mrs_lookup_failure at h hd ⊢
    simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, SProg.sbind_assoc, SProg.sbind] at h hd ⊢
    refine once_liftR h (fun i ei h => ?_)
    have hd1 := hd_liftR hd ei
    refine one _ _ (by simp) hT h hd1 (fun r h2 hd2 Wd' => ?_) _
    cases lf with
    | InvalidRoot =>
      simp only [SProg.sbind, interp_ret'] at h2 hd2 ⊢
      cases ok_inj_ff hd2
      exact hk h2 Wd'
    | MissingCapability bl =>
      simp only [SProg.sbind] at h2 hd2 ⊢
      exact last _ _ (Or.inl (w1 1#u64 (by simp))) subset_rfl h2 hd2 _
    | DepthMismatch bf bl =>
      simp only [SProg.sbind, SProg.sbind_assoc] at h2 hd2 ⊢
      exact one _ _ (w1 1#u64 (by simp)) subset_rfl h2 hd2 (fun r' h3 hd3 Wd'' =>
        last _ _ (Or.inl (w1 2#u64 (by simp))) subset_rfl h3 hd3 _) _
    | GuardMismatch gf bl gs =>
      simp only [SProg.sbind, SProg.sbind_assoc] at h2 hd2 ⊢
      exact one _ _ (w1 1#u64 (by simp)) subset_rfl h2 hd2 (fun r' h3 hd3 Wd'' =>
        one _ _ (w1 2#u64 (by simp)) subset_rfl h3 hd3 (fun r'' h4 hd4 Wd3 =>
          last _ _ (Or.inr w3) subset_rfl h4 hd4 _) _) _
  unfold R.syscall.error_mrs at h hd ⊢
  cases e with
  | InvalidArgument arg => exact last _ _ (Or.inl (by simp)) z h hd _
  | InvalidCapability arg => exact last _ _ (Or.inl (by simp)) z h hd _
  | NotEnoughMemory bytes => exact last _ _ (Or.inl (by simp)) z h hd _
  | RangeError mn mx =>
    simp only [SProg.bind_eq_sbind, SProg.sbind_assoc] at h hd ⊢
    exact one _ _ (by simp) z h hd (fun r h2 hd2 Wd' => last _ _ (Or.inl (by simp)) subset_rfl h2 hd2 Wd') _
  | FailedLookup src lf =>
    simp only [SProg.bind_eq_sbind, SProg.sbind_assoc] at h hd ⊢
    by_cases hs : src = true
    · rw [if_pos hs] at h hd ⊢
      simp only [SProg.sbind_assoc] at h hd ⊢
      exact one _ _ (by simp) z h hd (fun r h2 hd2 Wd' => lkf lf subset_rfl h2 hd2 Wd') _
    · rw [if_neg hs] at h hd ⊢
      simp only [SProg.sbind_assoc] at h hd ⊢
      exact one _ _ (by simp) z h hd (fun r h2 hd2 Wd' => lkf lf subset_rfl h2 hd2 Wd') _
  | _ =>
    simp only [SProg.pure_eq_ret, SProg.sbind, interp_ret'] at h hd ⊢
    cases ok_inj_ff hd
    exact once_mono _ _ _ _ _ _ _ (hk h Wd1) subset_rfl z

/-- The error reply's buffer word (`DEBUG_MESSAGE_START + 1 = 7`) is not message word 4's. -/
theorem dbg_ne_mr4 (b i : U64) (hi : syscall.DEBUG_MESSAGE_START + 1#u64 = ok i) :
    core.num.U64.wrapping_add b (core.num.U64.wrapping_mul i 8#u64) ∉ ({mrW b 4#u64} : Set U64) := by
  intro hm
  obtain ⟨z, hz, hzv⟩ := spec_ex_fd (U64.add_spec (x := syscall.DEBUG_MESSAGE_START) (y := 1#u64) (by scalar_tac))
  rw [hz] at hi
  cases ok_inj_ff hi
  have e := congrArg UScalar.val (Set.mem_singleton_iff.mp hm)
  unfold mrW at e
  have hb := b.hBounds
  simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, hzv,
    syscall.DEBUG_MESSAGE_START.val_eq] at e
  simp [U64.size_def, U64.numBits, UScalarTy.numBits] at e hb
  omega

set_option maxHeartbeats 4000000 in
/-- **`Once` through `vinvPost`'s `Sys` error arm** (module docstring): the error reply (`SysCall`) or nothing
(`SysSend`); the continuation holds for every touched set. -/
theorem once_vpostE {Y : Type} {R0 W0 : U64 → Prop} (hR0 : ∀ q, R0 q → Rd q ∧ ¬ User q)
    (hW0 : ∀ q, W0 q → ¬ User q) {t sl : U64} {number : I64} {e : error.SysError}
    (hsl : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok sl)
    (hI : R0 (core.num.U64.wrapping_add t 3512#u64)) (h0 : R0 sl) (h8 : R0 (core.num.U64.wrapping_add sl 8#u64))
    (hrw : Regs W0 t) {K : Unit → SProg Y} {x : S} {a : A} {Wd : Set U64} {r' : Y × S × A} {w : Unit × S × A}
    (h : interp st ar ((R.vinvPost t number (.Err (.Sys e))).sbind K) x a = ok r')
    (hd : interp st ar (R.vinvPost t number (.Err (.Sys e))) x a = ok w)
    (hK : interp st ar (K ()) w.2.1 w.2.2 = ok r' → ∀ Wd' T', Once st ar Rd User Wd' T' (K ()) w.2.1 w.2.2) :
    Once st ar Rd User Wd ∅ ((R.vinvPost t number (.Err (.Sys e))).sbind K) x a := by
  have hd' : interp st ar ((R.vinvPost t number (.Err (.Sys e))).sbind SProg.ret) x a = ok w := by
    rw [SProg.sbind_ret]; exact hd
  clear hd
  unfold R.vinvPost at h hd' ⊢
  simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, SProg.blk, SProg.sbind_assoc, SProg.sbind] at h hd' ⊢
  by_cases hn : number = fl4_abi.syscall.SysCall
  · rw [if_pos hn] at h hd' ⊢
    rw [interp_sbind] at hd'
    obtain ⟨w0, hw0, hd'⟩ := bind_eq_ok' hd'
    rw [interp_ret'] at hd'
    cases ok_inj_ff hd'
    exact once_replyErrG hR0 hW0 hsl hI h0 h8 (hrw _ (by simp [layout.reg.BADGE])) (fun b => {mrW b 4#u64})
      dbg_ne_mr4 (fun b x1 a1 k Wd1 r1 r0 h hd hk => once_errmrs hR0 hW0 hrw b e h hd hk) h hw0 hK
  · rw [if_neg hn] at h hd' ⊢
    simp only [SProg.sbind, interp_ret'] at hd' h ⊢
    cases ok_inj_ff hd'
    exact hK h Wd ∅

/-! ## `X86VCPUWriteRegisters`' loop -/

theorem mrW_val (b j : U64) (hj : j.val < 127) : (mrW b j).val = (b.val + 8 * (j.val + 1)) % 2 ^ 64 := by
  have h1 : (core.num.U64.wrapping_add j 1#u64).val = j.val + 1 := by
    rw [core.num.U64.wrapping_add_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have h2 : (core.num.U64.wrapping_mul (core.num.U64.wrapping_add j 1#u64) 8#u64).val = 8 * (j.val + 1) := by
    rw [core.num.U64.wrapping_mul_val_eq, h1]; simp [U64.size_def, U64.numBits]; omega
  unfold mrW
  rw [core.num.U64.wrapping_add_val_eq, h2]
  simp [U64.size_def, U64.numBits]

theorem mrW_ne (b : U64) {i j : U64} (hi : i.val < 127) (hj : j.val < 127) (h : i.val ≠ j.val) : mrW b i ≠ mrW b j := by
  intro e
  have e' := congrArg UScalar.val e
  rw [mrW_val b i hi, mrW_val b j hj] at e'
  have hb := b.hBounds
  simp only [U64.size_def, U64.numBits, UScalarTy.numBits] at hb
  omega

/-- **`Once` through one `syscall_arg`**: a message register (on the guard) or the buffer word `mrW b i`, not touched
before; the continuation from any touched set `T'` holding `T` and, past the registers, that word. -/
theorem once_sarg {Z : Type} {R0 : U64 → Prop} (hR0 : ∀ q, R0 q → Rd q ∧ ¬ User q) {t b i : U64}
    (hrg : Regs R0 t) {k : U64 → SProg Z} {x : S} {a : A} {Wd T T' : Set U64} (hT : T ⊆ T')
    (hq : ¬ i < msg.N_MSG_REGISTERS → mrW b i ∈ T' ∧ mrW b i ∉ T) {r1 : Z × S × A}
    (h : interp st ar ((R.msg.syscall_arg t b i).sbind k) x a = ok r1)
    (hk : ∀ v, interp st ar (k v) x a = ok r1 → ∀ Wd', Once st ar Rd User Wd' T' (k v) x a) :
    Once st ar Rd User Wd T ((R.msg.syscall_arg t b i).sbind k) x a := by
  by_cases hi : i < msg.N_MSG_REGISTERS
  · unfold R.msg.syscall_arg at h ⊢
    rw [if_pos hi] at h ⊢
    simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, SProg.sbind_assoc, SProg.sbind] at h ⊢
    refine once_liftR h (fun i1 ei1 h => ?_)
    refine once_gstep (W0 := fun _ => False) hR0 (fun _ h => h.elim) (R.obj.Tcb.reg_nz _ _) h
      (fun r h1 => ?_) (fun r h1 hk2 Wd' _ => ?_)
    · rw [R.obj.Tcb.reg_eq] at h1 ⊢
      rw [obj.Tcb.reg.guard (gS := PathObl.guard st R0 (fun _ => False)) _ x _
        (hrg _ (post_of_ok (msg.msg_register.lt _) ei1))]
      exact h1
    rw [R.obj.Tcb.reg_eq] at h1
    obtain ⟨vv, -, rfl⟩ := bind_shape h1
    exact once_mono _ _ _ _ _ _ _ (hk _ hk2 Wd') subset_rfl hT
  · obtain ⟨h1, h2⟩ := hq hi
    exact once_sargB hi h h h2
      (fun v hv _ => once_mono _ _ _ _ _ _ _ (hk v hv Wd) subset_rfl (Set.insert_subset h1 hT))

set_option maxHeartbeats 4000000 in
/-- **`X86VCPUWriteRegisters`' loop reads each buffer word once** (module docstring): the message words `i`, the
registers below `N_MSG_REGISTERS` on the guard and the buffer words `mrW buf i` from a touched set holding none of the
words still to be read; the `REGS` writes (`hvs`: on `W0`, keeping `P`); the continuation from every touched set at
every `P` state. -/
theorem loop0_once_iter {Y : Type} {R0 W0 : U64 → Prop} (hR0 : ∀ q, R0 q → Rd q ∧ ¬ User q)
    (hW0 : ∀ q, W0 q → ¬ User q) {v buf ct : U64} (hrg : Regs R0 ct) (P : S → Prop)
    (hvs : ∀ s (i i1 i2 val : U64), P s → i.val < 15 → i * 8#u64 = ok i1 → vcpu.REGS + i1 = ok i2 →
      W0 (core.num.U64.wrapping_add v i2) ∧ P (L.wr s (core.num.U64.wrapping_add v i2) val))
    (k : Unit → SProg Y) {r' : Y × S × A}
    (hk : ∀ s1 a1, P s1 → interp st ar (k ()) s1 a1 = ok r' → ∀ Wd' T', Once st ar Rd User Wd' T' (k ()) s1 a1) :
    ∀ (m : Nat) (i : U64) (s : S) (a : A) (Wd T : Set U64),
      (∀ q ∈ T, ∀ j : U64, i.val ≤ j.val → j.val < 15 → q ≠ mrW buf j) → P s →
      interp st ar ((SProg.iter (fun x => R.vcpu.decode_loop0.body v buf ct x) m i).sbind k) s a = ok r' →
      Once st ar Rd User Wd T ((SProg.iter (fun x => R.vcpu.decode_loop0.body v buf ct x) m i).sbind k) s a
  | 0, i, s, a, Wd, T, _, _, _ => by simp only [SProg.iter, SProg.sbind, Once]
  | m + 1, i, s, a, Wd, T, hT, hPs, h => by
    rw [SProg.iter, SProg.sbind_assoc] at h ⊢
    generalize hI : SProg.iter (fun x => R.vcpu.decode_loop0.body v buf ct x) m = I at h ⊢
    unfold R.vcpu.decode_loop0.body at h ⊢
    by_cases h1 : i < 15#u64
    swap
    · rw [if_neg h1] at h ⊢
      simp only [SProg.pure_eq_ret, SProg.sbind] at h ⊢
      exact hk s a hPs h Wd T
    rw [if_pos h1] at h ⊢
    simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, SProg.sbind_assoc, SProg.sbind] at h ⊢
    have hi : i.val < 15 := by scalar_tac
    refine once_sarg (T' := insert (mrW buf i) T) hR0 hrg (Set.subset_insert _ _)
      (fun _ => ⟨Set.mem_insert _ _, fun hm => hT _ hm i le_rfl hi rfl⟩) h (fun val h Wd1 => ?_)
    refine once_liftR h (fun i1 ei1 h => ?_)
    refine once_liftR h (fun i2 ei2 h => ?_)
    obtain ⟨hw, hP'⟩ := hvs s i i1 i2 val hPs hi ei1 ei2
    refine once_gstep hR0 hW0 (R.vcpu.set_nz _ _ _) h (fun r h1 => ?_) (fun r h1 hk2 Wd2 _ => ?_)
    · rw [R.vcpu.set_eq] at h1 ⊢
      rw [vset_guard (gS := PathObl.guard st R0 W0) _ _ _ _ hw]
      exact h1
    rw [R.vcpu.set_eq, vset_ok] at h1
    obtain ⟨_, e', h1⟩ := bind_eq_ok h1
    cases ok_inj_ff e'
    cases ok_inj_ff h1
    try dsimp only at hk2 ⊢
    refine once_liftR hk2 (fun i3 ei3 h => ?_)
    try simp only [SProg.sbind] at h ⊢
    rw [← hI] at h ⊢
    obtain ⟨z, hz, hzv⟩ := spec_ex_fd (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
    rw [hz] at ei3
    have ez := ok_inj_ff ei3
    subst ez
    refine loop0_once_iter hR0 hW0 hrg P hvs k hk m z _ a _ _ ?_ hP' h
    intro q hq j hj1 hj2
    rcases hq with rfl | hq
    · exact mrW_ne buf (by omega) (by omega) (by simp at hzv; omega)
    · exact hT q hq j (by simp at hzv; omega) hj2

theorem wr_ne_set : fl4_abi.label.X86VCPUWriteRegisters ≠ fl4_abi.label.X86VCPUSetTCB := by
  unfold fl4_abi.label.X86VCPUWriteRegisters fl4_abi.label.X86VCPUSetTCB; decide

set_option maxHeartbeats 4000000 in
/-- **`Once` through `vcpu.decode` at `X86VCPUWriteRegisters` with `length ≥ 15`** (module docstring), at a state `X`
with `DecH0` for `guard st R0 W0`: the common prefix on the guard (the stall, the current thread, the first two
message words: registers), `loop0_once_iter` from the empty touched set, then `RAX` and `set_thread_state` on the
guard; the continuation from every touched set at every state after them (`hK`). -/
theorem once_decWR {Y : Type} {R0 W0 : U64 → Prop} (hR0 : ∀ q, R0 q → Rd q ∧ ¬ User q)
    (hW0 : ∀ q, W0 q → ¬ User q) {X : S} {v buf : U64} {D : U64 → Prop}
    (H : DecH0 (PathObl.guard st R0 W0) st R0 W0 X v buf D) {length : U64} (hlen : ¬ length < 15#u64)
    {call : Bool} {ex : Aeneas.Std.Array obj.Slot 3#usize} {K : core.result.Result Unit error.Exc → SProg Y}
    {a : A} {r' : Y × S × A}
    (h : interp st ar ((R.vcpu.decode fl4_abi.label.X86VCPUWriteRegisters length v call buf ex).sbind K) X a = ok r')
    (hK : ∀ s2 s4 a3, WritesIn st X s2 D → sched.set_thread_state st s2 (L.curW X) sched.TS_RESTART = ok s4 →
      interp st ar (K (.Ok ())) s4 a3 = ok r' → ∀ Wd' T', Once st ar Rd User Wd' T' (K (.Ok ())) s4 a3)
    (Wd : Set U64) :
    Once st ar Rd User Wd ∅
      ((R.vcpu.decode fl4_abi.label.X86VCPUWriteRegisters length v call buf ex).sbind K) X a := by
  unfold R.vcpu.decode at h ⊢
  simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, SProg.blk, SProg.sbind_assoc] at h ⊢
  -- the stall
  refine once_gstep hR0 hW0 (R.vcpu.stall_nz _) h (fun r h1 => ?_) (fun r h1 hk Wd1 _ => ?_)
  · rw [R.vcpu.stall_eq] at h1 ⊢
    rw [vcpu.stall.guardC ar X a v H.rT H.et H.rA H.hy]
    exact h1
  replace h := hk
  rw [R.vcpu.stall_eq, vcpu.stall_cur ar X a v H.et H.hy] at h1
  obtain ⟨⟨X1, a1⟩, e1, rfl⟩ := bind_shape h1
  obtain ⟨a1', -, e1⟩ := bind_eq_ok e1
  cases ok_inj_ff e1
  try dsimp only at h ⊢
  -- the current thread
  refine once_gstep hR0 hW0 R.sched.cur_thread_nz h (fun r h1 => ?_) (fun r h1 hk Wd2 _ => ?_)
  · rw [R.sched.cur_thread_eq] at h1 ⊢
    rw [PathObl.sched.cur_thread.guard (gS := PathObl.guard st R0 W0) X H.hc]
    exact h1
  replace h := hk
  rw [R.sched.cur_thread_eq, cur_thread_ok] at h1
  obtain ⟨ct, ect, rfl⟩ := bind_shape h1
  cases ok_inj_ff ect
  try dsimp only at h ⊢
  -- `virtualization`
  refine once_gstep hR0 hW0 AR.virtualization_nz h (fun r h1 => ?_) (fun r h1 hk Wd3 _ => ?_)
  · rw [AR.virtualization_eq] at h1 ⊢; exact h1
  replace h := hk
  rw [AR.virtualization_eq] at h1
  obtain ⟨i, -, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  -- the first two message words (registers)
  have hl0 : length > 0#u64 := by scalar_tac
  have hl1 : length > 1#u64 := by scalar_tac
  rw [if_pos hl0] at h ⊢
  try simp only [SProg.sbind_assoc] at h ⊢
  refine once_sarg hR0 H.rRg subset_rfl (fun hn => absurd (nmr_lt (by simp)) hn) h (fun f h Wd4 => ?_)
  rw [if_pos hl1] at h ⊢
  try simp only [SProg.sbind_assoc] at h ⊢
  refine once_sarg hR0 H.rRg subset_rfl (fun hn => absurd (nmr_lt (by simp)) hn) h (fun value h Wd5 => ?_)
  -- the labels
  simp only [if_neg wr_ne_set, ite_true, if_neg hlen, SProg.sbind_assoc] at h ⊢
  unfold R.vcpu.decode_loop0 at h ⊢
  have vR : VEW v (core.num.U64.wrapping_add v 1528#u64) := vew_c v (by simp) (by simp) (by simp)
  -- `set_thread_state`, then the continuation
  have tl : ∀ (s2 : S) (a2 : A), WritesIn st X s2 D →
      interp st ar ((R.sched.set_thread_state (L.curW X) sched.TS_RESTART).sbind fun _ =>
        (SProg.ret (core.result.Result.Ok ())).sbind K) s2 a2 = ok r' →
      ∀ Wd' T', Once st ar Rd User Wd' T' ((R.sched.set_thread_state (L.curW X) sched.TS_RESTART).sbind fun _ =>
        (SProg.ret (core.result.Result.Ok ())).sbind K) s2 a2 := by
    intro s2 a2 w2 h Wd' T'
    refine once_gstepW (W0 := W0) hR0 (R.sched.set_thread_state_nz _ _) h (fun r h1 => ?_) (fun r h1 hk Wd6 T6 => ?_)
    · rw [R.sched.set_thread_state_eq] at h1 ⊢
      rw [H.hST s2 _ w2 (Or.inr rfl)]
      exact h1
    rw [R.sched.set_thread_state_eq] at h1
    obtain ⟨s4, e4, rfl⟩ := bind_shape h1
    try simp only [SProg.sbind] at hk ⊢
    exact hK s2 s4 _ w2 e4 hk _ _
  refine loop0_once_iter hR0 hW0 H.rRg (fun s => WritesIn st X s (VEW v)) (fun s j i1 i2 val w hj ei1 ei2 => ?_)
    _ (fun s1 a1 w1 h Wd' T' => ?_) _ 0#u64 X _ _ ∅ (fun _ h => h.elim) (WritesIn.refl _ _) h
  · obtain ⟨z1, hz1, hz1v⟩ := spec_ex_fd (U64.mul_spec (x := j) (y := 8#u64) (by scalar_tac))
    rw [hz1] at ei1
    have e1 := ok_inj_ff ei1
    subst e1
    obtain ⟨z2, hz2, hz2v⟩ := spec_ex_fd (U64.add_spec (x := vcpu.REGS) (y := z1) (by simp [vcpu.REGS]; scalar_tac))
    rw [hz2] at ei2
    have e2 := ok_inj_ff ei2
    subst e2
    have hb : VEW v (core.num.U64.wrapping_add v z2) :=
      ⟨z2, by simp [vcpu.REGS] at hz2v hz1v; omega, by simp [vcpu.REGS] at hz2v hz1v; omega,
        by unfold OwnMapV.VcpuGate; simp [vcpu.REGS] at hz2v hz1v; omega, rfl⟩
    exact ⟨H.gVW _ hb, wi_vew w hb H.aV⟩
  · have w1' : WritesIn st X s1 D := w1.mono H.dV
    by_cases hi2 : i = 2#u64
    · rw [if_pos hi2] at h ⊢
      try simp only [SProg.sbind_assoc] at h ⊢
      refine once_gstepW (W0 := W0) hR0 (R.vcpu.get_nz _ _) h (fun r h1 => ?_) (fun r h1 hk Wd6 T6 => ?_)
      · rw [R.vcpu.get_eq] at h1 ⊢
        rw [vcpu.get.guard (gS := PathObl.guard st R0 W0) s1 v _
          (H.gV _ (by simp [vcpu.REGS]) (by simp [vcpu.REGS]))]
        exact h1
      rw [R.vcpu.get_eq] at h1
      obtain ⟨val, -, rfl⟩ := bind_shape h1
      try dsimp only at hk ⊢
      refine once_liftR hk (fun i1 ei1 h => ?_)
      have eR : i1 = 1528#u64 := by
        rw [eq_of_spec_fd vcpu.svm.RAX.spec] at ei1; exact (ok_inj_ff ei1).symm
      subst eR
      refine once_gstepW (W0 := W0) hR0 (R.vcpu.set_nz _ _ _) h (fun r h1 => ?_) (fun r h1 hk Wd7 T7 => ?_)
      · rw [R.vcpu.set_eq] at h1 ⊢
        rw [vset_guard (gS := PathObl.guard st R0 W0) _ _ _ _ (H.gVW _ vR)]
        exact h1
      rw [R.vcpu.set_eq, vset_ok] at h1
      obtain ⟨_, e', h1⟩ := bind_eq_ok h1
      cases ok_inj_ff e'
      cases ok_inj_ff h1
      try dsimp only at hk ⊢
      try simp only [SProg.sbind] at hk ⊢
      exact tl _ _ (H.wi_v w1' vR) hk _ _
    · rw [if_neg hi2] at h ⊢
      try simp only [SProg.sbind] at h ⊢
      exact tl _ _ w1' h _ _

end err

end Fl4Proofs.P2.PathObl
