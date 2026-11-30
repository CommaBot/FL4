/-
# P1 (AArch64): `ARMVCPURun` beside the serial gate (#113, line p2a64)

`localvm.handle_arm_vcpu_run_local` (fl4-sync's `local_arm_vcpu_run`: a `SysCall` invoking a VCPU cap with
label `ARMVCPURun`) and `localvm.handle_arm_vcpu_run_exit_local` (`local_arm_vcpu_run_exit`: a synchronous
exit of the current thread's guest). The shapes are x86_64's `P1/LocalVmInvoke.lean` (`…_same` /
`…_decline` / `…_triple`) and `P1/LocalVmExit.lean`:

* `vcpu_run_local_same`: an accepted run ends where `syscall.handle_syscall … number` ends (the number is
  `SysCall`). The general path: the same `FAULT_IP` write (`NEXT_IP - 4`) and `update_timestamp`
  (`lvr_prefix`); the flags read at the `FAULT_IP`-written state (the write misses them); `budget_ok`
  passes without writing (`check_budget_restart_suf`: the local entry checked `sufficient` at that state);
  `dispatch_syscall`'s `SysCall` arm; `handle_invocation` reads the same message info, finds fl4-sync's
  slot (`hL` [J]), which holds `Vcpu vc` (the local entry's `c != Cap::Vcpu(vc)` test, `cap_ne_vcpu`), and
  reads the IPC buffer and the extra caps at the same state as the local entry; `decode_invocation`'s
  `Vcpu` arm is the same `vcpu.decode` call; the reply arms agree on every result but `Err Preempted`,
  which `vcpu.decode` at `ARMVCPURun` never returns (`lvr_decode_np`); `after_invocation` passes; `finish`.
* `vcpu_run_local_decline`: a declined run returned the entry state, or the prefix (`LocalPre`) of a
  `SysCall`.
* `vcpu_run_exit_local_same` (no HVC): an accepted `handle_arm_vcpu_run_exit_local … none` ends where
  `syscall.handle_vcpu_run_exit` ends (the same `update_timestamp`, the current thread kept by it,
  `complete_run`, `check_budget`, `finish`).
* `vcpu_run_exit_hvc_local_same` (an HVC of guest `g`, return address `elr`): the general path is
  fl4-kernel's serial closure (`entry.rs` `vcpu_run_exit`): the ELR fix-up of `g` first, then
  `handle_vcpu_run_exit`; the local entry runs the fix-up after its `update_timestamp`. The two orders
  agree: the timestamp words are no TCB words (`StoreExt` [P], `g` a placed TCB).
* `vcpu_run_exit_local_decline`: a declined run returned the entry state or one `update_timestamp`.
* `vcpu_run_local_triple`, `vcpu_run_exit_local_triple`: every postcondition of the general entry holds on
  the accepted results.

Premises: `hL` [J] (fl4-sync's contract, as x86_64's `vcpu_invocation_local_same`: the general CSpace lookup
of the `CAP` register finds the slot fl4-sync passed), `CnOff` [J] (`P1/LocalVcpuKeep.lean`), `StoreExt`
[P] (HVC exit only). Other hypotheses: `BXI` / `NodePlaced` / `TcbPlaced` entry facts, Arch totality.
-/
import Fl4ProofsA64.P1.LocalVcpuKeep
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

/-! ## `vcpu.decode` at `ARMVCPURun` never preempts (x86_64 `P1/LocalVmDecNP.lean`'s walk) -/

/-- A bind whose first action's results all satisfy `Q` (goal-directed walks). -/
theorem np_bind_val {α β : Type _} {m : Result α} {f : α → Result β} {P : β → Prop} {G : Prop}
    {Q : α → Prop} (hm : ∀ x, m = ok x → Q x) (h : ∀ x, Q x → f x ⦃ P ⦄ → G) :
    (Std.bind m f) ⦃ P ⦄ → G := fun hb => by
  obtain ⟨x, hx, hf⟩ := spec_bind_inv hb; exact h x (hm x hx) hf

theorem np_illegal (T : Type _) :
    ∀ x, error.illegal T = ok x → x = .Err (.Sys .IllegalOperation) := by
  intro x hx; unfold error.illegal at hx; exact (ok_inj_ff hx).symm

theorem np_truncated (T : Type _) :
    ∀ x, error.truncated T = ok x → x = .Err (.Sys .TruncatedMessage) := by
  intro x hx; unfold error.truncated at hx; exact (ok_inj_ff hx).symm

theorem np_invalid_arg (T : Type _) (n : U64) :
    ∀ x, error.invalid_arg T n = ok x → x = .Err (.Sys (.InvalidArgument n)) := by
  intro x hx; unfold error.invalid_arg at hx; exact (ok_inj_ff hx).symm

theorem np_leaf3 {S A : Type _} {v r : core.result.Result Unit error.Exc} {s s' : S} {a a' : A}
    (hv : v ≠ .Err .Preempted) : (ok (v, s, a) : Result _) ⦃ x => x = (r, s', a') ⦄ → r ≠ .Err .Preempted := by
  intro h; rw [WP.spec_ok] at h; rw [← (Prod.mk.inj h).1]; exact hv

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A)

set_option maxHeartbeats 4000000 in
/-- **`vcpu.decode_run` never returns `Err Preempted`** (its errors are `illegal`, `truncated`,
`invalid_arg` and `DeleteFirst`; every callee returns a state). -/
theorem lvr_decode_run_np {s s' : S} {a a' : A} {len v : U64} {call : Bool} {buf : U64}
    {r : core.result.Result Unit error.Exc}
    (hd : vcpu.decode_run st ar s a v len call buf = ok (r, s', a')) : r ≠ .Err .Preempted := by
  have h' := spec_of_eq_fd hd
  clear hd
  revert h'
  unfold vcpu.decode_run
  repeat' (first
    | ((with_reducible refine np_bind_val (m := error.illegal _) (np_illegal _) (fun _ hq => ?_)); subst hq)
    | ((with_reducible refine np_bind_val (m := error.truncated _) (np_truncated _) (fun _ hq => ?_)); subst hq)
    | ((with_reducible refine np_bind_val (m := error.invalid_arg _ _) (np_invalid_arg _ _) (fun _ hq => ?_));
       subst hq)
    | ((with_reducible_and_instances refine spec_bind_imp (fun _ => ?_)); try simp only [uncurry_eta_fd])
    | ((with_reducible_and_instances refine spec_bind_imp' (fun _ => ?_)); try simp only [uncurry_eta_fd])
    | (with_reducible refine spec_ite_imp (fun _ => ?_) (fun _ => ?_))
    | split)
  all_goals (refine np_leaf3 ?_; first | (intro h; cases h; contradiction) | (simp; done) | simp)

theorem lvr_lbl_ne {x : U64} (hx : x.val ≠ 69) : ¬ fl4_abi.label.ARMVCPURun = x := by
  intro e; apply hx; rw [← e]; simp

/-- At `ARMVCPURun`, `vcpu.decode` is `decode_run`. -/
theorem lvr_decode_eq (s : S) (a : A) (len v : U64) (call : Bool) (buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) :
    vcpu.decode st ar s a fl4_abi.label.ARMVCPURun len v call buf ex = vcpu.decode_run st ar s a v len call buf := by
  unfold vcpu.decode
  rw [if_neg (lvr_lbl_ne (by simp)), if_neg (lvr_lbl_ne (by simp)), if_neg (lvr_lbl_ne (by simp)),
    if_neg (lvr_lbl_ne (by simp)), if_neg (lvr_lbl_ne (by simp)), if_neg (lvr_lbl_ne (by simp)),
    if_neg (lvr_lbl_ne (by simp)), if_pos rfl]

/-- **`vcpu.decode` at `ARMVCPURun` never returns `Err Preempted`.** -/
theorem lvr_decode_np {s s' : S} {a a' : A} {len v : U64} {call : Bool} {buf : U64}
    {ex : Aeneas.Std.Array obj.Slot 3#usize} {r : core.result.Result Unit error.Exc}
    (hd : vcpu.decode st ar s a fl4_abi.label.ARMVCPURun len v call buf ex = ok (r, s', a')) :
    r ≠ .Err .Preempted := by
  rw [lvr_decode_eq] at hd
  exact lvr_decode_run_np ar hd

end

/-! ## Helpers -/

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

omit L in
/-- `localvm::finish` is `syscall::finish`. -/
theorem lvr_finish_eq (s : S) (a : A) : localvm.finish st ar s a = syscall.finish st ar s a := by
  unfold localvm.finish syscall.finish; rfl

theorem lvr_insn_len : localtimer.SYSCALL_INSN_LEN = 4#u64 := by
  first | rfl | (unfold localtimer.SYSCALL_INSN_LEN; rfl) | simp [localtimer.SYSCALL_INSN_LEN]

/-- `update_timestamp`'s two writes miss the current-thread word. -/
theorem lvr_curW_utW {T : Set U64} {s : S} (hN : NodePlaced st T s (L.cpu s)) (n : U64) :
    L.curW (utW (L := L) s n) = L.curW s := by
  have vC := nodeAt_val hN (off := layout.node.CUR_THREAD) (by simp [layout.node.CUR_THREAD])
  have aC : Aligned (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) :=
    nodeAt_aligned hN (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
  have vb := nodeAt_val hN (off := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME])
  have vn := nodeAt_val hN (off := layout.node.CONSUMED) (by simp [layout.node.CONSUMED])
  unfold LawfulStore.curW
  rw [utW_cpu, nodeAt_of_ksb (utW_ksb s n)]
  refine utW_mem hN n aC ?_ ?_
  · intro e
    have e' := congrArg UScalar.val e
    unfold ctA at e'
    rw [vC, vb] at e'
    simp [layout.node.CUR_THREAD, layout.node.CUR_TIME] at e'
  · intro e
    have e' := congrArg UScalar.val e
    unfold cnA at e'
    rw [vC, vn] at e'
    simp [layout.node.CUR_THREAD, layout.node.CONSUMED] at e'

/-- **The prefix of a local syscall entry on AArch64** (x86_64's `LocalPre` with `NEXT_IP - 4`). -/
def LocalPre (s : S) (a : A) (r : S × A) : Prop :=
  ∃ t nx s1, sched.cur_thread st s = ok t ∧ obj.Tcb.reg st t s layout.reg.NEXT_IP = ok nx ∧
    obj.Tcb.set_reg st t s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1 ∧
    sched.update_timestamp st ar s1 a = ok r

theorem lvr_fin {x y : S} {u w : A} (e : (ok (false, x, u) : Result (Bool × S × A)) = ok (false, y, w)) :
    y = x ∧ w = u := by
  have e := ok_inj_ff e
  simp only [Prod.mk.injEq, true_and] at e
  exact ⟨e.1.symm, e.2.symm⟩

/-- The tail of a declined run after a state-changing step: its `false` exits are that state. -/
syntax "lvr_tail" : tactic
macro_rules
  | `(tactic| lvr_tail) => `(tactic| (
      repeat' (first
        | ((with_reducible_and_instances refine spec_bind_imp (fun _ => ?_)); try simp only [uncurry_eta_fd])
        | ((with_reducible_and_instances refine spec_bind_imp' (fun _ => ?_)); try simp only [uncurry_eta_fd])
        | (with_reducible refine spec_ite_imp (fun _ => ?_) (fun _ => ?_))
        | split)
      all_goals (intro h'; rw [WP.spec_ok] at h')
      all_goals first
        | exact ⟨(congrArg (fun r => r.2.1) h').symm, (congrArg (fun r => r.2.2) h').symm⟩
        | simp at h'))

/-! ## The exit -/

/-- The tail of `handle_arm_vcpu_run_exit_local` after its read-only checks (the extraction's text). -/
def lvrExitTail (s : S) (a : A) (vc stop w1 w2 w3 : U64) (hvc : Option (obj.Tcb × U64)) (ct : obj.Tcb)
    (cpu csc : U64) : Result (Bool × S × A) := do
  match hvc with
  | none =>
    let (s1, a1) ←
      sched.update_timestamp st ar s a
    let now ← sched.cur_time st s1
    let i2 ← sched.consumed st s1
    let b3 ←
      sporadic.sufficient st ar s1 a1
        csc i2
    if b3
    then
      let b4 ← localvm.awaken_quiet st s1 cpu now
      if b4
      then
        let (s2, a2) ←
          vcpu.complete_run st ar s1
            a1 ct stop w1 w2 w3
        let (_, s3, a3) ←
          sched.check_budget st ar s2
            a2
        let (s4, a4) ←
          localvm.finish st ar s3 a3
        ok (true, s4, a4)
      else ok (false, s1, a1)
    else ok (false, s1, a1)
  | some p =>
    let (g, elr) := p
    let t ← localvm.vcpu_guest st s vc
    let b3 ←
      core.cmp.PartialEq.ne.trait_default
        obj.Tcb.Insts.CoreCmpPartialEqTcb t g
    if b3
    then ok (false, s, a)
    else
      let (s1, a1) ←
        sched.update_timestamp st ar s
          a
      let now ← sched.cur_time st s1
      let i2 ← sched.consumed st s1
      let b4 ←
        sporadic.sufficient st ar s1
          a1 csc i2
      if b4
      then
        let b5 ←
          localvm.awaken_quiet st s1 cpu now
        if b5
        then
          let i3 ←
            obj.Tcb.reg st g s1 layout.reg.ELR_EL1
          let i4 ← lift (core.num.U64.wrapping_sub elr 4#u64)
          let s2 ←
            if i3 = i4
            then
              obj.Tcb.set_reg st g s1
                layout.reg.ELR_EL1 elr
            else ok s1
          let (s3, a2) ←
            vcpu.complete_run st ar s2
              a1 ct stop w1 w2 w3
          let (_, s4, a3) ←
            sched.check_budget st ar
              s3 a2
          let (s5, a4) ←
            localvm.finish st ar s4 a3
          ok (true, s5, a4)
        else ok (false, s1, a1)
      else ok (false, s1, a1)

set_option maxHeartbeats 4000000 in
/-- **`handle_arm_vcpu_run_exit_local` unfolded**: a run that did not return at the entry state passed the
checks and ran `lvrExitTail` with the current thread. -/
theorem lvr_exit_unfold {s : S} {a : A} {vc stop w1 w2 w3 : U64} {hvc : Option (obj.Tcb × U64)}
    {r : Bool × S × A}
    (h : localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 hvc = ok r) :
    r = (false, s, a) ∨ ∃ ct cpu csc, sched.cur_thread st s = ok ct ∧
      lvrExitTail (st := st) ar s a vc stop w1 w2 w3 hvc ct cpu csc = ok r := by
  have fin : (ok (false, s, a) : Result (Bool × S × A)) = ok r → r = (false, s, a) := fun e => (ok_inj_ff e).symm
  unfold localvm.handle_arm_vcpu_run_exit_local at h
  obtain ⟨ct, et, h⟩ := bind_eq_ok h
  obtain ⟨cpu, -, h⟩ := bind_eq_ok h
  obtain ⟨csc, -, h⟩ := bind_eq_ok h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  by_cases c1 : (i != sched.TS_RUNNING_VM) = true
  · rw [if_pos c1] at h; exact Or.inl (fin h)
  rw [if_neg c1] at h
  by_cases c2 : vc = 0#u64
  · rw [if_pos c2] at h; exact Or.inl (fin h)
  rw [if_neg c2] at h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  by_cases c3 : (i1 != vc) = true
  · rw [if_pos c3] at h; exact Or.inl (fin h)
  rw [if_neg c3] at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (fin h)
  simp only [↓reduceIte] at h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (fin h)
  simp only [↓reduceIte] at h
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  cases b2
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (fin h)
  simp only [↓reduceIte] at h
  exact Or.inr ⟨ct, cpu, csc, et, h⟩

set_option maxHeartbeats 4000000 in
/-- **A declined `handle_arm_vcpu_run_exit_local`**: the entry state, or one `update_timestamp`. -/
theorem vcpu_run_exit_local_decline {s s' : S} {a a' : A} {vc stop w1 w2 w3 : U64}
    {hvc : Option (obj.Tcb × U64)}
    (h : localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 hvc = ok (false, s', a')) :
    (s' = s ∧ a' = a) ∨ sched.update_timestamp st ar s a = ok (s', a') := by
  rcases lvr_exit_unfold ar h with e | ⟨ct, cpu, csc, -, h⟩
  · simp only [Prod.mk.injEq, true_and] at e; exact Or.inl e
  unfold lvrExitTail at h
  cases hvc with
  | none =>
    try dsimp only at h
    obtain ⟨⟨s1, a1⟩, eu, h⟩ := bind_eq_ok h
    try simp only [uncurry_apply_pair] at h
    right
    obtain ⟨rfl, rfl⟩ : s' = s1 ∧ a' = a1 := by
      have h' := spec_of_eq_fd h
      clear h
      revert h'
      lvr_tail
    exact eu
  | some p =>
    obtain ⟨g, elr⟩ := p
    try dsimp only at h
    obtain ⟨t, -, h⟩ := bind_eq_ok h
    obtain ⟨b3, -, h⟩ := bind_eq_ok h
    cases b3
    swap
    · simp only [↓reduceIte] at h; exact Or.inl (lvr_fin h)
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨s1, a1⟩, eu, h⟩ := bind_eq_ok h
    try simp only [uncurry_apply_pair] at h
    right
    obtain ⟨rfl, rfl⟩ : s' = s1 ∧ a' = a1 := by
      have h' := spec_of_eq_fd h
      clear h
      revert h'
      lvr_tail
    exact eu

set_option maxHeartbeats 4000000 in
/-- **`vcpu_run_exit_local_same`: an accepted exit without an HVC beside the serial gate is the general
entry** `syscall.handle_vcpu_run_exit` (module docstring). -/
theorem vcpu_run_exit_local_same (hA : P0.ArchTotal ar) {T : Set U64} {s s' : S} {a a' : A}
    {vc stop w1 w2 w3 : U64} (hN : NodePlaced st T s (L.cpu s))
    (h : localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 none = ok (true, s', a')) :
    syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 = ok (s', a') := by
  rcases lvr_exit_unfold ar h with e | ⟨ct, cpu, csc, et, h⟩
  · simp at e
  unfold lvrExitTail at h
  try dsimp only at h
  obtain ⟨⟨s1, a1⟩, eu, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨now, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨b3, -, h⟩ := bind_eq_ok h
  cases b3
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b4, -, h⟩ := bind_eq_ok h
  cases b4
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨⟨s2, a2⟩, ecr, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨x, s3, a3⟩, ecb, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s4, a4⟩, efin, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  have e := ok_inj_ff h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  -- the current thread after the timestamp update
  obtain ⟨⟨n, an⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  have eu' := eu
  rw [update_timestamp_ok ar hN hn] at eu'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff eu')
  have et1 : sched.cur_thread st (utW (L := L) s n) = ok ct := by
    rw [cur_thread_ok] at et ⊢; rw [lvr_curW_utW hN]; exact et
  unfold syscall.handle_vcpu_run_exit
  rw [eu]; simp only [bind_ok, uncurry_apply_pair]
  rw [et1]; simp only [bind_ok]
  rw [ecr]; simp only [bind_ok, uncurry_apply_pair]
  rw [ecb]; simp only [bind_ok, uncurry_apply_pair]
  rw [← lvr_finish_eq, efin]

set_option maxHeartbeats 4000000 in
/-- **`vcpu_run_exit_hvc_local_same`: an accepted exit for an HVC of guest `g` beside the serial gate is
fl4-kernel's serial path** (the ELR fix-up, then `syscall.handle_vcpu_run_exit`), given `StoreExt` [P]
and `g` a placed TCB (module docstring). -/
theorem vcpu_run_exit_hvc_local_same (hX : StoreExt st) (hA : P0.ArchTotal ar) {T : Set U64} {s s' : S}
    {a a' : A} {vc stop w1 w2 w3 elr : U64} {g : obj.Tcb} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s))
    (hgT : g ∈ T)
    (h : localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 (some (g, elr)) = ok (true, s', a')) :
    (do
      let x ← obj.Tcb.reg st g s layout.reg.ELR_EL1
      let s0 ← if x = core.num.U64.wrapping_sub elr 4#u64
        then obj.Tcb.set_reg st g s layout.reg.ELR_EL1 elr else ok s
      syscall.handle_vcpu_run_exit st ar s0 a stop w1 w2 w3) = ok (s', a') := by
  rcases lvr_exit_unfold ar h with e | ⟨ct, cpu, csc, et, h⟩
  · simp at e
  unfold lvrExitTail at h
  try dsimp only at h
  obtain ⟨t, -, h⟩ := bind_eq_ok h
  obtain ⟨b3, -, h⟩ := bind_eq_ok h
  cases b3
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨s1, a1⟩, eu, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨now, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨b4, -, h⟩ := bind_eq_ok h
  cases b4
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b5, -, h⟩ := bind_eq_ok h
  cases b5
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨i3, ei3, h⟩ := bind_eq_ok h
  try simp only [lift, bind_ok] at h
  obtain ⟨s2, es2, h⟩ := bind_eq_ok h
  obtain ⟨⟨s3, a2⟩, ecr, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨x, s4, a3⟩, ecb, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s5, a4⟩, efin, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  have e := ok_inj_ff h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  -- the timestamp update and the guest's ELR word
  have hg := hT g hgT
  obtain ⟨⟨n, an⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  have eu' := eu
  rw [update_timestamp_ok ar hN hn] at eu'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff eu')
  obtain ⟨KE, hKE, eKE⟩ := regA_eq hg (r := layout.reg.ELR_EL1) (by simp [layout.reg.ELR_EL1])
  have hKE4 : KE.val < 4096 := by rw [hKE]; simp [layout.reg.ELR_EL1]
  have aE : Aligned (core.num.U64.wrapping_add g KE) := field_aligned hg hKE4 (by rw [hKE]; first | simp | (simp; omega))
  have nE1 : core.num.U64.wrapping_add g KE ≠ ctA (L := L) s :=
    tcb_node_ne hN hgT hg hKE4 (by simp [layout.node.CUR_TIME])
  have nE2 : core.num.U64.wrapping_add g KE ≠ cnA (L := L) s :=
    tcb_node_ne hN hgT hg hKE4 (by simp [layout.node.CONSUMED])
  have nEC : core.num.U64.wrapping_add g KE ≠ L.nodeAt s (L.cpu s) layout.node.CUR_THREAD :=
    tcb_node_ne hN hgT hg hKE4 (by simp [layout.node.CUR_THREAD])
  have eR : obj.Tcb.reg st g (utW (L := L) s n) layout.reg.ELR_EL1 = obj.Tcb.reg st g s layout.reg.ELR_EL1 := by
    rw [reg_ok, reg_ok, eKE, utW_mem hN n aE nE1 nE2]
  rw [eR] at ei3
  rw [ei3]; simp only [bind_ok]
  by_cases cE : i3 = core.num.U64.wrapping_sub elr 4#u64
  · rw [if_pos cE] at es2 ⊢
    have hW := obj.Tcb.set_reg.wrK (L := L) s g layout.reg.ELR_EL1 elr hg (by simp [layout.reg.ELR_EL1])
    obtain ⟨s0, es0⟩ : ∃ s0, obj.Tcb.set_reg st g s layout.reg.ELR_EL1 elr = ok s0 := by
      obtain ⟨y, ey, -⟩ := spec_ex_fd hW; exact ⟨y, ey⟩
    rw [es0] at hW ⊢; rw [WP.spec_ok] at hW
    obtain ⟨K, hK, rfl⟩ := hW
    have eK : K = KE := UScalar.eq_of_val_eq (by rw [hK, hKE])
    subst eK
    have hW2 := obj.Tcb.set_reg.wrK (L := L) (utW (L := L) s n) g layout.reg.ELR_EL1 elr hg
      (by simp [layout.reg.ELR_EL1])
    rw [es2, WP.spec_ok] at hW2
    obtain ⟨K2, hK2, rfl⟩ := hW2
    have eK2 : K2 = K := UScalar.eq_of_val_eq (by rw [hK, hK2])
    subst eK2
    simp only [bind_ok]
    -- the general run from the written state
    have hN0 : NodePlaced st T (L.wr s (core.num.U64.wrapping_add g K2) elr)
        (L.cpu (L.wr s (core.num.U64.wrapping_add g K2) elr)) := by rw [LawfulStore.cpu_wr]; exact hN.wr
    have eC : ctA (L := L) (L.wr s (core.num.U64.wrapping_add g K2) elr) = ctA (L := L) s := by
      unfold ctA; rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
    have eN : cnA (L := L) (L.wr s (core.num.U64.wrapping_add g K2) elr) = cnA (L := L) s := by
      unfold cnA; rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
    obtain ⟨hct, hcn, -⟩ := ct_cn hN
    have ecomm : utW (L := L) (L.wr s (core.num.U64.wrapping_add g K2) elr) n =
        L.wr (utW (L := L) s n) (core.num.U64.wrapping_add g K2) elr := by
      unfold utW
      rw [eC, eN, mem_wr_ne' aE hcn nE2, mem_wr_ne' aE hct nE1,
        wr_comm hX _ _ _ aE hct nE1, wr_comm hX _ _ _ aE hcn nE2]
    unfold syscall.handle_vcpu_run_exit
    rw [update_timestamp_ok ar hN0 hn]; simp only [bind_ok, uncurry_apply_pair]
    rw [ecomm]
    have et1 : sched.cur_thread st (L.wr (utW (L := L) s n) (core.num.U64.wrapping_add g K2) elr) = ok ct := by
      rw [cur_thread_ok] at et ⊢
      have aC : Aligned (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) :=
        nodeAt_aligned hN (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
      have : L.curW (L.wr (utW (L := L) s n) (core.num.U64.wrapping_add g K2) elr) = L.curW (utW (L := L) s n) := by
        unfold LawfulStore.curW
        rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _), utW_cpu, nodeAt_of_ksb (utW_ksb s n)]
        exact mem_wr_ne' aE aC nEC
      rw [this, lvr_curW_utW hN]; exact et
    rw [et1]; simp only [bind_ok]
    rw [ecr]; simp only [bind_ok, uncurry_apply_pair]
    rw [ecb]; simp only [bind_ok, uncurry_apply_pair]
    rw [← lvr_finish_eq, efin]
  · rw [if_neg cE] at es2 ⊢
    have e2 := ok_inj_ff es2
    subst e2
    simp only [bind_ok]
    have et1 : sched.cur_thread st (utW (L := L) s n) = ok ct := by
      rw [cur_thread_ok] at et ⊢; rw [lvr_curW_utW hN]; exact et
    unfold syscall.handle_vcpu_run_exit
    rw [eu]; simp only [bind_ok, uncurry_apply_pair]
    rw [et1]; simp only [bind_ok]
    rw [ecr]; simp only [bind_ok, uncurry_apply_pair]
    rw [ecb]; simp only [bind_ok, uncurry_apply_pair]
    rw [← lvr_finish_eq, efin]

/-- **The exit local entry where it ran (no HVC): the general entry's postconditions.** -/
theorem vcpu_run_exit_local_triple (hA : P0.ArchTotal ar) {T : Set U64} {s : S} {a : A}
    {vc stop w1 w2 w3 : U64} {P : S × A → Prop} (hN : NodePlaced st T s (L.cpu s))
    (hG : syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 ⦃ P ⦄) :
    localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 none ⦃ r => r.1 = true → P (r.2.1, r.2.2) ⦄ := by
  obtain ⟨⟨b, s', a'⟩, e, -⟩ := spec_ex_fd
    (P0.localvm.handle_arm_vcpu_run_exit_local.p0 st ar s a vc stop w1 w2 w3 none L.total hA)
  rw [e, WP.spec_ok]
  intro hb
  simp only at hb
  subst hb
  have hs := vcpu_run_exit_local_same ar hA hN e
  rw [hs, WP.spec_ok] at hG
  exact hG

/-! ## The entry -/

/-- The checks of `handle_arm_vcpu_run_local` before its prefix, as one fact (what an accepted or a
past-the-checks declined run read at the entry state). -/
structure LvrChecks (s : S) (number : I64) (slot : obj.Slot) (vc : U64) (ct : obj.Tcb)
    (info : msginfo.MessageInfo) (i csc : U64) : Prop where
  hct : sched.cur_thread st s = ok ct
  hinfo : msg.msg_info st s ct = ok info
  hnum : number = fl4_abi.syscall.SysCall
  hflags : obj.Tcb.flags st ct s = ok i
  htrap : ¬ (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  hlbl : info.label = fl4_abi.label.ARMVCPURun
  hextra : info.extra_caps = 0#u64
  hcap : obj.Slot.cap st slot s = ok (capability.Cap.Vcpu vc)
  hcsc : sched.cur_sc st s = ok csc

/-- The tail of `handle_arm_vcpu_run_local` after its prefix (the extraction's text). -/
def lvrTail (s1 : S) (a1 : A) (cpu csc vc : U64) (ct : obj.Tcb) (info : msginfo.MessageInfo) :
    Result (Bool × S × A) :=
  do
          let now ← sched.cur_time st s1
          let i11 ← sched.consumed st s1
          let b7 ← sporadic.sufficient st ar s1 a1 csc i11
          if b7 then
            let b8 ← localvm.awaken_quiet st s1 cpu now
            if b8 then
              let buf ← msg.lookup_ipc_buffer st s1 false ct
              let b9 ← localvm.lr_error_overlap st s1 ct buf
              if b9 then ok (false, s1, a1) else
                let r ← ipc.lookup_extra_caps st s1 ct buf info
                match r with
                | core.result.Result.Ok e =>
                  let length ← if info.length > msg.N_MSG_REGISTERS then
                      if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length
                    else ok info.length
                  let (r1, s2, a2) ← vcpu.decode st ar s1 a1 info.label length vc true buf e
                  let (s3, a3) ← match r1 with
                    | core.result.Result.Ok _ => do
                      let i12 ← obj.Tcb.state st ct s2
                      let t ← if i12 = sched.TS_RESTART then do
                          let s4 ← msg.reply_success_empty st s2 ct
                          sched.set_thread_state st s4 ct sched.TS_RUNNING
                        else ok s2
                      ok (t, a2)
                    | core.result.Result.Err e1 => do
                      let t ← match e1 with
                        | error.Exc.Fault _ => ok s2
                        | error.Exc.Lookup _ => ok s2
                        | error.Exc.Sys e2 => syscall.reply_error st s2 ct e2
                        | error.Exc.Preempted => ok s2
                      ok (t, a2)
                  let (s4, a4) ← localvm.finish st ar s3 a3
                  ok (true, s4, a4)
                | core.result.Result.Err _ => ok (false, s1, a1)
            else ok (false, s1, a1)
          else ok (false, s1, a1)

set_option maxHeartbeats 4000000 in
/-- **`handle_arm_vcpu_run_local` unfolded**: a run that did not return at the entry state passed the
checks (`LvrChecks`) and ran the prefix and then its tail. -/
theorem lvr_unfold {s : S} {a : A} {number : I64} {slot : obj.Slot} {vc n : U64} {hw : Bool}
    {r : Bool × S × A}
    (h : localvm.handle_arm_vcpu_run_local st ar s a number slot vc n hw = ok r) :
    r = (false, s, a) ∨ ∃ ct info i csc cpu s1 a1, LvrChecks (st := st) s number slot vc ct info i csc ∧
      st.cur_cpu s = ok cpu ∧ localvm.syscall_prefix st ar s a ct = ok (s1, a1) ∧
      lvrTail (st := st) ar s1 a1 cpu csc vc ct info = ok r := by
  have fin : (ok (false, s, a) : Result (Bool × S × A)) = ok r → r = (false, s, a) := fun e => (ok_inj_ff e).symm
  unfold localvm.handle_arm_vcpu_run_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨ct, et, h⟩ := bind_eq_ok h
  obtain ⟨cpu, ecpu, h⟩ := bind_eq_ok h
  obtain ⟨info, ei, h⟩ := bind_eq_ok h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases cn : (number != fl4_abi.syscall.SysCall) = true
  · rw [if_pos cn] at h; exact Or.inl (fin h)
  rw [if_neg cn] at h
  obtain ⟨i, ei0, h⟩ := bind_eq_ok h
  by_cases c1 : (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · rw [if_pos c1] at h; exact Or.inl (fin h)
  rw [if_neg c1] at h
  by_cases c2 : (info.label != fl4_abi.label.ARMVCPURun) = true
  · rw [if_pos c2] at h; exact Or.inl (fin h)
  rw [if_neg c2] at h
  by_cases c3 : (info.extra_caps != 0#u64) = true
  · rw [if_pos c3] at h; exact Or.inl (fin h)
  rw [if_neg c3] at h
  by_cases c4 : vc = 0#u64
  · rw [if_pos c4] at h; exact Or.inl (fin h)
  rw [if_neg c4] at h
  obtain ⟨c, ec, h⟩ := bind_eq_ok h
  obtain ⟨b, eb, h⟩ := bind_eq_ok h
  cases b
  swap
  · simp only [↓reduceIte] at h; exact Or.inl (fin h)
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  by_cases c5 : (i2 != n) = true
  · rw [if_pos c5] at h; exact Or.inl (fin h)
  rw [if_neg c5] at h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (fin h)
  simp only [↓reduceIte] at h
  obtain ⟨guest, -, h⟩ := bind_eq_ok h
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  cases b2
  swap
  · simp only [↓reduceIte] at h; exact Or.inl (fin h)
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b3, -, h⟩ := bind_eq_ok h
  cases b3
  swap
  · simp only [↓reduceIte] at h; exact Or.inl (fin h)
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  by_cases c6 : (i3 != sched.TS_INACTIVE) = true
  · rw [if_pos c6] at h; exact Or.inl (fin h)
  rw [if_neg c6] at h
  obtain ⟨i4, -, h⟩ := bind_eq_ok h
  by_cases c7 : (i4 != vc) = true
  · rw [if_pos c7] at h; exact Or.inl (fin h)
  rw [if_neg c7] at h
  obtain ⟨i6, -, h⟩ := bind_eq_ok h
  by_cases c8 : (i6 != 0#u64) = true
  · rw [if_pos c8] at h; exact Or.inl (fin h)
  rw [if_neg c8] at h
  obtain ⟨i8, -, h⟩ := bind_eq_ok h
  by_cases c9 : (i8 != core.num.U64.wrapping_add cpu 1#u64) = true
  · rw [if_pos c9] at h; exact Or.inl (fin h)
  rw [if_neg c9] at h
  cases hw
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (fin h)
  simp only [↓reduceIte] at h
  obtain ⟨csc, ecsc, h⟩ := bind_eq_ok h
  obtain ⟨b4, -, h⟩ := bind_eq_ok h
  cases b4
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (fin h)
  simp only [↓reduceIte] at h
  obtain ⟨i10, -, h⟩ := bind_eq_ok h
  by_cases c10 : (i10 != sched.TS_RUNNING) = true
  · rw [if_pos c10] at h; exact Or.inl (fin h)
  rw [if_neg c10] at h
  obtain ⟨b5, -, h⟩ := bind_eq_ok h
  cases b5
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (fin h)
  simp only [↓reduceIte] at h
  obtain ⟨b6, -, h⟩ := bind_eq_ok h
  cases b6
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (fin h)
  simp only [↓reduceIte] at h
  obtain ⟨⟨s1, a1⟩, epre, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  right
  refine ⟨ct, info, i, csc, cpu, s1, a1, ⟨et, ei, ?_, ei0, c1, ?_, ?_, ?_, ecsc⟩, ecpu, epre, ?_⟩
  · simp only [bne_iff_ne, ne_eq, not_not] at cn; exact cn
  · simp only [bne_iff_ne, ne_eq, not_not] at c2; exact c2
  · simp only [bne_iff_ne, ne_eq, not_not] at c3; exact c3
  · rw [ec, cap_ne_vcpu eb]
  · exact h

set_option maxHeartbeats 4000000 in
/-- **A declined `handle_arm_vcpu_run_local`**: the entry state, or the prefix (`LocalPre`) of a
`SysCall`. -/
theorem vcpu_run_local_decline {s s' : S} {a a' : A} {number : I64} {slot : obj.Slot} {vc n : U64}
    {hw : Bool} (h : localvm.handle_arm_vcpu_run_local st ar s a number slot vc n hw = ok (false, s', a')) :
    (s' = s ∧ a' = a) ∨ (LocalPre (st := st) ar s a (s', a') ∧ number = fl4_abi.syscall.SysCall) := by
  rcases lvr_unfold ar h with e | ⟨ct, info, i, csc, cpu, s1, a1, C, -, epre, h⟩
  · simp only [Prod.mk.injEq, true_and] at e; exact Or.inl e
  right
  obtain ⟨rfl, rfl⟩ : s' = s1 ∧ a' = a1 := by
    unfold lvrTail at h
    have h' := spec_of_eq_fd h
    clear h
    revert h'
    lvr_tail
  unfold localvm.syscall_prefix at epre
  try simp only [lift, bind_ok] at epre
  obtain ⟨nx, enx, epre⟩ := bind_eq_ok epre
  obtain ⟨s0, es0, eu⟩ := bind_eq_ok epre
  rw [lvr_insn_len] at es0
  exact ⟨⟨ct, nx, s0, C.hct, enx, es0, eu⟩, C.hnum⟩

theorem lvr_rng_call : ¬ fl4_abi.syscall.SysCall < fl4_abi.syscall.SYSCALL_MIN ∧
    ¬ fl4_abi.syscall.SysCall > fl4_abi.syscall.SYSCALL_MAX := by
  constructor
  · unfold fl4_abi.syscall.SysCall fl4_abi.syscall.SYSCALL_MIN
    first | decide | simp | (simp [IScalar.lt_equiv]) | (simp [IScalar.lt_equiv]; omega)
  · unfold fl4_abi.syscall.SysCall fl4_abi.syscall.SYSCALL_MAX
    first | decide | simp | (simp [IScalar.lt_equiv]) | (simp [IScalar.lt_equiv]; omega)

set_option hygiene false in
/-- The common end of `vcpu_run_local_same`'s reply arms: `after_invocation` on `Ok`, then `finish`. -/
local macro "lvr_inv_fin" : tactic => `(tactic| (
  unfold syscall.after_invocation
  simp only [bind_ok, uncurry_apply_pair]
  rw [← lvr_finish_eq, efin]
  try simp only [bind_ok, uncurry_apply_pair]))

set_option maxHeartbeats 4000000 in
/-- **`vcpu_run_local_same`: `ARMVCPURun` beside the serial gate, where it ran, is the general entry**
`syscall.handle_syscall … number` (module docstring). `hL` [J]: fl4-sync's contract (`lookup_slot_locked`
found `slot` with the general lookup's walk); `CnOff` [J]. -/
theorem vcpu_run_local_same (hA : P0.ArchTotal ar) {T Cs Sg : Set U64} {s s' : S} {a a' : A}
    {number : I64} {slot : obj.Slot} {vc n : U64} {hw : Bool} {Ω Rp Scs Nt Ac : Set U64} {H : Heap}
    {Z : U64 → Nat} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hCn : ∀ t, sched.cur_thread st s = ok t → CnOff (L := L) T Cs Sg s t)
    (hL : ∀ t, sched.cur_thread st s = ok t → ∃ r : cspace.Resolved,
      cspace.lookup_slot st s t (L.mem s (regA t layout.reg.CAP)) = ok (core.result.Result.Ok r) ∧
      r.slot = slot)
    (h : localvm.handle_arm_vcpu_run_local st ar s a number slot vc n hw = ok (true, s', a')) :
    syscall.handle_syscall st ar s a number = ok (s', a') := by
  obtain ⟨⟨Q, R, hSQ⟩, -⟩ := hI
  have hT : TcbPlaced T := hSQ.tcbs
  have hcC : L.cpu s ∈ Cs := hSQ.cur
  have hN : NodePlaced st T s (L.cpu s) := hSQ.nodes _ hcC
  have hcT : L.curW s ∈ T := hSQ.curT
  rcases lvr_unfold ar h with e | ⟨t, info, i, csc, cpu, P, a1, C, -, epre, h⟩
  · simp at e
  unfold lvrTail at h
  obtain ⟨now, -, h⟩ := bind_eq_ok h
  obtain ⟨i11, ecns, h⟩ := bind_eq_ok h
  obtain ⟨b7, eb7, h⟩ := bind_eq_ok h
  cases b7
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b8, -, h⟩ := bind_eq_ok h
  cases b8
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨buf, ebuf, h⟩ := bind_eq_ok h
  -- #130: the list-register overlap check declines
  obtain ⟨b9, -, h⟩ := bind_eq_ok h
  cases b9
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨rx, erx, h⟩ := bind_eq_ok h
  rcases rx with ex | ef
  swap
  · simp at h
  try dsimp only at h
  obtain ⟨len, elen, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, s3, a3⟩, edec, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s4, a4⟩, etail, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s5, a5⟩, efin, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  have e := ok_inj_ff h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  have et := C.hct
  rw [C.hlbl] at edec
  have hnp := lvr_decode_np ar edec
  rw [← C.hlbl] at edec
  -- the prefix
  unfold localvm.syscall_prefix at epre
  try simp only [lift, bind_ok] at epre
  obtain ⟨nx, enx, epre⟩ := bind_eq_ok epre
  obtain ⟨s1, es1, eu⟩ := bind_eq_ok epre
  rw [lvr_insn_len] at es1
  have htT : t ∈ T := by rw [cur_thread_ok] at et; rw [← ok_inj_ff et]; exact hcT
  have ht' := hT t htT
  obtain ⟨e1, hW, et2⟩ := lvr_prefix ar hT hN et htT es1 eu hA
  have tK := lvr_tK hN htT ht' hW
  have oK := lvr_oK hN hcC htT ht' hW
  -- the flags at the `FAULT_IP`-written state
  have efl : obj.Tcb.flags st t s1 = ok i := by
    have e0 := C.hflags
    rw [flags_ok] at e0 ⊢
    rw [e1, mem_wr_ne' (field_aligned ht' (by simp) (by simp)) (field_aligned ht' (by simp) (by simp))
      (tcb_word_ne ht' ht' (by simp) (by simp) (fun _ => by simp))]
    exact e0
  -- `cur_sc` at the dispatch state
  have ecsc2 : sched.cur_sc st P = ok csc := by
    have ecsc := C.hcsc
    rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) s)] at ecsc
    rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) P), ← ok_inj_ff ecsc]
    have aC : Aligned (L.nodeAt s (L.cpu s) layout.node.CUR_SC) :=
      nodeAt_aligned hN (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
    have eA : L.nodeA P layout.node.CUR_SC = L.nodeA s layout.node.CUR_SC := by
      unfold LawfulStore.nodeA; rw [hW.2.1, nodeAt_of_ksb hW.1]
    rw [eA]
    unfold LawfulStore.nodeA
    refine congrArg ok (hW.mem_eq aC ?_)
    have vS := nodeAt_val hN (off := layout.node.CUR_SC) (by simp [layout.node.CUR_SC])
    have vb := nodeAt_val hN (off := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME])
    have vn := nodeAt_val hN (off := layout.node.CONSUMED) (by simp [layout.node.CONSUMED])
    rintro (e | e | e)
    · exact tcb_node_ne hN htT ht' (K := 528#u64) (by simp) (by simp [layout.node.CUR_SC]) e.symm
    · have e' := congrArg UScalar.val e; unfold ctA at e'; rw [vS, vb] at e'
      simp [layout.node.CUR_SC, layout.node.CUR_TIME] at e'
    · have e' := congrArg UScalar.val e; unfold cnA at e'; rw [vS, vn] at e'
      simp [layout.node.CUR_SC, layout.node.CONSUMED] at e'
  have hb : syscall.budget_ok st ar s1 a = ok (true, P, a1) := by
    unfold syscall.budget_ok
    rw [eu]; simp only [bind_ok, uncurry_apply_pair]
    exact check_budget_restart_suf ar ecsc2 ecns eb7
  -- the reads of `handle_invocation` at the dispatch state
  have ei2' : msg.msg_info st P t = ok info := by
    have ei := C.hinfo
    unfold msg.msg_info at ei ⊢
    rw [reg_keepK ht' (r := layout.reg.MSG_INFO) (by simp [layout.reg.MSG_INFO, layout.reg.X1])
      (by simp [layout.reg.MSG_INFO, layout.reg.X1]) tK]; exact ei
  have ecap2 : obj.Tcb.reg st t P layout.reg.CAP = ok (L.mem s (regA t layout.reg.CAP)) := by
    rw [reg_keepK ht' (r := layout.reg.CAP) (by simp [layout.reg.CAP, layout.reg.X0])
      (by simp [layout.reg.CAP, layout.reg.X0]) tK, reg_ok]
  obtain ⟨r, er0, hrs⟩ := hL t et
  have er2 := lookup_slot_keep ht' (hCn t et) tK oK er0
  have ecr2 : obj.Slot.cap st r.slot P = ok (capability.Cap.Vcpu vc) := by
    rw [found_cap_keep (hCn t et) oK er0, hrs]; exact C.hcap
  have nRR : ¬ fl4_abi.syscall.SysCall = fl4_abi.syscall.SysReplyRecv := by
    unfold fl4_abi.syscall.SysCall fl4_abi.syscall.SysReplyRecv; decide
  have n15 : ¬ fl4_abi.syscall.SysCall = fl4_abi.syscall.SysSend := by
    unfold fl4_abi.syscall.SysCall fl4_abi.syscall.SysSend; decide
  have n16 : ¬ fl4_abi.syscall.SysCall = fl4_abi.syscall.SysNBSend := by
    unfold fl4_abi.syscall.SysCall fl4_abi.syscall.SysNBSend; decide
  rw [C.hnum]
  -- the general run
  unfold syscall.handle_syscall syscall.syscall
  rw [et]; simp only [bind_ok]
  rw [enx]; simp only [lift, bind_ok]
  rw [es1]; simp only [bind_ok]
  rw [efl]
  simp only [lift, bind_ok, if_neg C.htrap, lvr_rng_call.1, lvr_rng_call.2, ↓reduceIte, if_false]
  rw [hb]
  simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, if_true, nRR, if_false]
  unfold syscall.dispatch_syscall
  rw [et2]; simp only [bind_ok]
  rw [ecap2]; simp only [bind_ok]
  rw [reg_ok]; simp only [bind_ok]
  simp only [n15, n16, ↓reduceIte, if_true, if_false]
  unfold syscall.handle_invocation
  rw [et2]; simp only [bind_ok]
  rw [ei2']; simp only [bind_ok]
  rw [er2]; simp only [bind_ok]
  rw [ecr2]; simp only [bind_ok]
  rw [ebuf]; simp only [bind_ok]
  rw [erx]; simp only [bind_ok]
  rw [elen]; simp only [bind_ok]
  unfold syscall.decode_invocation
  rw [et2]; simp only [bind_ok]
  rw [edec]; simp only [bind_ok, uncurry_apply_pair]
  -- the reply arms
  rcases r1 with _ | (f | l | e2 | _)
  all_goals (try simp only [bind_ok] at etail)
  · obtain ⟨i7, ei7, etail⟩ := bind_eq_ok etail
    rw [ei7]; simp only [bind_ok]
    by_cases cR : i7 = sched.TS_RESTART
    · rw [if_pos cR] at etail ⊢
      try simp only [↓reduceIte, if_true, bind_ok, Std.bind_assoc] at etail ⊢
      repeat (obtain ⟨x, ex', etail⟩ := bind_eq_ok etail; rw [ex']; simp only [bind_ok])
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff etail)
      simp only [bind_ok, uncurry_apply_pair]
      lvr_inv_fin
    · rw [if_neg cR] at etail ⊢
      try simp only [bind_ok] at etail
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff etail)
      simp only [bind_ok, uncurry_apply_pair]
      lvr_inv_fin
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff etail)
    simp only [bind_ok, uncurry_apply_pair]
    lvr_inv_fin
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff etail)
    simp only [bind_ok, uncurry_apply_pair]
    lvr_inv_fin
  · try simp only [↓reduceIte, if_true, bind_ok] at etail ⊢
    repeat (obtain ⟨x, ex', etail⟩ := bind_eq_ok etail; rw [ex']; simp only [bind_ok])
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff etail)
    simp only [bind_ok, uncurry_apply_pair]
    lvr_inv_fin
  · exact absurd rfl hnp

/-- **The `ARMVCPURun` local entry where it ran: the general entry's postconditions** (on the `true`
results). -/
theorem vcpu_run_local_triple (hA : P0.ArchTotal ar) {T Cs Sg : Set U64} {s : S} {a : A}
    {number : I64} {slot : obj.Slot} {vc n : U64} {hw : Bool} {Ω Rp Scs Nt Ac : Set U64} {H : Heap}
    {Z : U64 → Nat} {P : S × A → Prop} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hCn : ∀ t, sched.cur_thread st s = ok t → CnOff (L := L) T Cs Sg s t)
    (hL : ∀ t, sched.cur_thread st s = ok t → ∃ r : cspace.Resolved,
      cspace.lookup_slot st s t (L.mem s (regA t layout.reg.CAP)) = ok (core.result.Result.Ok r) ∧
      r.slot = slot)
    (hG : syscall.handle_syscall st ar s a number ⦃ P ⦄) :
    localvm.handle_arm_vcpu_run_local st ar s a number slot vc n hw ⦃ r => r.1 = true → P (r.2.1, r.2.2) ⦄ := by
  obtain ⟨⟨b, s', a'⟩, e, -⟩ := spec_ex_fd
    (P0.localvm.handle_arm_vcpu_run_local.p0 st ar s a number slot vc n hw L.total hA)
  rw [e, WP.spec_ok]
  intro hb
  simp only at hb
  subst hb
  have hs := vcpu_run_local_same ar hA hI hCn hL e
  rw [hs, WP.spec_ok] at hG
  exact hG

end

end Fl4ProofsA64.P1
