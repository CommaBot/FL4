/-
P1 (aarch64, Wave 16 slot 4, T4): **the `fast = true` entry's fault fast path ends where the general entry ends** (`unknown_syscall_fault`,
`handle_unknown_syscall`, the `fastpath.fault` hit route of `syscall.syscall … true`).

`syscall.syscall` with `fast = true` reaches `fastpath.fault` only through `syscall.unknown_syscall_fault` (the trapped `SVC`, or any
out-of-range number via `handle_unknown_syscall`). There is no `fastpath_call` on AArch64: `Call` under `fast = true` is the general
dispatch (`Funs.lean`, `syscall.syscall`).
* `UsfPre`: the per-run read facts of the accepted fault fast path at the state it is called from: `FaultOK` / `FaultNvm` of P1/FastFin
  (as the VM-fault entry's `VmFaultOK`, a hypothesis of the statement, nested under the run's own `budget_ok` and `cur_thread`; vacuous off
  the runs where `fastpath.fault` answers). `HusPre`: the same at `handle_unknown_syscall`'s post-`debug_syscall` state.
* `usf_same`, `hus_same`: a `true` run of `unknown_syscall_fault` / `handle_unknown_syscall` with the fast path enabled ends where the run
  with it disabled ends (`fault_same`, `StoreExt` [P]).
Named premises: [P] `StoreExt`; the per-run `FaultOK` / `FaultNvm` facts above. No new [J]/[W]; no free `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.FastFin
import Fl4ProofsA64.P1.FastDecline
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

/-- One bind of a `spec` hypothesis taken apart (the result destructured when it is a pair). -/
macro "fd_step " h:ident : tactic => `(tactic| (
  have hb := spec_bind_inv $h:ident
  clear $h:ident
  obtain ⟨x, -, $h:ident⟩ := hb
  try obtain ⟨_, _⟩ := x))

/-- Close a goal from a hypothesis `c ⦃ r => r = (true, …) ⦄` where `c` binds (up to three times) and ends in `ok (false, …)`. -/
macro "fd_absurd " h:ident : tactic => `(tactic| first
  | (simp [WP.spec_ok] at $h:ident; done)
  | (fd_step $h; simp [WP.spec_ok] at $h:ident; done)
  | (fd_step $h; fd_step $h; simp [WP.spec_ok] at $h:ident; done)
  | (fd_step $h; fd_step $h; fd_step $h; simp [WP.spec_ok] at $h:ident; done))

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

/-- **The per-run reads of the accepted fault fast path** at `unknown_syscall_fault s a n`: after its `budget_ok` (when it passes) and
`cur_thread`, `FaultOK` and `FaultNvm` (P1/FastFin) at the state it calls `fastpath.fault` from. -/
def UsfPre (s : S) (a : A) (n : U64) : Prop :=
  syscall.budget_ok st ar s a ⦃ b s1 a1 => b = true → sched.cur_thread st s1 ⦃ t =>
    FaultOK (L := L) ar s1 a1 t n ∧ FaultNvm (L := L) ar s1 a1 t n ⦄ ⦄

/-- `handle_unknown_syscall`'s fault calls all happen at the state `debug_syscall` returns, with the number reinterpreted unsigned. -/
def HusPre (s : S) (a : A) (n : Std.I64) : Prop :=
  ∀ t, sched.cur_thread st s = ok t → syscall.debug_syscall st ar s a t n ⦃ b s1 a1 =>
    UsfPre (L := L) ar s1 a1 (IScalar.hcast .U64 n) ⦄

/-- **`unknown_syscall_fault` with the fast path, where it answered, is the run without it.** -/
theorem usf_same (hX : StoreExt st) {s : S} {a : A} {n : U64} {s' : S} {a' : A}
    (hP : UsfPre (L := L) ar s a n)
    (h : syscall.unknown_syscall_fault st ar s a n true = ok (true, s', a')) :
    syscall.unknown_syscall_fault st ar s a n false = ok (false, s', a') := by
  have h' := spec_of_eq_fd h
  clear h
  unfold UsfPre at hP
  unfold syscall.unknown_syscall_fault at h' ⊢
  obtain ⟨⟨b, s1, a1⟩, e, h'⟩ := spec_bind_inv h'
  rw [e]; simp only [bind_ok, uncurry_apply_pair]
  rw [e, WP.spec_ok] at hP
  simp only [WP.uncurry'_pair] at hP
  try simp only [uncurry_apply_pair] at h'
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h'
    fd_absurd h'
  · simp only [↓reduceIte] at h' ⊢
    obtain ⟨t, e1, h'⟩ := spec_bind_inv h'
    rw [e1]; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true]
    have hP2 := hP rfl
    rw [e1, WP.spec_ok] at hP2
    try simp only [↓reduceIte] at h'
    obtain ⟨⟨b1, s2, a2⟩, e2, h'⟩ := spec_bind_inv h'
    try simp only [uncurry_apply_pair] at h'
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h'
      fd_absurd h'
    · simp only [↓reduceIte, WP.spec_ok, Prod.mk.injEq, true_and] at h'
      obtain ⟨rfl, rfl⟩ := h'
      have fs := fault_same ar hX e2 hP2.1 hP2.2
      obtain ⟨⟨s3, a3⟩, e3, e4⟩ := bind_eq_ok fs
      try simp only [uncurry_apply_pair] at e4
      rw [e3]; simp only [bind_ok, uncurry_apply_pair]
      rw [e4]; simp only [bind_ok]
      try rfl

/-- **`handle_unknown_syscall` with the fast path, where it answered, is the run without it.** -/
theorem hus_same (hX : StoreExt st) {s : S} {a : A} {n : Std.I64} {s' : S} {a' : A}
    (hP : HusPre (L := L) ar s a n)
    (h : syscall.handle_unknown_syscall st ar s a n true = ok (true, s', a')) :
    syscall.handle_unknown_syscall st ar s a n false = ok (false, s', a') := by
  have h' := spec_of_eq_fd h
  clear h
  unfold HusPre at hP
  unfold syscall.handle_unknown_syscall at h' ⊢
  simp only [fl4_abi.config.PRINTING, fl4_abi.config.DEBUG_BUILD, fl4_abi.config.SET_TLS_BASE_SELF,
    ↓reduceIte, lift, bind_ok] at h' ⊢
  obtain ⟨t, e0, h'⟩ := spec_bind_inv h'
  rw [e0]; simp only [bind_ok, uncurry_apply_pair]
  by_cases h1 : n = fl4_abi.syscall.SysDebugPutChar
  · simp only [if_pos h1] at h'; fd_absurd h'
  simp only [if_neg h1] at h' ⊢
  by_cases h2 : n = fl4_abi.syscall.SysDebugDumpScheduler
  · simp only [if_pos h2] at h'; fd_absurd h'
  simp only [if_neg h2] at h' ⊢
  obtain ⟨⟨b, s1, a1⟩, e, h'⟩ := spec_bind_inv h'
  have hP1 := hP t e0
  rw [e, WP.spec_ok] at hP1
  simp only [WP.uncurry'_pair] at hP1
  rw [e]; simp only [bind_ok, uncurry_apply_pair]
  try simp only [uncurry_apply_pair] at h'
  cases b
  swap
  · simp only [↓reduceIte] at h'; fd_absurd h'
  simp only [Bool.false_eq_true, ↓reduceIte] at h' ⊢
  by_cases h3 : n = fl4_abi.syscall.SysSetTLSBase
  · simp only [if_pos h3] at h'; fd_absurd h'
  simp only [if_neg h3] at h' ⊢
  by_cases h4 : n = fl4_abi.syscall.SysVMEnter
  swap
  · simp only [if_neg h4] at h' ⊢; exact usf_same ar hX hP1 (eq_of_spec_fd h')
  simp only [if_pos h4] at h' ⊢
  obtain ⟨i, e, h'⟩ := spec_bind_inv h'
  rw [e]; simp only [bind_ok, uncurry_apply_pair]
  by_cases h5 : (i != 0#u64) = true
  swap
  · simp only [if_neg h5] at h' ⊢; exact usf_same ar hX hP1 (eq_of_spec_fd h')
  simp only [if_pos h5] at h' ⊢
  obtain ⟨i1, e, h'⟩ := spec_bind_inv h'
  rw [e]; simp only [bind_ok, uncurry_apply_pair]
  by_cases h6 : (i1 != 0#u64) = true
  swap
  · simp only [if_neg h6] at h' ⊢; exact usf_same ar hX hP1 (eq_of_spec_fd h')
  simp only [if_pos h6] at h'
  fd_absurd h'

end
end Fl4ProofsA64.P1
