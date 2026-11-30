/-
# P1 (AArch64): a declined frame-cap invocation beside the serial gate (line a64lr)

x86_64 `P1/FastLocalDecline.lean`'s `invocation_local_decline` over `Fl4CoreA64`. AArch64's extraction of
`syscall.handle_invocation_local` is x86_64's text but for the restart `NEXT_IP - 4` (x86_64 `- 2`), which
AArch64's `LocalPre` (`P1/LocalVcpuRun.lean`) already carries; x86_64's `RoT` is AArch64's `SysRoT`
(`P1/LocalSys.lean`), and x86_64's `decl_walk` / `decl_leaf` walk is `lvr_tail` (the invocation tail's
leaves are all `ok` exits; no fast-path decline is reached).

* **`invocation_local_decline`**: a declined `handle_invocation_local` returned the entry state, or the
  entry state after the prefix `LocalPre` (the current thread's `FAULT_IP` from `NEXT_IP - 4`, then one
  `update_timestamp`), and then the number is `SysCall`, in the native range (`SysRoT`'s left disjunct).

Named premises: none.
-/
import Fl4ProofsA64.P1.LocalSys
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

set_option maxHeartbeats 4000000 in
/-- **A declined `handle_invocation_local`** (x86_64 `invocation_local_decline`): the entry state, or the
prefix (Call). -/
theorem invocation_local_decline {s s' : S} {a a' : A} {n : I64} {p : localinv.Plan}
    (h : syscall.handle_invocation_local st ar s a n p = ok (false, s', a')) :
    (s' = s ∧ a' = a) ∨ (LocalPre (st := st) ar s a (s', a') ∧ SysRoT st s n) := by
  unfold syscall.handle_invocation_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨t, et, h⟩ := bind_eq_ok h
  obtain ⟨info, -, h⟩ := bind_eq_ok h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  try simp only [lift, bind_ok] at h
  by_cases c1 : (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · rw [if_pos c1] at h
    exact Or.inl (lvr_fin h)
  · rw [if_neg c1] at h
    by_cases c2 : (n != fl4_abi.syscall.SysCall) = true
    · rw [if_pos c2] at h
      exact Or.inl (lvr_fin h)
    · rw [if_neg c2] at h
      have hn : n = fl4_abi.syscall.SysCall := by simpa only [bne_iff_ne, ne_eq, not_not] using c2
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact Or.inl (lvr_fin h)
      · simp only [↓reduceIte] at h
        right
        obtain ⟨nx, enx, h⟩ := bind_eq_ok h
        try simp only [lift, bind_ok] at h
        obtain ⟨s1, es1, h⟩ := bind_eq_ok h
        obtain ⟨⟨s2, a1⟩, eu, h⟩ := bind_eq_ok h
        try simp only [uncurry_apply_pair] at h
        obtain ⟨rfl, rfl⟩ : s' = s2 ∧ a' = a1 := by
          have h' := spec_of_eq_fd h
          clear h
          revert h'
          lvr_tail
        subst hn
        exact ⟨⟨t, nx, s1, et, enx, es1, eu⟩, Or.inl lvr_rng_call⟩

end

end Fl4ProofsA64.P1
