/-
P1 (aarch64, A64-P1 Wave-25 slot 5, part 6): **the TCB `SetFlags` arm and the `Domain` cap arm of `decode_invocation` never return `Err Preempted`**.
`tcb.decode_set_flags` and `domain.decode` have only `Sys` errors (the argument checks); every other path is `Ok ()`.
* **`tcb.decode_set_flags.np`**, **`tcb.decode.flagsNP`**, **`syscall.decode_invocation.flagsNP`** (the `Thread` arm at `SetFlags`, `first_phase = false`).
* **`domain.decode.np`**, **`syscall.decode_invocation.domainNP`** (the `Domain` cap arm, `first_phase = false`).
Named premises: [P] `P0.ArchTotal`. No [S]/[J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW25S5Np

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, core.num.U64.MAX, U64.rMax]))

local macro "npauto" : tactic => `(tactic| repeat (first
  | exact NPe.ok _
  | exact NPe.sys _
  | exact (WP.spec_ok _).2 (NPe.ok _)
  | exact (WP.spec_ok _).2 (NPe.sys _)
  | refine WP.spec_bind (P0.sched.set_thread_state.p0 st _ _ _ hS) fun _ _ => ?_
  | split
  | split_ifs
  | step))

set_option maxHeartbeats 4000000 in
/-- **`decode_set_flags` never returns `Err Preempted`**. -/
theorem tcb.decode_set_flags.np (hA : P0.ArchTotal ar) (s : S) (a : A) (t : obj.Tcb) (c : tcb.Ctx) :
    tcb.decode_set_flags st ar s a t c ⦃ r _ _ => NPe r ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.decode_set_flags
  simp only [error.truncated, bind_ok]
  npauto

/-- **`tcb.decode` at `SetFlags` never returns `Err Preempted`**. -/
theorem tcb.decode.flagsNP (hA : P0.ArchTotal ar) (s : S) (a : A) {lbl : U64} (t : obj.Tcb) (c : tcb.Ctx)
    (hl : lbl = fl4_abi.label.TCBSetFlags) :
    tcb.decode st ar s a lbl t c ⦃ r _ _ => NPe r ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.decode
  refine WP.spec_bind (P0.smp.remote_tcb_stall.p0 st ar s a t hS hA) ?_
  rintro ⟨s1, a1⟩ -
  try simp only [uncurry_apply_pair]
  iterate 22
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_set_flags.np hA s1 a1 t c

/-- **The `Thread` arm of `decode_invocation` at `SetFlags` never returns `Err Preempted`**. -/
theorem syscall.decode_invocation.flagsNP (hA : P0.ArchTotal ar) (s : S) (a : A) {lbl t len slot : U64}
    (hl : lbl = fl4_abi.label.TCBSetFlags) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (blk call don : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don false buf extra ⦃ r _ _ => NPe r ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact tcb.decode.flagsNP hA s a _ _ hl

set_option maxHeartbeats 4000000 in
/-- **`domain.decode` never returns `Err Preempted`**. -/
theorem domain.decode.np (hA : P0.ArchTotal ar) (s : S) (a : A) (lbl len buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) :
    domain.decode st ar s a lbl len buf extra ⦃ r _ _ => NPe r ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold domain.decode
  simp only [error.truncated, error.invalid_arg, error.range, error.illegal, bind_ok]
  refine WP.spec_bind (sched.cur_thread.spec s) fun ct _ => ?_
  by_cases h1 : lbl = fl4_abi.label.DomainSetSet
  · rw [if_pos h1]; npauto
  · rw [if_neg h1]
    by_cases h2 : lbl = fl4_abi.label.DomainScheduleConfigure
    · rw [if_pos h2]; npauto
    · rw [if_neg h2]; npauto

/-- **The `Domain` cap arm of `decode_invocation` never returns `Err Preempted`**. -/
theorem syscall.decode_invocation.domainNP (hA : P0.ArchTotal ar) (s : S) (a : A) (lbl len slot : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (blk call don : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .Domain blk call don false buf extra ⦃ r _ _ => NPe r ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact domain.decode.np hA s a lbl len buf extra

end Fl4ProofsA64.P1.W7.R.ST
