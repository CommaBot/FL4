/-
P1 (aarch64, A64-P1 Wave-21 slot 3, part 1): **`TCB SetTLSBase` never returns `Err Preempted`** (names `tcb.decode_set_tls_base.np`, `tcb.decode.tlsNP`, `syscall.decode_invocation.tlsNP`).

`DecPost` (`QueueInvAll`) leaves the `Preempted` arm open at the `decode_invocation` level and `tcb.decode.tlsDFK` exposes only the state, so the `Err` arm of the
entry's per-run fact `SnRun` cannot be excluded from them. This file proves the missing result fact, from totality only:
* **`tcb.decode_set_tls_base.np`**: the only error is `truncated` (a `Sys` error); every other path is `Ok ()`.
* **`tcb.decode.tlsNP`**: `tcb.decode` at `SetTLSBase` (after the target's stall and the label walk) returns a result `≠ Err Preempted`.
* **`syscall.decode_invocation.tlsNP`**: the `Thread` arm of `decode_invocation` at `SetTLSBase` and `first_phase = false`.
Named premises: [P] `P0.ArchTotal`. No [J]/[S]/[W]. New file only.
-/
import Fl4ProofsA64.P1.MdbLiveX
import Fl4ProofsA64.P1.QueueDecTcb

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

/-- **`decode_set_tls_base` never returns `Err Preempted`** (module docstring). -/
theorem tcb.decode_set_tls_base.np (s : S) (t : obj.Tcb) (c : tcb.Ctx) :
    tcb.decode_set_tls_base st s t c ⦃ r => r.1 ≠ core.result.Result.Err error.Exc.Preempted ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.decode_set_tls_base
  split
  · simp only [error.truncated, bind_ok]
    exact (WP.spec_ok _).2 (by simp)
  refine WP.spec_bind (P0.tcb.arg.p0 st s _ _ hS) fun base _ => ?_
  refine WP.spec_bind (P0.tcb.restart_caller.p0 st s hS) fun s1 _ => ?_
  refine WP.spec_bind (P0.regs.sanitise.p0 _ _) fun i _ => ?_
  refine WP.spec_bind (P0.obj.Tcb.set_reg.p0 st _ _ _ _ hS) fun s2 _ => ?_
  refine WP.spec_bind (P0.sched.cur_thread.p0 st s2 hS) fun ct _ => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · refine WP.spec_bind (P0.sched.reschedule_required.p0 st s2 hS) fun s3 _ => ?_
    exact (WP.spec_ok _).2 (by simp)
  · exact (WP.spec_ok _).2 (by simp)

/-- **`tcb.decode` at `SetTLSBase` never returns `Err Preempted`** (module docstring). -/
theorem tcb.decode.tlsNP (hA : P0.ArchTotal ar) (s : S) (a : A) {lbl : U64} (t : obj.Tcb) (c : tcb.Ctx)
    (hl : lbl = fl4_abi.label.TCBSetTLSBase) :
    tcb.decode st ar s a lbl t c ⦃ r => r.1 ≠ core.result.Result.Err error.Exc.Preempted ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.decode
  refine WP.spec_bind (P0.smp.remote_tcb_stall.p0 st ar s a t hS hA) ?_
  rintro ⟨s1, a1⟩ -
  try simp only [uncurry_apply_pair]
  iterate 21
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  refine WP.spec_bind (tcb.decode_set_tls_base.np (st := st) s1 t c) fun r hr => ?_
  exact (WP.spec_ok _).2 hr

/-- **The `Thread` arm of `decode_invocation` at `SetTLSBase` never returns `Err Preempted`** (module docstring). -/
theorem syscall.decode_invocation.tlsNP (hA : P0.ArchTotal ar) (s : S) (a : A) {lbl t len slot : U64}
    (hl : lbl = fl4_abi.label.TCBSetTLSBase) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (blk call don : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don false buf extra ⦃ r _ _ =>
      r ≠ core.result.Result.Err error.Exc.Preempted ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact WP.spec_mono (tcb.decode.tlsNP hA s a t _ hl) fun r h => h

end Fl4ProofsA64.P1.W7.R.ST
