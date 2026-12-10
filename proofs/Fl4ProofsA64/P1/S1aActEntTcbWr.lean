import Fl4ProofsA64.P1.S1aEntryW21S3Np
import Fl4ProofsA64.P1.S1aCGEV2

/-!
P1 (aarch64, Wave 36 slot 2, leaf 1): **TCB `WriteRegisters` as a D-layer `G2` arm** — the first piece (`writeRegs` never returns `Err Preempted`).

* **`tcb.decode_write_registers.np`**: `decode_write_registers` returns `Ok`, `truncated` or `illegal`; never `Err Preempted`.
* **`tcb.decode.writeRegsNP`**: `tcb.decode` at `TCBWriteRegisters` (after the target's stall and the label walk).
* **`syscall.decode_invocation.writeRegsNP`**: the `Thread` arm of `decode_invocation`.

Premises: [P] `P0.ArchTotal`. No `[S]`/`[W]`/`[V?]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}

/-- **`decode_write_registers` never returns `Err Preempted`** (module docstring). -/
theorem tcb.decode_write_registers.np (hA : P0.ArchTotal ar) (s : S) (a : A) (t : obj.Tcb) (c : tcb.Ctx) :
    tcb.decode_write_registers st ar s a t c ⦃ r => r.1 ≠ core.result.Result.Err error.Exc.Preempted ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.decode_write_registers
  split
  · simp only [error.truncated, bind_ok]
    exact (WP.spec_ok _).2 (by simp)
  refine WP.spec_bind (P0.tcb.arg.p0 st s _ _ hS) fun flags _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s _ _ hS) fun w _ => ?_
  step as ⟨i, _⟩
  split
  · simp only [error.truncated, bind_ok]
    exact (WP.spec_ok _).2 (by simp)
  refine WP.spec_bind (P0.sched.cur_thread.p0 st s hS) fun ct _ => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · simp only [error.illegal, bind_ok]
    exact (WP.spec_ok _).2 (by simp)
  refine WP.spec_bind (P0.tcb.restart_caller.p0 st s hS) fun s1 _ => ?_
  refine WP.spec_bind (WP.spec_ok _ |>.2 trivial : _ ⦃ _ => True ⦄) fun i1 _ => ?_
  refine WP.spec_bind (P0.tcb.write_registers.p0 st ar s1 a t _ _ _ hS hA) fun r _ => ?_
  exact (WP.spec_ok _).2 (by simp)

end Fl4ProofsA64.P1.W7.R.ST
