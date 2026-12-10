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

local macro "lbl_ne4" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetEPTRoot, core.num.U64.MAX, U64.rMax]))

/-- **`tcb.decode` at `TCBWriteRegisters` never returns `Err Preempted`** (module docstring). -/
theorem tcb.decode.writeRegsNP (hA : P0.ArchTotal ar) (s : S) (a : A) {lbl : U64} (t : obj.Tcb) (c : tcb.Ctx)
    (hl : lbl = fl4_abi.label.TCBWriteRegisters) :
    tcb.decode st ar s a lbl t c ⦃ r => r.1 ≠ core.result.Result.Err error.Exc.Preempted ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.decode
  refine WP.spec_bind (P0.smp.remote_tcb_stall.p0 st ar s a t hS hA) ?_
  rintro ⟨s1, a1⟩ -
  try simp only [uncurry_apply_pair]
  iterate 4
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne4
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_write_registers.np hA s1 a1 t c

/-- **The `Thread` arm of `decode_invocation` at `TCBWriteRegisters` never returns `Err Preempted`** (module docstring). -/
theorem syscall.decode_invocation.writeRegsNP (hA : P0.ArchTotal ar) (s : S) (a : A) {lbl t len slot : U64}
    (hl : lbl = fl4_abi.label.TCBWriteRegisters) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (blk call don : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don false buf extra ⦃ r _ _ =>
      r ≠ core.result.Result.Err error.Exc.Preempted ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact WP.spec_mono (tcb.decode.writeRegsNP hA s a t _ hl) fun r h => h

end Fl4ProofsA64.P1.W7.R.ST
