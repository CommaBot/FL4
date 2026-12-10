import Fl4ProofsA64.P1.S1aEntryW21S3Np
import Fl4ProofsA64.P1.S1aCGEV2
import Fl4ProofsA64.P1.S1aCTcbWrV
import Fl4ProofsA64.P1.S1aActIntrExh
import Fl4ProofsA64.P1.S1aEntryW25S5Np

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

/-- **The `Thread` arm of `decode_invocation` at `TCBWriteRegisters` never returns `Err Preempted`** (module docstring; `first_phase = true` returns `InvalidCapability`). -/
theorem syscall.decode_invocation.writeRegsNP (hA : P0.ArchTotal ar) (s : S) (a : A) {lbl t len slot : U64}
    (hl : lbl = fl4_abi.label.TCBWriteRegisters) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r _ _ =>
      r ≠ core.result.Result.Err error.Exc.Preempted ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  cases fp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact WP.spec_mono (tcb.decode.writeRegsNP hA s a t _ hl) fun r h => h
  · simp only [↓reduceIte]
    exact (WP.spec_ok _).2 (by simp)

variable {H : Heap} {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {ia ie : Nat}
  {K : capability.Cap → Prop} {Ty : S → Prop} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- **The Thread arm of `decode_invocation` at `TCBWriteRegisters` posts `ArmVPost`** (`writeRegs_armT` without dropping `VKeep`). -/
theorem syscall.decode_invocation.writeRegs_armV (hA : P0.ArchTotal ar) {s : S} {t : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBWriteRegisters)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      ArmVPost st H Cs OS Vc ia ie Ac s s' ⦄ :=
  syscall.decode_invocation.tcbG
    (Φ := fun x => ArmVPost st H Cs OS Vc ia ie Ac s x)
    (ArmNPost.toV (ArmNPost.refl B Y D.bxi.blk I.irq)) a len blk call don fp buf
    fun _ _ e => WP.spec_mono (tcb.decode.writeRegsV hA I D P B Y hks hcap (e.trans hl)) fun _ h => h

set_option maxHeartbeats 4000000 in
/-- **The decode of `TCBWriteRegisters`, every return path**: never `Err Preempted`; the call's `SysPlace`, `BlkOK` and `VKeep` at the end
(`RunVcpuInv` is not here: it needs the register loops' footprint). -/
theorem syscall.decode_invocation.writeRegs_post (hA : P0.ArchTotal ar) {s : S} {t : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBWriteRegisters)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      NPe r ∧ SysPlace st H Cs H.frame H.replies H.ntfns OS s' extra slot ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ VKeep st H.tcbs Vc s s' ⦄ := by
  have armV := syscall.decode_invocation.writeRegs_armV hA I D P B Y hks hcap a hl len blk call don fp buf
  have np := syscall.decode_invocation.writeRegsNP (st := st) (ar := ar) (extra := extra) hA s a hl (t := t) (slot := slot) (len := len) blk call don fp buf
  refine WP.spec_mono (WP.spec_and armV np) ?_
  rintro ⟨r, s', a'⟩ ⟨hV, hnp⟩
  obtain ⟨⟨hQ, -, -, hX⟩, hb, -, -, hvk, -⟩ := hV
  exact ⟨fun e h hp => hnp (by rw [h, hp]),
    SysPlace.ofXfer2 P hQ.1.sys.stz.1.1.mdbS hX hvk.ksb, hb, hvk⟩

end Fl4ProofsA64.P1.W7.R.ST
