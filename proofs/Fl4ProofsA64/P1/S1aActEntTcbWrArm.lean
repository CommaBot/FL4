import Fl4ProofsA64.P1.S1aActEntTcbWr
import Fl4ProofsA64.P1.S1aActEntTcbWrRv
import Fl4ProofsA64.P1.S1aEntryW25S5Cn

/-!
P1 (aarch64, Wave 36 slot 2, leaf 1c): **the per-run facts `SnRun` of the TCB `WriteRegisters` arm, `Send` / `NBSend` shape, at any chain state**
(the general arm, resume included; `S1aEntryW25S5Tls` is the template).

* **`WriteRegsArm`**: the invocation's lookups succeed and give a Thread cap, and the message label is `TCBWriteRegisters`.
* **`syscall.decode_invocation.writeRegs_postRv`**: that arm posts `NPe`, `SysPlace`, `RunVcpuInv`, `BlkOK` (`writeRegs_post` and `tcb.decode.writeRegsRv`).
* **`syscall.handle_invocation.writeRegs.run`**, **`WriteRegsArm.snRun`**: via `run_of_dec`.

Premises: [P] `P0.ArchTotal`. No `[S]`/`[W]`; **[V?]**: no state is shown to satisfy `WriteRegsArm`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

variable (st) in
/-- **The arm**: the invocation's lookups succeed and give a Thread cap, and the message label is `TCBWriteRegisters`. -/
def WriteRegsArm (s : S) (cptr : U64) : Prop :=
  ∃ r1 t buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) ∧
    obj.Slot.cap st r1.slot s = ok (.Thread t) ∧ msg.msg_info st s (L.curW s) = ok info ∧
    msg.lookup_ipc_buffer st s false (L.curW s) = ok buf ∧
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) ∧
    info.label = fl4_abi.label.TCBWriteRegisters

set_option maxHeartbeats 4000000 in
/-- **The `Thread` arm at `WriteRegisters`**: not preempted, posts `SysPlace`, `RunVcpuInv`, `BlkOK` (module docstring). -/
theorem syscall.decode_invocation.writeRegs_postRv (hA : P0.ArchTotal ar) {s : S} {t : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBWriteRegisters) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      NPe r ∧ SysPlace st H Cs H.frame H.replies H.ntfns OS s' extra slot ∧ RunVcpuInv st H.tcbs s' ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ⦄ := by
  have rv : syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      RunVcpuInv st H.tcbs s' ⦄ :=
    syscall.decode_invocation.tcbG (Φ := fun x => RunVcpuInv st H.tcbs x) D.rv a len blk call don fp buf
      fun _ _ e => WP.spec_mono (tcb.decode.writeRegsRv hA D (e.trans hl)) fun _ h => h
  refine WP.spec_mono (WP.spec_and (syscall.decode_invocation.writeRegs_post hA I D P B Y hks hcap a hl len blk call don fp buf) rv) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨n, p, b, -⟩, v⟩
  exact ⟨n, p, v, b⟩

/-- **`handle_invocation` on the `WriteRegisters` arm, `Send` / `NBSend` shape** (module docstring). -/
theorem syscall.handle_invocation.writeRegs.run (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64) (blk don : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hDec : LkDec st H Cs OS U Ac s cptr) (harm : WriteRegsArm st s cptr) :
    syscall.handle_invocation st ar s a false blk don false cptr ⦃ r s1 _ => r = core.result.Result.Ok () ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄ := by
  obtain ⟨r1, t, buf, info, e, hlk, hcap, hinfo, hbuf, hex, hlbl⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  exact syscall.handle_invocation.run_of_dec a cptr blk don D Pz hlk hcap hinfo hbuf hex fun length =>
    syscall.decode_invocation.writeRegs_postRv hA D.I Dp Pp' D.ch.sys D.ch.sym D.ch.hks hcap a hlbl length blk false don false buf

/-- **`SnRun` holds on the `WriteRegisters` arm** (`Send` / `NBSend` shape). -/
theorem WriteRegsArm.snRun (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} {blk : Bool}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hDec : LkDec st H Cs OS U Ac s cptr) (harm : WriteRegsArm st s cptr) :
    SnRun st ar H Cs OS Ac extra slot blk s a cptr := by
  refine WP.spec_mono (syscall.handle_invocation.writeRegs.run hA a cptr blk false D Pz hDec harm) ?_
  rintro ⟨r, s1, a1⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨rfl, P, R⟩ := h
  exact ⟨P, fun e he => by simp at he, (WP.spec_ok _).2 R⟩

end Fl4ProofsA64.P1.W7.R.ST
