/-
P1 (aarch64, A64-P1 Wave-25 slot 5, part 3): **the per-run facts `SnRun` of the TCB `SetTLSBase` arm, `Send` / `NBSend` shape, at any chain state**.

* **`TlsArm`**: the invocation's lookups succeed and give a Thread cap, and the message label is `TCBSetTLSBase`.
* **`syscall.decode_invocation.tls_post`**: that arm (never `Err Preempted`, S1aEntryW21S3Np's `tlsNP`) posts `SysPlace`, `BlkOK` and `RunVcpuInv` (`ArmNPost`'s `VKeep` keeps every
  `RUN_VCPU` word, the `DF` frame every other thread's `STATE` word; the caller runs no VCPU by `rv` / `nvm` of `DecPre`).
* **`syscall.handle_invocation.tls.run`**, **`TlsArm.snRun`**: via S1aEntryW25S5Cn's `run_of_dec`.
Only the `Send` / `NBSend` shape. Named premises: [P] `P0.ArchTotal`. No new [S]/[J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW25S5Cn
import Fl4ProofsA64.P1.S1aCDfV

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

variable (st) in
/-- **The arm**: the invocation's lookups succeed and give a Thread cap, and the message label is `TCBSetTLSBase`. -/
def TlsArm (s : S) (cptr : U64) : Prop :=
  ∃ r1 t buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) ∧
    obj.Slot.cap st r1.slot s = ok (.Thread t) ∧ msg.msg_info st s (L.curW s) = ok info ∧
    msg.lookup_ipc_buffer st s false (L.curW s) = ok buf ∧
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) ∧
    info.label = fl4_abi.label.TCBSetTLSBase

set_option maxHeartbeats 4000000 in
/-- **The `Thread` arm at `SetTLSBase`**: not preempted, posts `SysPlace`, `RunVcpuInv`, `BlkOK` (module docstring). -/
theorem syscall.decode_invocation.tls_post (hA : P0.ArchTotal ar) {s : S} {t : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetTLSBase) (len : U64) (blk call don : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don false buf extra ⦃ r s' _ =>
      NPe r ∧ SysPlace st H Cs H.frame H.replies H.ntfns OS s' extra slot ∧ RunVcpuInv st H.tcbs s' ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ⦄ := by
  have armN := syscall.decode_invocation.tls_armN hA I D P B Y a hl len blk call don false buf
  have np := syscall.decode_invocation.tlsNP (st := st) (ar := ar) hA s a hl (t := t) (len := len) (slot := slot) (extra := extra)
    blk call don buf
  have df : syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don false buf extra ⦃ _ s' _ =>
      DF st H Cs (L.curW s) ∅ s s' ⦄ := by
    unfold syscall.decode_invocation
    step with sched.cur_thread.spec as ⟨ct, _⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact WP.spec_mono (tcb.decode.tlsDFK hA D hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d.1
  refine WP.spec_mono (WP.spec_and (WP.spec_and armN np) df) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨hN, hnp⟩, hdf⟩
  obtain ⟨⟨-, -, -, hOS⟩, hb, -, -, hvk, -⟩ := hN
  refine ⟨fun e h hp => hnp (by rw [h, hp]), P.keepO hOS hvk.ksb, fun y hy h0 => ?_, hb⟩
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have rvy : L.mem s' (runVcpuA y) = L.mem s (runVcpuA y) := hvk.run y hy
  by_cases hyc : y = L.curW s
  · subst hyc
    exact absurd (by rw [rvy]; exact D.rv.zero hct D.nvm) h0
  · have sty : L.mem s' (stA y) = L.mem s (stA y) := by
      rw [stA_eq]
      exact hdf.lv.t y hy 3328#u64 (by simp [LvO]) (fun h => hyc h.1)
    rw [sty]
    exact D.rv y hy (by rw [← rvy]; exact h0)

/-- **`handle_invocation` on the `SetTLSBase` arm, `Send` / `NBSend` shape** (module docstring). -/
theorem syscall.handle_invocation.tls.run (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64) (blk don : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hDec : LkDec st H Cs OS U Ac s cptr) (harm : TlsArm st s cptr) :
    syscall.handle_invocation st ar s a false blk don false cptr ⦃ r s1 _ => r = core.result.Result.Ok () ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄ := by
  obtain ⟨r1, t, buf, info, e, hlk, hcap, hinfo, hbuf, hex, hlbl⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  exact syscall.handle_invocation.run_of_dec a cptr blk don D Pz hlk hcap hinfo hbuf hex fun length =>
    syscall.decode_invocation.tls_post hA D.I Dp Pp' D.ch.sys D.ch.sym a hlbl length blk false don buf

/-- **`SnRun` holds on the `SetTLSBase` arm** (`Send` / `NBSend` shape). -/
theorem TlsArm.snRun (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} {blk : Bool}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hDec : LkDec st H Cs OS U Ac s cptr) (harm : TlsArm st s cptr) :
    SnRun st ar H Cs OS Ac extra slot blk s a cptr := by
  refine WP.spec_mono (syscall.handle_invocation.tls.run hA a cptr blk false D Pz hDec harm) ?_
  rintro ⟨r, s1, a1⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨rfl, P, R⟩ := h
  exact ⟨P, fun e he => by simp at he, (WP.spec_ok _).2 R⟩

end Fl4ProofsA64.P1.W7.R.ST
