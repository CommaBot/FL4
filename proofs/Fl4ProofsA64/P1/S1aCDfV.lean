/-
P1 (aarch64, A64-P1 Wave-18 slot 4, G): **the `DF`-family arms of `decode_invocation` with the VCPU frame and `IrqN`** (prefix `cdfv_`):
the `Domain` cap, `TCB SetTLSBase` and `TCB SetFlags`.

* **`ArmNPost.ofDFK`**: a `DF (curW s)` step of a decode arm (MdbLiveX) with `BlkOK` at its end posts `ArmNPost`: MdbArmDf's `ArmQIAt.ofDFK`
  (`ArmQIAt`, `TabKeep`, `OSKeep`, `ArmVsK`), `VKeep` by S1aCSched's `VKeep.ofDfW` on the `DfW` footprint, `XC` / `XV` by `XC.keep` / `XV.keep`,
  `IrqN` by `IrqN.ofK`.
* **`syscall.decode_invocation.domain_armN`**, **`.tls_armN`**, **`.flags_armN`**: MdbArmDf's tops over `domain.decode.dfK`, `tcb.decode.tlsDFK`,
  `tcb.decode.flagsDFK`; the unchanged exit by `ArmNPost.refl`.

Named premises: [P] `P0.ArchTotal`. No [J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aCTcbEV
import Fl4ProofsA64.P1.MdbArmDf
import Fl4ProofsA64.P1.S1aEntryRpWVC

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 4000000 in
/-- **A `DF` step of a decode arm with `BlkOK` at its end posts `ArmNPost`** (module docstring). -/
theorem ArmNPost.ofDFK {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Ko : Set Nat}
    {s s' : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (d : DF st H Cs (L.curW s) Ko s s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s') :
    ArmNPost st H Cs OS Vc ia ie Ac s s' := by
  obtain ⟨A1, t, k, v⟩ := ArmQIAt.ofDFK (Vc := Vc) D P B Y I.del.vr d hb
  have vk := VKeep.ofDfW D.bxi.blk I.del.os I.del.vc I.del.sca I.vty B.ly.kslo d.w
  exact ⟨⟨A1, t.toDel, v, k⟩, hb, XC.keep k t, XV.keep v k, vk, IrqN.ofK I rfl d.w.1 I.irq k⟩

set_option maxHeartbeats 4000000 in
/-- **The `Domain` cap arm of `decode_invocation` posts `ArmNPost`** (module docstring). -/
theorem syscall.decode_invocation.domain_armN (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .Domain extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .Domain blk call don fp buf extra
      ⦃ _ s' _ => ArmNPost st H Cs OS Vc ia ie Ac s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).2 (ArmNPost.refl B Y D.bxi.blk I.irq)
  · exact WP.spec_mono (domain.decode.dfK hA s a lbl len buf extra D) fun r d => by
      obtain ⟨r, s', a'⟩ := r
      exact ArmNPost.ofDFK I D P B Y d.1 d.2

set_option maxHeartbeats 4000000 in
/-- **The `Thread` cap arm at `SetTLSBase` posts `ArmNPost`** (module docstring). -/
theorem syscall.decode_invocation.tls_armN (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot t : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetTLSBase) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra
      ⦃ _ s' _ => ArmNPost st H Cs OS Vc ia ie Ac s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).2 (ArmNPost.refl B Y D.bxi.blk I.irq)
  · exact WP.spec_mono (tcb.decode.tlsDFK hA D hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact ArmNPost.ofDFK I D P B Y d.1 d.2

set_option maxHeartbeats 4000000 in
/-- **The `Thread` cap arm at `SetFlags` posts `ArmNPost`** (module docstring). -/
theorem syscall.decode_invocation.flags_armN (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot t : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetFlags) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra
      ⦃ _ s' _ => ArmNPost st H Cs OS Vc ia ie Ac s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).2 (ArmNPost.refl B Y D.bxi.blk I.irq)
  · exact WP.spec_mono (tcb.decode.flagsDFK hA D hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact ArmNPost.ofDFK I D P B Y d.1 d.2

end Fl4ProofsA64.P1.W7.R.ST
