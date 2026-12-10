/-
P1 (aarch64, A64-P1 Wave-18 slot 2, T3): **the real TCB `SetMCPriority` and `SetPriority` arms of `decode_invocation` with the VCPU typing** (prefix `tcpm_`).

Neither arm calls `cancel_run`, so each keeps the VCPU words (`VKeep`) and posts an `ArmVPost` by S1aCTcbRsV's `ArmVPost.ofK`:

* **`tcb.decode.mcpV`**: MdbMcpArm's `mcpDFK` (a `DF` step with `BlkOK`): `ArmQIAt.ofDFK`, `VKeep.ofDfW`.
* **`tcb.decode.prioV`**: MdbPrioArm's `prioDM` (a `DmPost`): `ArmQIAt.ofDMK`, S1aCTcbRsV's `VKeep.ofDmW`.
* **`syscall.decode_invocation.mcp_armT`**, **`syscall.decode_invocation.prio_armT`** (post `ArmTPost`).

Named premises: [P] `P0.ArchTotal`; [S] `hmcp` at SetPriority (every TCB's `MCP` below 256, QueueDecTcb's `TcbPlace.mcp`); `hcs` is not owed (`DecPre.bxi` / `DecPre.act`). New file only.
-/
import Fl4ProofsA64.P1.S1aCTcbRsV
import Fl4ProofsA64.P1.MdbPrioArm
import Fl4ProofsA64.P1.MdbMcpArm

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add

/-- **TCB SetMCPriority to `ArmVPost`** (module docstring). -/
theorem tcb.decode.mcpV (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBSetMCPriority) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmVPost st H Cs OS Vc ia ie Ac s r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode.mcpDFK hA D hl) fun _ d =>
    ArmVPost.ofK I (ArmQIAt.ofDFK D P B Y I.del.vr d.1 d.2) d.2
      (VKeep.ofDfW D.bxi.blk I.del.os I.del.vc I.del.sca I.vty B.ly.kslo d.1.w)

/-- **TCB SetPriority to `ArmVPost`** (module docstring). -/
theorem tcb.decode.prioV (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (hcs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (hl : lbl = fl4_abi.label.TCBSetPriority) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmVPost st H Cs OS Vc ia ie Ac s r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode.prioDM hA D P B Y I.del.sca hcap hmcp hcs hl) fun _ d =>
    ArmVPost.ofK I (ArmQIAt.ofDMK D P B I.del.vr hks I.del.sca d.w d.sys d.blk) d.blk
      (VKeep.ofDmW D.bxi.blk I.del.os I.del.vc I.del.sca I.vty B.ly.kslo d.w)

/-- **The Thread arm of `decode_invocation` at SetMCPriority posts `ArmTPost`** (module docstring). -/
theorem syscall.decode_invocation.mcp_armT (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetMCPriority)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      ArmTPost st H Cs OS Vc Uq ia ie Ac s s' ⦄ :=
  syscall.decode_invocation.tcbG
    (Φ := fun x => ArmTPost st H Cs OS Vc Uq ia ie Ac s x)
    (ArmTPost.refl B Y D.bxi.blk I.irq) a len blk call don fp buf
    fun _ _ e => WP.spec_mono (tcb.decode.mcpV hA I D P B Y (e.trans hl)) fun _ h => ArmTPost.ofV h

/-- **The Thread arm of `decode_invocation` at SetPriority posts `ArmTPost`** (module docstring). -/
theorem syscall.decode_invocation.prio_armT (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetPriority)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      ArmTPost st H Cs OS Vc Uq ia ie Ac s s' ⦄ :=
  syscall.decode_invocation.tcbG
    (Φ := fun x => ArmTPost st H Cs OS Vc Uq ia ie Ac s x)
    (ArmTPost.refl B Y D.bxi.blk I.irq) a len blk call don fp buf
    fun _ _ e => WP.spec_mono (tcb.decode.prioV hA I D P B Y hks hcap hmcp (D.bxi.2.1.resume D.act) (e.trans hl))
      fun _ h => ArmTPost.ofV h

end Fl4ProofsA64.P1.W7.R.ST
