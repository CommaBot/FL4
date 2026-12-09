/-
P1 (aarch64, A64-P1 Wave-18 slot 2 (M#2), T3): **the covered arms of the `Send` / `Call` walks with the TCB `BindNotification` arm added** (prefix `tcrq_`).

* **`SnArmR2`**: S1aCTcbRpA's `SnArmR` plus a `Thread` cap with the `TCBBindNotification` label; **`SnDecR2`**: `SnDecR` over `SnArmR2`; **`SnDecR.toR2`**.
* **`syscall.decode_invocation.sendArmR2`**: the covered arms post `ArmTPost` (`sendArmR`, S1aCTcbBnV's `bindN_armT`).

Named premises: [P] `P0.ArchTotal`; [S] `SnMcp` (as `SnDecR`). New file only.
-/
import Fl4ProofsA64.P1.S1aCTcbRpA
import Fl4ProofsA64.P1.S1aCTcbBnV

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The arms of `SnArmR` plus TCB BindNotification** (module docstring). -/
def SnArmR2 (cap : capability.Cap) (lbl : U64) : Prop :=
  SnArmR cap lbl ∨ ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBBindNotification

variable (st) in
/-- **The lookups' facts of the invoked cap** (`SnDecR` over `SnArmR2`). -/
def SnDecR2 (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      SnArmR2 cap info.label ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot ∧
        (info.label = fl4_abi.label.TCBSetPriority → SnMcp st H s)

/-- **`SnDecR` is `SnDecR2`**. -/
theorem SnDecR.toR2 {s : S} {cptr : U64} (h : SnDecR st H Cs OS U Ac s cptr) : SnDecR2 st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => let ⟨x, y, z, m⟩ := h r1 cap buf info e a b c d f; ⟨Or.inl x, y, z, m⟩

set_option maxHeartbeats 8000000 in
/-- **`decode_invocation` on the covered arms posts `ArmTPost`** (module docstring). -/
theorem syscall.decode_invocation.sendArmR2 (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A) {lbl : U64}
    (hc : SnArmR2 cap lbl) (hm : lbl = fl4_abi.label.TCBSetPriority → SnMcp st H s)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra
      ⦃ _ s' _ => ArmTPost st H Cs OS Vc Uq ia ie Ac s s' ⦄ := by
  rcases hc with hc | ⟨t, rfl, hl⟩
  · exact syscall.decode_invocation.sendArmR hA I D P B Y hcap hks a hc hm len blk call don fp buf
  · exact syscall.decode_invocation.bindN_armT hA I D P B Y hks hcap a hl len blk call don fp buf

end Fl4ProofsA64.P1.W7.R.ST
