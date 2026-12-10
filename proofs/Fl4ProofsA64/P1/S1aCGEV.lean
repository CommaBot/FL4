/-
P1 (aarch64, A64-P1 Wave-18 slot 4, G): **the covered arms of the `Send` / `Call` walks with `Reply`, `Domain`, `TCB SetTLSBase` and `TCB SetFlags`** (prefix `cgev_`).

* **`SnArmG`**: S1aCTcbEV's `SnArmT` plus a `Reply` cap, the `Domain` cap, and a `Thread` cap at `TCBSetTLSBase` / `TCBSetFlags`; **`SnDecG`**: `SnDecT` over `SnArmG`;
  **`SnDecT.toG`**.
* **`syscall.decode_invocation.sendArmG`**: the covered arms post `ArmTPost` (`sendArmT`; S1aCReplyVC's `reply_armV`; S1aCDfV's `domain_armN` / `tls_armN` /
  `flags_armN`, by `ArmTPost.ofV` over `ArmNPost.toV`).

Named premises: [P] `P0.ArchTotal`. [S] `SnDecG`. New file only.
-/
import Fl4ProofsA64.P1.S1aCDfV
import Fl4ProofsA64.P1.S1aCReplyVC

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The arms covered by the `Send` / `NBSend` / `Call` walks with `Reply`, `Domain`, `SetTLSBase` and `SetFlags`** (module docstring). -/
def SnArmG (cap : capability.Cap) (lbl : U64) : Prop :=
  SnArmT cap lbl ∨ (∃ p g, cap = .Reply p g) ∨ cap = .Domain ∨
    ∃ t, cap = .Thread t ∧ (lbl = fl4_abi.label.TCBSetTLSBase ∨ lbl = fl4_abi.label.TCBSetFlags)

variable (st) in
/-- **The lookups' facts of the invoked cap** (S1aCTcbEV's `SnDecT` over `SnArmG`). -/
def SnDecG (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      SnArmG cap info.label ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot

/-- **`SnDecT` is `SnDecG`**. -/
theorem SnDecT.toG {s : S} {cptr : U64} (h : SnDecT st H Cs OS U Ac s cptr) : SnDecG st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => let ⟨x, y, z⟩ := h r1 cap buf info e a b c d f; ⟨Or.inl x, y, z⟩

set_option maxHeartbeats 8000000 in
/-- **`decode_invocation` on the covered arms posts `ArmTPost`** (module docstring). -/
theorem syscall.decode_invocation.sendArmG (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A) {lbl : U64}
    (hc : SnArmG cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra
      ⦃ _ s' _ => ArmTPost st H Cs OS Vc Uq ia ie Ac s s' ⦄ := by
  rcases hc with hc | ⟨p, g, rfl⟩ | rfl | ⟨t, rfl, hl | hl⟩
  · exact syscall.decode_invocation.sendArmT hA I D P B Y hcap hks a hc len blk call don fp buf
  · exact WP.spec_mono (syscall.decode_invocation.reply_armV hA I D P B Y hks a lbl len blk call don fp buf)
      fun r h => by obtain ⟨_, _, _⟩ := r; exact ArmTPost.ofV h
  · exact WP.spec_mono (syscall.decode_invocation.domain_armN hA I D P B Y a lbl len blk call don fp buf)
      fun r h => by obtain ⟨_, _, _⟩ := r; exact ArmTPost.ofV (ArmNPost.toV h)
  · exact WP.spec_mono (syscall.decode_invocation.tls_armN hA I D P B Y a hl len blk call don fp buf)
      fun r h => by obtain ⟨_, _, _⟩ := r; exact ArmTPost.ofV (ArmNPost.toV h)
  · exact WP.spec_mono (syscall.decode_invocation.flags_armN hA I D P B Y a hl len blk call don fp buf)
      fun r h => by obtain ⟨_, _, _⟩ := r; exact ArmTPost.ofV (ArmNPost.toV h)

end Fl4ProofsA64.P1.W7.R.ST
