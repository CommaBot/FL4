/-
P1 (aarch64): R2 across the arms that keep every capability slot: Page GetAddress, the notification
invocation, TCB Suspend and ReadRegisters, and the VCPU invocations (A64-S1A gen 41).

Their tops export `ArmVsK` (the VSpace words) and `OSKeep` (every slot word). Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2OfImage
import Fl4ProofsA64.P1.MdbArmQHD

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {ia ie : Nat} {A : Type _}
  {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- An arm keeping the VSpace words and every slot keeps R2. -/
theorem S1aR2.ofArmKeep {s r : S} (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (mem : ArmVsK st H OS Vc s r) (slots : OSKeep st OS s r) :
    S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n r :=
  h.ofImage mem.1 (mem.2 Ub Pt I.del.vr I.fu)
    (.ofSame h.capRefs.refs fun _ hy => Or.inl (slots.capA hy))

/-- The invocations that keep every capability slot. -/
def DecArmR2Keep (cap : capability.Cap) (lbl : U64) : Prop :=
  (∃ n b sd rv, cap = .Notification n b sd rv) ∨
    (∃ t, cap = .Thread t ∧ (lbl = fl4_abi.label.TCBSuspend ∨ lbl = fl4_abi.label.TCBReadRegisters)) ∨
    (∃ v, cap = .Vcpu v ∧ (lbl = fl4_abi.label.ARMVCPURun ∨ lbl = fl4_abi.label.ARMVCPUAckVPPI ∨
      lbl = fl4_abi.label.ARMVCPUWriteReg ∨ lbl = fl4_abi.label.ARMVCPUInjectIRQ ∨
      lbl = fl4_abi.label.ARMVCPUReadState ∨ lbl = fl4_abi.label.ARMVCPUWriteState ∨
      lbl = fl4_abi.label.ARMVCPUSetTCB)) ∨
    (∃ p sz r d m e a v, cap = .Frame p sz r d m e a v ∧ lbl = fl4_abi.label.ARMPageGetAddress)

/-- **The slot-keeping invocations keep R2.** -/
theorem syscall.decode_invocation.keepSlotsExactR2 (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot lbl : U64}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok cap)
    (arm : DecArmR2Keep cap lbl) (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' ⦄ := by
  have close {m : Result ((core.result.Result Unit error.Exc) × S × A)}
      (top : m ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧
        OSKeep st OS s s' ⦄) :
      m ⦃ _ s' _ => S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' ⦄ :=
    WP.spec_mono top fun r d => by
      obtain ⟨_, _, _⟩ := r
      exact h.ofArmKeep I d.2.2.1 d.2.2.2
  rcases arm with ⟨m, b, sd, rv, rfl⟩ | ⟨t, rfl, hl | hl⟩ |
    ⟨v, rfl, hl | hl | hl | hl | hl | hl | hl⟩ | ⟨p, sz, r, d, m, e, asid, va, rfl, hl⟩
  · exact close (syscall.decode_invocation.ntfn_armSAt hA I D P B Y hks hcap a lbl len blk call don fp buf)
  · exact close (syscall.decode_invocation.suspend_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.readRegs_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.run_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.ackVppi_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.vcWr_armSAt hA I D P B Y hks hcap a (Or.inl hl) len blk call don fp buf)
  · exact close (syscall.decode_invocation.vcWr_armSAt hA I D P B Y hks hcap a (Or.inr hl) len blk call don fp buf)
  · exact close (syscall.decode_invocation.vcSt_armSAt hA I D P B Y hks hcap a (Or.inl hl) len blk call don fp buf)
  · exact close (syscall.decode_invocation.vcSt_armSAt hA I D P B Y hks hcap a (Or.inr hl) len blk call don fp buf)
  · exact close (syscall.decode_invocation.setTcb_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.getAddr_armSAt I D P B Y hks a hl len blk call don fp buf)

end Fl4ProofsA64.P1.W7.R.ST
