/-
P1 (aarch64, A64-P1 Wave-18 slot 3): **the covered arms of the `Send` / `NBSend` / `Call` walks with the CNode `Copy` / `Mint` / `Move` / `Mutate` / `Rotate` arm** (prefix `cnrc_`).

* **`SnArmC3`** / **`SnDecC3`**: S1aCnVC's `SnArmC` / `SnDecC` at the five labels, with [S] `hNIp`.
* **`syscall.decode_invocation.sendArmC3`**: the covered arms post S1aCnVC's `ArmVCPost` (so S1aCnCh's `S1aChainD.ofArmVC` applies unchanged).

Named premises: [P] `P0.ArchTotal`; [S] `SnDecC3` (with S1aCSendEV's `SnDecE` facts and `hNI`). New file only.
-/
import Fl4ProofsA64.P1.S1aCnRtV
import Fl4ProofsA64.P1.S1aCnVC

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The arms covered by the `Send` / `NBSend` walk with the CNode `Copy` / `Mint` / `Move` / `Mutate` / `Rotate` arm** (module docstring). -/
def SnArmC3 (cap : capability.Cap) (lbl : U64) : Prop :=
  SnArmE cap lbl ∨ ∃ p r g b, cap = .CNode p r g b ∧ (lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)

variable (st) in
/-- **The lookups' facts of the invoked cap** (S1aCSendEV's `SnDecE` over `SnArmC3`; [S] `hNI`: the CNode target lookup meets no IRQ-node slot; [S] `hNIp` (second conjunct, `CNodeRotate` only): the pivot-slot lookup of each non-null extra cap meets none). -/
def SnDecC3 (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      SnArmC3 cap info.label ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot ∧
        ∀ p r g b, cap = .CNode p r g b →
          (∀ i d, cspace.lookup_target_slot st s cap i d ⦃ x => ∀ y, x = .Ok y → ¬ IslN (L.ksb s) y ⦄) ∧
          (info.label = fl4_abi.label.CNodeRotate → ∀ e0 ∈ e.val, e0 ≠ 0#u64 → ∀ i d : U64,
            cspace.lookup_pivot_slot st s (capA st s e0) i d ⦃ x => ∀ y, x = .Ok y → ¬ IslN (L.ksb s) y ⦄)

set_option maxHeartbeats 8000000 in
/-- **`decode_invocation` on the covered arms posts `ArmVCPost`** (module docstring). -/
theorem syscall.decode_invocation.sendArmC3 (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (refs : S1aRefs st OS s)
    (a : A) {lbl : U64} (hc : SnArmC3 cap lbl)
    (hNI : ∀ p r g b, cap = .CNode p r g b →
      (∀ i d, cspace.lookup_target_slot st s cap i d ⦃ x => ∀ y, x = .Ok y → ¬ IslN (L.ksb s) y ⦄) ∧
      (lbl = fl4_abi.label.CNodeRotate → ∀ e0 ∈ extra.val, e0 ≠ 0#u64 → ∀ i d : U64,
        cspace.lookup_pivot_slot st s (capA st s e0) i d ⦃ x => ∀ y, x = .Ok y → ¬ IslN (L.ksb s) y ⦄))
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra
      ⦃ _ s' _ => ArmVCPost st H Cs OS Vc Uq Kt ia ie Ac s s' ⦄ := by
  rcases hc with hc | ⟨p, r, g, b, rfl, hl⟩
  · exact WP.spec_mono (syscall.decode_invocation.sendArmE hA I D P B Y hcap hks a hc len blk call don fp buf)
      fun _ h => Or.inl h
  · exact WP.spec_mono (syscall.decode_invocation.cnode_armCn5 (Kt := Kt) I D P B Y hcap refs (hNI p r g b rfl).1 a hl (hNI p r g b rfl).2 rfl len blk
      call don fp buf) fun _ h => Or.inr h

end Fl4ProofsA64.P1.W7.R.ST
