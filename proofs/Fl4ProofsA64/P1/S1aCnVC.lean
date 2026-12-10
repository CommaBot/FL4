/-
P1 (aarch64, A64-P1 Wave-17 slot 2): **the arms of the `Send` / `NBSend` walk with the real CNode `Copy` / `Mint` arm** (prefix `cnvc_`).

* **`SnArmC`** / **`SnDecC`**: S1aCSendEV's `SnArmE` / `SnDecE` with a `CNode` cap and the label `CNodeCopy` / `CNodeMint`; the lookups' facts of the
  invoked cap add [S] the target lookup of a CNode cap returns no IRQ-node slot.
* **`ArmVCPost`** (`ArmVPost ∨ ArmCnPost`), **`S1aChainD.ofArmVC`**, **`syscall.decode_invocation.sendArmC`**: the covered arms post `ArmVCPost`.

Named premises: [P] `P0.ArchTotal`; [S] `SnDecC` (with S1aCSendEV's `SnDecE` facts and `hNI`). New file only.
-/
import Fl4ProofsA64.P1.S1aCnCh
import Fl4ProofsA64.P1.S1aCSendEVC

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The arms covered by the `Send` / `NBSend` walk with the CNode `Copy` / `Mint` arm** (module docstring). -/
def SnArmC (cap : capability.Cap) (lbl : U64) : Prop :=
  SnArmE cap lbl ∨ ∃ p r g b, cap = .CNode p r g b ∧ (lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint)

variable (st) in
/-- **The lookups' facts of the invoked cap** (S1aCSendEV's `SnDecE` over `SnArmC`; [S] the CNode target lookup meets no IRQ-node slot). -/
def SnDecC (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      SnArmC cap info.label ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot ∧
        ∀ p r g b, cap = .CNode p r g b →
          ∀ i d, cspace.lookup_target_slot st s cap i d ⦃ x => ∀ y, x = .Ok y → ¬ IslN (L.ksb s) y ⦄

variable (st) in
/-- **The post of the covered arms**: the Send-walk arms' `ArmVPost` or the CNode arm's `ArmCnPost`. -/
def ArmVCPost (H : Heap) (Cs OS Vc Uq Kt : Set U64) (ia ie : Nat) (Ac : Set U64) (s q : S) : Prop :=
  ArmVPost st H Cs OS Vc ia ie Ac s q ∨ ArmCnPost st H Cs OS Vc Uq Kt ia ie Ac s q

/-- **An `ArmVCPost` keeps the chain with `DelIn`**. -/
theorem S1aChainD.ofArmVC {s q : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (P : ArmVCPost st H Cs OS Vc Uq Kt ia ie Ac s q) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty q :=
  P.elim D.ofArmV D.ofArmCn

set_option maxHeartbeats 8000000 in
/-- **`decode_invocation` on the covered arms posts `ArmVCPost`** (module docstring). -/
theorem syscall.decode_invocation.sendArmC (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (refs : S1aRefs st OS s)
    (a : A) {lbl : U64} (hc : SnArmC cap lbl)
    (hNI : ∀ p r g b, cap = .CNode p r g b →
      ∀ i d, cspace.lookup_target_slot st s cap i d ⦃ x => ∀ y, x = .Ok y → ¬ IslN (L.ksb s) y ⦄)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra
      ⦃ _ s' _ => ArmVCPost st H Cs OS Vc Uq Kt ia ie Ac s s' ⦄ := by
  rcases hc with hc | ⟨p, r, g, b, rfl, hl⟩
  · exact WP.spec_mono (syscall.decode_invocation.sendArmE hA I D P B Y hcap hks a hc len blk call don fp buf)
      fun _ h => Or.inl h
  · exact WP.spec_mono (syscall.decode_invocation.cnode_armCn (Kt := Kt) I D P B Y hcap refs (hNI p r g b rfl) a hl rfl len blk
      call don fp buf) fun _ h => Or.inr h

end Fl4ProofsA64.P1.W7.R.ST
