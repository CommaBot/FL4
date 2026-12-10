/-
P1 (aarch64, A64-P1 Wave-18 slot 3): **the CNode `Copy` / `Mint` / `Move` / `Mutate` / `Rotate` arm of `decode_invocation`** (prefix `cnrv_`), by cases on `Rotate`.

* **`syscall.decode_invocation.cnode_armCn5`**: S1aCnMvV's `cnode_armCn4` at the five labels (`IrqN` by `cnode.decode.cnodeG` onto S1aCnMvI's
  `decode_copy.irqN4` and S1aCnRtI's `decode_rotate.irqN`); the post is the same `ArmCnPost`.

Named premises: [S] `hNI` (S1aCnV) and `hNIp` (the pivot lookup meets no IRQ-node slot). New file only.
-/
import Fl4ProofsA64.P1.S1aCnMvV
import Fl4ProofsA64.P1.S1aCnRtI

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Kt : Set U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 8000000 in
/-- **The CNode `Copy` / `Mint` / `Move` / `Mutate` / `Rotate` arm of `decode_invocation` posts `ArmCnPost`** (module docstring; [S] `hNI`, and
`hNIp` at `Rotate`). -/
theorem syscall.decode_invocation.cnode_armCn5 {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hcap : obj.Slot.cap st slot s = ok cap) (refs : S1aRefs st OS s)
    (hNI : ∀ i d, cspace.lookup_target_slot st s cap i d ⦃ r => ∀ x, r = .Ok x → ¬ IslN (L.ksb s) x ⦄)
    (a : A) {lbl : U64} (hl5 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hNIp : lbl = fl4_abi.label.CNodeRotate → ∀ e0 ∈ extra.val, e0 ≠ 0#u64 → ∀ i d : U64,
      cspace.lookup_pivot_slot st s (capA st s e0) i d ⦃ r => ∀ x, r = .Ok x → ¬ IslN (L.ksb s) x ⦄)
    (hf : capFam cap = .cnode) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra
      ⦃ _ s' _ => ArmCnPost st H Cs OS Vc Uq Kt ia ie Ac s s' ⦄ := by
  by_cases hr : lbl = fl4_abi.label.CNodeRotate
  swap
  · exact syscall.decode_invocation.cnode_armCn4 I D P B Y hcap refs hNI a (by tauto) hf len blk call don fp buf
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hc : RootOK OS cap := RootOK.of_slot P.ty P.src hcap
  exact syscall.decode_invocation.cnode_armCnIrq I D P B Y hcap refs a hl5 hf len blk call don fp buf
    (syscall.decode_invocation.cnodeG I.irq a len slot cap blk call don fp buf extra hf
      (cnode.decode.cnodeG (Dq := fun x => x ∈ OS ∧ ¬ IslN (L.ksb s) x) I.irq a hl5 cap
        (fun i d => WP.spec_mono (WP.spec_and (lookup_tgt_in P.ty cap hc i d) (hNI i d))
          fun _ ⟨h1, h2⟩ x e => ⟨h1 x e, h2 x e⟩)
        (fun hl4 dest ⟨hd, hnd⟩ => cnode.decode_copy.irqN4 P.os P.win q P.ty B.sys.stz.1.1 I.del.irq I.irq P.ext hl4 hd hnd)
        fun dest ⟨hd, hnd⟩ => cnode.decode_rotate.irqN P.os P.win q P.ty B.sys.stz.1.1 I.del.irq I.irq P.ext hd hnd (hNIp hr)))

end Fl4ProofsA64.P1.W7.R.ST
