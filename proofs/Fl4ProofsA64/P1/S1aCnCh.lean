/-
P1 (aarch64, A64-P1 Wave-17 slot 2): **the chain after a slot-image arm** (prefix `cnch_`).

* **`S1aChain.ofImage`**: S1aEntryChain's `S1aChain.ofKeep` with the `OSKeep` of the slots replaced by the slot image `S1aSlotImage` (R2 by
  `S1aR2.ofImage`), the `S1aKtUt` carry and the `FrUb` carry (the arms whose caps move: CNode Copy / Mint and, later, Move / Mutate).
* **`S1aChainD.ofArmCn`**: S1aCnV's `ArmCnPost` keeps the chain with `DelIn` (`DelIn.ofCarryTy`: the VCPU typing is given, not `VKeep`).

Named premises: none. New file only.
-/
import Fl4ProofsA64.P1.S1aCnV
import Fl4ProofsA64.P1.S1aEntryRpWVE

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **A slot-image step keeps the chain** (`S1aChain.ofKeep`'s body; the slots through `S1aSlotImage`). -/
theorem S1aChain.ofImage {s q : S} (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s)
    (d : ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ S1aSlotImage st OS s q)
    (hk : S1aKtUt st OS Kt s → S1aKtUt st OS Kt q) (hf : FrUb st Uq OS q)
    (blk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac q := by
  obtain ⟨arm, tab, mem, img⟩ := d
  have vs : VsKeep st (L.ksb s) Pt s q := mem.2 Uq Pt C.del.vr C.fu
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q := C.r2.ofImage mem.1 vs img
  obtain ⟨Ub', hsub, hC, hK⟩ := (S1aColU.of arm.1 (S1aArmCol.ofTZ tab C.col))
  exact ⟨Ub', hsub, C.ofKeepParts (by rw [mem.1]; exact C.del) hf (arm.2.2.2.1 C.vcc) arm.1 arm.2.1 blk
    (by rw [mem.1]; exact C.hks) hC hK (arm.devFr C.df) R' (hk C.sep)
    (C.hik.keep ⟨EdgeKeepOn.ofVsKeep C.r2 vs, arm.hiRoots C.r2.highHeaders⟩)⟩

/-- **The CNode arm's post keeps the chain with `DelIn`** (module docstring). -/
theorem S1aChainD.ofArmCn {s q : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (P : ArmCnPost st H Cs OS Vc Uq Kt ia ie Ac s q) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty q := by
  obtain ⟨⟨arm, tab, vs⟩, img, kt, blk, xc, xv, vt, irq⟩ := P
  obtain ⟨Ub', hs, c⟩ := D.ch.ofImage ⟨arm, tab.toDel, vs, img⟩ kt (xv.2 Uq D.ch.fu) blk
  exact ⟨Ub', hs, ⟨c, DelIn.ofCarryTy D.I xc xv vt irq⟩⟩

end Fl4ProofsA64.P1.W7.R.ST
