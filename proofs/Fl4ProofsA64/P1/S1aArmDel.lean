/-
P1 (aarch64, A64-S1A gen 9): **the S1a column across the deletion-family arms** (Architect ruling for gen 9, item 3;
a64 gen 144's `ArmQI.ofDelR` / `ArmQI.ofPR`, which post `ArmQI ∧ TabKeepOrZero`, MdbPoolDelR / MdbHiVsArm).

The deletion family zeroes a table entry (`delete_asid_pool`), so its frame is MdbTabKeep's `TabKeepOrZero`, not
`TabKeep`. Every table-reading field of S1aArmCol's column is an "each nonzero entry has `Q`" fact, so it is monotone
under it, by a64's lemmas:
* **`S1aArmCol.ofTZ`**: a `TabKeepOrZero` step at the same heap and slots keeps the column. `PoolOff` by
  MdbPoolDelR's `PoolOff.ofTZ`, `PoolObj` by `PoolObj.ofTZ`, `UbPoolT` by MdbTabKeep's `TabKeepOrZero.nz`, and
  `KsBridge` by the kept base (S1aArmCol's `KsBridge.ofKsb`). The other fields read no state.
* **`S1aArmCol.liftTZ`**: an `ArmQI ∧ TabKeepOrZero` post gives the column across the step (the `TabKeepOrZero`
  sibling of S1aArmTop's `S1aArmCol.liftT`).
* Instances, one lifter application each over a64's tops with their hypotheses:
  **`syscall.decode_invocation.highVS_s1aCol`** (TCB SetHighVSpace) and **`cdt.delete.s1aCol`** (the exposed
  deletion from `DelR ∧ PoolR`).

The cap-reading facts (`S1aCapCol`) are not claimed: the deletion moves and empties caps (no `OSKeep`).

Named premises: none. Case facts: none new (a64's tops read MdbDelIn's `DelIn`, MdbPoolN's `PoolIdx` and the class fact
`FinKZ`).
-/
import Fl4ProofsA64.P1.S1aArmTop
import Fl4ProofsA64.P1.MdbHiVsArm
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-- **A `TabKeepOrZero` step keeps the column** (module docstring). -/
theorem S1aArmCol.ofTZ {s s' : S} (h : TabKeepOrZero st s s') (C : S1aArmCol st H Cs OS Vc Ub s) :
    S1aArmCol st H Cs OS Vc Ub s' :=
  ⟨⟨C.case.slot, C.case.ts, PoolOff.ofTZ h C.case.po, PoolObj.ofTZ h C.case.pobj⟩, C.kb.ofKsb h.1, C.nt,
    h.nz (Q := fun e => ∀ b ∈ Ub, ¬ (e.val ≤ b.val ∧ b.val < e.val + 4096)) C.pool, C.vh⟩

section lift
variable {s : S} {α β : Type _} {m : Result (α × S × β)} {Vq : Set U64}

/-- **The deletion-family lifter**: an `ArmQI ∧ TabKeepOrZero` post gives the column across the step. -/
theorem S1aArmCol.liftTZ (h : m ⦃ r s' _ => ArmQI st H Cs OS Vq ia ie s s' ∧ TabKeepOrZero st s s' ⦄) :
    m ⦃ r s' _ => S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s' ⦄ :=
  WP.spec_mono h fun r d => by
    obtain ⟨_, s', _⟩ := r
    exact S1aArmCol.ofTZ d.2

end lift

section tops
variable {Vq Ub' Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **TCB SetHighVSpace carries the column** (a64's `highVS_armQI`). -/
theorem syscall.decode_invocation.highVS_s1aCol (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vq Ub' Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetHighVSpace) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s' ⦄ :=
  S1aArmCol.liftTZ (syscall.decode_invocation.highVS_armQI hA I hKZ hPI D P B Y a hl len blk call don fp buf)

/-- **The exposed deletion carries the column** (a64's `cdt.delete.armQI`). -/
theorem cdt.delete.s1aCol {s0 s : S} (I : DelIn st ar H Cs OS Vq Ub' Pt K Ty s0) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K)
    (hPI : PoolIdx st OS s0) {a : A} {x : U64} (R : DelR st H Cs OS Vq Ub' Ac Ty ia ie s0 s)
    (Q : PoolR st OS s0 s) (hx : x ∈ OSN OS (L.ksb s0)) :
    cdt.delete st ar s a x true ⦃ r => S1aArmCol st H Cs OS Vc Ub s0 → S1aArmCol st H Cs OS Vc Ub r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.armQI I hKZ hPI R Q hx) fun _ d => S1aArmCol.ofTZ d.2

end tops

end ST
end R
end W7

end

end Fl4ProofsA64.P1
