/-
P1 (aarch64, A64-S1A gen 22): **the page-table column `S1aPtCol` at the window-relocated boot witness `w1`**
(Architect ruling 17:45Z, item 3; A64-Boot gen 9's window relocation, BootW1 / BootW1Win).

* **`capOf_ptK`**: every root CNode slot's cap (`capOf nc i`) is `PtCapP w1Pt` (its only page-table caps are the three
  tables `L1b`, `L2b`, `L3b` of `create_it_address_space`) and no `HighVSpace` cap (the root VSpace is a `Pml4`).
* **`w1_ptCapK`**: the same for every `w1` slot (BootMdb1's `w1_capS`: idle / IRQ-node / root TCB slots hold `Null`, the
  root CNode cap, the root VSpace cap or the IPC-buffer frame `bufC`).
* **`w1_ptHG`**: `PtHG (w1H …) w1Pt` — S1aPtStep's `PtHG.ofVcH` of BootW1Items' `w1_pt` (every page of `w1Pt`, the
  VSpace root, the pool and the three tables, is a 4 KiB `other` object of `w1H`; unchanged by the relocation).
* **`w1_s1aPtCol`**: `S1aPtCol bst (w1H …) (w1OS …) w1Pt (w1S …)` (`cap` by `w1_ptCapK`, `ph` by `w1_ptHG`, `hi` by
  `HiCap511.ofNoHv`: `w1` has no `HighVSpace` cap).
* (gen 33) **`capOf_devFr`** / **`w1_devFrAl`**: `DevFrAl` at `w1` (every boot frame cap is non-device).
* (gen 39) **`w1_hvPt`**: S1aHvPt's `HvPt` at `w1` (no `HighVSpace` cap).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.BootSysL1
import Fl4ProofsA64.P1.S1aPtStep
import Fl4ProofsA64.P1.S1aHvPt
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

namespace W7
namespace R
namespace ST
namespace BootWit

noncomputable section

/-- A table page of `w1Pt` by its address (the three tables the root task's `PageTable` caps name). -/
theorem w1Pt_l1 : bwv L1b ∈ w1Pt := Or.inr (Or.inr (Or.inl (bwv_val (by norm_num))))
theorem w1Pt_l2 : bwv L2b ∈ w1Pt := Or.inr (Or.inr (Or.inr (Or.inl (bwv_val (by norm_num)))))
theorem w1Pt_l3 : bwv L3b ∈ w1Pt := Or.inr (Or.inr (Or.inr (Or.inr (bwv_val (by norm_num)))))

set_option maxHeartbeats 4000000 in
/-- **Every root CNode slot's cap is `PtCapP w1Pt` and no `HighVSpace` cap** (module docstring; BootMdb1's
`capsplit`, as BootSysL1's `rootK_of`). -/
theorem capOf_ptK (nc i : Nat) :
    PtCapP w1Pt (capOf nc i) ∧ ∀ p m a, capOf nc i ≠ .HighVSpace p m a := by
  capsplit (refine ⟨fun p m a v h => ?_, fun p m a h => ?_⟩ <;>
    first
    | (cases h; done)
    | (cases h; exact w1Pt_l1)
    | (cases h; exact w1Pt_l2)
    | (cases h; exact w1Pt_l3))

set_option maxHeartbeats 4000000 in
/-- **No root CNode slot holds a device `Frame` cap** (gen 33; BootMdb1's `capsplit`: every boot frame is
non-device). -/
theorem capOf_devFr (nc i : Nat) : DevFrP (capOf nc i) := by
  capsplit (refine fun p sz r m e a v h => ?_; cases h)

section w1
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "H1" => w1H kb ib nc
set_option hygiene false in
local notation "OS1" => w1OS kb ib nc

/-- **Every `w1` slot's cap is `PtCapP w1Pt` and no `HighVSpace` cap** (module docstring). -/
theorem w1_ptCapK {y : U64} (hy : y ∈ OS1) :
    PtCapP w1Pt (capA bst S1 y) ∧ ∀ p m a, capA bst S1 y ≠ .HighVSpace p m a := by
  rcases w1_capS P hy with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h]
  · exact ⟨PtCapP.null _, fun _ _ _ h => by cases h⟩
  · exact capOf_ptK nc i
  · exact capOf_ptK nc 2
  · exact capOf_ptK nc 3
  · exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  · exact ⟨PtCapP.null _, fun _ _ _ h => by cases h⟩

/-- **`PtHG` at `w1`** (module docstring; gen 34: the alignment by `w1H_ok`). -/
theorem w1_ptHG : PtHG H1 w1Pt := PtHG.ofVcH (w1H_ok P) w1_pt

/-- **The S1a page-table column at `w1`** (module docstring). -/
theorem w1_s1aPtCol : S1aPtCol bst H1 OS1 w1Pt S1 :=
  ⟨fun _ hy => (w1_ptCapK P hy).1, w1_ptHG P, HiCap511.ofNoHv fun _ hy => (w1_ptCapK P hy).2⟩

/-- **`DevFrAl` at `w1`** (gen 33; also at the extended `w1` of S1aBootK, same state and slots). -/
theorem w1_devFrAl : DevFrAl bst OS1 S1 := fun y hy => by
  rcases w1_capS P hy with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h]
  · exact fun _ _ _ _ _ _ _ e => by cases e
  · exact capOf_devFr nc i
  · exact capOf_devFr nc 2
  · exact capOf_devFr nc 3
  · exact fun _ _ _ _ _ _ _ e => by cases e
  · exact fun _ _ _ _ _ _ _ e => by cases e

/-- (gen 39) **`HvPt` at `w1`** (no `HighVSpace` cap, `w1_ptCapK`). -/
theorem w1_hvPt : HvPt bst w1Pt OS1 S1 := HvPt.ofNoHv fun _ hy => (w1_ptCapK P hy).2

end w1

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
