/-
P1 (aarch64, A64-Boot gen 5, Architect ruling 10:33Z): **the IRQ node at the boot witnesses `w0` and `w1`**.

Since gen 5 the slot sets `bootOS kb ib nc` (`w0`) and `w1OS kb ib nc` (`w1`) hold all 5376 IRQ-node slots
`irqSlotA kb i = kb + 43232 + 32·i` (A64 P1's convention `IrqOK OS D kb`, QueueZombieS). This module states the
IRQ-node facts A64 P1 takes about `OS` at both witnesses:
* **`IrqOK`** (`boot_irqOK`, `w1_irqOK`): every IRQ-node slot is in `OS`, for any domain `D` off the IRQ node;
* **`IrqN`** (`boot_irqN`, `w1_irqN`): every IRQ-node slot holds a notification or `Null` (here `Null`: the block is
  cleared and boot writes no IRQ-node word; `init_irq_states` writes the IRQ-state words `kb + 224 … kb + 43232`
  below the node);
* **`IrqStApart`** (`boot_irqStApart`, `w1_irqStApart`): no IRQ-state word lies in an `OS` slot.

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.BootW1
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST
namespace BootWit

noncomputable section

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

/-- Every IRQ-node slot is a `w0` slot. -/
theorem boot_irqIn {i : U64} (hi : i.val < 5376) : irqSlotA kb i ∈ bootOS kb ib nc := Or.inr ⟨i, hi, rfl⟩

/-- **`IrqOK` at `w0`**, for any domain off the IRQ node. -/
theorem boot_irqOK {D : Set U64} (hD : ∀ y ∈ D, ¬ IslN kb y) : IrqOK (bootOS kb ib nc) D kb :=
  ⟨fun _ hi => boot_irqIn hi, hD⟩

/-- **`IrqOK` at `w1`**, for any domain off the IRQ node. -/
theorem w1_irqOK {D : Set U64} (hD : ∀ y ∈ D, ¬ IslN kb y) : IrqOK (w1OS kb ib nc) D kb :=
  ⟨fun _ hi => Or.inl (Or.inl (boot_irqIn hi)), hD⟩

/-- **`IrqN` at `w0`**: every IRQ-node slot is `Null`. -/
theorem boot_irqN (P : BootLay kb ib nc) : IrqN bst kb (bootS kb ib nc r now mt) := by
  intro i hi c hc
  rw [capA_eq, boot_null P _ (boot_irqIn hi)] at hc
  exact Or.inr (okinj hc).symm

/-- **`IrqN` at `w1`**: every IRQ-node slot is `Null`. -/
theorem w1_irqN (P : BootLay1 kb ib nc) : IrqN bst kb (w1S kb ib nc r now mt sl uw) := by
  intro i hi c hc
  rw [capA_eq, cap_idle P (boot_irqIn hi)] at hc
  exact Or.inr (okinj hc).symm

/-- **`IrqStApart` at `w0`**: the IRQ-state words are off the slots. -/
theorem boot_irqStApart (P : BootLay kb ib nc) : IrqStApart (bootOS kb ib nc) kb := by
  intro o h1 h2 y hy ⟨g1, g2⟩
  have hk := P.kbw
  have hA := P.apart
  have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
  rcases bootOS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ey⟩ | ⟨j, hj, -, ey⟩ <;> omega

/-- **`IrqStApart` at `w1`**: the IRQ-state words are off the slots. -/
theorem w1_irqStApart (P : BootLay1 kb ib nc) : IrqStApart (w1OS kb ib nc) kb := by
  intro o h1 h2 y hy ⟨g1, g2⟩
  have hk := P.w0.kbw
  have hA := P.w0.apart
  have := P.kbR
  have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
  rcases w1OS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ey⟩ | ⟨i, hi, -, ey⟩ | ⟨i, hi, ey⟩ | ⟨j, hj, -, ey⟩ <;> omega

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
