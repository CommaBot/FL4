/-
P1 (aarch64, A64-Boot gen 8, Architect ruling 12:30Z item 1): **the slot apartness facts of A64 P1's deletion tops
(`MdbLiveK.DelS`) at the boot witnesses `w0` and `w1`** — the state-free facts A64-P3's `SlotApA` collects for
`JEntA`.

* **`ScApart.ofPlaced`**: under `HeapOK`, `SlotPlaced` gives `ScApart` (every slot lies inside a TCB or an `other`
  object, which is disjoint from every SC object by `HeapOK.disj`).
* **`boot_scApart`** / **`w1_scApart`**: `ScApart (H.scs) (H.scBits) OS` at `w0` (`bootH`, `bootOS`: idle TCB slots
  and IRQ-node slots) and at `w1` (`w1H`, `w1OS`: also the root TCB's and root CNode's slots), from
  `boot_slotPlaced` / `w1_slotPlaced`.
* **`boot_irqStApartK`** / **`w1_irqStApartK`**: `IrqStApart` at the state's block base `ksb` (BootIrq's
  `boot_irqStApart` / `w1_irqStApart`, stated at `kb`).
* **`boot_vcApart`** / **`w1_vcApart`**: the VCPU-word facts (alignment; the `TCB` / `RUN_CALLER` words in no `OS`
  slot and no TCB slot word) for the witnesses' VCPU set, which is empty at both (`create_root_task` makes no VCPU;
  `UbA` at `w1` has `Vc = ∅`, BootEpB `w1_ubA`).

Named premises: none. Case facts: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P1.BootIrq
import Fl4ProofsA64.P1.QueueSlotTyEp
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-- **`ScApart` from `SlotPlaced`** (module docstring): a slot inside a TCB or an `other` object is off every SC. -/
theorem ScApart.ofPlaced {H : Heap} {OS : Set U64} (hH : HeapOK H) (hS : SlotPlaced H OS) :
    ScApart H.scs H.scBits OS := by
  intro x hx c ⟨z, hz⟩
  obtain ⟨-, q, k, hq, h1, h2, -, hk⟩ := hS x hx
  have hne : q ≠ c := by
    rintro rfl
    rw [hz] at hq
    rcases hk with rfl | ⟨z', rfl⟩ <;> simp at hq
  have e : H.scBits c = z := by unfold Heap.scBits; rw [hz]
  rw [e]
  rcases hH.disj q k c (.sc z) hq hz hne with h | h
  · left; omega
  · right; simp only [HKind.bits] at h; omega

namespace BootWit

noncomputable section

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

/-- **`ScApart` at `w0`.** -/
theorem boot_scApart (P : BootLay kb ib nc) : ScApart (bootH kb ib nc).scs (bootH kb ib nc).scBits (bootOS kb ib nc) :=
  ScApart.ofPlaced (bootH_ok P) (boot_slotPlaced P)

/-- **`ScApart` at `w1`.** -/
theorem w1_scApart (P : BootLay1 kb ib nc) : ScApart (w1H kb ib nc).scs (w1H kb ib nc).scBits (w1OS kb ib nc) :=
  ScApart.ofPlaced (w1H_ok P) (w1_slotPlaced P)

/-- **`IrqStApart` at `w0`**, at the state's block base. -/
theorem boot_irqStApartK (P : BootLay kb ib nc) :
    IrqStApart (bootOS kb ib nc) (LawfulStore.ksb (st := bst) (bootS kb ib nc r now mt)) :=
  boot_irqStApart P

/-- **`IrqStApart` at `w1`**, at the state's block base. -/
theorem w1_irqStApartK (P : BootLay1 kb ib nc) :
    IrqStApart (w1OS kb ib nc) (LawfulStore.ksb (st := bst) (w1S kb ib nc r now mt sl uw)) :=
  w1_irqStApart P

/-- **The VCPU-word facts at `w0`** (no VCPU). -/
theorem boot_vcApart :
    (∀ v ∈ (∅ : Set U64), Aligned v) ∧ ∀ v ∈ (∅ : Set U64), ∀ b, (b = v ∨ b = wa v 24#u64) →
      ¬ InOS (bootOS kb ib nc) b ∧ ¬ W7.TLow (bootH kb ib nc).tcbs b :=
  ⟨fun v hv => absurd hv (Set.notMem_empty v), fun v hv => absurd hv (Set.notMem_empty v)⟩

/-- **The VCPU-word facts at `w1`** (no VCPU). -/
theorem w1_vcApart :
    (∀ v ∈ (∅ : Set U64), Aligned v) ∧ ∀ v ∈ (∅ : Set U64), ∀ b, (b = v ∨ b = wa v 24#u64) →
      ¬ InOS (w1OS kb ib nc) b ∧ ¬ W7.TLow (w1H kb ib nc).tcbs b :=
  ⟨fun v hv => absurd hv (Set.notMem_empty v), fun v hv => absurd hv (Set.notMem_empty v)⟩

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
