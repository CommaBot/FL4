/-
P4 (DESIGN.md §9), FinInv, x86: **`RootAlignedA`**, the [J-align] premise: every root (PML4) an ASID pool names is aligned to the
size of a root table. Ported from the A64 `AcVsAsid` (`RootAlignedA`, `.of_keep`, `.of_diff`) on the x86 ASID table
`x64AsidTable`; the A64 Ext-root exception (Stage-2 / high window) does not exist on x86. Stand-in until L2's generic `AcVs`
port provides it (then delete this file and re-point the import). No premises.
-/
import Fl4Proofs.P4.AcVsDefs

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {Z : Type}

/-- **[J-align]** every root an ASID pool names is aligned to the size of a root table. -/
def RootAlignedA (σ : State Z) : Prop :=
  ∀ hi pl ko r, σ.archState.x64AsidTable hi = some pl → σ.kheap pl = some ko → PoolEnt ko r →
    isAligned r pml4Bits

/-- The ASID roots stay aligned along a step that keeps the VSpace objects and the ASID table. -/
theorem RootAlignedA.of_keep {σ σ' : State Z} (hK : VsKeepA σ σ') (h : RootAlignedA σ) : RootAlignedA σ' := by
  intro hi pl ko r htab hk hpe
  have hv : IsVsObj ko := hpe.vs
  exact h hi pl ko r (by rw [← hK.table]; exact htab) ((hK.obj pl hv).1 hk) hpe

theorem RootAlignedA.of_diff {σ σ' : State Z}
    (hd : ∀ x, σ'.kheap x = σ.kheap x ∨ ∃ o o', σ.kheap x = some o ∧ σ'.kheap x = some o' ∧ ¬ IsVsObj o ∧ ¬ IsVsObj o')
    (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) (h : RootAlignedA σ) : RootAlignedA σ' :=
  h.of_keep (VsKeepA.of_diff hd ha)

end

end Fl4Proofs.P4
