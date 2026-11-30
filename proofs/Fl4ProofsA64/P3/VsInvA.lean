/-
P3 (aarch64, A64-P3 VS gen 1, gen 2): **the spec-side VSpace well-formedness invariant `SpecVsA`** — the AArch64 analogue
of the VSpace clauses x86 keeps beside `SInvX` (l4v `valid_asid_table`, `valid_vspace_objs`' pool and table
parts), pure spec, and its preservation by spec steps that do not touch the VSpace objects.

| field | l4v (`ArchInvariants_AI`, AARCH64) | statement |
|---|---|---|
| `tab` | `valid_asid_table` (`ran asid_table ⊆ dom asid_pools`) | every ASID-table entry names an `ASIDPool` |
| `tabInj` | `valid_asid_table` (`inj_on`) | no pool is named by two ASID-table entries |
| `asid0` | (ruling Q5; l4v `vspace_for_asid` asserts `0 < asid`) | ASID 0's pool entry is empty |
| `pool` | `valid_vspace_objs` (`ASIDPool` case), FL4 roots | a pool entry names a `VSRootPT_T` table or an FL4 root (`Ext/Stage2` `rootKindAt`) |
| `pte` | `valid_vspace_objs` (`PageTable` case) | a `PageTablePTE` names a `NormalPT_T` table |
| `hpte` | (FL4, `Ext/ArmHighVSpace`) | the same for a high window's level-1 entries |

**The pointer of a `PageTablePTE` is l4v's** (gen 2, ruling Q1): `ptrFromPAddr (paddr_from_ppn ppn)`, l4v's
`pptr_from_pte`. Gen 1 took it as a parameter `pp`; with the additive shift `specPtr` (`PtrA`) the relation's tables
sit at `specPtr p` and FL4's `table_of` is `ptrFromPAddr` there (`ptrFromPAddr_wa`), so the parameter is gone.
**`asid0`** (gen 2, ruling Q5): the pool of ASID-table entry 0 has no entry 0 (ASID 0 names nothing, so
`vspace_for_asid`'s `0 < asid` assertion and the pool agree).

* **`SpecVsSameA σ σ'`**: the ASID table kept and every VSpace object (`ASIDPool`, `PageTable`, FL4 root) the same
  at every pointer both ways; **`SpecVsA.of_same`** (the spec-side frame); **`SpecVsSameA.ofSlot`**: a `SpecSlotA`
  step (CNode contents only, `FrameA`) with the ASID table kept is one.

No named premise. No `Fl4SpecA64` edit.
-/
import Fl4ProofsA64.P3.VsRelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3

noncomputable section

/-- A VSpace root as an ASID pool entry may name it (module docstring): a `VSRootPT_T` page table or an FL4 root. -/
def VsRootObjA (σ : Fl4SpecA64.State Unit) (r : Fl4SpecA64.ObjRef) : Prop :=
  (∃ t, σ.kheap r = some (.archObj (.pageTable t)) ∧ Fl4SpecA64.ptType t = .vsRootPtT) ∨
    ∃ o, σ.kheap r = some (.archObj (.ext o))

/-- **The spec's VSpace well-formedness** (module docstring). -/
structure SpecVsA (σ : Fl4SpecA64.State Unit) : Prop where
  tab : ∀ hi p, σ.archState.armAsidTable hi = some p → ∃ f, σ.kheap p = some (.archObj (.asidPool f))
  tabInj : ∀ hi hi' p, σ.archState.armAsidTable hi = some p → σ.archState.armAsidTable hi' = some p → hi = hi'
  asid0 : ∀ p f, σ.archState.armAsidTable 0 = some p → σ.kheap p = some (.archObj (.asidPool f)) → f 0 = none
  pool : ∀ p f lo e, σ.kheap p = some (.archObj (.asidPool f)) → f lo = some e → VsRootObjA σ e.apVspace
  pte : ∀ p t i ppn, σ.kheap p = some (.archObj (.pageTable t)) → Fl4SpecA64.ptApply t i = .pageTablePTE ppn →
    ∃ t', σ.kheap (Fl4SpecA64.ptrFromPAddr (Fl4SpecA64.paddrFromPpn ppn)) = some (.archObj (.pageTable t')) ∧
      Fl4SpecA64.ptType t' = .normalPtT
  hpte : ∀ p l1 i ppn, σ.kheap p = some (.archObj (.ext (.highVSpace l1))) → l1 i = .pageTablePTE ppn →
    ∃ t', σ.kheap (Fl4SpecA64.ptrFromPAddr (Fl4SpecA64.paddrFromPpn ppn)) = some (.archObj (.pageTable t')) ∧
      Fl4SpecA64.ptType t' = .normalPtT

/-- A VSpace object (module docstring). -/
def VsObjA (ko : Fl4SpecA64.KernelObject) : Prop :=
  (∃ f, ko = .archObj (.asidPool f)) ∨ (∃ t, ko = .archObj (.pageTable t)) ∨ ∃ o, ko = .archObj (.ext o)

/-- **A spec step that keeps the VSpace** (module docstring). -/
structure SpecVsSameA (σ σ' : Fl4SpecA64.State Unit) : Prop where
  tab : σ'.archState.armAsidTable = σ.archState.armAsidTable
  kh : ∀ p ko, VsObjA ko → (σ'.kheap p = some ko ↔ σ.kheap p = some ko)

theorem VsRootObjA.of_same {σ σ' : Fl4SpecA64.State Unit} (H : SpecVsSameA σ σ') {r : Fl4SpecA64.ObjRef}
    (h : VsRootObjA σ r) : VsRootObjA σ' r := by
  rcases h with ⟨t, hk, ht⟩ | ⟨o, hk⟩
  · exact Or.inl ⟨t, (H.kh _ _ (Or.inr (Or.inl ⟨t, rfl⟩))).2 hk, ht⟩
  · exact Or.inr ⟨o, (H.kh _ _ (Or.inr (Or.inr ⟨o, rfl⟩))).2 hk⟩

/-- **The spec-side frame of `SpecVsA`** (module docstring). -/
theorem SpecVsA.of_same {σ σ' : Fl4SpecA64.State Unit}
    (I : SpecVsA σ) (H : SpecVsSameA σ σ') : SpecVsA σ' where
  tab hi p h := by
    rw [H.tab] at h
    obtain ⟨f, hk⟩ := I.tab hi p h
    exact ⟨f, (H.kh _ _ (Or.inl ⟨f, rfl⟩)).2 hk⟩
  tabInj hi hi' p h h' := by rw [H.tab] at h h'; exact I.tabInj hi hi' p h h'
  asid0 p f h hk := by
    rw [H.tab] at h
    exact I.asid0 p f h ((H.kh _ _ (Or.inl ⟨f, rfl⟩)).1 hk)
  pool p f lo e hk he :=
    (I.pool p f lo e ((H.kh _ _ (Or.inl ⟨f, rfl⟩)).1 hk) he).of_same H
  pte p t i ppn hk he := by
    obtain ⟨t', hk', ht'⟩ := I.pte p t i ppn ((H.kh _ _ (Or.inr (Or.inl ⟨t, rfl⟩))).1 hk) he
    exact ⟨t', (H.kh _ _ (Or.inr (Or.inl ⟨t', rfl⟩))).2 hk', ht'⟩
  hpte p l1 i ppn hk he := by
    obtain ⟨t', hk', ht'⟩ := I.hpte p l1 i ppn ((H.kh _ _ (Or.inr (Or.inr ⟨_, rfl⟩))).1 hk) he
    exact ⟨t', (H.kh _ _ (Or.inr (Or.inl ⟨t', rfl⟩))).2 hk', ht'⟩

theorem SpecVsSameA.refl (σ : Fl4SpecA64.State Unit) : SpecVsSameA σ σ := ⟨rfl, fun _ _ _ => Iff.rfl⟩

theorem SpecVsSameA.trans {σ₁ σ₂ σ₃ : Fl4SpecA64.State Unit} (h₁ : SpecVsSameA σ₁ σ₂) (h₂ : SpecVsSameA σ₂ σ₃) :
    SpecVsSameA σ₁ σ₃ := ⟨h₂.tab.trans h₁.tab, fun p ko h => (h₂.kh p ko h).trans (h₁.kh p ko h)⟩

/-- No VSpace object is a CNode. -/
theorem vsObjA_not_cnode {ko : Fl4SpecA64.KernelObject} (h : VsObjA ko) {r : Nat}
    {cs : Fl4SpecA64.CnodeContents} : ko ≠ .cnode r cs := by
  rcases h with ⟨f, rfl⟩ | ⟨t, rfl⟩ | ⟨o, rfl⟩ <;> exact fun e => by cases e

/-- No VSpace object is a TCB. -/
theorem vsObjA_not_tcb {ko : Fl4SpecA64.KernelObject} (h : VsObjA ko) {x : Fl4SpecA64.Tcb} : ko ≠ .tcb x := by
  rcases h with ⟨f, rfl⟩ | ⟨t, rfl⟩ | ⟨o, rfl⟩ <;> exact fun e => by cases e

/-- **A slot-only spec step keeps the VSpace** (module docstring): `SpecSlotA` changes only CNodes. -/
theorem SpecVsSameA.ofSlot {σ σ' : Fl4SpecA64.State Unit} (HS : SpecSlotA σ σ')
    (ht : σ'.archState.armAsidTable = σ.archState.armAsidTable) : SpecVsSameA σ σ' where
  tab := ht
  kh p ko hv := by
    rcases HS.kh p with e | ⟨r, cs, cs', h1, h2⟩ | ⟨x, x', h1, h2, -⟩
    · rw [e]
    · rw [h1, h2]
      exact ⟨fun e => absurd (Option.some.inj e).symm (vsObjA_not_cnode hv),
        fun e => absurd (Option.some.inj e).symm (vsObjA_not_cnode hv)⟩
    · rw [h1, h2]
      exact ⟨fun e => absurd (Option.some.inj e).symm (vsObjA_not_tcb hv),
        fun e => absurd (Option.some.inj e).symm (vsObjA_not_tcb hv)⟩

end

end Fl4ProofsA64.P3
