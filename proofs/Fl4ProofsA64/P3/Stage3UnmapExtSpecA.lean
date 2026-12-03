/-
P3 (AArch64, merge line, D8 step 5 (ii)): **the spec side of the Ext (Stage-2 / high-window) unmaps as a `VsSpecA` step**.

`P3/Stage3UnmapSpecA` shows l4v's `unmap_page` invalidates page-table entries (`InvA`). FL4's own unmaps
(`extUnmapPageStX`: one entry of a Stage-2 root, a high window's L1 table or a normal `PageTable` cleared, nothing else)
also invalidate entries of the two Ext objects. `ArchInvA`/`InvXA` is the common relation over all three (an arch object
is replaced by one of the same shape with entries kept or invalid); `InvA.toX` embeds the page-table one,
`extSlotWriteX_invX` / `extUnmapPageStX_invX` show the Ext write is such a step, `VsSpecA.of_invX` closes to `VsSpecA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3UnmapSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64

noncomputable section

/-- An arch object replaced by one of the same shape whose entries are kept or invalid. -/
def ArchInvA : Fl4SpecA64.ArchKernelObj → Fl4SpecA64.ArchKernelObj → Prop
  | .pageTable t, .pageTable t' => Fl4SpecA64.ptType t' = Fl4SpecA64.ptType t ∧
      ∀ i, Fl4SpecA64.ptApply t' i = Fl4SpecA64.ptApply t i ∨ Fl4SpecA64.ptApply t' i = .invalidPTE
  | .ext (.stage2Root e), .ext (.stage2Root e') => ∀ j, e' j = e j ∨ e' j = .invalidPTE
  | .ext (.highVSpace e), .ext (.highVSpace e') => ∀ j, e' j = e j ∨ e' j = .invalidPTE
  | _, _ => False

theorem ArchInvA.nonvcpu {o o' : Fl4SpecA64.ArchKernelObj} (h : ArchInvA o o') :
    (∀ v, o ≠ .vcpu v) ∧ (∀ v, o' ≠ .vcpu v) := by
  constructor
  · intro v e; subst e; cases o' <;> exact absurd h (by simp [ArchInvA])
  · intro v e; subst e; cases o <;> exact absurd h (by simp [ArchInvA])

theorem ArchInvA.pt {t : Fl4SpecA64.PT} {o' : Fl4SpecA64.ArchKernelObj} (h : ArchInvA (.pageTable t) o') :
    ∃ t', o' = .pageTable t' ∧ Fl4SpecA64.ptType t' = Fl4SpecA64.ptType t ∧
      ∀ i, Fl4SpecA64.ptApply t' i = Fl4SpecA64.ptApply t i ∨ Fl4SpecA64.ptApply t' i = .invalidPTE := by
  cases o' with
  | pageTable t' => exact ⟨t', rfl, h.1, h.2⟩
  | _ => exact absurd h (by simp [ArchInvA])

theorem ArchInvA.s2 {e : Fin 1024 → Fl4SpecA64.PTE} {o' : Fl4SpecA64.ArchKernelObj}
    (h : ArchInvA (.ext (.stage2Root e)) o') :
    ∃ e', o' = .ext (.stage2Root e') ∧ ∀ j, e' j = e j ∨ e' j = .invalidPTE := by
  cases o' with
  | ext x =>
    cases x with
    | stage2Root e' => exact ⟨e', rfl, h⟩
    | highVSpace e' => exact absurd h (by simp [ArchInvA])
  | _ => exact absurd h (by simp [ArchInvA])

theorem ArchInvA.hi {e : Fin 512 → Fl4SpecA64.PTE} {o' : Fl4SpecA64.ArchKernelObj}
    (h : ArchInvA (.ext (.highVSpace e)) o') :
    ∃ e', o' = .ext (.highVSpace e') ∧ ∀ j, e' j = e j ∨ e' j = .invalidPTE := by
  cases o' with
  | ext x =>
    cases x with
    | highVSpace e' => exact ⟨e', rfl, h⟩
    | stage2Root e' => exact absurd h (by simp [ArchInvA])
  | _ => exact absurd h (by simp [ArchInvA])

/-- **Arch objects only get entries invalidated** (every other object kept). -/
def InvXA (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  ∀ q, σ'.kheap q = σ.kheap q ∨ ∃ o o', σ.kheap q = some (.archObj o) ∧ σ'.kheap q = some (.archObj o') ∧ ArchInvA o o'

theorem InvA.toX {σ σ' : Fl4SpecA64.State Unit} (h : InvA σ σ') : InvXA σ σ' := fun q => by
  rcases h q with e | ⟨t, t', a, b, ty, ap⟩
  · exact Or.inl e
  · exact Or.inr ⟨_, _, a, b, ⟨ty, ap⟩⟩

theorem VsSpecA.of_invX {σ σ' : Fl4SpecA64.State Unit} (h : QvA σ σ') (hi : InvXA σ σ') : VsSpecA σ σ' :=
  VsSpecA.of_qvA h (fun p => by
    rcases hi p with e | ⟨o, o', a, b, hn⟩
    · exact Or.inl e
    · exact Or.inr ⟨_, _, a, b, hn.nonvcpu.1, hn.nonvcpu.2⟩) h.asidTable

theorem InvXA.refl (σ : Fl4SpecA64.State Unit) : InvXA σ σ := fun _ => Or.inl rfl


/-- **An Ext table-slot write of an invalid entry is an `InvXA` step** (and `QvA`: only the heap changes). -/
theorem extSlotWriteX_invX (σ : Fl4SpecA64.State Unit) (sl : Fl4SpecA64.ExtSlot) :
    QvA σ (extSlotWriteX σ sl .invalidPTE) ∧ InvXA σ (extSlotWriteX σ sl .invalidPTE) := by
  refine ⟨vmA_refl _, fun q => ?_⟩
  show extSlotKhX σ sl .invalidPTE q = σ.kheap q ∨ ∃ o o', σ.kheap q = some (.archObj o) ∧
    extSlotKhX σ sl .invalidPTE q = some (.archObj o') ∧ ArchInvA o o'
  cases sl with
  | root r i =>
    cases ho : extObjAt σ r with
    | none => exact Or.inl (by simp only [extSlotKhX, ho])
    | some o =>
      have e : extSlotKhX σ (.root r i) .invalidPTE =
          Function.update σ.kheap r (some (.archObj (.ext (o.setEntry i .invalidPTE)))) := by
        simp only [extSlotKhX, ho]
      rw [e]
      by_cases hq : q = r
      · subst hq
        have hk : σ.kheap q = some (.archObj (.ext o)) := extObjAt_someX.1 ho
        refine Or.inr ⟨_, .ext (o.setEntry i .invalidPTE), hk, (by first | exact Function.update_self _ _ _ | simp [Function.update]), ?_⟩
        cases o with
        | stage2Root e => exact fun j => by simp only [ExtArchObj.setEntry]; split_ifs <;> simp
        | highVSpace e => exact fun j => by simp only [ExtArchObj.setEntry]; split_ifs <;> simp
      · exact Or.inl (Function.update_of_ne hq _ _)
  | pt p =>
    cases hk : σ.kheap (tableBase .normalPtT p) with
    | none => exact Or.inl (by simp only [extSlotKhX, hk])
    | some ko =>
      cases ko with
      | archObj ao =>
        cases ao with
        | pageTable t =>
          have e : extSlotKhX σ (.pt p) .invalidPTE = Function.update σ.kheap (tableBase .normalPtT p)
              (some (.archObj (.pageTable (ptUpd t (tableIndex .normalPtT p) .invalidPTE)))) := by
            simp only [extSlotKhX, hk]
          rw [e]
          by_cases hq : q = tableBase .normalPtT p
          · subst hq
            exact Or.inr ⟨_, .pageTable (ptUpd t (tableIndex .normalPtT p) .invalidPTE), hk, (by first | exact Function.update_self _ _ _ | simp [Function.update]),
              ptUpd_inv t (tableIndex .normalPtT p)⟩
          · exact Or.inl (Function.update_of_ne hq _ _)
        | _ => exact Or.inl (by simp only [extSlotKhX, hk])
      | _ => exact Or.inl (by simp only [extSlotKhX, hk])

theorem extUnmapPageStX_invX (σ : Fl4SpecA64.State Unit) (k : Fl4SpecA64.ExtRootKind) (sz : Fl4SpecA64.VMPageSize)
    (asid : Fl4SpecA64.Asid) (va : Fl4SpecA64.VSpaceRef) (p : Fl4SpecA64.ObjRef) :
    QvA σ (extUnmapPageStX σ k sz asid va p) ∧ InvXA σ (extUnmapPageStX σ k sz asid va p) := by
  unfold extUnmapPageStX
  cases extPageSlotX σ k sz asid va p with
  | none => exact ⟨QvA.refl σ, InvXA.refl σ⟩
  | some sl => exact extSlotWriteX_invX σ sl

theorem extUnmapTableStX_invX (σ : Fl4SpecA64.State Unit) (k : Fl4SpecA64.ExtRootKind)
    (asid : Fl4SpecA64.Asid) (va : Fl4SpecA64.VSpaceRef) (pt : Fl4SpecA64.ObjRef) :
    QvA σ (extUnmapTableStX σ k asid va pt) ∧ InvXA σ (extUnmapTableStX σ k asid va pt) := by
  unfold extUnmapTableStX
  cases extTableSlotX σ k asid va pt with
  | none => exact ⟨QvA.refl σ, InvXA.refl σ⟩
  | some sl => exact extSlotWriteX_invX σ sl

end

end Fl4ProofsA64.P3
