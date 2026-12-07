/-
P4 (DESIGN.md §9), S3b, AArch64: **the no-wrap fact `hnw` of the fpuTransfer decode, derived** (`P4/AcDecodeS2c`).
S2f's `FrameNoWrapA` (`P4/AcInvFrA`) covers plain frame caps in `HolderOkA` slots; the Stage-2 frame cap of FL4's `Frame
{ is_ept: true }` is the same Rust cap (`absFrameE`), hence the same `CapWfA`'s `SpNoOvA`: `Stage2FrameNoWrapA` is
`frameNoWrap_of_entry`'s proof with the other `absFrameE` arm. A slot that reads a cap (`capsOfState = some _`) is a TCB or
a well-formed CNode, i.e. `HolderOkA` (`holderOk_of_caps`). No new premise: `JStage3EntryA` with `J5 := J5A st`.
-/
import Fl4ProofsA64.P4.AcInvFrA
import Fl4ProofsA64.P4.AcDecodeS2c

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

/-- No Stage-2 frame cap in a slot has a range that wraps the address space. -/
def Stage2FrameNoWrapA {Z : Type} (σ : State Z) : Prop :=
  ∀ (sl : CslotPtr) (p : ObjRef) (R : VMRights) (sz : VMPageSize) (dev : Bool) md, HolderOkA σ sl.1 →
    capsOfState σ sl = some (.archObjectCap (.ext (.stage2FrameCap p R sz dev md))) →
    p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

theorem stage2FrameNoWrap_of_entry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) :
    Stage2FrameNoWrapA σ := by
  intro sl p R sz dev md hh hc
  obtain ⟨b, -, hw, he⟩ := slotCapRel X hh hc
  have key : ∀ c : capability.Cap, CapWfA c →
      (Cap.archObjectCap (.ext (.stage2FrameCap p R sz dev md)) = absCapA c) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64 := by
    intro c hwc h
    cases c <;> simp [absCapA] at h
    rename_i p' sz' r' dev' m' ept asid va
    cases ept <;> simp [absFrameE] at h
    obtain ⟨rfl, -, rfl, -⟩ := h
    have hno := hwc.2.2.2
    exact noWrap_toNat _ (by cases sz' <;> decide) hno
  rcases CapEqA.eq_or_pt he with h | ⟨p', asid', va', h⟩
  · exact key _ hw h
  · cases h

/-- **Both no-wrap facts at a `JStage3EntryA` state.** -/
theorem frameNoWrap_both_of_entry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) :
    FrameNoWrapA σ ∧ Stage2FrameNoWrapA σ :=
  ⟨frameNoWrap_of_entry X, stage2FrameNoWrap_of_entry X⟩

end

theorem FrameNoWrapA.of_MOnly {Z : Type} {σ σ' : State Z} (h : FrameNoWrapA σ) (hk : σ'.kheap = σ.kheap) :
    FrameNoWrapA σ' := by
  intro sl p R sz dev md hh hc
  unfold HolderOkA at hh; unfold capsOfState at hc
  rw [hk] at hh hc
  exact h sl p R sz dev md hh hc

theorem Stage2FrameNoWrapA.of_kheap {Z : Type} {σ σ' : State Z} (h : Stage2FrameNoWrapA σ) (hk : σ'.kheap = σ.kheap) :
    Stage2FrameNoWrapA σ' := by
  intro sl p R sz dev md hh hc
  unfold HolderOkA at hh; unfold capsOfState at hc
  rw [hk] at hh hc
  exact h sl p R sz dev md hh hc

/-- **`hnw` of the fpuTransfer decode, derived**: every frame cap (plain or Stage-2) held in a `HolderOkA` slot has a
non-wrapping range. -/
theorem hnw_of_noWrap {Z : Type} {σ : State Z} (h1 : FrameNoWrapA σ) (h2 : Stage2FrameNoWrapA σ)
    {ex : List (Cap × CslotPtr)} (hs : ∀ c ∈ ex, ∃ slot, HolderOkA σ slot.1 ∧ capsOfState σ slot = some c.1) :
    ∀ c ∈ ex, ∀ a, c.1 = .archObjectCap a → a.isFrameCap = true →
      a.acapObj.toNat + 2 ^ pageBitsForSize a.acapFsize ≤ 2 ^ 64 := by
  intro c hc a0 hca hF
  obtain ⟨slot, hh, hcs⟩ := hs c hc
  rw [hca] at hcs
  cases a0 with
  | frameCap p R sz dev md => exact h1 slot p R sz dev md hh hcs
  | ext e =>
    cases e with
    | stage2FrameCap p R sz dev md => exact h2 slot p R sz dev md hh hcs
    | stage2VSpaceCap _ _ => simp [ArchCap.isFrameCap] at hF
    | highVSpaceCap _ _ => simp [ArchCap.isFrameCap] at hF
  | _ => simp [ArchCap.isFrameCap] at hF

end

end Fl4ProofsA64.P4
