/-
P4 (DESIGN.md §9), S2f, AArch64: **`JStage3EntryA ⇒` no frame cap in a spec slot has a wrapping range**
(`FrameNoWrapA`), and its non-vacuity at `w1`. The fact is `CapWfA`'s `SpNoOvA` of the related Rust cap (as
`AcInvUtA`'s `UtValid` for Untyped caps); `AcInvA.capOk` does not state it for frames. No new premise: `JStage3EntryA`
with `J5 := J5A st`.
-/
import Fl4ProofsA64.P4.AcInvUtA

namespace Fl4ProofsA64.P4

open Fl4SpecA64
open Classical

/-- No frame cap in a slot has a range that wraps the address space. -/
def FrameNoWrapA {Z : Type} (σ : State Z) : Prop :=
  ∀ (sl : CslotPtr) (p : ObjRef) (R : VMRights) (sz : VMPageSize) (dev : Bool) md, HolderOkA σ sl.1 →
    capsOfState σ sl = some (.archObjectCap (.frameCap p R sz dev md)) → p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64

end Fl4ProofsA64.P4

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

theorem noWrap_toNat (x : BitVec 64) {n : Nat} (hn : n < 64) (h : x ≤ x + ((1 : BitVec 64) <<< n) - 1) :
    x.toNat + 2 ^ n ≤ 2 ^ 64 := by
  have h1 : ((1 : BitVec 64) <<< n).toNat = 2 ^ n := by
    rw [BitVec.toNat_shiftLeft]
    have : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hn
    simp [Nat.shiftLeft_eq]
    try exact this
  have h2 : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hn
  have h3 : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_add, h1] at h
  have hx := x.isLt
  have h4 : (1 : BitVec 64).toNat = 1 := rfl
  rw [h4] at h
  generalize 2 ^ n = k at h h2 h3 ⊢
  omega

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **No frame cap in a spec slot wraps** (module docstring). -/
theorem frameNoWrap_of_entry
    (X : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) :
    FrameNoWrapA σ := by
  intro sl p R sz dev md hh hc
  obtain ⟨b, -, hw, he⟩ := slotCapRel X hh hc
  have key : ∀ c : capability.Cap, CapWfA c → (Cap.archObjectCap (.frameCap p R sz dev md) = absCapA c) →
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

end

/-! ## Non-vacuity: `w1` -/

open Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit in
/-- **`FrameNoWrapA` at the `w1` boot state on a one-node platform.** -/
theorem w1_acInvFr {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A}
    (r now mt sl : U64) (uw : U64 → U64) (n : U64) (hAR : AR a bootHwA)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) : FrameNoWrapA (w1SUA KB IB 1 now mt sl uw) :=
  frameNoWrap_of_entry (w1_stage3_one AR ar r now mt sl uw n hAR h1 hsl hr).toJStage3A

end

end Fl4ProofsA64.P4
