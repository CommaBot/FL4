/-
P4 (DESIGN.md §9), S2-0, AArch64: **`JStage3EntryA ⇒ AcInvA`**, and its non-vacuity at `w1`.

Every field of `AcInvA` (`P4/AcInvA`) is discharged from the kernel-entry record, with no new premise:

| `AcInvA` field | from |
|---|---|
| `sinv` | `JStage3A.sinv` |
| `cdtSlot` | `CdtRelA.cdt_slot` (`AbsSlotA`) and `StateRelA` (a typed-heap CNode / TCB is a spec CNode / TCB): `AbsSlotA.specSlot` |
| `cdtOrig` | `CdtRelA.po` |
| `origSlot` | `JStage3A.origLive` and `AbsSlotA.specSlot` |
| `nullOrig` | `JStage3A.nullOrig` (`specCapAtA` equals `capsOfState` at a slot of a TCB / well-formed CNode) |
| `capOk` | `JAtZA.cv` (`CapValidA`) and `CapRelA` (`CapWfA`), through `StateRelA` / `FinCovA` (the heap CNode / TCB at a spec slot is the typed-heap one) |

* `AcInvA.ofEntry`: the bridge.
* `w1_acInv`: `AcInvA` at the `w1` boot state on a one-node platform, from `w1_stage3_one` and the bridge.

No named premises beyond `JStage3EntryA`'s own and `w1_stage3_one`'s ([S] `numNodes = 1`, `AR a bootHwA`, `sl ≥ MIN_BUDGET`).
New module; no existing statement changed.
-/
import Fl4ProofsA64.P4.AcInvA
import Fl4ProofsA64.P3.Stage3A
import Fl4ProofsA64.P3.EmptyA
import Fl4ProofsA64.P3.CnodeFinalA
import Fl4ProofsA64.P3.PtrA
import Fl4ProofsA64.P3.A64WitW1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

/-! ## Slots -/

/-- The seven TCB slots of the typed heap are the spec's. -/
theorem tcbSlotsA_eq : tcbSlotsA = fl4TcbSlotCount := rfl

/-- A slot of the typed heap is a slot of the spec heap. -/
theorem AbsSlotA.specSlot {th : TypedHeapA} {mem : U64 → U64} {σ : State Unit} (R : StateRelA th mem σ)
    {sl : CslotPtr} (h : AbsSlotA th sl) : SpecSlotA σ sl := by
  obtain ⟨p, e, hc | ⟨ht, i, hi, e2⟩⟩ := h
  · obtain ⟨cs, hk, -⟩ := R.cnode p _ hc
    exact Or.inl ⟨_, cs, by rw [e]; exact hk, rfl⟩
  · obtain ⟨x, hk, -⟩ := R.tcb p ht
    exact Or.inr ⟨x, by rw [e]; exact hk, i, hi, e2⟩

/-- A cap a TCB's slot map holds sits at one of the seven TCB indices. -/
theorem tcbCnodeMap_some {t : Tcb} {idx : CnodeIndex} {c : Cap} (h : tcbCnodeMap t idx = some c) :
    ∃ i, i < fl4TcbSlotCount ∧ idx = tcbCnodeIndex i := by
  unfold tcbCnodeMap at h
  simp only [Function.update_apply] at h
  by_cases h6 : idx = tcbCnodeIndex tcbHighVSpaceSlot
  · exact ⟨tcbHighVSpaceSlot, by decide, h6⟩
  by_cases h5 : idx = tcbCnodeIndex tcbStage2Slot
  · exact ⟨tcbStage2Slot, by decide, h5⟩
  by_cases h4 : idx = tcbCnodeIndex 4
  · exact ⟨4, by decide, h4⟩
  by_cases h3 : idx = tcbCnodeIndex 3
  · exact ⟨3, by decide, h3⟩
  by_cases h2 : idx = tcbCnodeIndex 2
  · exact ⟨2, by decide, h2⟩
  by_cases h1 : idx = tcbCnodeIndex 1
  · exact ⟨1, by decide, h1⟩
  by_cases h0 : idx = tcbCnodeIndex 0
  · exact ⟨0, by decide, h0⟩
  simp [h6, h5, h4, h3, h2, h1, h0] at h

theorem bitsOfA_length (x : Nat) : ∀ n, (bitsOfA x n).length = n
  | 0 => rfl
  | n + 1 => by simp [bitsOfA, bitsOfA_length x n]

/-! ## Caps -/

/-- The spec cap of a related, valid FL4 cap names an object of its kind. -/
theorem specCapOk_of_rel {th : TypedHeapA} {mem : U64 → U64} {σ : State Unit} (R : StateRelA th mem σ)
    {c : capability.Cap} {cap : Cap} (hr : CapRelA c cap) (hv : CapValidA th c) : SpecCapOkA σ cap := by
  obtain ⟨hw, he⟩ := hr
  rcases CapEqA.eq_or_pt he with rfl | ⟨p', asid', va', rfl⟩
  · cases c with
    | CNode p r gs g =>
      obtain ⟨hth, hr0⟩ := hv
      obtain ⟨cs, hk, -⟩ := R.cnode p _ hth
      obtain ⟨h1, h2, -⟩ := hw
      exact ⟨⟨Nat.pos_of_ne_zero hr0, h1, by simp [absCapA, h2]⟩, cs, hk⟩
    | Thread p =>
      obtain ⟨x, hk, -⟩ := R.tcb p hv
      exact ⟨x, hk⟩
    | Untyped p sb fi dev => exact hw
    | _ => exact True.intro
  · exact True.intro

/-! ## The bridge -/

/-- `specCapAtA` is `capsOfState` at a slot of a TCB or of a well-formed CNode. -/
theorem specCapAtA_eq_capsOfState {σ : State Unit} {sl : CslotPtr} (hh : HolderOkA σ sl.1) :
    specCapAtA σ sl = capsOfState σ sl := by
  unfold specCapAtA capsOfState
  rcases hh with ⟨t, hk⟩ | ⟨r, cs, hk, hw⟩
  · rw [hk]; rfl
  · rw [hk]; simp [capOf, hw]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **`JStage3EntryA ⇒ AcInvA`**: every field of `AcInvA` is a consequence of the kernel-entry record (module
docstring). -/
theorem AcInvA.ofEntry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) : AcInvA σ m n := by
  have SR := X.j.1.st
  refine ⟨X.sinv, fun sl q h => ?_, CdtRelA.po X.j.1.cdt, fun sl h => AbsSlotA.specSlot SR (X.origLive sl h),
    fun sl hh hc => X.nullOrig sl (by rw [specCapAtA_eq_capsOfState hh]; exact hc), ?_⟩
  · obtain ⟨h1, h2⟩ := X.j.1.cdt.cdt_slot sl q h
    exact ⟨AbsSlotA.specSlot SR h1, AbsSlotA.specSlot SR h2⟩
  · intro sl cap hh hc
    rcases hh with ⟨t, hk⟩ | ⟨r, cs, hk, hw⟩
    · have hcm : tcbCnodeMap t sl.2 = some cap := by
        unfold capsOfState at hc; rw [hk] at hc; exact hc
      obtain ⟨i, hi, hidx⟩ := tcbCnodeMap_some hcm
      have hth : Z.th (fl4Ptr sl.1) = some .tcb := X.finCov.tcb sl.1 t hk
      obtain ⟨x, hkx, hsl⟩ := SR.tcb _ hth
      rw [specPtr_fl4Ptr, hk] at hkx
      have hxt : x = t := (KernelObject.tcb.inj (Option.some.inj hkx)).symm
      subst hxt
      obtain ⟨ac, hac, hrel⟩ := hsl i hi
      rw [hidx] at hcm
      have hc' : cap = ac := Option.some.inj (hcm.symm.trans hac)
      subst hc'
      exact specCapOk_of_rel SR hrel (X.j.1.cv _ ⟨fl4Ptr sl.1, Or.inr ⟨hth, i, hi, rfl⟩⟩)
    · have hcm : cs sl.2 = some cap := by
        unfold capsOfState at hc; rw [hk] at hc; exact hc
      have hlen : sl.2.length = r := by
        have : sl.2 ∈ dom cs := by simp [dom, hcm]
        rw [hw] at this; exact this
      have hth : Z.th (fl4Ptr sl.1) = some (.cnode r) := X.finCov.cnode sl.1 r cs hk hw
      obtain ⟨cs', hk', -, hsl⟩ := SR.cnode _ r hth
      rw [specPtr_fl4Ptr, hk] at hk'
      have hcs : cs = cs' := (KernelObject.cnode.inj (Option.some.inj hk')).2
      subst hcs
      obtain ⟨ac, hac, hrel⟩ := hsl sl.2 hlen
      have hc' : cap = ac := Option.some.inj (hcm.symm.trans hac)
      subst hc'
      have hs := AbsSlotA.isSlot X.j.1.place (sl := sl)
        ⟨fl4Ptr sl.1, (specPtr_fl4Ptr _).symm, Or.inl (by rw [hlen]; exact hth)⟩
      unfold cslotAddrA at hs
      rw [← specPtr_fl4Ptr sl.1] at hs
      exact specCapOk_of_rel SR hrel (X.j.1.cv _ hs)

end

/-! ## Non-vacuity: `w1` -/

open Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit in
/-- **`AcInvA` at the `w1` boot state on a one-node platform**: `w1_stage3_one` and the bridge. -/
theorem w1_acInv {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A}
    (r now mt sl : U64) (uw : U64 → U64) (n : U64) (hAR : AR a bootHwA)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    AcInvA (w1SUA KB IB 1 now mt sl uw) (w1MA IB 1) 1 :=
  AcInvA.ofEntry (w1_stage3_one AR ar r now mt sl uw n hAR h1 hsl hr)

end

end Fl4ProofsA64.P4
