/-
P4 (DESIGN.md §9), FinInv, x86: **`RootAlignedA`**, the [J-align] premise: every root (PML4) an ASID pool names is aligned to the
size of a root table. Ported from the A64 `AcVsAsid` (`RootAlignedA`, `.of_keep`, `.of_diff`) on the x86 ASID table
`x64AsidTable`; the A64 Ext-root exception (Stage-2 / high window) does not exist on x86. The generic `AcVs` module of this name (it replaces the stand-in `AcVsRootAl`): the definition, `of_keep` / `of_diff`, and `ofVs`
(from `Vs.VsRel`, `Vs.PoolsIn`, `Vs.PtPlaced`). No premises.
-/
import Fl4Proofs.P4.AcVsShrink
import Fl4Proofs.P3.VsRel
import Fl4Proofs.P3.VsPt

open Aeneas Aeneas.Std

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

/-- Every table a reached VSpace object points to is 4 KiB aligned. -/
def VsAligned (σ : State Z) : Prop :=
  ∀ q ko p, VsReach σ q → σ.kheap q = some ko → VsTable ko p → p.toNat % 4096 = 0

theorem VsAligned.of_keep {Z : Type} [StateExt Z] {σ σp : State Z} (h : VsAligned σ) (hK : VsKeepA σ σp) : VsAligned σp :=
  fun q ko p hr hk ht => h q ko p (VsReach.of_keep hK hr) ((hK.obj q ht.vs).1 hk) ht

/-- The two alignment facts of the VSpace that `FinK` carries. -/
def PtOk (σ : State Z) : Prop := RootAlignedA σ ∧ VsAligned σ

theorem PtOk.of_diff {Z : Type} [StateExt Z] {σ σ' : State Z}
    (hd : ∀ x, σ'.kheap x = σ.kheap x ∨ ∃ o o', σ.kheap x = some o ∧ σ'.kheap x = some o' ∧ ¬ IsVsObj o ∧ ¬ IsVsObj o')
    (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) (h : PtOk σ) : PtOk σ' :=
  ⟨h.1.of_keep (VsKeepA.of_diff hd ha), h.2.of_keep (VsKeepA.of_diff hd ha)⟩

/-- The pool an ASID-table entry names is a pool of the ghost set `P` (`VsRel.table`, `VsRel.tmem`). -/
theorem asidTable_in_P {σ : State Unit} {P : Set U64} {m : U64 → U64} {ksb : U64} (hR : Fl4Proofs.P3.Vs.VsRel P m ksb σ)
    {hi : AsidHighIndex} {pl : ObjRef} (htab : σ.archState.x64AsidTable hi = some pl) : ∃ u : U64, u.bv = pl ∧ u ∈ P := by
  obtain ⟨hi', hlt, hhi⟩ : ∃ hi' : U64, hi'.val < 2048 ∧ Fl4Spec.ucast 11 hi'.bv = hi := by
    refine ⟨⟨BitVec.setWidth 64 hi⟩, ?_, ?_⟩
    · show (BitVec.setWidth 64 hi).toNat < 2048
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_of_lt_of_le hi.isLt (by decide))]
      exact hi.isLt
    · unfold Fl4Spec.ucast
      simp
  have h1 := hR.table hi' hlt
  rw [hhi, htab] at h1
  have hw0 : m (Fl4Proofs.P3.Vs.atA ksb hi') ≠ 0#u64 := by
    intro h0
    simp [Fl4Proofs.P3.Notif.optRef, h0] at h1
  have hwpl : (m (Fl4Proofs.P3.Vs.atA ksb hi')).bv = pl := by
    simp [Fl4Proofs.P3.Notif.optRef, hw0] at h1
    exact h1.symm
  exact ⟨_, hwpl, hR.tmem hi' hlt hw0⟩

/-- A native entry of a pool of `P` is a PML4 of `L4` (`PoolsIn`). -/
theorem poolEnt_in_L4 {P L4 : Set U64} {m : U64 → U64} (hPI : Fl4Proofs.P3.Vs.PoolsIn P L4 m) {u : U64} (hu : u ∈ P)
    {f : AsidLowIndex → Option ObjRef}
    (hf : ∀ lo : U64, lo.val < 512 → f (Fl4Spec.ucast 9 lo.bv) = Fl4Proofs.P3.Notif.optRef (m (Fl4Proofs.P3.Vs.peA u lo)))
    {lo : AsidLowIndex} {r : ObjRef} (hlo : Fl4Spec.nativeAsidRoot (f lo) = some r) : ∃ w : U64, w.bv = r ∧ w ∈ L4 := by
  obtain ⟨lo', hlt', hlo'⟩ : ∃ lo' : U64, lo'.val < 512 ∧ Fl4Spec.ucast 9 lo'.bv = lo := by
    refine ⟨⟨BitVec.setWidth 64 lo⟩, ?_, ?_⟩
    · show (BitVec.setWidth 64 lo).toNat < 512
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_of_lt_of_le lo.isLt (by decide))]
      exact lo.isLt
    · unfold Fl4Spec.ucast
      simp
  have h2 := hf lo' hlt'
  rw [hlo'] at h2
  rw [h2] at hlo
  have he0 : m (Fl4Proofs.P3.Vs.peA u lo') ≠ 0#u64 := by
    intro h0
    simp [Fl4Proofs.P3.Notif.optRef, h0, Fl4Spec.nativeAsidRoot] at hlo
  simp only [Fl4Proofs.P3.Notif.optRef, he0, if_false, Fl4Spec.nativeAsidRoot] at hlo
  have hnat : m (Fl4Proofs.P3.Vs.peA u lo') &&& 1#u64 = 0#u64 := by
    by_cases hb : (m (Fl4Proofs.P3.Vs.peA u lo')).bv &&& 1 = 0
    · exact UScalar.eq_of_val_eq (by simpa using congrArg BitVec.toNat hb)
    · rw [if_neg hb] at hlo; cases hlo
  have hb : (m (Fl4Proofs.P3.Vs.peA u lo')).bv &&& 1 = 0 := by
    by_contra hb
    rw [if_neg hb] at hlo; cases hlo
  rw [if_pos hb] at hlo
  exact ⟨_, Option.some.inj hlo, hPI u hu lo' hlt' he0 hnat⟩

/-- **`RootAlignedA` from the VSpace relation** (x86 P3 `Vs`): an ASID pool's native entry is a PML4 of `L4` (`PoolsIn`), and the tables
are 4 KiB aligned (`PtPlaced`, part of `Vs.TopPlaced`). -/
theorem RootAlignedA.ofVs {σ : State Unit} {P L4 L3 L2 L1 : Set U64} {m : U64 → U64} {ksb : U64}
    (hR : Fl4Proofs.P3.Vs.VsRel P m ksb σ) (hPI : Fl4Proofs.P3.Vs.PoolsIn P L4 m)
    (hPl : Fl4Proofs.P3.Vs.PtPlaced L4 L3 L2 L1) : RootAlignedA σ := by
  intro hi pl ko r htab hk hpe
  obtain ⟨u, hu, hP⟩ := asidTable_in_P hR htab
  obtain ⟨f, hkf, hf⟩ := hR.pool u hP
  have hk' : σ.kheap u.bv = some ko := by rw [hu]; exact hk
  rw [hkf] at hk'
  obtain rfl := Option.some.inj hk'
  obtain ⟨lo, hlo⟩ := hpe
  obtain ⟨w, hw, hwL⟩ := poolEnt_in_L4 hPI hP hf hlo
  have hal := hPl _ (Or.inl hwL)
  rw [← hw]
  unfold isAligned pml4Bits tableSize
  exact Nat.dvd_of_mod_eq_zero hal

end

end Fl4Proofs.P4
