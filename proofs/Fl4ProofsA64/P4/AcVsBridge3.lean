/-
P4 (DESIGN.md §9), S4b, AArch64: **`JStage3EntryA ⇒` an unmapped page-table cap names an empty table** (the `MapPre.newTbl` /
`PoolPre.root` premises, discharged).

A spec `pageTableCap p t none` in a spec slot comes (`slotCapRel`, `CapRelA`/`CapEqA`) from a concrete unmapped
`PageTable p' false …` (`t = normalPtT`) or `Pml4 p' false …` (`t = vsRootPtT`) with `p = specPtr p'`;
`JStage3A.unmPt` (`UnmPtSpecA`: `UnmTabA`) gives a spec page table of that type at `p` all of whose entries are invalid.
No premise.
-/
import Fl4ProofsA64.P4.AcVsBridge2

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

theorem setWidth_ofNat_fin {k : Nat} (hk : k ≤ 64) (i : BitVec k) :
    BitVec.setWidth k (BitVec.ofNat 64 i.toNat) = i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h1 := i.isLt
  have h2 : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
  rw [Nat.mod_mod_of_dvd _ h2]
  exact Nat.mod_eq_of_lt h1

theorem vsIndexLen_eq : vsIndexLen = 9 := by
  simp [vsIndexLen, vsIndexBits, config_ARM_PA_SIZE_BITS_40]

theorem ptApply_invalid_pteIn (t : PT) (h : ∀ i : U64, i.val < 512 → ptApply t i.bv = .invalidPTE) :
    ∀ e, PteIn (.archObj (.pageTable t)) e → e = .invalidPTE := by
  cases t with
  | vsRootPT f =>
    rintro e ⟨i, rfl⟩
    have hi : i.toNat < 512 := by
      have h9 : 2 ^ vsIndexLen = 512 := by rw [vsIndexLen_eq]; norm_num
      have := i.isLt
      rw [h9] at this
      exact this
    have hv : (⟨BitVec.ofNat 64 i.toNat⟩ : U64).val < 512 := by
      show (BitVec.ofNat 64 i.toNat).toNat < 512
      rw [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hi
    have := h ⟨BitVec.ofNat 64 i.toNat⟩ hv
    simp only [ptApply] at this
    change f (ucast vsIndexLen (BitVec.ofNat 64 i.toNat)) = _ at this
    rw [show ucast vsIndexLen (BitVec.ofNat 64 i.toNat) = i from
      setWidth_ofNat_fin (by rw [vsIndexLen_eq]; norm_num) i] at this
    exact this
  | normalPT f =>
    rintro e ⟨i, rfl⟩
    have hi : i.toNat < 512 := by
      have := i.isLt
      simpa [ptIndexLen] using this
    have hv : (⟨BitVec.ofNat 64 i.toNat⟩ : U64).val < 512 := by
      show (BitVec.ofNat 64 i.toNat).toNat < 512
      rw [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hi
    have := h ⟨BitVec.ofNat 64 i.toNat⟩ hv
    simp only [ptApply] at this
    change f (ucast ptIndexLen (BitVec.ofNat 64 i.toNat)) = _ at this
    rw [show ucast ptIndexLen (BitVec.ofNat 64 i.toNat) = i from
      setWidth_ofNat_fin (by simp [ptIndexLen]) i] at this
    exact this

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

theorem unmCap_empty_of_entry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {sl : CslotPtr} {p : ObjRef} {t : PtType} (hh : HolderOkA σ sl.1)
    (hc : capsOfState σ sl = some (.archObjectCap (.pageTableCap p t none))) :
    ∃ pt0, σ.kheap p = some (.archObj (.pageTable pt0)) ∧ ptType pt0 = t ∧
      ∀ e, PteIn (.archObj (.pageTable pt0)) e → e = .invalidPTE := by
  obtain ⟨b, hb, hw, he⟩ := slotCapRel X.toJStage3A hh hc
  have hOS : b ∈ OS := X.toJStage3A.j5.2.1 b hb
  generalize hcA : capAtA (L.mem s) b = c at he
  cases c with
  | PageTable p0 m0 asid0 va0 =>
    cases m0 with
    | true => cases t <;> simp [CapEqA, absCapA, mapDataA] at he
    | false =>
      cases t with
      | normalPtT =>
        have hp : specPtr p0 = p := by simp [CapEqA, absCapA, mapDataA] at he; exact he
        subst hp
        have hcap : capA st s b = .PageTable p0 false asid0 va0 := hcA
        obtain ⟨-, ⟨pt0, hk, hty, hall⟩, -⟩ := X.unmPt.pt b hOS p0 asid0 va0 hcap
        exact ⟨pt0, hk, hty, ptApply_invalid_pteIn pt0 hall⟩
      | vsRootPtT => simp [CapEqA, absCapA, mapDataA] at he
  | Pml4 p0 m0 asid0 =>
    cases m0 with
    | true => cases t <;> simp [CapEqA, absCapA, mapDataA] at he
    | false =>
      cases t with
      | normalPtT => simp [CapEqA, absCapA, mapDataA] at he
      | vsRootPtT =>
        have hp : specPtr p0 = p := by simp [CapEqA, absCapA, mapDataA] at he; exact he
        subst hp
        have hcap : capA st s b = .Pml4 p0 false asid0 := hcA
        obtain ⟨-, ⟨pt0, hk, hty, hall⟩, -⟩ := X.unmPt.vs b hOS p0 asid0 hcap
        exact ⟨pt0, hk, hty, ptApply_invalid_pteIn pt0 hall⟩
  | Frame p0 sz r dev m0 ept asid0 va0 => cases ept <;> cases t <;> simp [CapEqA, absCapA, absFrameE] at he
  | _ => cases t <;> simp [CapEqA, absCapA] at he

end

end

end Fl4ProofsA64.P4
