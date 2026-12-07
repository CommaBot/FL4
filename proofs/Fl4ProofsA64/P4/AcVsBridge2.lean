/-
P4 (DESIGN.md §9), S4b, AArch64: **`JStage3EntryA ⇒` a mapped page-table cap's object is aligned** (the `hcal` premise of
`performPtInvUnmap_step`, discharged).

A mapped spec `pageTableCap p t (some _)` in a spec slot comes (`slotCapRel`, `CapRelA`/`CapEqA`) from a concrete mapped
`PageTable p' …` (`p = specPtr p'`, `t = normalPtT`) or a mapped `Pml4 p' …` (`t = vsRootPtT`). `JStage3A.ptCapIn`
(`PtCapInA`) puts a mapped `PageTable`'s `p'` in `Z.S1` (depth ≥ 1) or `Z.T2`; `JAtZA.pml` puts a `Pml4`'s in `Z.S1`;
`VsRelA.al` / `ExtVsRelA.tal` give `4096 ∣ p'`; `ptBits _ = 12` (`config_ARM_PA_SIZE_BITS_40 = false`). No premise.
-/
import Fl4ProofsA64.P4.AcVsBridge

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

theorem ptBits_normal : ptBits .normalPtT = 12 := by
  simp [ptBits, tableSize, ptTranslationBits, pteBits, wordSizeBits]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

theorem ptCapAligned_of_entry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {sl : CslotPtr} {p : ObjRef} {t : PtType} {asid : Asid} {va : VSpaceRef} (hh : HolderOkA σ sl.1)
    (hc : capsOfState σ sl = some (.archObjectCap (.pageTableCap p t (some (asid, va))))) :
    isAligned p (ptBits t) := by
  obtain ⟨b, hb, hw, he⟩ := slotCapRel X.toJStage3A hh hc
  have V := X.j.1.vs
  have E2 := X.j.1.ext
  have al12 : ∀ q : U64, 4096 ∣ q.val → isAligned (specPtr q) 12 := fun q hq =>
    (Fl4ProofsA64.P3.specPtr_aligned q (n := 12) (by norm_num)).2 (Nat.mod_eq_zero_of_dvd hq)
  have he' := he
  generalize hcA : capAtA (L.mem s) b = c at he'
  cases c with
  | PageTable p0 m0 asid0 va0 =>
    cases m0 with
    | false => cases t <;> simp [CapEqA, absCapA, mapDataA] at he'
    | true =>
      have hcap : capAtA (L.mem s) b = .PageTable p0 true asid0 va0 := hcA
      cases t with
      | normalPtT =>
        have hp : specPtr p0 = p := by simp only [CapEqA] at he'; exact he'.1
        subst hp
        rw [ptBits_normal]
        rcases X.ptCapIn b hb p0 asid0 va0 hcap with ⟨hS, -⟩ | hT
        · exact al12 p0 (V.al p0 hS)
        · exact al12 p0 (E2.tal p0 hT)
      | vsRootPtT => simp [CapEqA, absCapA, mapDataA] at he'
  | Pml4 p0 m0 asid0 =>
    cases m0 with
    | false => cases t <;> simp [CapEqA, absCapA, mapDataA] at he'
    | true =>
      have hcap : capAtA (L.mem s) b = .Pml4 p0 true asid0 := hcA
      cases t with
      | normalPtT => simp [CapEqA, absCapA, mapDataA] at he'
      | vsRootPtT =>
        have hp : specPtr p0 = p := by simp [CapEqA, absCapA, mapDataA] at he'; exact he'.1
        subst hp
        rw [ptBits_vsRoot]
        exact al12 p0 (V.al p0 (X.j.1.pml b hb p0 true asid0 hcap).1)
  | Frame p0 sz r dev m0 ept asid0 va0 => cases ept <;> cases t <;> simp [CapEqA, absCapA, absFrameE] at he'
  | _ => cases t <;> simp [CapEqA, absCapA] at he'

end

end

end Fl4ProofsA64.P4
