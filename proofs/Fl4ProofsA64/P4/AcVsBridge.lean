/-
P4 (DESIGN.md §9), S4b, AArch64: **`JStage3EntryA ⇒ RootAlignedA`** (the [J-align] premise of S4a, discharged).

`RootAlignedA σ`: every non-Ext root an installed ASID pool names is aligned to `ptBits .vsRootPtT = 12`
(`config_ARM_PA_SIZE_BITS_40 = false`). From `VsRelA` (`table`, `tmem`, `pool`, `kind`, `al`) and the Stage-2 / high-window
records (`Stage2CoreA.obj`, `HighVSpaceCoreA.obj`: a root tagged 1 / 2 is an Ext object). No premise.
-/
import Fl4ProofsA64.P4.AcInvUtA
import Fl4ProofsA64.P4.AcVsAsid

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

theorem ptBits_vsRoot : ptBits .vsRootPtT = 12 := by
  simp [ptBits, tableSize, ptTranslationBits, pteBits, wordSizeBits, config_ARM_PA_SIZE_BITS_40]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

theorem rootAligned_of_j
    (X : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) : RootAlignedA σ := by
  intro hi pl ko r htab hk hpe hnx
  have V := X.j.1.vs
  let i : U64 := ⟨BitVec.ofNat 64 hi.toNat⟩
  have hival : i.val = hi.toNat := by
    show (BitVec.ofNat 64 hi.toNat).toNat = hi.toNat
    rw [BitVec.toNat_ofNat]
    have h128 : hi.toNat < 128 := hi.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hlt : i.val < 128 := by rw [hival]; exact hi.isLt
  have e7 : BitVec.ofNat 7 i.val = hi := by rw [hival]; simp
  have ht := V.table i hlt
  rw [e7, htab] at ht
  have hw0 : L.mem s (atAF (L.ksb s) i) ≠ 0#u64 ∧ specPtr (L.mem s (atAF (L.ksb s) i)) = pl := by
    unfold optPtrA at ht
    split at ht
    · cases ht
    · rename_i hne
      exact ⟨hne, (Option.some.inj ht).symm⟩
  have hPp := V.tmem i hlt hw0.1
  obtain ⟨f, hkf, hact⟩ := V.pool _ hPp
  rw [hw0.2, hk] at hkf
  have hko : ko = .archObj (.asidPool f) := Option.some.inj hkf
  subst hko
  obtain ⟨lo', hlo'⟩ := hpe
  let lo : U64 := ⟨BitVec.ofNat 64 lo'.toNat⟩
  have hlov : lo.val = lo'.toNat := by
    show (BitVec.ofNat 64 lo'.toNat).toNat = lo'.toNat
    rw [BitVec.toNat_ofNat]
    have h512 : lo'.toNat < 512 := lo'.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hlo512 : lo.val < 512 := by rw [hlov]; exact lo'.isLt
  have hactive : ActivePoolA (L.mem s) (L.ksb s) (L.mem s (atAF (L.ksb s) i)) := ⟨hw0.1, i, hlt, rfl⟩
  have hf := hact hactive lo hlo512
  have elo : BitVec.ofNat 9 lo.val = lo' := by rw [hlov]; simp
  rw [elo, hlo'] at hf
  have hkind := V.kind _ hPp hactive lo hlo512
  generalize L.mem s (peAF (L.mem s (atAF (L.ksb s) i)) lo) = w' at hf hkind
  unfold poolEntA at hf
  split at hf
  · cases hf
  · rename_i hne
    have hr : r = specPtr (untagA w') := by
      have := Option.some.inj hf
      cases this
      rfl
    subst hr
    rcases hkind with h0 | ⟨ht0, hT, -⟩ | ⟨ht1, hx⟩ | ⟨ht2, hy⟩
    · exact absurd h0 hne
    · have hal := V.al _ hT
      rw [ptBits_vsRoot]
      exact (Fl4ProofsA64.P3.specPtr_aligned (untagA w') (n := 12) (by norm_num)).2 (by omega)
    · obtain ⟨es, hes⟩ := X.j.2.2.1.obj _ hx
      exact absurd hes (hnx _)
    · obtain ⟨l1, hl1⟩ := X.j.2.2.2.obj _ hy
      exact absurd hl1 (hnx _)

theorem rootAligned_of_entry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) : RootAlignedA σ :=
  rootAligned_of_j X.toJStage3A

end

end

end Fl4ProofsA64.P4
