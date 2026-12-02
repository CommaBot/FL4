/-
P1 (aarch64, A64-S1A): Table capability metadata through capability transformers.
Named premises: none.
-/
import Fl4ProofsA64.P1.MdbCnArmQ
import Fl4ProofsA64.P1.S1aVsUnm

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

/-- The capability kinds used as roots or child tables in R2. -/
def R2TableCap : capability.Cap → Prop
  | .PageTable .. | .Pml4 .. | .HighVSpace .. | .Ept .. => True
  | _ => False

/-- The transformer preserves all fields of a table capability. -/
def R2TableFields (after before : capability.Cap) : Prop :=
  R2TableCap before → after = before

theorem R2TableFields.refl (c : capability.Cap) : R2TableFields c c := fun _ => rfl

theorem R2TableFields.trans {a b c : capability.Cap}
    (ab : R2TableFields a b) (bc : R2TableFields b c) : R2TableFields a c := by
  intro hc
  have e := bc hc
  exact (ab (e.symm ▸ hc)).trans e

theorem R2TableFields.iff_eq {after before c : capability.Cap} (fields : R2TableFields after before)
    (fe : FE after before) (hc : R2TableCap c) : after = c ↔ before = c := by
  constructor
  · intro eq
    subst c
    have nz : kindA after ≠ 0 := by cases after <;> simp_all [R2TableCap, kindA]
    have eq := fe.kind nz
    have hb : R2TableCap before := by
      cases after <;> try contradiction
      all_goals cases before <;> simp_all [R2TableCap, kindA]
    exact (fields hb).symm
  · intro eq
    subst c
    exact fields hc

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

theorem capability.mask_cap_rights.r2TableFields (rights : capability.Rights) (c : capability.Cap) :
    capability.mask_cap_rights rights c ⦃ d => R2TableFields d c ⦄ := by
  have fallback (hc : ¬ R2TableCap c) :
      capability.mask_cap_rights rights c ⦃ d => R2TableFields d c ⦄ :=
    WP.spec_mono (P0.capability.mask_cap_rights.p0 rights c) fun _ _ h => (hc h).elim
  cases c <;> first
    | solve | apply fallback; simp [R2TableCap]
    | simp only [capability.mask_cap_rights]
      exact (WP.spec_ok _).2 (R2TableFields.refl _)

theorem objects.update_cap_data.r2TableFields (preserve : Bool) (data : U64) (c : capability.Cap) :
    objects.update_cap_data preserve data c ⦃ d => R2TableFields d c ⦄ := by
  have fallback (hc : ¬ R2TableCap c) :
      objects.update_cap_data preserve data c ⦃ d => R2TableFields d c ⦄ :=
    WP.spec_mono (P0.objects.update_cap_data.p0 preserve data c) fun _ _ h => (hc h).elim
  cases c <;> first
    | solve | apply fallback; simp [R2TableCap]
    | simp only [objects.update_cap_data]
      exact (WP.spec_ok _).2 (R2TableFields.refl _)

theorem objects.derive_cap.r2TableFields (s : S) (slot : U64) (c : capability.Cap) :
    objects.derive_cap st s slot c ⦃ r => ∀ d, r = .Ok d → R2TableFields d c ⦄ := by
  have fallback (hc : ¬ R2TableCap c) :
      objects.derive_cap st s slot c ⦃ r => ∀ d, r = .Ok d → R2TableFields d c ⦄ :=
    WP.spec_mono (P0.objects.derive_cap.p0 st s slot c L.total) fun _ _ _ _ h => (hc h).elim
  cases c <;> first
    | solve | apply fallback; simp [R2TableCap]
    | simp only [objects.derive_cap]
      split
      · exact (WP.spec_ok _).2 fun _ e => by cases e; exact R2TableFields.refl _
      · try simp only [error.illegal]
        exact (WP.spec_ok _).2 fun _ e => by cases e

/-- Copying or minting a table cap retains its mapped flag, ASID and address. -/
theorem cnode.copied_cap.r2TableFields (s : S) (lbl len buf src : U64) (c : capability.Cap) :
    cnode.copied_cap st s lbl len buf src c ⦃ r => ∀ nc, r = .Ok (nc, false) → R2TableFields nc c ⦄ :=
  cnode.copied_cap.uaG (R := R2TableFields) R2TableFields.trans capability.mask_cap_rights.r2TableFields
    objects.update_cap_data.r2TableFields (objects.derive_cap.r2TableFields (st := st)) s lbl len buf src c

/-- Moving or mutating a table cap retains its mapped flag, ASID and address. -/
theorem cnode.copied_cap.r2TableFieldsMove (s : S) (lbl len buf src : U64) (c : capability.Cap)
    (hl : lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate) :
    cnode.copied_cap st s lbl len buf src c ⦃ r => ∀ nc b, r = .Ok (nc, b) → R2TableFields nc c ⦄ :=
  cnode.copied_cap.uaMG (R := R2TableFields) R2TableFields.refl objects.update_cap_data.r2TableFields
    s lbl len buf src c hl

end Fl4ProofsA64.P1.W7.R.ST
