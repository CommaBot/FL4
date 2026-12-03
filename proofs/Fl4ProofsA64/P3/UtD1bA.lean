/-
P3 (aarch64, A64-P3 Untyped): **the record's `vsOk` gives the reset's `hvs`** (the clause shapes are in
`P3/Stage3D1bA`).

* `utHvs_ofA`: with `UtVsOkA`, no reachable VSpace word or ASID-table word is a word of a slot of `OS`.

No named premise.
-/
import Fl4ProofsA64.P3.Stage3D1bA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {OS V Pp Tb : Set U64} {Lv : U64 → Nat} {s : S}

/-- **`hvs`** from the placement clause. -/
theorem utHvs_ofA (h : UtVsOkA st H OS V Pp Tb Lv s) {x : U64} (hx : x ∈ OS) (hfit : x.val + 32 ≤ 2 ^ 64) :
    ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ x ∧ b ≠ wa x 8#u64 := by
  intro b hb
  have e8 : (wa x 8#u64).val = x.val + 8 := by
    rw [wa_valP, show (8#u64 : U64).val = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨h.al b hb, fun e => h.os b hb ?_, fun e => h.os b hb ?_⟩
  · exact ⟨x, hx, by rw [e], by rw [e]; omega⟩
  · exact ⟨x, hx, by rw [e, e8]; omega, by rw [e, e8]; omega⟩

end

end Fl4ProofsA64.P3
