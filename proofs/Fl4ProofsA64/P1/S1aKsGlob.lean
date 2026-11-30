/-
P1 (aarch64, gen 135): **finding: `BXI` at `H.omega` and `HeapKsOff` contradict** (stop-first, before the gen-135
ruling's option (a) for gen 134's `vrOK_heapKsOff_false`).

`BXI`'s `SgOK.ksΩ` (also `SCsOK.ksΩ`) puts every kernel-global word `kb + o` (`o < 223488`, aligned) into `Ω`. At
`Ω := H.omega` (the decode's `DecPre.bxi`, `JV`, S1b's `EntryInvA.bxi`) such a word is an aligned word inside a heap
object (`Heap.omega`), which `HeapKsOff H kb` (gen 132's ruled `PlaceA.ks`: no heap object meets `[kb, kb + 788736)`)
forbids; the word at offset 0 already gives the contradiction. So widening `VrOK` to `H.omega ∪ AsW kb` (option (a))
leaves every lemma taking `BXI … H.omega …` (or `DecPre … H.omega …`) together with `HeapKsOff` vacuous.

* **`bxi_heapKsOff_false`**, **`DecPre.heapKsOff_false`**.

Named premises: none. Case facts: none new (S1aPlace's `HeapKsOff`).
-/
import Fl4ProofsA64.P1.S1aUser
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}

namespace W7
namespace R
namespace ST

/-- (gen 135 finding) **`BXI` over `H.omega` and `HeapKsOff` cannot both hold** (module docstring): the global word at
offset 0 of the state block is an `Ω` word (`SgOK.ksΩ`), hence inside a heap object. -/
theorem bxi_heapKsOff_false {T Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {s : S}
    (hB : BXI st T Cs H.omega H Sg Rp Scs Nt Z Ac s) (hks : HeapKsOff H (L.ksb s)) : False := by
  obtain ⟨-, p, k, hp, -, hin⟩ := hB.2.2.2.1.ksΩ 0#u64 (by simp) (by simp)
  have hv : (core.num.U64.wrapping_add (L.ksb s) 0#u64).val = (L.ksb s).val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]
  obtain ⟨i1, i2⟩ := hin
  rw [hv] at i1 i2
  rcases hks p k hp with h | h <;> omega

/-- (gen 135 finding) **The decode's entry record at `H.omega` contradicts `HeapKsOff`**. -/
theorem DecPre.heapKsOff_false {T Cs Sg Rp Scs Nt U Ac : Set U64} {Z : U64 → Nat} {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (D : DecPre st T Cs H.omega H Sg Rp Scs Nt Z U Ac s cap extra)
    (hks : HeapKsOff H (L.ksb s)) : False :=
  bxi_heapKsOff_false D.bxi hks

end ST
end R
end W7

end

end Fl4ProofsA64.P1
