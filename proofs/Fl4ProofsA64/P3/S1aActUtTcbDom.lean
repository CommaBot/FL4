import Fl4ProofsA64.P3.UtRtTcbWordsA

/-!
P3 (aarch64, Wave 36 slot 5 for slot 1): **a retype of one TCB leaves its `DOMAIN` word equal to the current domain** (`utRetype_tcbDomain`).

`UtRtTcbWordsA.utRetype_tcbWordsA` (A64-P3 W5) proves, for a non-reset RAM retype of TCBs from `CrtP`, that the words `3432` (the domain), `3664`, `3672` of every new TCB are zero, from the premise that the kernel
state's `CUR_DOMAIN` word (`ksb + 8`) is zero (`hks0`) and the usual placement facts. For a one-object window this is: **`t + 3432` holds the `CUR_DOMAIN` word of the start state** (which is `0`).
Premises: those of `utRetype_tcbWordsA` (unchanged, plus `win = 1`). No [S]/[J]/[W]. Not covered: more than one object, a reset. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The new TCB's `DOMAIN` word is the current domain** (module docstring). -/
theorem utRetype_tcbDomain (hA : P0.ArchTotal ar) {H1 : Heap} {Cs Sg OS1 : Set U64} {s1 : S}
    {slot p sb fi1 : U64} {aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win) {G : List (List U64)}
    {par : U64 → Option U64} (hT : TreeA st OS1 G par s1) (hn1 : nt.val = 1) (hal4 : aligned.val % 4096 = 0)
    (hb0 : 0 < aligned.val) (hwin : win.val = 1)
    (hks0 : L.mem s1 (wa (L.ksb s1) 8#u64) = 0#u64)
    (hks8 : (L.ksb s1).val % 8 = 0) (hksw : (L.ksb s1).val + 16 ≤ 2 ^ 64)
    (hksF : (L.ksb s1).val + 8 < p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s1).val + 8)
    (hkso : ¬ InOS OS1 (wa (L.ksb s1) 8#u64))
    (hkT : ∀ y, H1 y = some .tcb → (L.ksb s1).val + 8 < y.val ∨ y.val + 4096 ≤ (L.ksb s1).val + 8) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win false ⦃ r =>
      L.mem r.2.1 (wa aligned 3432#u64) = L.mem s1 (wa (L.ksb s1) 8#u64) ⦄ := by
  have b0 : bjA aligned (zA nt.val us) 0 = aligned :=
    UScalar.eq_of_val_eq (by
      have := UScalar.hBounds aligned
      rw [bjA_val (by simp [U64.size_def, U64.numBits] at this ⊢; omega)]; simp)
  refine WP.spec_mono (utRetype_tcbWordsA (ar := ar) hA C hT hn1 hal4 hb0 hks0 hks8 hksw hksF hkso hkT a1) ?_
  intro r h
  have := h 0 (by omega) 3432#u64 (Or.inl rfl)
  rw [b0] at this
  rw [this, hks0]

end

end

end Fl4ProofsA64.P3
