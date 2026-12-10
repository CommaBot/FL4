import Fl4ProofsA64.P1.S1aActUtGrow
import Fl4ProofsA64.P1.S1aR2RetypeFrame

/-!
P1 (aarch64, Wave 32 slot 4, heap growth step 2): **`Ty` over a Retype: the `VsR` words are kept.**

* **`untyped.decode.vsKeep`**: `untyped::decode` of an `Untyped` cap keeps every `VsR kb Pt` word (`VsKeep`), given that every table word is
  owned (`hown`: `S1aRetypeWordOwner`, a live range-keyed cap or a kernel table holds its object: the reset cannot drop it). The `AsW` words lie
  in the state block, off the source's region (`R.stz`). `hown` is a case fact over the start state, **not discharged here**: it is not a
  field of `S1aR2`, which only gives `Pp, Tb, Gran Te ⊆ Pt`, `PtCap`, `kernelTables`, `highRoots` (module `S1aActUtGrowTy` header lists the blocks).
* **`DelIn.ty_of_vsKeep`**: `Ty` at the end from `TyK` (`DelIn.tyk`) and `VsKeep`.

**Design note.** `hown` cannot be a chain invariant: deleting the last cap to a table leaves the object in the heap and the table in the ghost set `Pt`
(not owned), and a childless RAM retype resets (drops) the dead objects of its region. `S1aRtIn.r2` handles that by **shrinking** the ghost
footprint (`s1aRtPt = PtOffR Pt lo hi ∪ new`). The abstract `TyK st kb Pt Ty` is monotone only under growth (`Pt ⊆ Pt'`), so for a retype that drops
tables the exit state needs `Ty'`, `DelIn.tyk`/`fin` at the shrunken `Pt'`, i.e. concrete lemmas for the `VsTyR`/`S2TyR` form, not a transport of the
abstract fields. `vsKeep` serves the case where nothing is dropped (no reset, or every `Pt` table owned).

Named premise (a hypothesis of `vsKeep`, tagged [S]): `hown`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {A : Type _} {ar : machine.Arch A} {H : Heap} {Cs OS Pt Kt : Set U64} {s : S} {ia ie : Nat}
  {slot p sb fi : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  {U Ac Sg Scs Vc Ub : Set U64} {Z : U64 → Nat}

set_option maxHeartbeats 4000000 in
/-- **A Retype keeps every `VsR` word** (module docstring; [S] `hown`). -/
theorem untyped.decode.vsKeep (total : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (masks : A64FrameMasks st s)
    (vr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s) Pt) (sep : S1aKtUt st OS Kt s)
    (hown : ∀ b, PtW Pt b → S1aRetypeWordOwner st H OS Kt s b)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      VsKeep st (L.ksb s) Pt s s' ⦄ := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  have hks : dev = false → (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val := fun hd => by
    subst hd
    exact (R.stz.2.2 slot R.src p sb fi R.cap).2
  have hkw := B.ly.ksw
  let X : Set U64 := {b | AsW (L.ksb s) b}
  have asv : ∀ b, AsW (L.ksb s) b → (L.ksb s).val + 772352 ≤ b.val ∧ b.val < (L.ksb s).val + 773376 := by
    rintro b ⟨o, o1, o2, -, rfl⟩
    have : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
      rw [wa_val, Nat.mod_eq_of_lt (by omega)]
    omega
  refine WP.spec_mono (WP.spec_and
    (untyped.decode.keepOwnedVsWords total D P B cap masks vr sep a lbl len buf)
    (untyped.decode.keepVsWords total D P B cap masks vr (X := X) (fun b hb => Or.inr hb) ?_ ?_ a lbl len buf))
    ?_
  · intro ram b hb touch
    have := asv b hb
    rcases hks ram with g | g <;> omega
  · intro ram childless b hb touch
    have := asv b hb
    have pos := Nat.two_pow_pos sb.val
    rcases hks ram with g | g <;> omega
  · rintro ⟨x, s', a'⟩ ⟨keep1, keep2⟩ b hb
    rcases hb with hpt | has
    · exact keep1 b (Or.inl hpt) (hown b hpt)
    · exact keep2 b has

/-- **`Ty` at the end of a step keeping every `VsR` word** (`TyK`). -/
theorem DelIn.ty_of_vsKeep {K : capability.Cap → Prop} {Ty : S → Prop} {Vc Uq : Set U64} {q : S}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hk : VsKeep st (L.ksb s) Pt s q) (hty : Ty s) : Ty q :=
  I.tyk s q hty hk

end Fl4ProofsA64.P1.W7.R.ST
