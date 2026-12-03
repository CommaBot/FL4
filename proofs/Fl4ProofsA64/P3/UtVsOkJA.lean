/-
P3 (aarch64, A64-P3 Untyped): **the record's `vsOk` follows from J7 and the narrowed typing.**

The pools and tables reachable under the record's typing are pages of J7's `Pt`: J7's `S1aR2` types the same installed
pools, and by induction along the walk the two typings give each reachable table the same level. So J7's placement of
`Pt` places them. Steps that re-establish J7 (the drops) get `vsOk` from this.

* `utVsPt_subR2A`: `utVsPtA ⊆ Pt`.
* **`utVsOk_of_J7A`**.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.Stage3J7A
import Fl4ProofsA64.P3.Stage3D1bA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {ar : machine.Arch A}
variable {H : Heap} {OS Pt Pp7 Tb7 Hr Te Kt Pp Tb : Set U64} {Lv7 Re bits Lv : U64 → Nat} {n : U64} {s : S}

theorem utVsPt_subR2A (R : S1aR2 st H OS Pt Pp7 Tb7 Hr Te Kt Lv7 Re bits n s)
    (vs : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) : utVsPtA st Pp Tb Lv s ⊆ Pt := by
  have v7 := R.core.stage1
  have pools : PoolSet st Pp s ⊆ PoolSet st Pp7 s := by
    rintro p ⟨-, o, h1, h2, h8, hm, hn⟩
    have h := v7.tbl o h1 h2 h8 (hm ▸ hn)
    rwa [hm] at h
  have walk : ∀ p, VsReach st (PoolSet st Pp s) ∅ Lv s p →
      p ∈ Tb ∧ p ∈ Tb7 ∧ Lv7 p = Lv p ∧ VsReach st (PoolSet st Pp7 s) ∅ Lv7 s p := by
    intro p hr
    induction hr with
    | hr hR => exact absurd hR (Set.notMem_empty _)
    | @root0 q o hq ho h8 hne h0 =>
      have a := (vs.pool q hq o ho h8 hne).1 h0
      have b := (v7.pool q (pools hq) o ho h8 hne).1 h0
      exact ⟨a.1, b.1, b.2.trans a.2.symm, .root0 (pools hq) ho h8 hne h0⟩
    | @root2 q o hq ho h8 h2 =>
      have hne : L.mem s (wa q o) ≠ 0#u64 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
      have a := (vs.pool q hq o ho h8 hne).2 h2
      have b := (v7.pool q (pools hq) o ho h8 hne).2 h2
      exact ⟨a.1, b.1, b.2.trans a.2.symm, .root2 (pools hq) ho h8 h2⟩
    | @step q o hq hl ho h8 h3 ih =>
      obtain ⟨hT, hT7, hlv, hr7⟩ := ih
      have a := vs.desc q hT hq hl o ho h8 h3
      have hl7 : Lv7 q < 3 := by omega
      have b := v7.desc q hT7 hr7 hl7 o ho h8 h3
      exact ⟨a.1, b.1, by rw [b.2, a.2, hlv], .step hr7 hl7 ho h8 h3⟩
  rintro p (h | h)
  · exact R.place.pools (pools h)
  · exact R.place.tables (walk p h.2).2.1

/-- **`vsOk` from J7 and the narrowed typing** (module docstring). -/
theorem utVsOk_of_J7A {Z : XSetsA} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {nA : U64}
    (h : J7A st (J7R2A st ar nA) Z H OS s σ m) (vs : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) :
    UtVsOkA st H OS Z.V Pp Tb Lv s := by
  obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, -, -, -, -, -, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, r2, -⟩ := h
  exact vrOK_monoPtA vr (utVsPt_subR2A r2 vs)

end Fl4ProofsA64.P3
