/-
P3 (AArch64, merge line, D8 step 5 (ii)): **the record's Stage-1 typing from the final-state J7**. An arm that changes
which tables are reachable (ASIDPool Assign installs a root) cannot keep the record's tables `Tb` / depths `Lv`. Option
A already takes J7 at the final state as an arm hypothesis, and its `S1aR2.core.stage1` is a narrowed typing there. So
the record's new tables are that typing's, joined with the relation's Stage-1 tables `Z.S1` (which the record must
contain); the added tables are unreachable or already typed, and the placement `UtVsOkA` is J7's `VrOK`.

* `VsTyR.unionTblA`: a narrowed typing still holds with more tables.
* **`vsPost_of_j7A`**: from J7 at `s` and the installed ASID-table entries lying in `Pp`: some `T`, `L` with the
  record's typing at `S1 ∪ T` and `L`, and `UtVsOkA` there.
* **`vsPostB_of_j7A`** (12′ Part 2): the same `T`, `L`, and every pinned tracked buffer is off the typed VSpace words.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3J7A
import Fl4ProofsA64.P3.Stage3D1bA
import Fl4ProofsA64.P3.Stage3VsZeroA
import Fl4ProofsA64.P3.Stage3MapUnmA
import Fl4ProofsA64.P1.S1aR2MapReach
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A narrowed typing holds with more tables: the added ones matter only when reachable, and every reachable table is
already one of the typing's. -/
theorem VsTyR.unionTblA {s : S} {Pp Tb S1 : Set U64} {Lv : U64 → Nat}
    (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) :
    VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ (S1 ∪ Tb) Lv s := by
  refine ⟨h.tbl, fun p hp o ho h8 hne => ?_, fun p _ hr hl o ho h8 h3 => ?_⟩
  · obtain ⟨a, b⟩ := h.pool p hp o ho h8 hne
    exact ⟨fun e => ⟨Or.inr (a e).1, (a e).2⟩, fun e => ⟨Or.inr (b e).1, (b e).2⟩⟩
  · obtain ⟨c, d⟩ := h.desc p (VsTyR.reachableMember h hr) hr hl o ho h8 h3
    exact ⟨Or.inr c, d⟩

/-- **The record's typing and placement from J7, with the tracked buffers off the new typed words** (12′ Part 2): a
buffer pinned in a live frame is a word of J7's user-frame set `Ub` (`FrUb`), which the placed VSpace words miss
(`VrOK.ub`). -/
theorem vsPostB_of_j7A {A : Type} {ar : machine.Arch A} {nA : U64} {Z : XSetsA} {H : Heap} {OS Pp S1 : Set U64}
    {s : S} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (hj7 : J7A st (J7R2A st ar nA) Z H OS s σ m)
    (htbl : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 → L.mem s (wa (L.ksb s) o) ≠ 0#u64 →
      L.mem s (wa (L.ksb s) o) ∈ Pp) :
    ∃ (T : Set U64) (Lv : U64 → Nat), VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ (S1 ∪ T) Lv s ∧
      UtVsOkA st H OS Z.V Pp (S1 ∪ T) Lv s ∧
      ∀ (Tc : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)), (∀ bp ∈ Bf, BufPinA st Tc OS s bp.1) →
        ∀ b, Fl4ProofsA64.P3.Endp.BufW Bf b → ¬ VsR (L.ksb s) (utVsPtA st Pp (S1 ∪ T) Lv s) b := by
  obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, -, -, frub, -, -, R⟩ := hj7
  obtain ⟨PpJ, TbJ, Hr, Te, Kt, LvJ, Re, bits, R2, -, -⟩ := R
  have h1 := R2.core.stage1
  have eP : PoolSet st Pp s = PoolSet st PpJ s := by
    ext p
    constructor
    · rintro ⟨-, o, a, b, c, d, e⟩
      have := h1.tbl o a b c (by rw [d]; exact e)
      rw [d] at this
      exact ⟨this.1, o, a, b, c, d, e⟩
    · rintro ⟨-, o, a, b, c, d, e⟩
      have := htbl o a b c (by rw [d]; exact e)
      rw [d] at this
      exact ⟨this, o, a, b, c, d, e⟩
  have h1' : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ TbJ LvJ s := by rw [eP]; exact h1
  have sub : ∀ p ∈ utVsPtA st Pp (S1 ∪ TbJ) LvJ s, p ∈ Pt := by
    rintro p (hp | ⟨-, hr⟩)
    · rw [eP] at hp
      exact R2.place.pools hp
    · exact R2.place.tables (VsTyR.reachableMember h1' hr)
  refine ⟨TbJ, LvJ, VsTyR.unionTblA h1',
    VrOK.monoPtA (VrOK.ofUb vr fun b hb => (Set.notMem_empty b hb).elim) sub, fun T Bf pin b hb hv => ?_⟩
  obtain ⟨bp, hbp, k, hk, rfl⟩ := hb
  exact (VrOK.monoPtA vr sub).ub _ hv ((pin bp hbp).ubA frub hk)

/-- **The record's typing and placement from J7** (module docstring). -/
theorem vsPost_of_j7A {A : Type} {ar : machine.Arch A} {nA : U64} {Z : XSetsA} {H : Heap} {OS Pp S1 : Set U64}
    {s : S} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (hj7 : J7A st (J7R2A st ar nA) Z H OS s σ m)
    (htbl : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 → L.mem s (wa (L.ksb s) o) ≠ 0#u64 →
      L.mem s (wa (L.ksb s) o) ∈ Pp) :
    ∃ (T : Set U64) (Lv : U64 → Nat), VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ (S1 ∪ T) Lv s ∧
      UtVsOkA st H OS Z.V Pp (S1 ∪ T) Lv s := by
  obtain ⟨T, Lv, a, b, -⟩ := vsPostB_of_j7A (S1 := S1) hj7 htbl
  exact ⟨T, Lv, a, b⟩

end

end

end Fl4ProofsA64.P3
