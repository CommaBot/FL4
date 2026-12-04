/-
P3 (aarch64, A64-P3 Untyped, full-record post, part A): **which old caps share a region with a new cap**
(`hsr_left`'s input). A cap that is no untyped and is `same_region_as` a physical cap points where it does, unless
both are frames.

* **`utJ5_sraNonUt_utA`**: no cap that is no untyped is `same_region_as` an untyped.
* **`utJ5_hsrLeftA`**: `hsr_left`, from each old cap's placement against the source's region and the new object.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P1.MdbTreeL
import Fl4ProofsA64.P1.MdbSemA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4Proofs.P3 Fl4ProofsA64.P1.W7.R.ST

set_option maxHeartbeats 4000000 in
theorem utJ5_sraNonUtA {a b : capability.Cap} (hut : isUtA a = false) (hp : objects.cap_is_physical b = ok true)
    (h : sraA a b = true) : capability.Cap.ptr a = capability.Cap.ptr b ∨ (isFrA a = true ∧ isFrA b = true) := by
  cases a <;> cases b
  all_goals try (rw [sraA_of_eq (v := false) rfl] at h; exact Bool.noConfusion h)
  all_goals try (exact Bool.noConfusion hut)
  all_goals try (exact Or.inr ⟨rfl, rfl⟩)
  all_goals try (simp [objects.cap_is_physical] at hp; done)
  all_goals
    refine Or.inl ?_
    unfold capability.Cap.ptr
    by_contra ne
    rw [sraA_of_eq (v := false) (by
      unfold objects.same_region_as
      dsimp only
      split_ifs <;> first
        | rfl
        | (subst_vars; exact absurd rfl ne))] at h
    exact Bool.noConfusion h

set_option maxHeartbeats 1000000 in
theorem utJ5_sraNonUt_utA {a : capability.Cap} (hut : isUtA a = false) (p sb fi : U64) (d : Bool) :
    sraA a (.Untyped p sb fi d) = false := by
  apply sraA_of_eq
  cases a <;> first
    | rfl
    | exact Bool.noConfusion hut

/-- **`hsr_left`**: against the new cap `c` an old cap `a` reads as it does against the source untyped `u`. `hU`: an
old untyped's two readings agree (it holds the whole source region, or meets neither: P1 `UtInvA.noov`); `hN`: an old
cap that is no untyped does not share the new object's region. -/
theorem utJ5_hsrLeftA {a c : capability.Cap} {p sb fi : U64} {d : Bool}
    (hU : isUtA a = true → sraA a c = sraA a (.Untyped p sb fi d))
    (hN : isUtA a = false → sraA a c = false) : sraA a c = sraA a (.Untyped p sb fi d) := by
  cases h : isUtA a
  · rw [hN h, utJ5_sraNonUt_utA h]
  · exact hU h

end Fl4ProofsA64.P3
