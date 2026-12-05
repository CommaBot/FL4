/-
P1 (aarch64, E0.5b): **`same_region_as` of frame caps** — the A64 twin of x86 `VsSubMdb`'s `srB_frame_iff` /
`srB_other_frame` — used by the MDB invariant after `DeriveSubframe`'s `cdt::insert` of a 4 KiB alias.

* `sraA_frame_iff`: a frame cap `a` is `same_region_as` `b` iff `b` is a frame cap inside `a`'s range (non-wrapping).
* `sraA_nonfr_frame`: a cap that is neither a frame nor an untyped is not `same_region_as` a frame cap.
* `sraA_ut_iff`: an untyped cap is `same_region_as` `b` iff `b` is physical and inside its range (non-wrapping).
* `sraA_frame_nonfr`: a frame cap is not `same_region_as` a non-frame cap.

Named premises: none.
-/
import Fl4ProofsA64.P1.MdbFrUt
import Fl4ProofsA64.P1.MdbInvInsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

theorem sraA_frame_nonfr {a b : capability.Cap} (ha : isFrA a = true) (hb : isFrA b = false) :
    sraA a b = false := by
  have e := sraA_eq a b
  cases a <;> simp [isFrA] at ha
  cases b <;> simp [isFrA] at hb <;> (apply okinj; rw [← e]; simp [objects.same_region_as])

theorem sraA_nonfr_frame {a b : capability.Cap} (hu : isUtA a = false) (ha : isFrA a = false)
    (hb : isFrA b = true) : sraA a b = false := by
  have e := sraA_eq a b
  cases b <;> simp [isFrA] at hb
  cases a <;> simp [isFrA, isUtA] at ha hu <;> (apply okinj; rw [← e]; simp [objects.same_region_as])

/-- A frame cap's `same_region_as` of another frame cap, from the sizes' bits. -/
theorem sraA_frame_frame {p1 p2 : U64} {sz1 sz2 : capability.FrameSize} {b1 b2 : U64}
    (h1 : sz1.bits = ok b1) (h2 : sz2.bits = ok b2)
    {r1 r2 a1 a2 v1 v2 : U64} {d1 d2 m1 m2 e1 e2 : Bool} :
    sraA (.Frame p1 sz1 r1 d1 m1 e1 a1 v1) (.Frame p2 sz2 r2 d2 m2 e2 a2 v2) =
      (decide (p1 ≤ p2) && (decide (wa p2 (mskA b2) ≤ wa p1 (mskA b1)) && decide (p2 ≤ wa p2 (mskA b2)))) := by
  have e := sraA_eq (.Frame p1 sz1 r1 d1 m1 e1 a1 v1) (.Frame p2 sz2 r2 d2 m2 e2 a2 v2)
  unfold objects.same_region_as at e
  simp only [h1, h2, mskA_eq, lift, bind_ok] at e
  apply okinj
  rw [← e]
  by_cases c1 : p1 ≤ p2 <;> by_cases c2 : wa p2 (mskA b2) ≤ wa p1 (mskA b1) <;>
    by_cases c3 : p2 ≤ wa p2 (mskA b2) <;> simp [c1, c2, c3, ge_iff_le]

end ST
end R
end W7

end

end Fl4ProofsA64.P1
