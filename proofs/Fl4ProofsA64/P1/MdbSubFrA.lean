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

theorem frameBits_exA (sz : capability.FrameSize) : ∃ bits, sz.bits = ok bits := by
  cases sz <;> exact ⟨_, rfl⟩

theorem isFrA_ex {c : capability.Cap} (h : isFrA c = true) :
    ∃ p sz r d m e a v, c = .Frame p sz r d m e a v := by
  cases c <;> simp [isFrA] at h
  exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- **A frame cap is `same_region_as` `b` iff `b` is a (non-wrapping) frame cap inside its range.** -/
theorem sraA_frame_iff {a b : capability.Cap} (ha : isFrA a = true) :
    sraA a b = true ↔ isFrA b = true ∧ WithinA b a ∧ baseA b ≤ topA b := by
  obtain ⟨p1, s1, r1, d1, m1, e1, a1, v1, rfl⟩ := isFrA_ex ha
  by_cases hb : isFrA b = true
  · obtain ⟨p2, s2, r2, d2, m2, e2, a2, v2, rfl⟩ := isFrA_ex hb
    obtain ⟨c1, hc1⟩ := frameBits_exA s1
    obtain ⟨c2, hc2⟩ := frameBits_exA s2
    rw [sraA_frame_frame hc1 hc2]
    have f1 := frA_size (ptr := p1) (rights := r1) (x3 := a1) (x4 := v1) (dv := d1) (x1 := m1) (x2 := e1) hc1
    have f2 := frA_size (ptr := p2) (rights := r2) (x3 := a2) (x4 := v2) (dv := d2) (x1 := m2) (x2 := e2) hc2
    simp only [WithinA, baseA, topA, f1.1, f2.1, f1.2.1, f2.2.1, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨hb, ⟨h1, h2⟩, h3⟩
    · rintro ⟨-, ⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · have hb' : isFrA b = false := by simpa using hb
    rw [sraA_frame_nonfr (a := .Frame p1 s1 r1 d1 m1 e1 a1 v1) rfl hb']
    simp [hb]

/-- **An untyped cap is `same_region_as` `b` iff `b` is physical and a (non-wrapping) range inside its own.** -/
theorem sraA_ut_iff (p b i : U64) (d : Bool) (c : capability.Cap) :
    sraA (.Untyped p b i d) c = true ↔ physA c = true ∧ WithinA c (.Untyped p b i d) ∧ baseA c ≤ topA c := by
  rw [sraA_ut]
  simp only [WithinA, baseA, topA, ptrA_ut, sizeA_ut, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; exact ⟨h0, ⟨h1, h2⟩, h3⟩
  · rintro ⟨h0, ⟨h1, h2⟩, h3⟩; exact ⟨h0, h1, h2, h3⟩

/-- **A cap that is neither a frame nor an untyped sees no frame cap** (re-statement for the case split). -/
theorem sraA_kind {u b : capability.Cap} (hb : isFrA b = true) :
    isUtA u = false → isFrA u = false → sraA u b = false := fun hu hf => sraA_nonfr_frame hu hf hb

/-- **A cap `u` seeing the alias `c` sees the large frame `src`, and conversely, when `u` is disjoint from or
contains `src`** (x86 `InsFCtx.k2`'s core). -/
theorem sraA_sub_eq {u src c : capability.Cap} (hsF : isFrA src = true) (hcF : isFrA c = true)
    (hsr : baseA src ≤ topA src) (hcr : baseA c ≤ topA c) (hcin : WithinA c src)
    (hno : physA u = true → DisjA u src ∨ WithinA src u) : sraA u c = sraA u src := by
  by_cases hU : isUtA u = true
  · obtain ⟨p, b, i, d, rfl⟩ : ∃ p b i d, u = .Untyped p b i d := by
      cases u <;> simp [isUtA] at hU
      exact ⟨_, _, _, _, rfl⟩
    apply Bool.eq_iff_iff.2
    rw [sraA_ut_iff, sraA_ut_iff]
    have hphc := (isFrA_phys hcF).1
    have hphs := (isFrA_phys hsF).1
    rcases hno (physA_ut _ _ _ _) with hd | hw
    · unfold DisjA at hd; unfold WithinA at hcin
      constructor
      · rintro ⟨-, ⟨h1, h2⟩, h3⟩; omega
      · rintro ⟨-, ⟨h1, h2⟩, h3⟩; omega
    · unfold WithinA at hw hcin
      exact ⟨fun _ => ⟨hphs, hw, hsr⟩, fun _ => ⟨hphc, ⟨by omega, by omega⟩, hcr⟩⟩
  · have hU' : isUtA u = false := by simpa using hU
    by_cases hF : isFrA u = true
    · apply Bool.eq_iff_iff.2
      rw [sraA_frame_iff hF, sraA_frame_iff hF]
      rcases hno (isFrA_phys hF).1 with hd | hw
      · unfold DisjA at hd; unfold WithinA at hcin
        constructor
        · rintro ⟨-, ⟨h1, h2⟩, h3⟩; omega
        · rintro ⟨-, ⟨h1, h2⟩, h3⟩; omega
      · unfold WithinA at hw hcin
        exact ⟨fun _ => ⟨hsF, hw, hsr⟩, fun _ => ⟨hcF, ⟨by omega, by omega⟩, hcr⟩⟩
    · have hF' : isFrA u = false := by simpa using hF
      rw [sraA_nonfr_frame hU' hF' hcF, sraA_nonfr_frame hU' hF' hsF]

end ST
end R
end W7

end

end Fl4ProofsA64.P1
