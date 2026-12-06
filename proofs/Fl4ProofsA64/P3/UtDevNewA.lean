/-
P3 (AArch64, Stage 6 `dev`, D2): **fresh device caps** and the cap-reading keeps of `JStage3A` across a device Retype.

A device Retype writes a fresh cap (a device Untyped with free index `0`, or a device Frame) into each destination slot.
That cap is not derived from an old cap (`DerivA`), so `CapsFromA` (`P3/Stage3CapDerivA`, not edited) does not apply.
`FreshDevA` is the sibling relation: the new cap's range lies in the free part `[q + fi, q + 2^b)` of a device Untyped
cap held in some `OS` slot of the old state. `CapsFromDevA` relates the two states' slot caps (every new cap is null,
derived from an old one, or fresh), and each cap-reading field of `JStage3A` gets a `*.devNewA` keep lemma from it, in
the style of the `*.derivA` family. The fresh case of each field comes from the parent's old facts and the
containment of the new range in the parent's range.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3CapDerivA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {OS : Set U64} {s s' : S}

variable (st) in
/-- **A range in the free part of a device Untyped** of an `OS` slot of `s`. -/
def FreshRegA (OS : Set U64) (s : S) (base : U64) (len : Nat) : Prop :=
  ∃ u ∈ OS, ∃ q b fi : U64, capA st s u = .Untyped q b fi true ∧ q.val + fi.val ≤ base.val ∧
    base.val + len ≤ q.val + 2 ^ b.val

variable (st) in
/-- **A fresh device cap** (module docstring): a device Untyped with free index `0` or a device Frame whose range
lies in the free part of a device Untyped of `s`. -/
def FreshDevA (OS : Set U64) (s : S) (d : capability.Cap) : Prop :=
  (∃ q b : U64, d = .Untyped q b 0#u64 true ∧ FreshRegA st OS s q (2 ^ b.val)) ∨
    (∃ p sz r m e a v, d = .Frame p sz r true m e a v ∧
      ∀ bits : U64, capability.FrameSize.bits sz = ok bits → FreshRegA st OS s p (2 ^ bits.val))

theorem FreshDevA.not_fixed {e : capability.Cap} (h : FreshDevA st OS s e) : ¬ FixedCapA e := by
  rcases h with ⟨q, b, rfl, -⟩ | ⟨p, sz, r, m, e', a, v, rfl, -⟩ <;> simp [FixedCapA]

variable (st) in
/-- **The slot caps of `s'` are derived from, or fresh against, those of `s`** (module docstring). -/
structure CapsFromDevA (OS : Set U64) (s s' : S) : Prop where
  back : ∀ u ∈ OS, capA st s' u = .Null ∨ (∃ v ∈ OS, DerivA (capA st s' u) (capA st s v)) ∨
    FreshDevA st OS s (capA st s' u)
  fwd : ∀ v ∈ OS, capA st s v = .Null ∨ ∃ u ∈ OS, DerivA (capA st s' u) (capA st s v)

variable (F : CapsFromDevA st OS s s')
include F

theorem CapsFromDevA.src {u : U64} (hu : u ∈ OS) {e : capability.Cap} (hc : capA st s' u = e) (hn : e ≠ .Null) :
    (∃ v ∈ OS, DerivA e (capA st s v)) ∨ FreshDevA st OS s e := by
  rcases F.back u hu with h | ⟨v, hv, h⟩ | h
  · exact absurd (hc.symm.trans h) hn
  · exact Or.inl ⟨v, hv, hc ▸ h⟩
  · exact Or.inr (hc ▸ h)

/-- A new cap of a kind that derivation and freshness do not produce is an old cap. -/
theorem CapsFromDevA.fixed {u : U64} (hu : u ∈ OS) {e : capability.Cap} (he : FixedCapA e) (hn : e ≠ .Null)
    (hc : capA st s' u = e) : ∃ v ∈ OS, capA st s v = e := by
  rcases F.src hu hc hn with ⟨v, hv, h⟩ | h
  · exact ⟨v, hv, h.back_eq he rfl⟩
  · exact absurd he h.not_fixed

/-- A new Untyped cap is an old one with a smaller or equal free index, or a fresh device one. -/
theorem CapsFromDevA.untyped {u : U64} (hu : u ∈ OS) {q b fi : U64} {d : Bool}
    (hc : capA st s' u = .Untyped q b fi d) :
    (∃ v ∈ OS, ∃ fi0 : U64, capA st s v = .Untyped q b fi0 d ∧ fi0.val ≤ fi.val) ∨
      (d = true ∧ fi = 0#u64 ∧ FreshRegA st OS s q (2 ^ b.val)) := by
  rcases F.src hu hc (by simp) with ⟨v, hv, h⟩ | h
  · obtain ⟨fi0, e, le⟩ := h.ut_back rfl
    exact Or.inl ⟨v, hv, fi0, e, le⟩
  · rcases h with ⟨q', b', e, hr⟩ | ⟨p, sz, r, m, e', a, v, e, -⟩
    · injection e with e1 e2 e3 e4
      subst e1 e2 e3 e4
      exact Or.inr ⟨rfl, rfl, hr⟩
    · cases e

/-- A new non-device Frame cap is derived from an old cap. -/
theorem CapsFromDevA.frameNd {u : U64} (hu : u ∈ OS) {p : U64} {sz : capability.FrameSize} {r : U64}
    {m e : Bool} {a v : U64} (hc : capA st s' u = .Frame p sz r false m e a v) :
    ∃ w ∈ OS, DerivA (.Frame p sz r false m e a v) (capA st s w) := by
  rcases F.src hu hc (by simp) with h | ⟨q, b, e', -⟩ | ⟨p', sz', r', m', e', a', v', e'', -⟩
  · exact h
  · cases e'
  · injection e'' with e1 e2 e3 e4
    cases e4

/-- A new device Frame cap is derived from an old cap or fresh. -/
theorem CapsFromDevA.frameDv {u : U64} (hu : u ∈ OS) {p : U64} {sz : capability.FrameSize} {r : U64}
    {m e : Bool} {a v : U64} (hc : capA st s' u = .Frame p sz r true m e a v) :
    (∃ w ∈ OS, ∃ r0 m0 e0 a0 v0, capA st s w = .Frame p sz r0 true m0 e0 a0 v0) ∨
      ∀ bits : U64, capability.FrameSize.bits sz = ok bits → FreshRegA st OS s p (2 ^ bits.val) := by
  rcases F.src hu hc (by simp) with ⟨w, hw, d⟩ | ⟨q, b, e', -⟩ | ⟨p', sz', r', m', e', a', v', e'', hb⟩
  · rcases d.frame_back rfl with ⟨r0, m0, e0, a0, v0, e1⟩ | ⟨hdv, -⟩
    · exact Or.inl ⟨w, hw, r0, m0, e0, a0, v0, e1⟩
    · cases hdv
  · cases e'
  · injection e'' with e1 e2 e3 e4 e5 e6 e7 e8
    subst e1 e2
    exact Or.inr hb

theorem UtFreeA.devNewBack {dev : Bool → Prop} {a : Nat} (hf : UtFreeA st OS s' dev a) :
    UtFreeA st OS s dev a := by
  obtain ⟨u, hu, q, b, fi, d, hc, hd, h1, h2⟩ := hf
  rcases F.untyped hu hc with ⟨v, hv, fi0, e, le⟩ | ⟨hdt, hfi, w, hw, q0, b0, fi0, hcw, h3, h4⟩
  · exact ⟨v, hv, q, b, fi0, d, e, hd, by omega, h2⟩
  · subst hdt
    have : fi.val = 0 := by rw [hfi]; rfl
    exact ⟨w, hw, q0, b0, fi0, true, hcw, hd, by omega, by omega⟩

end

end

end Fl4ProofsA64.P3
