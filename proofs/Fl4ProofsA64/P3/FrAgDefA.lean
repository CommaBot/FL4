/-
P3 (AArch64, A64-P3 delframe): **frame-word agreement** of the deletion engine (Architect ruling (b′), 2026-12-05).

* **`FrameWordLive st OS s b`**: some `OS` slot holds a non-device `Frame` cap covering `b` (the words `FrUbP` puts in
  `Ub`).
* **`FrAgA st OS Ag s σ`**: every aligned live frame word of the guard set `Ag` holds the same 64-bit word in FL4's
  memory and in the spec's `underlyingMemory` (at `specPtr b`). `Ag = ∅` gives `True` (`FrAgA.nilA`).
* **`FrAgA.stepA`**: agreement across a step that keeps liveness backwards (`FrameWordLive.keepA` / `.fromA`), the
  live words and the spec's user memory.

No named premise. New module.
-/
import Fl4ProofsA64.P3.EpRelA
import Fl4ProofsA64.P1.MdbA64

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **A live non-device frame word**: some `OS` slot holds a non-device `Frame` cap covering `b` (the words `FrUbP`
puts in `Ub`). -/
def FrameWordLive (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) (b : U64) : Prop :=
  ∃ u ∈ OS, ∃ ptr size rights x1 x2 x3 x4 bits, capA st s u = .Frame ptr size rights false x1 x2 x3 x4 ∧
    capability.FrameSize.bits size = ok bits ∧ ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ bits.val

/-- **Frame-word agreement on `Ag`** (module docstring): every aligned live frame word of `Ag` holds the same 64-bit
word on both sides. -/
def FrAgA (st : machine.Store S) [L : LawfulStore st] (OS Ag : Set U64) (s : S) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ b ∈ Ag, Aligned b → FrameWordLive st OS s b →
    (L.mem s b).bv = loadWordAt σ.machineState.underlyingMemory (specPtr b)

variable {OS Ag : Set U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}

theorem FrAgA.nilA : FrAgA st OS ∅ s σ := fun _ h => by simp at h

/-- **Agreement across a step** that keeps liveness backwards, the live words and the spec's user memory. -/
theorem FrAgA.stepA (h : FrAgA st OS Ag s σ) (back : ∀ b, FrameWordLive st OS s' b → FrameWordLive st OS s b)
    (fm : ∀ b, Aligned b → FrameWordLive st OS s b → L.mem s' b = L.mem s b)
    (um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) : FrAgA st OS Ag s' σ' :=
  fun b hb al lv => by rw [um, fm b al (back b lv)]; exact h b hb al (back b lv)

/-- Liveness backwards across a step keeping the `OS` caps. -/
theorem FrameWordLive.keepA (capE : ∀ u ∈ OS, capA st s' u = capA st s u) {b : U64}
    (h : FrameWordLive st OS s' b) : FrameWordLive st OS s b := by
  obtain ⟨u, hu, ptr, size, rights, x1, x2, x3, x4, bits, hc, r⟩ := h
  exact ⟨u, hu, ptr, size, rights, x1, x2, x3, x4, bits, (capE u hu).symm.trans hc, r⟩

/-- Liveness backwards across a step moving caps (`Null`, `Zombie`, or a cap an `OS` slot held). -/
theorem FrameWordLive.fromA
    (caps : ∀ y ∈ OS, capA st s' y = .Null ∨ (∃ p t c, capA st s' y = .Zombie p t c) ∨
      ∃ z ∈ OS, capA st s' y = capA st s z) {b : U64}
    (h : FrameWordLive st OS s' b) : FrameWordLive st OS s b := by
  obtain ⟨u, hu, ptr, size, rights, x1, x2, x3, x4, bits, hc, r⟩ := h
  rcases caps u hu with c | ⟨_, _, _, c⟩ | ⟨z, hz, c⟩
  · rw [c] at hc; cases hc
  · rw [c] at hc; cases hc
  · exact ⟨z, hz, ptr, size, rights, x1, x2, x3, x4, bits, c.symm.trans hc, r⟩

/-- **Agreement kept pointwise** by a step that keeps the `OS` caps: every aligned live frame word that agreed still
agrees (VCPU steps; `read_state_to_frame` writes the same word on both sides). -/
def FrKeepA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) (σ : Fl4SpecA64.State Unit) (s' : S)
    (σ' : Fl4SpecA64.State Unit) : Prop :=
  (∀ u ∈ OS, capA st s' u = capA st s u) ∧
  ∀ b, Aligned b → FrameWordLive st OS s b →
    (L.mem s b).bv = loadWordAt σ.machineState.underlyingMemory (specPtr b) →
    (L.mem s' b).bv = loadWordAt σ'.machineState.underlyingMemory (specPtr b)

theorem FrKeepA.refl : FrKeepA st OS s σ s σ := ⟨fun _ _ => rfl, fun _ _ _ h => h⟩

theorem FrKeepA.trans {s'' : S} {σ'' : Fl4SpecA64.State Unit} (h : FrKeepA st OS s σ s' σ')
    (k : FrKeepA st OS s' σ' s'' σ'') : FrKeepA st OS s σ s'' σ'' :=
  ⟨fun u hu => (k.1 u hu).trans (h.1 u hu), fun b al lv e =>
    k.2 b al (FrameWordLive.keepA (fun u hu => (h.1 u hu).symm) lv) (h.2 b al lv e)⟩

/-- A step keeping the live words and the spec's user memory. -/
theorem FrKeepA.of_off (capE : ∀ u ∈ OS, capA st s' u = capA st s u)
    (fm : ∀ b, Aligned b → FrameWordLive st OS s b → L.mem s' b = L.mem s b)
    (um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) : FrKeepA st OS s σ s' σ' :=
  ⟨capE, fun b al lv e => by rw [um, fm b al lv]; exact e⟩

theorem FrAgA.keepP (h : FrAgA st OS Ag s σ) (k : FrKeepA st OS s σ s' σ') : FrAgA st OS Ag s' σ' :=
  fun b hb al lv => by
    have lv0 := FrameWordLive.keepA k.1 lv
    exact k.2 b al lv0 (h b hb al lv0)

end

end

end Fl4ProofsA64.P3
