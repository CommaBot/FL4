import Fl4ProofsA64.P3.S1aRunStab
import Fl4ProofsA64.P3.PtrA

/-!
P3 (aarch64, W36 slot 2): **the main line's "kept words" as one step-independent predicate** (`KeepW`), with the word catalogue the seams need.

Each step's conclusion carries `WritesIn bst x y W` (`W` without an existential); the facts the next step needs of words the step does not write are *derived* here, not restated in every `Post`:
* **`KeepW st x y K`**: every aligned word `b` with `K b` has the same value at `x` and `y`. **`KeepW.of_writes`**: `WritesIn x y W` and `K` disjoint from `W` give `KeepW x y K` (the one generic lemma); `.mono`, `.trans`,
  **`.cap`** (a slot whose two words are in `K` keeps its cap), **`.osKeep`** (`OSKeep` from `OsW`).
* **The word catalogue** (parameters, not constants): **`TcbCapW t`** (the seven cap-slot words of the TCB `t`), **`RootSlotW cn I`** (the words of the root-CNode slots whose numbers are in `I`), **`OsW OS`**,
  **`ScKeepW sc z e`** (the SC object's words but `e`).
* **Disjointness helpers** for the per-step proofs: the `TcbCapW` words lie in `[t, t + 232)`, so a field of another TCB (`TcbCapW.not_other`), a field at offset `≥ 232` of `t` itself (`TcbCapW.not_field`) and a node word
  (`TcbCapW.not_node`, `NodePlaced`) are none of them.

Premises: none (hypotheses only). No [S]/[J]/[W]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

/-- **The words in `K` keep their value from `x` to `y`** (module docstring). -/
def KeepW (st : machine.Store S) [L : LawfulStore st] (x y : S) (K : U64 → Prop) : Prop :=
  ∀ b, Aligned b → K b → L.mem y b = L.mem x b

theorem KeepW.of_writes {x y : S} {W K : U64 → Prop} (w : WritesIn st x y W)
    (h : ∀ b, Aligned b → K b → ¬ W b) : KeepW st x y K :=
  fun b ab hk => w.2.2 b ab (h b ab hk)

theorem KeepW.refl (x : S) (K : U64 → Prop) : KeepW st x x K := fun _ _ _ => rfl

theorem KeepW.mono {x y : S} {K K' : U64 → Prop} (k : KeepW st x y K) (h : ∀ b, K' b → K b) : KeepW st x y K' :=
  fun b ab hb => k b ab (h b hb)

theorem KeepW.trans {x y z : S} {K : U64 → Prop} (k1 : KeepW st x y K) (k2 : KeepW st y z K) : KeepW st x z K :=
  fun b ab hb => (k2 b ab hb).trans (k1 b ab hb)

theorem KeepW.and {x y : S} {K K' : U64 → Prop} (k : KeepW st x y K) (k' : KeepW st x y K') :
    KeepW st x y (fun b => K b ∨ K' b) :=
  fun b ab hb => hb.elim (k b ab) (k' b ab)

/-- **A cap slot whose two words are kept keeps its cap.** -/
theorem KeepW.cap {x y : S} {K : U64 → Prop} (k : KeepW st x y K) {p : U64} (h0 : K p) (h8 : K (wa p 8#u64))
    (a0 : Aligned p) (a8 : Aligned (wa p 8#u64)) : capA st y p = capA st x p := by
  unfold capA
  rw [k p a0 h0, k _ a8 h8]

/-- **The seven cap-slot words of the TCB `t`** (slot `i` at `slotIdx t i`, two words). -/
def TcbCapW (t b : U64) : Prop := ∃ i : U64, i.val < 7 ∧ (b = slotIdx t i ∨ b = wa (slotIdx t i) 8#u64)

/-- **The words of the root-CNode slots numbered in `I`** (slot `i` at `slotIdx cn i`, 32 bytes). -/
def RootSlotW (cn : U64) (I : Set U64) (b : U64) : Prop := ∃ i ∈ I, ∃ o : U64, o.val < 32 ∧ b = wa (slotIdx cn i) o

/-- **The four words of each slot of `OS`.** -/
def OsW (OS : Set U64) (b : U64) : Prop := ∃ z ∈ OS, b = z ∨ b = wa z 8#u64 ∨ b = wa z 16#u64 ∨ b = wa z 24#u64

/-- **The words of the SC object at `sc` (size exponent `z`) but `e`.** -/
def ScKeepW (sc : U64) (z : Nat) (e b : U64) : Prop := InSC sc z b ∧ b ≠ e

/-- **`KeepW` on `OsW` is `OSKeep`.** -/
theorem KeepW.osKeep {x y : S} {OS : Set U64} (k : KeepW st x y (OsW OS)) (hal : ∀ z ∈ OS, Aligned z) :
    OSKeep st OS x y := by
  intro z hz
  have az := hal z hz
  have a8 : Aligned (wa z 8#u64) := by unfold Aligned at az ⊢; rw [wa_valP]; simp; omega
  have a16 : Aligned (wa z 16#u64) := by unfold Aligned at az ⊢; rw [wa_valP]; simp; omega
  have a24 : Aligned (wa z 24#u64) := by unfold Aligned at az ⊢; rw [wa_valP]; simp; omega
  exact ⟨k z az ⟨z, hz, Or.inl rfl⟩, k _ a8 ⟨z, hz, Or.inr (Or.inl rfl)⟩,
    k _ a16 ⟨z, hz, Or.inr (Or.inr (Or.inl rfl))⟩, k _ a24 ⟨z, hz, Or.inr (Or.inr (Or.inr rfl))⟩⟩

/-- **A `TcbCapW` word of `t` lies in `[t, t + 232)`.** -/
theorem TcbCapW.range {t b : U64} (ht : TcbAddr t) (h : TcbCapW t b) : t.val ≤ b.val ∧ b.val < t.val + 232 := by
  obtain ⟨i, hi, hb⟩ := h
  have hf := ht.fits
  have e := slotIdx_val (t := t) (i := i) (by omega) hi
  rcases hb with rfl | rfl
  · omega
  · rw [wa_valP]; simp; omega

/-- **A field of another TCB is no `TcbCapW` word.** -/
theorem TcbCapW.not_other {t u K : U64} (ht : TcbAddr t) (hu : TcbAddr u) (hne : u.val ≠ t.val) (hK : K.val < 4096) :
    ¬ TcbCapW t (wa u K) := by
  intro h
  have := TcbCapW.range ht h
  have hf := hu.fits
  have e : (wa u K).val = u.val + K.val := by rw [wa_valP]; simp; omega
  have a1 := ht.align
  have a2 := hu.align
  omega

/-- **A field of `t` at offset `≥ 232` is no `TcbCapW` word.** -/
theorem TcbCapW.not_field {t K : U64} (ht : TcbAddr t) (hK : 232 ≤ K.val) (hK2 : K.val < 4096) :
    ¬ TcbCapW t (wa t K) := by
  intro h
  have := TcbCapW.range ht h
  have hf := ht.fits
  have e : (wa t K).val = t.val + K.val := by rw [wa_valP]; simp; omega
  omega

/-- **A node word is no `TcbCapW` word of a TCB of `T`.** -/
theorem TcbCapW.not_node {T : Set U64} {s : S} {cpu o t : U64} (hN : NodePlaced st T s cpu) (ho : o.val < 4288)
    (htT : t ∈ T) (ht : TcbAddr t) : ¬ TcbCapW t (L.nodeAt s cpu o) := by
  intro h
  have := TcbCapW.range ht h
  have := nodeAt_out hN ho htT
  omega

end

end Fl4ProofsA64.P3
