/-
P3 (aarch64, A64-P3 Untyped, J7 widening; Architect 03:24Z, lead 04:33Z): **Retype's new page-table pages for J7's
`SchedPageA ⊆ Pt`**.

* `UtSchedNewA`: the pages `SchedPageA` newly names after a Retype: a new Stage-1 table's or VSpace root's page,
  a new Stage-2 root's two pages, a new `HighVSpace`'s private L1 page (`+ 4096`), and a new `HighVSpace`'s root page
  when it joins `Z.Y`.
* **`utRt_schedPageA`**: every page `SchedPageA` names after the creation was named before, or is in `UtSchedNewA`.
  So J7's inclusion holds at `Pt ∪ UtSchedNewA`.
* **`utSchedNew_inWinA`**: those pages lie inside the creation window, in the untyped's free part;
  **`utSchedNew_thOffA`**: hence off every object of the old typed heap.

Hypotheses: how the new VSpace ghosts split (`hsets`: a member is old or a new object's page), and the cap split of
`UtEnd` (`utEnd_capsA`). `VrOK` and `S1aR2` at `Pt ∪ UtSchedNewA` are A64 P1-S1A's and are not proved here. No named
premise.
-/
import Fl4ProofsA64.P3.UtRtEndA
import Fl4ProofsA64.P3.Stage3J7A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The pages a Retype of type `nt` adds to what `SchedPageA` names (module docstring). -/
def UtSchedNewA (nt us aligned : U64) (win : Nat) : Set U64 :=
  {p | ∃ j < win,
    ((nt.val = 8 ∨ nt.val = 11) ∧ p = bjA aligned (zA nt.val us) j) ∨
    (nt.val = 13 ∧ (p = bjA aligned (zA nt.val us) j ∨ p = wa (bjA aligned (zA nt.val us) j) 4096#u64)) ∨
    (nt.val = 14 ∧ (p = bjA aligned (zA nt.val us) j ∨ p = wa (bjA aligned (zA nt.val us) j) 4096#u64))}

theorem utNewCap_schedA {n : Nat} (hn : n < 15) (base us : U64) (dev : Bool) :
    (∀ q m a v, newCapA n base us dev = .PageTable q m a v → n = 11 ∧ q = base) ∧
    (∀ q m a, newCapA n base us dev = .Pml4 q m a → n = 8 ∧ q = base) ∧
    (∀ q l m a v, newCapA n base us dev = .Ept q l m a v → n = 13 ∧ q = base) ∧
    (∀ q m a, newCapA n base us dev = .HighVSpace q m a → n = 14 ∧ q = base) := by
  refine ⟨fun q m a v h => ?_, fun q m a h => ?_, fun q l m a v h => ?_, fun q m a h => ?_⟩ <;>
    (interval_cases n <;> simp [newCapA] at h; exact ⟨rfl, h.1.symm⟩)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **J7's inclusion across a Retype** (module docstring). -/
theorem utRt_schedPageA {Z Z' : XSetsA} {OS OS' : Set U64} {s s' : S} {nt us aligned : U64} {win : Nat} {dev : Bool}
    (hn : nt.val < 15)
    (hsets : (∀ p ∈ Z'.Pp, p ∈ Z.Pp) ∧ (∀ p ∈ Z'.S1, p ∈ Z.S1 ∨ p ∈ UtSchedNewA nt us aligned win) ∧
      (∀ p ∈ Z'.T2, p ∈ Z.T2 ∨ p ∈ UtSchedNewA nt us aligned win) ∧
      (∀ r ∈ Z'.X, r ∈ Z.X ∨ (r ∈ UtSchedNewA nt us aligned win ∧
        wa r 4096#u64 ∈ UtSchedNewA nt us aligned win)) ∧
      (∀ y ∈ Z'.Y, y ∈ Z.Y ∨ (y ∈ UtSchedNewA nt us aligned win ∧
        wa y 4096#u64 ∈ UtSchedNewA nt us aligned win)))
    (hcaps : ∀ u ∈ OS', (∃ q sb i d, capA st s' u = .Untyped q sb i d) ∨
      (u ∈ OS ∧ capA st s' u = capA st s u) ∨
      ∃ j < win, capA st s' u = newCapA nt.val (bjA aligned (zA nt.val us) j) us dev) :
    ∀ p, SchedPageA st Z' OS' s' p → SchedPageA st Z OS s p ∨ p ∈ UtSchedNewA nt us aligned win := by
  obtain ⟨hPp, hS1, hT2, hX, hY⟩ := hsets
  intro p hp
  unfold SchedPageA at hp ⊢
  rcases hp with m | m | m | m | ⟨r, m, e⟩ | m | ⟨y, m, e⟩ | ⟨u, hu, h⟩
  · exact Or.inl (Or.inl (hPp p m))
  · rcases hS1 p m with a | a
    · exact Or.inl (Or.inr (Or.inl a))
    · exact Or.inr a
  · rcases hT2 p m with a | a
    · exact Or.inl (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr a
  · rcases hX p m with a | ⟨a, -⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr a
  · rcases hX r m with a | ⟨-, a⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, a, e⟩)))))
    · exact Or.inr (e ▸ a)
  · rcases hY p m with a | ⟨a, -⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))
    · exact Or.inr a
  · rcases hY y m with a | ⟨-, a⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, a, e⟩)))))))
    · exact Or.inr (e ▸ a)
  rcases hcaps u hu with ⟨q, sb, i, d, hc⟩ | ⟨huO, hc⟩ | ⟨j, hj, hc⟩
  · rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ <;> rw [hc] at h <;> cases h
  · rw [hc] at h
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, huO, h⟩)))))))
  · rw [hc] at h
    obtain ⟨c1, c2, c3, c4⟩ := utNewCap_schedA hn (bjA aligned (zA nt.val us) j) us dev
    refine Or.inr ⟨j, hj, ?_⟩
    rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨q, _, _, h, e⟩ | ⟨y, _, h, e⟩
    · obtain ⟨a, b⟩ := c1 _ _ _ _ h
      exact Or.inl ⟨Or.inr a, b⟩
    · obtain ⟨a, b⟩ := c2 _ _ _ h
      exact Or.inl ⟨Or.inl a, b⟩
    · obtain ⟨a, b⟩ := c3 _ _ _ _ _ h
      exact Or.inr (Or.inl ⟨a, Or.inl b⟩)
    · obtain ⟨a, b⟩ := c3 _ _ _ _ _ h
      exact Or.inr (Or.inl ⟨a, Or.inr (b ▸ e)⟩)
    · obtain ⟨a, b⟩ := c4 _ _ _ h
      exact Or.inr (Or.inr ⟨a, Or.inr (b ▸ e)⟩)

end

/-- **The new pages lie inside the creation window.** -/
theorem utSchedNew_inWinA {nt us aligned : U64} {win : Nat}
    (hfit : aligned.val + win * 2 ^ (zA nt.val us).val ≤ 2 ^ 64) :
    ∀ p ∈ UtSchedNewA nt us aligned win,
      aligned.val ≤ p.val ∧ p.val + 4096 ≤ aligned.val + win * 2 ^ (zA nt.val us).val := by
  rintro p ⟨j, hj, h⟩
  have h1 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at h1
  have hz : 0 < 2 ^ (zA nt.val us).val := Nat.two_pow_pos _
  have hb : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val :=
    bjA_val (by omega)
  -- a page at `base + off`, inside the object
  have at4 : ∀ off : Nat, off + 4096 ≤ 2 ^ (zA nt.val us).val →
      p.val = (bjA aligned (zA nt.val us) j).val + off →
      aligned.val ≤ p.val ∧ p.val + 4096 ≤ aligned.val + win * 2 ^ (zA nt.val us).val := fun off ho hp => by
    omega
  have sz : ∀ n, nt.val = n → (n = 8 ∨ n = 11) → 2 ^ (zA nt.val us).val = 4096 := fun n e h => by
    rcases h with rfl | rfl <;> rw [e] <;> simp [zA]
  have sz2 : (nt.val = 13 ∨ nt.val = 14) → 2 ^ (zA nt.val us).val = 8192 := fun h => by
    rcases h with e | e <;> rw [e] <;> simp [zA]
  have hi : (nt.val = 13 ∨ nt.val = 14) → p = wa (bjA aligned (zA nt.val us) j) 4096#u64 →
      aligned.val ≤ p.val ∧ p.val + 4096 ≤ aligned.val + win * 2 ^ (zA nt.val us).val := fun h e => by
    have s := sz2 h
    refine at4 4096 (by omega) ?_
    have e4 : (4096#u64 : U64).val = 4096 := rfl
    rw [e, wa_valP, e4]
    exact Nat.mod_eq_of_lt (by omega)
  rcases h with ⟨h, e⟩ | ⟨h, e | e⟩ | ⟨h, e | e⟩
  · exact at4 0 (by rw [sz _ rfl h]) (by rw [e]; rfl)
  · exact at4 0 (by rw [sz2 (Or.inl h)]; omega) (by rw [e]; rfl)
  · exact hi (Or.inl h) e
  · exact at4 0 (by rw [sz2 (Or.inr h)]; omega) (by rw [e]; rfl)
  · exact hi (Or.inr h) e

/-- **The new pages are off the old typed heap's objects**: with the window off them (`utEnd_thDisjA`). -/
theorem utSchedNew_thOffA {th : TypedHeapA} {nt us aligned : U64} {win : Nat}
    (hfit : aligned.val + win * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (hdisj : ∀ q k, th q = some k →
      q.val + k.size ≤ aligned.val ∨ aligned.val + win * 2 ^ (zA nt.val us).val ≤ q.val) :
    ∀ p ∈ UtSchedNewA nt us aligned win, ∀ q k, th q = some k →
      p.val + 4096 ≤ q.val ∨ q.val + k.size ≤ p.val := by
  intro p hp q k hq
  obtain ⟨a, b⟩ := utSchedNew_inWinA hfit p hp
  rcases hdisj q k hq with g | g
  · right; omega
  · left; omega

end

end Fl4ProofsA64.P3
