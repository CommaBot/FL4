/-
P3 (aarch64, A64 P7, line `rich`, R2 `Lk`): **`rich_vsLk` and `rich_ptFndAll`** at `w1r` over the shared
parameters of `A64WitRichR2Par`.
-/
import Fl4ProofsA64.P3.A64WitRichR2Par
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section r2lk
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- The tables a rich cap can name: the old `w1Pt` pages and the new objects. -/
def LkNew (t : U64) : Prop :=
  t = bwv S2n ∨ t = bwv HWn ∨ t = bwv H1n ∨ t = bwv T2n ∨ t = bwv UPn

/-- **The cap-local facts of the rich world**: the only unmapped cap is the `UPn` page, named tables
are old or new, and no mapped cap names `UPn`. -/
def LkCap (c : capability.Cap) : Prop :=
  (∀ p n, UnmCap c p n → p = bwv UPn ∧ n = 4096) ∧
  (∀ t, NamesV c t → t ∈ w1Pt ∨ LkNew t) ∧ (∀ t, MapV c t → t ≠ bwv UPn)

theorem lk_ne_up : bwv S2n ≠ bwv UPn ∧ bwv HWn ≠ bwv UPn ∧ bwv H1n ≠ bwv UPn ∧ bwv T2n ≠ bwv UPn := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    (have := congrArg (fun x : U64 => x.val) e; simp only [vS2, vHW, vH1, vT2, vUP] at this; omega)

theorem lk_upPt : bwv UPn ∉ w1Pt := by
  intro h
  have h' : (bwv UPn).val = VSb ∨ (bwv UPn).val = PLb ∨ (bwv UPn).val = L1b ∨ (bwv UPn).val = L2b ∨
    (bwv UPn).val = L3b := h
  rw [vUP] at h'
  norm_num at h'

theorem lk_triv (c : capability.Cap) (h1 : ∀ t m a v, c ≠ .PageTable t m a v) (h2 : ∀ t m a, c ≠ .Pml4 t m a)
    (h3 : ∀ t m a, c ≠ .HighVSpace t m a) (h4 : ∀ t l m a v, c ≠ .Ept t l m a v) : LkCap c := by
  obtain ⟨u, n⟩ := vs_triv c h1 h2 h3 h4
  exact ⟨fun p k h => (u p k h).elim, fun t h => Or.inl (n t h), fun t h hu => lk_upPt (by subst hu; exact n _ h.names)⟩

theorem lk_newC {k : Nat} (hk : k < 5) : LkCap (newC k) := by
  obtain ⟨n1, n2, n3, n4⟩ := lk_ne_up
  interval_cases k
  · show LkCap (.Ept (bwv S2n) 0#u64 true 2#u64 0#u64)
    refine ⟨fun p n h => ?_, fun t h => ?_, fun t h => ?_⟩
    · rcases h with ⟨-, a, v, h⟩ | ⟨-, a, v, h⟩ <;> cases h
    · rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨m, a, h⟩ | ⟨R, m, a, h, -⟩ | ⟨l, m, a, v, h⟩ <;> cases h
      exact Or.inr (Or.inl rfl)
    · rcases h with ⟨a, v, h⟩ | ⟨a, h⟩ | ⟨a, h⟩ | ⟨R, a, h, -⟩ | ⟨l, a, v, h⟩ <;> cases h
      exact n1
  · show LkCap (.HighVSpace (bwv HWn) true 3#u64)
    refine ⟨fun p n h => ?_, fun t h => ?_, fun t h => ?_⟩
    · rcases h with ⟨-, a, v, h⟩ | ⟨-, a, v, h⟩ <;> cases h
    · rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨m, a, h⟩ | ⟨R, m, a, h, ht⟩ | ⟨l, m, a, v, h⟩ <;> cases h
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rw [ht, waHW]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rcases h with ⟨a, v, h⟩ | ⟨a, h⟩ | ⟨a, h⟩ | ⟨R, a, h, ht⟩ | ⟨l, a, v, h⟩ <;> cases h
      · exact n2
      · rw [ht, waHW]; exact n3
  · show LkCap (.PageTable (bwv T2n) true 2#u64 0#u64)
    refine ⟨fun p n h => ?_, fun t h => ?_, fun t h => ?_⟩
    · rcases h with ⟨-, a, v, h⟩ | ⟨-, a, v, h⟩ <;> cases h
    · rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨m, a, h⟩ | ⟨R, m, a, h, ht⟩ | ⟨l, m, a, v, h⟩ <;> cases h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rcases h with ⟨a, v, h⟩ | ⟨a, h⟩ | ⟨a, h⟩ | ⟨R, a, h, ht⟩ | ⟨l, a, v, h⟩ <;> cases h
      exact n4
  · show LkCap (.PageTable (bwv UPn) false 0#u64 0#u64)
    refine ⟨fun p n h => ?_, fun t h => ?_, fun t h => ?_⟩
    · rcases h with ⟨hn, a, v, h⟩ | ⟨-, a, v, h⟩ <;> cases h
      exact ⟨rfl, hn⟩
    · rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨m, a, h⟩ | ⟨R, m, a, h, ht⟩ | ⟨l, m, a, v, h⟩ <;> cases h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rcases h with ⟨a, v, h⟩ | ⟨a, h⟩ | ⟨a, h⟩ | ⟨R, a, h, ht⟩ | ⟨l, a, v, h⟩ <;> cases h
  · exact lk_triv _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)

/-- Every slot of `richOS` satisfies `LkCap`. -/
theorem rich_lkCap (P : BootLay1 kb ib nc) : CapInv bst LkCap (richOS kb ib nc) SR := by
  refine rich_capInv (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P ?_ (fun k hk => lk_newC hk) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨u, n⟩ := w1_capV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy
    exact ⟨fun p k h => (u p k h).elim, fun t h => Or.inl (n t h), fun t h hu => lk_upPt (by subst hu; exact n _ h.names)⟩
  · intro k hk; exact lk_triv _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)
  · exact lk_triv _ (fun _ _ _ _ h => by simp [devC] at h) (fun _ _ _ h => by simp [devC] at h)
      (fun _ _ _ h => by simp [devC] at h) (fun _ _ _ _ _ h => by simp [devC] at h)
  · exact lk_triv _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)
  · exact lk_triv _ (fun _ _ _ _ h => by simp [tvC] at h) (fun _ _ _ h => by simp [tvC] at h)
      (fun _ _ _ h => by simp [tvC] at h) (fun _ _ _ _ _ h => by simp [tvC] at h)

end r2lk

end

end Fl4ProofsA64.P3.Wit
