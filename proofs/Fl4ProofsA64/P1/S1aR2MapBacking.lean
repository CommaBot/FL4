/-
P1 (aarch64): backing of exact active paths after PageTable Map.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapPaths

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {slot addr word tag asid ptr saved : U64} {level va : Nat}

private theorem widthPos (tag n : U64) (level : Nat) : 0 < s1aTableWidth tag n level := by
  unfold s1aTableWidth
  split
  · split
    · positivity
    · split <;> decide
  · decide

/-- An unmapped PageTable's object is distinct from every old active walk table. -/
theorem S1aR2.pathNeUnmapped (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) {x a v k id t : U64} {ℓ base : Nat} (hx : x ∈ OS)
    (cap : capA st s x = .PageTable ptr false a v)
    (path : S1aPath st Pp n s k id ℓ base t) : t ≠ ptr := by
  have bound : (0#u64 : U64).val < s1aTableWidth k n ℓ := widthPos k n ℓ
  obtain ⟨y, hy, p, d, z, obj, _, span, addr, map, _⟩ := h.pathWordObject path bound
  have unmapped : UnmCap (capA st s x) ptr 4096 := Or.inl ⟨rfl, a, v, cap⟩
  have ne : p ≠ ptr := fun e => h.core.lookup.ex x hx y hy ptr 4096 unmapped (e ▸ map)
  intro e
  have different := tableWordsNe heap obj (h.pageObjects x hx ptr false a v cap) ne span
    (by decide : (0#u64 : U64).val < 2 ^ 12)
  exact different (addr.symm.trans (congrArg (wa · 0#u64) e))

set_option maxHeartbeats 3800000 in
/-- The PageTable Map adds the new table at the selected level. All prior
child-cap and frame-leaf backing survives. -/
theorem S1aTablePaths.backing {oldAsid oldVa : U64}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (member : slot ∈ OS) (before : capA st s slot = .PageTable ptr false oldAsid oldVa)
    (atSlot : S1aSlotAt st Pp n s tag asid va level addr)
    (deep : 12 < level) (tagged : word &&& 3#u64 = 3#u64)
    (write : S1aMapWrite st OS Pt s q slot addr word (.PageTable ptr true asid saved))
    (paths : S1aTablePaths st Pp n s q tag asid (level - 9) (s1aCapAddress tag n saved) ptr) :
    let Tb' := if tag = 1#u64 then Tb else insert ptr Tb
    let Lv' := if tag = 1#u64 then Lv else Function.update Lv ptr ((39 - level) / 9 + 1)
    let Te' := if tag = 1#u64 then insert ptr Te else Te
    let Re' := if tag = 1#u64 then Function.update Re ptr ((level - 12) / 9 - 1) else Re
    let bits' := if tag = 1#u64 then Function.update bits ptr 12 else bits
    S1aPathBacking st H OS Pp Tb' Te' Lv' Re' bits' n q := by
  dsimp only
  obtain ⟨t, base, o, chosen, below, aligned, position, _, _, _⟩ := atSlot.entry
  have levels := atSlot.levels
  have within : level - 9 < s1aTopShift tag n := by
    have top := chosen.geometry.2.elim (fun e => e.1.le) (fun e => e.1.le)
    omega
  have newWidth : s1aTableWidth tag n (level - 9) = 4096 := by
    rw [s1aTableWidth, if_neg (Nat.ne_of_lt within)]
  refine ⟨?_, ?_, ?_⟩
  · intro k a ℓ b p path
    rcases paths.classify k a ℓ b p path with old | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have different := h.pathNeUnmapped heap member before old
      have prior := h.paths.tables k a ℓ b p old
      by_cases stage : k = 1#u64 <;> by_cases editStage : tag = 1#u64 <;>
        simp only [stage, editStage, if_true, if_false, Function.update_of_ne different] at prior ⊢
      · exact ⟨Set.mem_insert_of_mem _ prior.1, prior.2⟩
      · exact prior
      · exact prior
      · exact ⟨Set.mem_insert_of_mem _ prior.1, prior.2⟩
    · by_cases stage : k = 1#u64
      · have width1 := newWidth
        rw [stage] at width1
        simp only [stage, if_true, Function.update_self, Set.mem_insert_iff, true_or, true_and, width1]
        refine ⟨?_, by decide⟩
        rcases levels with e | e | e | e <;> omega
      · simp only [stage, if_false, Function.update_self, Set.mem_insert_iff, true_or, true_and]
        rcases levels with e | e | e | e <;> omega
  · intro k a ℓ b p path belowTop
    rcases paths.classify k a ℓ b p path with old | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨x, hx, va, cap, ref⟩ := h.paths.children k a ℓ b p old belowTop
      have other : x ≠ slot := by
        rintro rfl
        rw [before] at cap
        cases cap
      exact ⟨x, hx, va, (write.other x hx other).trans cap, ref⟩
    · exact ⟨slot, member, saved, write.cap, rfl⟩
  · intro k a ℓ b p path i width al range valid
    rcases paths.classify k a ℓ b p path with old | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have different : wa p i ≠ addr := by
        intro atEdit
        have same := h.samePathWord heap kinds old chosen width below (atEdit.trans position)
        rw [atEdit, write.descriptor, same.2.2.1] at valid
        rcases valid with ⟨e, _⟩ | ⟨_, e⟩
        · omega
        · rw [tagged] at e
          exact (by decide : (3#u64 : U64) ≠ 1#u64) e
      have keep := write.memory _ (Or.inl (h.pathWord old width al)) different
      rw [keep] at valid ⊢
      obtain ⟨x, hx, size, rights, dev, saved, shift, cap, ref, obj⟩ :=
        h.paths.leaves k a ℓ b p old i width al range valid
      have other : x ≠ slot := by
        rintro rfl
        rw [before] at cap
        cases cap
      exact ⟨x, hx, size, rights, dev, saved, shift, (write.other x hx other).trans cap, ref, obj⟩
    · rw [newWidth] at width
      rw [paths.empty i width al] at valid
      rcases valid with ⟨_, e⟩ | ⟨_, e⟩
      · exact ((by decide : (0#u64 &&& 3#u64) ≠ 3#u64) e).elim
      · exact ((by decide : (0#u64 &&& 3#u64) ≠ 1#u64) e).elim

end Fl4ProofsA64.P1.W7.R.ST
