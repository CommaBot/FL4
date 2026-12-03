/-
P1 (aarch64): obtain concrete PageTable Unmap lookup from exact route backing.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2PathReference
import Fl4ProofsA64.P1.S1aR2UnmapS1
import Fl4ProofsA64.P1.S1aR2UnmapS2

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {s : S}
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}

private theorem VsNm.tableWord {ptr b : U64} (parent : VsNm st (PoolSet st Pp s) ∅ Lv s ptr b) :
    (L.mem s b &&& 3#u64) = 3#u64 ∧ wa (L.mem s b &&& vspace.ADDR_MASK) layout.PPTR_BASE = ptr := by
  obtain ⟨_, _, _, _, _, _, _, tag, target⟩ := parent
  exact ⟨tag, target⟩

private theorem S2Nm.tableWord {ptr b : U64} (parent : S2Nm st (PoolSet st Pp s) Re bits s ptr b) :
    (L.mem s b &&& 3#u64) = 3#u64 ∧ wa (L.mem s b &&& ept.ADDR_MASK) layout.PPTR_BASE = ptr := by
  obtain ⟨_, _, _, _, _, _, _, tag, target⟩ := parent
  exact ⟨tag, target⟩

/-- Mapped PageTable capabilities locate their parent through their saved
references in either stage. Raw reachability is classified before the walk. -/
theorem S1aRouteFacts.recoverWalk (h : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s) :
    PtFndAll st OS Pp Lv Re bits n s := by
  intro x hx ptr a v cap
  refine ⟨h.root.pageTableNoRoot kinds hx cap, ?_, ?_⟩
  · intro b parent
    obtain ⟨edge, target⟩ := parent.tableWord
    obtain ⟨asid, sh, base, p, o, path, deep, width, al, rfl, range⟩ :=
      h.classifyPageTableParent2 parent
    have masks : ept.ADDR_MASK = vspace.ADDR_MASK := UScalar.eq_of_val_eq (by
      simp only [P0.Consts.ept.ADDR_MASK.val_eq, P0.Consts.vspace.ADDR_MASK.val_eq])
    have child := path.child deep width al range edge
    rw [← masks, target] at child
    have below : sh - 9 < s1aTopShift 1#u64 n := by
      have hi := path.geometry.2.elim (fun h => h.1.le) (fun h => h.1.le)
      omega
    obtain ⟨id, saved⟩ := h.paths.childRef h.capRefs child below hx cap
    subst asid
    have typed k va t (p : S1aPath st Pp n s 1#u64 a k va t) : k = 12 + 9 * Re t :=
      (show _ ∧ _ ∧ _ from h.paths.tables _ _ _ _ _ p).2.1
    obtain ⟨raw, root, g, ⟨entry, kind, found, geom⟩, walk⟩ :=
      path.unmapFind2 typed deep width al range edge target saved
    exact ⟨raw, root, g, entry.find, kind, found, geom, walk⟩
  · intro b parent
    obtain ⟨edge, target⟩ := parent.tableWord
    obtain ⟨tag, asid, sh, base, p, o, stage, path, deep, width, al, rfl, range⟩ :=
      h.classifyPageTableParent1 heap hx cap parent
    have no2 : tag ≠ 1#u64 := by rcases stage with rfl | rfl <;> decide
    have child := path.child deep width al range edge
    rw [target] at child
    have below : sh - 9 < s1aTopShift tag n := by
      have hi := path.geometry.2.elim (fun h => h.1.le) (fun h => h.1.le)
      omega
    obtain ⟨id, saved⟩ := h.paths.childRef h.capRefs child below hx cap
    subst asid
    have typed k va t (p : S1aPath st Pp n s tag a k va t) : k + 9 * Lv t = 39 := by
      have level := h.paths.tables _ _ _ _ _ p
      rw [ite_eq_right no2] at level
      exact level.2
    obtain ⟨raw, root, shift, level, ⟨entry, start⟩, walk⟩ :=
      path.unmapFind1 no2 typed deep width al range edge target (by simpa [s1aCapAddress, no2] using saved)
    refine ⟨raw, root, shift, level, entry.find, ?_, ?_, walk⟩
    · rcases start with ⟨tag, _⟩ | ⟨tag, _⟩ <;> rw [tag] <;> decide
    · rcases start with high | ⟨native, rootEq, shEq, levelEq⟩
      · exact Or.inl high
      · have masked : raw &&& ~~~3#u64 = raw := and_not_of raw 3#u64 native
        exact Or.inr ⟨by rw [native]; decide, rootEq.trans masked.symm,
          shEq.trans (show vspace.TOP_LEVEL_SHIFT = 39#u64 by unfold vspace.TOP_LEVEL_SHIFT; rfl).symm, levelEq⟩

end Fl4ProofsA64.P1.W7.R.ST
