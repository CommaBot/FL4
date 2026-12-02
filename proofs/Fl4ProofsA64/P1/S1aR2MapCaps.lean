/-
P1 (aarch64): exact cap and unmapped-object preservation through PageTable Map.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapRootSlots

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {slot addr word tag asid ptr vaSaved : U64} {level va : Nat}

/-- A PageTable Map changes metadata at the invoked slot while keeping every
table-cap key and every other slot. -/
theorem S1aMapWrite.tableKeys {oldAsid oldVa : U64}
    (before : capA st s slot = .PageTable ptr false oldAsid oldVa)
    (write : S1aMapWrite st OS Pt s q slot addr word (.PageTable ptr true asid vaSaved)) :
    ∀ x ∈ OS, s1aTableKey (capA st q x) = s1aTableKey (capA st s x) := by
  intro x hx
  by_cases same : x = slot
  · rw [same, write.cap, before]
    rfl
  · rw [write.other x hx same]

/-- A previously unmapped PageTable had a unique cap, so publishing it
preserves exact cap-reference agreement and the uniqueness of other unmapped caps. -/
theorem S1aMapWrite.tableCaps {oldAsid oldVa : U64}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    (member : slot ∈ OS) (before : capA st s slot = .PageTable ptr false oldAsid oldVa)
    (write : S1aMapWrite st OS Pt s q slot addr word (.PageTable ptr true asid vaSaved)) :
    S1aTableCaps st OS q := by
  have keys := write.tableKeys before
  have sameSlot (x : U64) (hx : x ∈ OS) (key : s1aTableKey (capA st q x) = some (0, ptr)) : x = slot :=
    h.capRefs.unique slot member x hx _ (by rw [before]; rfl) ((keys x hx).symm.trans key) (by rw [before]; rfl)
  obtain ⟨native, high⟩ := write.emptyRoots h heap kinds path
  refine ⟨?_, ?_, native, high⟩
  · intro x hx y hy k cx cy
    by_cases eq : x = slot
    · have key : k = (0, ptr) := by rw [eq, write.cap] at cx; exact (Option.some.inj cx).symm
      rw [key] at cy
      rw [eq, sameSlot y hy cy]
    · by_cases same : y = slot
      · have key : k = (0, ptr) := by rw [same, write.cap] at cy; exact (Option.some.inj cy).symm
        rw [key] at cx
        exact (eq (sameSlot x hx cx)).elim
      · rw [write.other x hx eq, write.other y hy same]
        exact h.capRefs.references x hx y hy k ((keys x hx).symm.trans cx) ((keys y hy).symm.trans cy)
  · intro x hx y hy k cx cy empty
    by_cases eq : x = slot
    · rw [eq, write.cap] at empty
      cases empty
    · by_cases same : y = slot
      · have key : k = (0, ptr) := by rw [same, write.cap] at cy; exact (Option.some.inj cy).symm
        rw [key] at cx
        exact (eq (sameSlot x hx cx)).elim
      · rw [write.other x hx eq] at empty
        exact h.capRefs.unique x hx y hy k ((keys x hx).symm.trans cx) ((keys y hy).symm.trans cy) empty

/-- A Map in the active user window preserves every word of an unmapped
object whose cap survives. -/
theorem S1aMapWrite.keepUnmappedWordOfWrite {written : capability.Cap} {x p o : U64} {size : Nat}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    (write : S1aMapWrite st OS Pt s q slot addr word written)
    (hx : x ∈ OS) (cap : UnmCap (capA st s x) p size)
    (bound : o.val < size) (al : o.val % 8 = 0) :
    L.mem q (wa p o) = L.mem s (wa p o) := by
  obtain ⟨z, span, object⟩ := h.core.lookup.vh.1 x hx p size cap
  have loc : PtW Pt (wa p o) := by
    rcases cap with ⟨rfl, a, v, e⟩ | ⟨rfl, a, v, e⟩
    · exact ⟨p, h.pageTables x hx p false a v e, o, bound, al, rfl⟩
    · have words : PtWb {p} (fun _ => 13) (wa p o) :=
        ⟨p, Set.mem_singleton p, o, bound, al, rfl⟩
      exact ptw_mono (h.eptRoots x hx p 0#u64 false a v e).2 (ptwb_gran (fun _ _ => Or.inr rfl) words)
  obtain ⟨t, base, off, walk, width, _, position, _, _, _⟩ := path.entry
  obtain ⟨y, hy, owner, delta, z', obj, _, limit, atWord, backed, _⟩ := h.pathWordObject walk width
  have apart : p ≠ owner := fun e => h.core.lookup.ex x hx y hy p size cap (e.symm ▸ backed)
  have different : wa p o ≠ addr := by
    rw [position, atWord]
    exact tableWordsNe heap object obj apart (span ▸ bound) limit
  exact write.memory _ (Or.inl loc) different

/-- A PageTable Map keeps the words of objects that remain unmapped. -/
theorem S1aMapWrite.keepUnmappedWord {x p o : U64} {size : Nat}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    (write : S1aMapWrite st OS Pt s q slot addr word (.PageTable ptr true asid vaSaved))
    (hx : x ∈ OS) (cap : UnmCap (capA st s x) p size)
    (bound : o.val < size) (al : o.val % 8 = 0) :
    L.mem q (wa p o) = L.mem s (wa p o) :=
  write.keepUnmappedWordOfWrite h heap path hx cap bound al

end Fl4ProofsA64.P1.W7.R.ST
