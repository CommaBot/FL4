/-
P1 (aarch64): exact walks that reach a mapped child agree with its saved reference.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Domains

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pp Tb Te : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s : S}

/-- The ASID and tag come from the active root even at the end of a path. -/
theorem S1aPath.rootEntry {tag asid t : U64} {sh base : Nat}
    (p : S1aPath st Pp n s tag asid sh base t) :
    ∃ raw, ActiveAsidRoot st Pp s asid raw ∧ raw &&& 3#u64 = tag := by
  induction p with
  | native entry kind => exact ⟨_, entry, kind⟩
  | high entry kind _ => exact ⟨_, entry, kind⟩
  | stage2 entry kind => exact ⟨_, entry, kind⟩
  | child _ _ _ _ _ _ ih => exact ih

/-- The active ASID can only select one translation stage. -/
theorem S1aPath.sameTag {tag tag' asid t t' : U64} {sh sh' b b' : Nat}
    (p : S1aPath st Pp n s tag asid sh b t) (q : S1aPath st Pp n s tag' asid sh' b' t') :
    tag = tag' := by
  obtain ⟨raw, ep, hp⟩ := p.rootEntry
  obtain ⟨other, eq, hq⟩ := q.rootEntry
  have same := okinj (ep.find.symm.trans eq.find)
  cases same
  exact hp.symm.trans hq

/-- Every active path to a child table agrees with any mapped cap for
that table. This applies to both roots' address conventions. -/
theorem S1aPathBacking.childRef (h : S1aPathBacking st H OS Pp Tb Te Lv Re bits n s)
    (caps : S1aTableCaps st OS s) {tag asid t x savedAsid va : U64} {sh b : Nat}
    (p : S1aPath st Pp n s tag asid sh b t) (child : sh < s1aTopShift tag n)
    (member : x ∈ OS) (cap : capA st s x = .PageTable t true savedAsid va) :
    savedAsid = asid ∧ s1aCapAddress tag n va = b := by
  obtain ⟨y, hy, saved, same, addr⟩ := h.children tag asid sh b t p child
  have ref := caps.references x member y hy (0, t) (by rw [cap]; rfl) (by rw [same]; rfl)
  rw [cap, same] at ref
  change some (savedAsid, va) = some (asid, saved) at ref
  cases ref
  exact ⟨rfl, addr⟩

/-- A descendant named from two active paths has the same stage, ASID,
level and reference prefix. -/
theorem S1aPathBacking.childAgreement (h : S1aPathBacking st H OS Pp Tb Te Lv Re bits n s)
    (caps : S1aTableCaps st OS s) {t tag a tag' a' : U64} {sh b sh' b' : Nat}
    (p : S1aPath st Pp n s tag a sh b t) (q : S1aPath st Pp n s tag' a' sh' b' t)
    (child : sh < s1aTopShift tag n) (child' : sh' < s1aTopShift tag' n) :
    tag = tag' ∧ a = a' ∧ sh = sh' ∧ b = b' := by
  obtain ⟨x, hx, va, cap, bval⟩ := h.children tag a sh b t p child
  obtain ⟨aeq, bref⟩ := h.childRef caps q child' hx cap
  subst a'
  have stage := p.sameTag q
  subst tag'
  have t1 := h.tables tag a sh b t p
  have t2 := h.tables tag a sh' b' t q
  refine ⟨rfl, rfl, ?_, bval.symm.trans bref⟩
  by_cases stage : tag = 1#u64
  · rw [ite_eq_left stage] at t1 t2
    exact t1.2.1.trans t2.2.1.symm
  · rw [ite_eq_right stage] at t1 t2
    omega

end Fl4ProofsA64.P1.W7.R.ST
