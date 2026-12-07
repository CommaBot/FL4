/-
P4 (DESIGN.md §9), S4a, AArch64: **the root of an ASID** (`vspaceForAsid`, `findVspaceForAsid`) is reached, and is the
subject's when the subject holds the ASID (l4v `vspace_for_asid_is_subject`).

* `RootAlignedA σ` ([J-align], spec-only): every root an ASID pool names is aligned to `ptBits .vsRootPtT`
  (l4v `pspace_aligned` for the roots; a child table is aligned by construction, `AcVsAlign`).
* `vspaceForAsid_some`: the unfolding of `vspaceForAsid asid σ = some r`.
* `vspaceForAsid_reach`: such a root is `VsReach`ed, with the shift its object's kind gives (`rootShift`).
* `vspaceForAsid_owned`: if the ASID's label is the subject's, the root is the subject's (`lookup` edge + `PolicyWf.1`).

No premises beyond `RootAlignedA`.
-/
import Fl4ProofsA64.P4.AcVsWalk

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} {aag : PASA L}

/-- **[J-align]** every root an ASID pool names is aligned to the size of a root table. -/
def RootAlignedA (σ : State Z) : Prop :=
  ∀ pl ko r, σ.kheap pl = some ko → PoolEnt ko r → isAligned r (ptBits .vsRootPtT)

theorem vspaceForAsid_some {σ : State Z} {asid : Asid} {r : ObjRef} (h : vspaceForAsid asid σ = some r) :
    ∃ pl f, σ.archState.armAsidTable (asidHighBitsOf asid) = some pl ∧
      σ.kheap pl = some (.archObj (.asidPool f)) ∧ f (asidLowBitsOf asid) = some (.asidPoolVSpace r) := by
  unfold vspaceForAsid at h
  simp only [lookup_bind_eq, Lookup.oassert, Lookup.oreturn, Lookup.ofail] at h
  by_cases h0 : 0 < asid
  · simp only [h0, if_true] at h
    unfold entryForAsid at h
    simp only [lookup_bind_eq, poolForAsid] at h
    cases hp : asidTable σ (asidHighBitsOf asid) with
    | none => simp [hp] at h
    | some pl =>
      simp only [hp, Option.bind] at h
      unfold entryForPool at h
      simp only [lookup_bind_eq, oapply] at h
      cases hq : asidPoolsOf σ pl with
      | none => simp [hq] at h
      | some f =>
        simp only [hq, Option.bind] at h
        cases he : f (asidLowBitsOf asid) with
        | none => simp [he] at h
        | some ent =>
          simp [he] at h
          refine ⟨pl, f, hp, ?_, ?_⟩
          · unfold asidPoolsOf optMap aobjsOf aobjOf asidPoolOf at hq
            unfold optMap at hq
            cases hk : σ.kheap pl with
            | none => rw [hk] at hq; simp at hq
            | some ko =>
              rw [hk] at hq
              cases ko with
              | archObj ao =>
                cases ao with
                | asidPool pp => simp at hq; subst hq; rfl
                | _ => simp at hq
              | _ => simp at hq
          · rw [he]; cases ent; simp [AsidPoolEntry.apVspace] at h; rw [h]
  · simp [h0] at h

theorem vspaceForAsid_reach {σ : State Z} {asid : Asid} {r : ObjRef} (h : vspaceForAsid asid σ = some r) :
    VsReach σ r (rootShift (σ.kheap r)) ∧
      ∃ pl f, σ.kheap pl = some (.archObj (.asidPool f)) ∧ PoolEnt (.archObj (.asidPool f)) r ∧
        σ.archState.armAsidTable (asidHighBitsOf asid) = some pl := by
  obtain ⟨pl, f, ht, hk, he⟩ := vspaceForAsid_some h
  have hpe : PoolEnt (.archObj (.asidPool f)) r := ⟨asidLowBitsOf asid, he⟩
  exact ⟨.root pl 0 r _ (.pool _ pl f ht hk) hk hpe, pl, f, hk, hpe, ht⟩

/-- **The root of an ASID the subject holds is the subject's.** -/
theorem vspaceForAsid_owned {σ : State Z} (hp : PasRefined aag σ) {asid : Asid} {r : ObjRef}
    (h : vspaceForAsid asid σ = some r) (hasid : aag.asidAbs asid = aag.subject) : aag.objAbs r = aag.subject := by
  obtain ⟨pl, f, ht, hk, he⟩ := vspaceForAsid_some h
  have := hp.asids _ _ _ (.lookup asid pl r ht ⟨f, hk, he⟩)
  rw [hasid] at this
  exact (hp.wf.1 _ this).symm

end

end Fl4ProofsA64.P4
