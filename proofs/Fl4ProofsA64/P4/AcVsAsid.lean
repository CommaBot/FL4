/-
P4 (DESIGN.md §9), S4a, AArch64: **the root of an ASID** (`vspaceForAsid`, `findVspaceForAsid`) is reached, and is the
subject's when the subject holds the ASID (l4v `vspace_for_asid_is_subject`).

* `RootAlignedA σ` ([J-align], spec-only): every non-Ext root an *installed* ASID pool names is aligned to `ptBits .vsRootPtT`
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
  ∀ hi pl ko r, σ.archState.armAsidTable hi = some pl → σ.kheap pl = some ko → PoolEnt ko r →
    (∀ e, σ.kheap r ≠ some (.archObj (.ext e))) → isAligned r (ptBits .vsRootPtT)

/-- The ASID roots stay aligned along a step that keeps the VSpace objects and the ASID table. -/
theorem RootAlignedA.of_keep {σ σ' : State Z} (hK : VsKeepA σ σ') (h : RootAlignedA σ) : RootAlignedA σ' := by
  intro hi pl ko r htab hk hpe hnx
  have hv : IsVsObj ko := hpe.vs
  refine h hi pl ko r (by rw [← hK.table]; exact htab) ((hK.obj pl hv).1 hk) hpe (fun e he => ?_)
  exact hnx e ((hK.obj r (by simp [IsVsObj])).2 he)

theorem RootAlignedA.of_diff {σ σ' : State Z}
    (hd : ∀ x, σ'.kheap x = σ.kheap x ∨ ∃ o o', σ.kheap x = some o ∧ σ'.kheap x = some o' ∧ ¬ IsVsObj o ∧ ¬ IsVsObj o')
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) (h : RootAlignedA σ) : RootAlignedA σ' :=
  h.of_keep (VsKeepA.of_diff hd ha)

theorem vspaceForAsid_some {σ : State Z} {asid : Asid} {r : ObjRef} (h : vspaceForAsid asid σ = some r) :
    ∃ pl f, σ.archState.armAsidTable (asidHighBitsOf asid) = some pl ∧
      σ.kheap pl = some (.archObj (.asidPool f)) ∧ f (asidLowBitsOf asid) = some (.asidPoolVSpace r) := by
  unfold vspaceForAsid entryForAsid poolForAsid entryForPool at h
  simp [lookup_bind_eq, Lookup.oassert, Lookup.oreturn, Lookup.ofail, oapply, Option.bind_eq_some_iff] at h
  obtain ⟨-, pl, hp, ent, ⟨f, hq, he⟩, hr⟩ := h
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
  · cases ent
    simp only [AsidPoolEntry.apVspace] at hr
    subst hr
    exact he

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
