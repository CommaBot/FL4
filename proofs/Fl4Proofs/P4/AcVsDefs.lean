/-
P4 (DESIGN.md §9), S0, x86_64: **`state_vrefs`, the VSpace edges of the policy** (twin of `Fl4ProofsA64/P4/AcVsDefs`;
l4v has no X64 `ArchAccess`, so these are FL4 design clauses on the AARCH64 model), and the `VsKeepA` frame record.

`VsReach` is the inductive closure of the walk: an ASID-table pool; the PML4s its native entries name; the tables a
reached table points to. The level is the object's type. **PML4 entries at and above `getPml4Index pptr_base` give no
edge**: `copyGlobalMappings` puts the kernel's mappings there in every PML4. Guest-tagged pool entries (EPT roots) are
left to the VT-x phase.

No premises.
-/
import Fl4Spec
import Fl4AcBase

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {Z : Type}

/-- l4v `ptr_range`: the addresses `[p, p + 2^bits)`. -/
def ptrRange (p : ObjRef) (bits : Nat) : Set ObjRef := {q | p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 2 ^ bits}

/-- x86_64 `vspace_cap_rights_to_auth`: read / write authority over a frame's memory. -/
def vspaceCapRightsToAuth (r : CapRights) : Set Auth :=
  {a | (a = .read ∧ Rights.allowRead ∈ r) ∨ (a = .write ∧ Rights.allowWrite ∈ r)}

/-- The kernel objects `state_vrefs` reads. -/
def IsVsObj : KernelObject → Prop
  | .archObj (.pageMapL4 _) => True
  | .archObj (.pdPointerTable _) => True
  | .archObj (.pageDirectory _) => True
  | .archObj (.pageTable _) => True
  | .archObj (.asidPool _) => True
  | _ => False

/-- A PML4 index of the user half: the canonical lower half, the part of a PML4 that P3 relates to memory (`PtRel`, `UserV`: index below 256). The indices
256 to 510 are the non-canonical hole, 511 is the kernel's (`getPml4Index pptr_base`): the hardware walks none of them for a user address. -/
def UserPml4 (i : BitVec 9) : Prop := i.toNat < 256

/-- The table the object `ko` points to by a valid table entry. -/
def VsTable : KernelObject → ObjRef → Prop
  | .archObj (.pageMapL4 f), p => ∃ i t at' r, UserPml4 i ∧ f i = .pdPointerTablePML4E t at' r ∧ p = ptrFromPAddr t
  | .archObj (.pdPointerTable f), p => ∃ i t at' r, f i = .pageDirectoryPDPTE t at' r ∧ p = ptrFromPAddr t
  | .archObj (.pageDirectory f), p => ∃ i t at' r, f i = .pageTablePDE t at' r ∧ p = ptrFromPAddr t
  | _, _ => False

/-- The frame range (base and size bits) and rights a leaf entry of `ko` maps. -/
def VsFrame : KernelObject → ObjRef → Nat → CapRights → Prop
  | .archObj (.pdPointerTable f), p, n, r => ∃ i fr at', f i = .hugePagePDPTE fr at' r ∧ p = ptrFromPAddr fr ∧ n = 30
  | .archObj (.pageDirectory f), p, n, r => ∃ i fr at', f i = .largePagePDE fr at' r ∧ p = ptrFromPAddr fr ∧ n = 21
  | .archObj (.pageTable f), p, n, r => ∃ i fr at', f i = .smallPagePTE fr at' r ∧ p = ptrFromPAddr fr ∧ n = 12
  | _, _, _, _ => False

/-- `r` is the PML4 a native entry of the ASID pool object `ko` names. -/
def PoolEnt : KernelObject → ObjRef → Prop
  | .archObj (.asidPool f), r => ∃ lo, nativeAsidRoot (f lo) = some r
  | _, _ => False

/-- The edges one VSpace object gives. -/
def VsEdge (ko : KernelObject) : Set (ObjRef × Auth) :=
  {x | (∃ r, PoolEnt ko r ∧ x = (r, .control)) ∨ (∃ p, VsTable ko p ∧ x = (p, .control)) ∨
       (∃ p n r, VsFrame ko p n r ∧ x.1 ∈ ptrRange p n ∧ x.2 ∈ vspaceCapRightsToAuth r)}

/-- The VSpace objects reached from the ASID table. -/
inductive VsReach (σ : State Z) : ObjRef → Prop where
  | pool (hi : AsidHighIndex) (p : ObjRef) (f) :
      σ.archState.x64AsidTable hi = some p → σ.kheap p = some (.archObj (.asidPool f)) → VsReach σ p
  | root (pl r : ObjRef) (ko : KernelObject) : VsReach σ pl → σ.kheap pl = some ko → PoolEnt ko r → VsReach σ r
  | child (q p : ObjRef) (ko : KernelObject) : VsReach σ q → σ.kheap q = some ko → VsTable ko p → VsReach σ p

/-- l4v `state_vrefs`: the edges of every reached VSpace object. -/
def stateVrefs (σ : State Z) (q : ObjRef) : Set (ObjRef × Auth) :=
  {x | ∃ ko, VsReach σ q ∧ σ.kheap q = some ko ∧ x ∈ VsEdge ko}

theorem PoolEnt.vs {ko : KernelObject} {r : ObjRef} (h : PoolEnt ko r) : IsVsObj ko := by
  unfold PoolEnt at h
  split at h
  · trivial
  · exact h.elim

theorem VsTable.vs {ko : KernelObject} {p : ObjRef} (h : VsTable ko p) : IsVsObj ko := by
  unfold VsTable at h
  split at h <;> first | trivial | exact h.elim

theorem VsEdge.vs {ko : KernelObject} {x : ObjRef × Auth} (hx : x ∈ VsEdge ko) : IsVsObj ko := by
  rcases hx with ⟨r, h, -⟩ | ⟨p, h, -⟩ | ⟨p, n, r, h, -⟩
  · exact h.vs
  · exact h.vs
  · unfold VsFrame at h
    split at h <;> first | trivial | exact h.elim

/-! ## The frame record -/

/-- The VSpace part of an object. -/
def vsOf : Option KernelObject → Option KernelObject
  | some ko => if IsVsObj ko then some ko else none
  | none => none

theorem vsOf_eq_some {o : Option KernelObject} {k : KernelObject} : vsOf o = some k ↔ o = some k ∧ IsVsObj k := by
  cases o with
  | none => simp [vsOf]
  | some k' =>
    by_cases hv : IsVsObj k'
    · simp [vsOf, hv, eq_comm]
      intro e; subst e; exact hv
    · simp [vsOf, hv]
      intro e; subst e; exact hv

/-- Everything `stateVrefs` reads: the VSpace objects and the ASID table. -/
abbrev vsKey (σ : State Z) := (fun q => vsOf (σ.kheap q), σ.archState.x64AsidTable)

/-- Two states with the same key. -/
def VsKeepA (σ σ' : State Z) : Prop := vsKey σ' = vsKey σ

theorem VsKeepA.refl (σ : State Z) : VsKeepA σ σ := rfl
theorem VsKeepA.trans {σ σ' σ'' : State Z} (h1 : VsKeepA σ σ') (h2 : VsKeepA σ' σ'') : VsKeepA σ σ'' :=
  Eq.trans (show vsKey σ'' = vsKey σ' from h2) (show vsKey σ' = vsKey σ from h1)

theorem VsKeepA.table {σ σ' : State Z} (h : VsKeepA σ σ') : σ'.archState.x64AsidTable = σ.archState.x64AsidTable :=
  congrArg Prod.snd h

theorem VsKeepA.obj {σ σ' : State Z} (h : VsKeepA σ σ') (q : ObjRef) {ko : KernelObject} (hv : IsVsObj ko) :
    σ'.kheap q = some ko ↔ σ.kheap q = some ko := by
  have e : vsOf (σ'.kheap q) = vsOf (σ.kheap q) := congrFun (congrArg Prod.fst h) q
  constructor
  · intro hk
    have := (vsOf_eq_some (o := σ'.kheap q) (k := ko)).2 ⟨hk, hv⟩
    rw [e] at this
    exact (vsOf_eq_some.1 this).1
  · intro hk
    have := (vsOf_eq_some (o := σ.kheap q) (k := ko)).2 ⟨hk, hv⟩
    rw [← e] at this
    exact (vsOf_eq_some.1 this).1

/-- Every object that differs is a non-VSpace object replaced by a non-VSpace object. -/
theorem VsKeepA.of_diff {σ σ' : State Z}
    (hd : ∀ x, σ'.kheap x = σ.kheap x ∨ ∃ o o', σ.kheap x = some o ∧ σ'.kheap x = some o' ∧ ¬ IsVsObj o ∧ ¬ IsVsObj o')
    (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) : VsKeepA σ σ' := by
  refine Prod.ext ?_ ha
  funext x
  show vsOf (σ'.kheap x) = vsOf (σ.kheap x)
  rcases hd x with e | ⟨o, o', h1, h2, n1, n2⟩
  · rw [e]
  · rw [h1, h2]; simp [vsOf, n1, n2]

theorem VsKeepA.of_heap {σ σ' : State Z} (hk : σ'.kheap = σ.kheap)
    (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) : VsKeepA σ σ' :=
  VsKeepA.of_diff (fun x => Or.inl (by rw [hk])) ha

theorem VsKeepA.of_update {σ σ' : State Z} {p : ObjRef} {old new : KernelObject}
    (hold : σ.kheap p = some old) (hn : ¬ IsVsObj old) (hn' : ¬ IsVsObj new)
    (hk : σ'.kheap = Function.update σ.kheap p (some new))
    (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) : VsKeepA σ σ' := by
  refine VsKeepA.of_diff (fun q => ?_) ha
  by_cases hq : q = p
  · subst hq
    exact Or.inr ⟨old, new, hold, by rw [hk, Function.update_self], hn, hn'⟩
  · exact Or.inl (by rw [hk, Function.update_of_ne hq])

theorem VsReach.of_keep {σ σ' : State Z} (h : VsKeepA σ σ') {q : ObjRef} (hr : VsReach σ' q) : VsReach σ q := by
  induction hr with
  | pool hi p f hp hf => exact .pool hi p f (by rw [← h.table]; exact hp) ((h.obj p (by simp [IsVsObj])).1 hf)
  | root pl r ko _ hk hpe ih => exact .root pl r ko ih ((h.obj pl hpe.vs).1 hk) hpe
  | child q p ko _ hk ht ih => exact .child q p ko ih ((h.obj q ht.vs).1 hk) ht

theorem stateVrefs_subset_of_keep {σ σ' : State Z} (h : VsKeepA σ σ') (q : ObjRef) :
    stateVrefs σ' q ⊆ stateVrefs σ q := by
  rintro x ⟨ko, hr, hk, hx⟩
  exact ⟨ko, hr.of_keep h, (h.obj q (VsEdge.vs hx)).1 hk, hx⟩

end

end Fl4Proofs.P4
