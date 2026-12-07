/-
P4 (DESIGN.md §9), S4-0, AArch64: **`state_vrefs`, the VSpace edges of the policy** (l4v `AARCH64/ArchAccess.thy`
`pte_ref2`, `vs_refs_aux`, `state_vrefs`), and the **`VsKey`** that makes `StateObjsToPolicy`/`StateAsidsToPolicy`
frame lemmas O(1).

**Design (deviates from l4v in one place, on purpose).** l4v defines `state_vrefs` through `vs_lookup_table bot asid
vref` for `vref ∈ user_region`. FL4's `vsLookupTable` is a fuelled `Lookup`; to avoid carrying fuel through every lemma,
`VsReach` is the *inductive closure* of the walk: an ASID-table pool; the roots its entries name; the tables a
`pageTablePTE` of a reached table points to, one level (9 bits) down. It ignores the user-region and the index of the
walked address, so it **contains every table a walk reaches** and `stateVrefs` is a (finite-level) over-approximation of
l4v's. Every use in S4 is the unmap/clear direction (the new `stateVrefs` is a subset of the old) or the
walk-is-subject induction, both of which hold for the closure. The three root kinds (Stage-1 `vsRootPT`, FL4's Stage-2
root, the HighVSpace window's level-1 table) are told apart by the object at the root (`rootShift`, as `rootKindAt`),
and the entries of FL4's `ext` roots contribute edges exactly as a page table's.

Edges (`VsEdge`): a pool entry gives `(root, control)`; a `pagePTE` of a table at shift `sh` gives the frame range
`ptrRange (ptrFromPAddr paddr) sh` with the rights as `vspace_cap_rights_to_auth rights exec`; a `pageTablePTE` gives
`(pptrFromPte e, control)`.

No premises.
-/
import Fl4SpecA64
import Fl4AcBase

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {Z : Type}

/-- l4v `ptr_range`. -/
def ptrRange (p : ObjRef) (bits : Nat) : Set ObjRef := {q | p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 2 ^ bits}

/-- The kernel objects `state_vrefs` reads: page tables, ASID pools and FL4's Ext roots. -/
def IsVsObj : KernelObject → Prop
  | .archObj (.pageTable _) => True
  | .archObj (.asidPool _) => True
  | .archObj (.ext _) => True
  | _ => False

/-- l4v `vspace_cap_rights_to_auth rights exec`: read / write authority over a mapped frame. -/
def pteAuth (rights : CapRights) (attr : VMAttributes) : Set Auth :=
  {a | (a = .write ∧ Rights.allowWrite ∈ rights) ∨
       (a = .read ∧ (Rights.allowRead ∈ rights ∨ VMAttribute.execute ∈ attr))}

/-- The shift of the addresses the entries of the root object `ko` map: the Stage-1 root's, FL4's Stage-2 root's
(`s2Geom`), the HighVSpace window's level-1 table's (`highGeom`). -/
def rootShift : Option KernelObject → Nat
  | some (.archObj (.ext (.stage2Root _))) => s2Geom.topShift
  | some (.archObj (.ext (.highVSpace _))) => highGeom.topShift
  | _ => ptBitsLeft maxPtLevel

/-- `e` is an entry of the table object `ko` (page table, or FL4 Ext root). -/
def PteIn : KernelObject → PTE → Prop
  | .archObj (.pageTable (.vsRootPT f)), e => ∃ i, f i = e
  | .archObj (.pageTable (.normalPT f)), e => ∃ i, f i = e
  | .archObj (.ext (.stage2Root f)), e => ∃ i : Fin 1024, i.val ≤ s2Geom.topMask ∧ f i = e
  | .archObj (.ext (.highVSpace f)), e => ∃ i, f i = e
  | _, _ => False

/-- `r` is an entry of the ASID pool object `ko`. -/
def PoolEnt : KernelObject → ObjRef → Prop
  | .archObj (.asidPool f), r => ∃ lo, f lo = some (.asidPoolVSpace r)
  | _, _ => False

theorem PoolEnt.vs {ko : KernelObject} {r : ObjRef} (h : PoolEnt ko r) : IsVsObj ko := by
  rcases ko with _ | _ | _ | _ | _ | _ | a
  all_goals first
    | (simp only [PoolEnt] at h; done)
    | (cases a <;> simp_all [PoolEnt, IsVsObj])

theorem PteIn.vs {ko : KernelObject} {e : PTE} (h : PteIn ko e) : IsVsObj ko := by
  rcases ko with _ | _ | _ | _ | _ | _ | a
  all_goals first
    | (simp only [PteIn] at h; done)
    | (cases a <;> try (rename_i t; cases t)) <;> simp_all [PteIn, IsVsObj]

/-- l4v `pte_ref2` + `vs_refs_aux`: the edges one VSpace object gives, a table at shift `sh`. -/
def VsEdge (ko : KernelObject) (sh : Nat) : Set (ObjRef × Auth) :=
  {x | (∃ r, PoolEnt ko r ∧ x = (r, .control)) ∨
       (∃ e, PteIn ko e ∧ pageBits < sh ∧
         ((∃ pa sm ab rt, e = .pagePTE pa sm ab rt ∧ x.1 ∈ ptrRange (ptrFromPAddr pa) sh ∧ x.2 ∈ pteAuth rt ab) ∨
          (e.isPageTablePTE = true ∧ x = (pptrFromPte e, .control))))}

/-- **The tables reached from the ASID table** (module docstring), each with the shift of its entries. A pool is
reached with shift `0` (unused). -/
inductive VsReach (σ : State Z) : ObjRef → Nat → Prop where
  | pool (hi : AsidHighIndex) (p : ObjRef) (f : AsidPool) :
      σ.archState.armAsidTable hi = some p → σ.kheap p = some (.archObj (.asidPool f)) → VsReach σ p 0
  | root (pl : ObjRef) (sh : Nat) (r : ObjRef) (ko : KernelObject) :
      VsReach σ pl sh → σ.kheap pl = some ko → PoolEnt ko r → VsReach σ r (rootShift (σ.kheap r))
  | child (q : ObjRef) (sh : Nat) (ko : KernelObject) (e : PTE) (p : ObjRef) :
      VsReach σ q sh → σ.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → pageBits < sh →
      p = pptrFromPte e → VsReach σ p (sh - 9)

/-- l4v `state_vrefs`: the edges of every reached VSpace object. -/
def stateVrefs (σ : State Z) (q : ObjRef) : Set (ObjRef × Auth) :=
  {x | ∃ sh ko, VsReach σ q sh ∧ σ.kheap q = some ko ∧ x ∈ VsEdge ko sh}

/-! ## The key -/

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

theorem rootShift_vsOf (o : Option KernelObject) : rootShift (vsOf o) = rootShift o := by
  rcases o with _ | k
  · rfl
  · rcases k with _ | _ | _ | _ | _ | _ | a
    all_goals first
      | (simp [vsOf, IsVsObj, rootShift]; done)
      | ((cases a <;> try (rename_i t; cases t)) <;> simp [vsOf, IsVsObj, rootShift])

/-- **`VsKey`**: everything `stateVrefs` reads (the VSpace objects and the ASID table). -/
abbrev VsKeyT := (ObjRef → Option KernelObject) × (AsidHighIndex → Option ObjRef)

/-- The key of a state. -/
abbrev vsKey (σ : State Z) : VsKeyT := (fun q => vsOf (σ.kheap q), σ.archState.armAsidTable)

/-- Two states with the same key: the frame record. -/
def VsKeepA (σ σ' : State Z) : Prop := vsKey σ' = vsKey σ

theorem VsKeepA.ofKey {σ σ' : State Z} (h : vsKey σ' = vsKey σ) : VsKeepA σ σ' := h
theorem VsKeepA.refl (σ : State Z) : VsKeepA σ σ := rfl
theorem VsKeepA.trans {σ σ' σ'' : State Z} (h1 : VsKeepA σ σ') (h2 : VsKeepA σ' σ'') : VsKeepA σ σ'' :=
  Eq.trans (show vsKey σ'' = vsKey σ' from h2) (show vsKey σ' = vsKey σ from h1)

theorem VsKeepA.table {σ σ' : State Z} (h : VsKeepA σ σ') : σ'.archState.armAsidTable = σ.archState.armAsidTable :=
  congrArg Prod.snd h

theorem VsKeepA.vs {σ σ' : State Z} (h : VsKeepA σ σ') (q : ObjRef) : vsOf (σ'.kheap q) = vsOf (σ.kheap q) :=
  congrFun (congrArg Prod.fst h) q

theorem VsKeepA.obj {σ σ' : State Z} (h : VsKeepA σ σ') (q : ObjRef) {ko : KernelObject} (hv : IsVsObj ko) :
    σ'.kheap q = some ko ↔ σ.kheap q = some ko := by
  have e := h.vs q
  constructor
  · intro hk
    have := (vsOf_eq_some (o := σ'.kheap q) (k := ko)).2 ⟨hk, hv⟩
    rw [e] at this
    exact ((vsOf_eq_some.1 this).1)
  · intro hk
    have := (vsOf_eq_some (o := σ.kheap q) (k := ko)).2 ⟨hk, hv⟩
    rw [← e] at this
    exact ((vsOf_eq_some.1 this).1)

/-- A step that replaces a non-VSpace object by a non-VSpace object keeps the key. -/
theorem VsKeepA.of_update {σ σ' : State Z} {p : ObjRef} {old new : KernelObject}
    (hold : σ.kheap p = some old) (hn : ¬ IsVsObj old) (hn' : ¬ IsVsObj new)
    (hk : σ'.kheap = Function.update σ.kheap p (some new)) (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) :
    VsKeepA σ σ' := by
  refine VsKeepA.ofKey (Prod.ext ?_ ha)
  funext q
  show vsOf (σ'.kheap q) = vsOf (σ.kheap q)
  rw [hk]
  by_cases hq : q = p
  · subst hq
    simp only [Function.update_self, hold, vsOf, hn, hn', if_false]
  · rw [Function.update_of_ne hq]

theorem VsKeepA.of_heap {σ σ' : State Z} (hk : σ'.kheap = σ.kheap)
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) : VsKeepA σ σ' :=
  VsKeepA.ofKey (Prod.ext (by funext q; show vsOf (σ'.kheap q) = vsOf (σ.kheap q); rw [hk]) ha)

/-- Every object that differs is a non-VSpace object replaced by a non-VSpace object. -/
theorem VsKeepA.of_diff {σ σ' : State Z}
    (hd : ∀ x, σ'.kheap x = σ.kheap x ∨ ∃ o o', σ.kheap x = some o ∧ σ'.kheap x = some o' ∧ ¬ IsVsObj o ∧ ¬ IsVsObj o')
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) : VsKeepA σ σ' := by
  refine VsKeepA.ofKey (Prod.ext ?_ ha)
  funext x
  show vsOf (σ'.kheap x) = vsOf (σ.kheap x)
  rcases hd x with e | ⟨o, o', h1, h2, n1, n2⟩
  · rw [e]
  · rw [h1, h2]; simp [vsOf, n1, n2]

theorem VsKeepA.rootShift {σ σ' : State Z} (h : VsKeepA σ σ') (r : ObjRef) :
    rootShift (σ'.kheap r) = rootShift (σ.kheap r) := by
  rw [← rootShift_vsOf (σ'.kheap r), h.vs r, rootShift_vsOf]

/-- The same key means the same reach. -/
theorem VsReach.of_keep {σ σ' : State Z} (h : VsKeepA σ σ') {q : ObjRef} {sh : Nat} (hr : VsReach σ' q sh) :
    VsReach σ q sh := by
  have ht := h.table
  have key : ∀ q ko, σ'.kheap q = some ko → IsVsObj ko → σ.kheap q = some ko := fun q ko hk hv => (h.obj q hv).1 hk
  induction hr with
  | pool hi p f hp hf => exact .pool hi p f (by rw [← ht]; exact hp) ((h.obj p (by simp [IsVsObj])).1 hf)
  | root pl sh r ko hr hk hpe ih =>
    rw [h.rootShift r]
    exact .root pl sh r ko ih (key pl ko hk hpe.vs) hpe
  | child q sh ko e p hr hk hpe ht2 hsh hp ih =>
    exact .child q sh ko e p ih (key q ko hk hpe.vs) hpe ht2 hsh hp

theorem VsEdge.vs {ko : KernelObject} {sh : Nat} {x : ObjRef × Auth} (hx : x ∈ VsEdge ko sh) : IsVsObj ko := by
  simp only [VsEdge, Set.mem_setOf_eq] at hx
  rcases hx with ⟨r, hr, -⟩ | ⟨e, he, -⟩
  · exact hr.vs
  · exact he.vs

theorem stateVrefs_subset_of_keep {σ σ' : State Z} (h : VsKeepA σ σ') (q : ObjRef) :
    stateVrefs σ' q ⊆ stateVrefs σ q := by
  rintro x ⟨sh, ko, hr, hk, hx⟩
  exact ⟨sh, ko, hr.of_keep h, (h.obj q (VsEdge.vs hx)).1 hk, hx⟩

end

end Fl4ProofsA64.P4
