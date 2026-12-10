/-
P4 (DESIGN.md §9), S4a, AArch64: **writing a PTE into a table of the subject's label keeps `PasRefined`** (the map
direction; l4v `store_pte_pas_refined`, `perform_page_table_invocation_pas_refined` / `perform_page_invocation_pas_refined`
map cases).

* `PteEdge e sh`: the `stateVrefs` edges one entry `e` of a table at shift `sh` gives.
* `MapPre aag σ Q e` ([J-empty], [W-link]): the edges of `e` at every shift `Q` is reached with are in the policy from `Q`'s label, and a table `e` links
  is a distinct page table of `σ` with only invalid entries (l4v: an unmapped table is empty; not a pool, so `root` gives
  nothing new).
* `VsReach.of_pteGrow`, `stateVrefs_pteGrow`: after the write, everything reached is reached before, or is the newly
  linked table (which has no edges).
* `storePte_map_step`: `Integrity ∧ PasRefined ∧ VsStep` for `storePte ptT p e` with `Q = tableBase ptT p` owned.
-/
import Fl4ProofsA64.P4.AcVsOps2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- The edges one entry gives from a table at shift `sh` (the entry disjunct of `VsEdge`). -/
def PteEdge (e : PTE) (sh : Nat) : Set (ObjRef × Auth) :=
  {x | pageBits < sh ∧
    ((∃ pa sm ab rt, e = .pagePTE pa sm ab rt ∧ x.1 ∈ ptrRange (ptrFromPAddr pa) sh ∧ x.2 ∈ pteAuth rt ab) ∨
      (e.isPageTablePTE = true ∧ x = (pptrFromPte e, .control)))}

/-- The premises of a map write of `e` into the table `Q` (module docstring). -/
structure MapPre (aag : PASA L) (σ : State Z) (Q : ObjRef) (e : PTE) : Prop where
  edges : ∀ sh x, VsReach σ Q sh → x ∈ PteEdge e sh → (aag.objAbs Q, x.2, aag.objAbs x.1) ∈ aag.policy
  newTbl : e.isPageTablePTE = true → ∃ pt0, σ.kheap (pptrFromPte e) = some (.archObj (.pageTable pt0)) ∧
    (∀ e0, PteIn (.archObj (.pageTable pt0)) e0 → e0 = .invalidPTE) ∧ pptrFromPte e ≠ Q

theorem ptUpd_grow (pt : PT) (idx : Word) (e : PTE) (x : PTE)
    (h : PteIn (.archObj (.pageTable (ptUpd pt idx e))) x) : PteIn (.archObj (.pageTable pt)) x ∨ x = e := by
  cases pt with
  | vsRootPT f =>
    simp only [ptUpd, PteIn] at h ⊢
    obtain ⟨i, rfl⟩ := h
    by_cases hi : i = ucast vsIndexLen idx
    · subst hi; right; simp
    · left; exact ⟨i, by simp [Function.update_of_ne hi]⟩
  | normalPT f =>
    simp only [ptUpd, PteIn] at h ⊢
    obtain ⟨i, rfl⟩ := h
    by_cases hi : i = ucast ptIndexLen idx
    · subst hi; right; simp
    · left; exact ⟨i, by simp [Function.update_of_ne hi]⟩

theorem rootShift_pageTable (pt : PT) : rootShift (some (.archObj (.pageTable pt))) = ptBitsLeft maxPtLevel := by
  simp [rootShift]

theorem VsReach.of_pteGrow {σ σ' : State Z} {Q : ObjRef} {pt : PT} {idx : Word} {e : PTE}
    (hold : σ.kheap Q = some (.archObj (.pageTable pt)))
    (hk : σ'.kheap = Function.update σ.kheap Q (some (.archObj (.pageTable (ptUpd pt idx e)))))
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hT : e.isPageTablePTE = true → ∃ pt0, σ.kheap (pptrFromPte e) = some (.archObj (.pageTable pt0)) ∧
      (∀ e0, PteIn (.archObj (.pageTable pt0)) e0 → e0 = .invalidPTE) ∧ pptrFromPte e ≠ Q)
    {q : ObjRef} {sh : Nat} (hr : VsReach σ' q sh) :
    VsReach σ q sh ∨ (e.isPageTablePTE = true ∧ q = pptrFromPte e ∧ ∃ sh0, VsReach σ Q sh0 ∧ pageBits < sh0 ∧ sh = sh0 - 9) := by
  have back : ∀ q ko0, σ'.kheap q = some ko0 →
      (q ≠ Q ∧ σ.kheap q = some ko0) ∨ (q = Q ∧ ko0 = .archObj (.pageTable (ptUpd pt idx e))) := by
    intro q ko0 hq
    by_cases hqp : q = Q
    · subst hqp; rw [hk, Function.update_self] at hq; exact Or.inr ⟨rfl, (Option.some.inj hq).symm⟩
    · left; rw [hk, Function.update_of_ne hqp] at hq; exact ⟨hqp, hq⟩
  have hrs : ∀ r, rootShift (σ'.kheap r) = rootShift (σ.kheap r) := by
    intro r
    by_cases hrp : r = Q
    · subst hrp; rw [hk, Function.update_self, hold, rootShift_pageTable, rootShift_pageTable]
    · rw [hk, Function.update_of_ne hrp]
  induction hr with
  | pool hi p0 f hp0 hf =>
    rcases back p0 _ hf with ⟨-, hf'⟩ | ⟨-, e'⟩
    · exact Or.inl (.pool hi p0 f (by rw [← ha]; exact hp0) hf')
    · cases e'
  | root pl sh0 r ko0 hr' hk' hpe ih =>
    rw [hrs r]
    rcases back pl _ hk' with ⟨hne, hk''⟩ | ⟨-, e'⟩
    · rcases ih with ih | ⟨ht, hq, -⟩
      · exact Or.inl (.root pl sh0 r ko0 ih hk'' hpe)
      · exfalso
        obtain ⟨pt0, hpt0, -, hne2⟩ := hT ht
        rw [hq, hpt0] at hk''
        cases hk''
        simp [PoolEnt] at hpe
    · subst e'; simp [PoolEnt] at hpe
  | child q0 sh0 ko0 e0 p0 hr' hk' hpe ht2 hsh hpp ih =>
    rcases back q0 _ hk' with ⟨hne, hk''⟩ | ⟨hqQ, e'⟩
    · rcases ih with ih | ⟨ht, hq, -⟩
      · exact Or.inl (.child q0 sh0 ko0 e0 p0 ih hk'' hpe ht2 hsh hpp)
      · exfalso
        obtain ⟨pt0, hpt0, hemp, hne2⟩ := hT ht
        rw [hq, hpt0] at hk''
        cases hk''
        rw [hemp e0 hpe] at ht2
        simp [PTE.isPageTablePTE] at ht2
    · subst e'
      subst hqQ
      rcases ptUpd_grow pt idx e e0 hpe with hpe' | rfl
      · rcases ih with ih | ⟨ht, hq, -⟩
        · exact Or.inl (.child q0 sh0 _ e0 p0 ih hold hpe' ht2 hsh hpp)
        · exfalso
          obtain ⟨pt0, hpt0, -, hne2⟩ := hT ht
          exact hne2 hq.symm
      · rcases ih with ih | ⟨ht, hq, -⟩
        · exact Or.inr ⟨ht2, hpp, sh0, ih, hsh, rfl⟩
        · exfalso
          obtain ⟨pt0, hpt0, -, hne2⟩ := hT ht
          exact hne2 hq.symm

theorem stateVrefs_pteGrow {σ σ' : State Z} {Q : ObjRef} {pt : PT} {idx : Word} {e : PTE}
    (hold : σ.kheap Q = some (.archObj (.pageTable pt)))
    (hk : σ'.kheap = Function.update σ.kheap Q (some (.archObj (.pageTable (ptUpd pt idx e)))))
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) (hm : MapPre aag σ Q e) (q : ObjRef)
    (x : ObjRef × Auth) (hx : x ∈ stateVrefs σ' q) :
    x ∈ stateVrefs σ q ∨ (aag.objAbs q, x.2, aag.objAbs x.1) ∈ aag.policy := by
  obtain ⟨sh, ko, hr, hq, hx⟩ := hx
  rcases VsReach.of_pteGrow hold hk ha hm.newTbl hr with hr0 | ⟨ht, hq0, -⟩
  · by_cases hqQ : q = Q
    · subst hqQ
      rw [hk, Function.update_self] at hq
      cases Option.some.inj hq
      simp only [VsEdge, Set.mem_setOf_eq] at hx
      rcases hx with ⟨r, hr', -⟩ | ⟨e0, hpe, hsh, hc⟩
      · simp [PoolEnt] at hr'
      · rcases ptUpd_grow pt idx e e0 hpe with hpe' | rfl
        · exact Or.inl ⟨sh, _, hr0, hold, Or.inr ⟨e0, hpe', hsh, hc⟩⟩
        · exact Or.inr (hm.edges sh x hr0 ⟨hsh, hc⟩)
    · rw [hk, Function.update_of_ne hqQ] at hq
      exact Or.inl ⟨sh, ko, hr0, hq, hx⟩
  · exfalso
    obtain ⟨pt0, hpt0, hemp, hne⟩ := hm.newTbl ht
    rw [hq0] at hq
    rw [hk, Function.update_of_ne hne, hpt0] at hq
    cases Option.some.inj hq
    simp only [VsEdge, Set.mem_setOf_eq] at hx
    rcases hx with ⟨r, hr', -⟩ | ⟨e0, hpe, hsh, hc⟩
    · simp [PoolEnt] at hr'
    · rw [hemp e0 hpe] at hc
      rcases hc with ⟨pa, sm, ab, rt, h1, -⟩ | ⟨h1, -⟩ <;> simp_all [PTE.isPageTablePTE]

/-- **Writing `e` into a table of the subject's label keeps `PasRefined`** (module docstring). -/
theorem storePte_map_step {σ : State Z} (hp : PasRefined aag σ) {ptT : PtType} {p : ObjRef} {e : PTE}
    (hown : aag.objAbs (tableBase ptT p) = aag.subject) (hm : MapPre aag σ (tableBase ptT p) e)
    {x : Unit × State Z} (h : x ∈ ((storePte ptT p e : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ VsStep σ x.2 := by
  have hv := VsStep.storePte h
  obtain ⟨pt, hk, rfl⟩ := storePte_mem h
  refine ⟨Integrity.of_ownedUpd σ _ _ hown, ?_, hv⟩
  refine hp.of_vsGrow hv.nv hv.cdt hv.irq (fun q y hy => ?_) (fun hi p0 hp0 => Or.inl (by rw [← hv.asid]; exact hp0))
    (fun asid pp root f ht hf he => ?_)
  · exact stateVrefs_pteGrow (σ' := updHeap σ (tableBase ptT p) (.archObj (.pageTable (ptUpd pt (tableIndex ptT p) e)))) hk rfl rfl hm q y hy
  · by_cases hpp : pp = tableBase ptT p
    · subst hpp
      simp only [updHeap, Function.update_self, Option.some.injEq] at hf
      cases hf
    · simp only [updHeap, Function.update_of_ne hpp] at hf
      exact Or.inl ⟨by rw [← hv.asid]; exact ht, f, hf, he⟩

end

end Fl4ProofsA64.P4
