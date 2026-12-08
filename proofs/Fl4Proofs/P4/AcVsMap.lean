/-
P4 (DESIGN.md §9), S2f, x86 line `x86-AcVs-map`: **`PasRefined` across a map that adds leaf frames** (l4v `store_pte_pas_refined` for a PTE that maps a frame).

`PasRefined.of_vsLeaf`: replacing one VSpace object `ko` by `ko'` that has no more reach than `ko` (`VsObjReach`: no new table edge, no new pool entry) keeps
`PasRefined` when every new `VsEdge` (a frame the entry maps) is already in the policy at the table's label. The map direction of `AcVsShrink.of_vsGrow` for
the case that cannot change reachability; linking a table (a new `VsTable` edge) is separate and needs `[J-x86-link]`.
-/
import Fl4Proofs.P4.AcInvArch

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem PasRefined.of_vsLeaf {σ σ' : State Z} {p : ObjRef} {ko ko' : KernelObject} (hp : PasRefined aag σ)
    (hold : σ.kheap p = some ko) (hk : σ'.kheap = Function.update σ.kheap p (some ko'))
    (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) (hc : σ'.cdt = σ.cdt)
    (hi : σ'.interruptIrqNode = σ.interruptIrqNode) (h : VsObjReach ko ko')
    (hedge : ∀ x ∈ VsEdge ko', x ∈ VsEdge ko ∨ (aag.objAbs p, x.2, aag.objAbs x.1) ∈ aag.policy) :
    PasRefined aag σ' := by
  have nv : NvEq σ σ' := fun q ko0 hn => by
    by_cases hq : q = p
    · subst hq
      rw [hk, Function.update_self, hold]
      constructor
      · intro e; exact absurd (Option.some.inj e ▸ h.vs.2) hn
      · intro e; exact absurd (Option.some.inj e ▸ h.vs.1) hn
    · rw [hk, Function.update_of_ne hq]
  refine PasRefined.of_vsGrow hp nv hc hi (fun q x hx => ?_)
    (fun hi' p0 hp0 => Or.inl (by rw [← ha]; exact hp0)) (fun asid pp root f ht hf he => ?_)
  · obtain ⟨ko0, hr, hq, hxe⟩ := hx
    have hr0 := hr.of_objShrink hold hk ha h
    by_cases hqp : q = p
    · subst hqp
      rw [hk, Function.update_self] at hq
      cases hq
      rcases hedge x hxe with h1 | h1
      · exact Or.inl ⟨ko, hr0, hold, h1⟩
      · exact Or.inr h1
    · rw [hk, Function.update_of_ne hqp] at hq
      exact Or.inl ⟨ko0, hr0, hq, hxe⟩
  · refine Or.inl ⟨by rw [← ha]; exact ht, ?_⟩
    by_cases hpp : pp = p
    · subst hpp
      rw [hk, Function.update_self] at hf
      have e := (Option.some.inj hf).symm
      obtain ⟨f0, e0⟩ := h.isPool f e.symm
      refine ⟨f0, by rw [hold, e0], ?_⟩
      cases hf1 : f (asidLowBitsOf asid) with
      | none => rw [hf1] at he; simp [nativeAsidRoot] at he
      | some w =>
        rw [h.pool f f0 e.symm e0 _ w hf1]
        rw [hf1] at he
        exact he
    · rw [hk, Function.update_of_ne hpp] at hf
      exact ⟨f, hf, he⟩

/-- Replacing a subject-owned VSpace object by one with no more reach, whose new frame edges are in the policy. -/
theorem growStep {σ σ' : State Z} (hp : PasRefined aag σ) {b : ObjRef} {ko ko' : KernelObject} (hold : σ.kheap b = some ko)
    (hown : aag.objAbs b = aag.subject) (h : VsObjReach ko ko')
    (hedge : ∀ x ∈ VsEdge ko', x ∈ VsEdge ko ∨ (aag.objAbs b, x.2, aag.objAbs x.1) ∈ aag.policy)
    (he : σ' = updHeap σ b ko') : PIVS aag σ σ' := by
  subst he
  exact ⟨Integrity.of_ownedUpd σ b ko' hown, hp.of_vsLeaf hold rfl rfl rfl rfl h hedge, KS.of_vsUpd hold h⟩

/-- **A PTE written into a subject-owned page table** (leaf: no reach change); the frame it maps is covered by the policy (`hnew`). -/
theorem storePte_map_step {s : State Z} (hp : PasRefined aag s) {slot b : ObjRef} (hb : slot &&& ~~~(mask ptBits) = b)
    {f : BitVec 9 → PTE} (hk : s.kheap b = some (.archObj (.pageTable f))) (hown : aag.objAbs b = aag.subject) {e : PTE}
    (hnew : ∀ fr at' r', e = .smallPagePTE fr at' r' → ∀ o ∈ ptrRange (ptrFromPAddr fr) 12, ∀ a ∈ vspaceCapRightsToAuth r',
      (aag.objAbs b, a, aag.objAbs o) ∈ aag.policy)
    {x : Unit × State Z} (hx : x ∈ ((storePte slot e : SMonad Z Unit) s).1) : PIVS aag s x.2 := by
  obtain ⟨t, hk', ex⟩ := storePte_mem hx
  rw [hb] at hk' ex
  obtain rfl : f = t := by simpa using hk.symm.trans hk'
  rw [ex]
  refine growStep hp hk hown ⟨⟨by simp [IsVsObj], by simp [IsVsObj]⟩, fun q hq => by simp [VsTable] at hq,
    fun r hr => by simp [PoolEnt] at hr, fun f' f0 h1 h2 => by simp at h1 h2, fun f' h => by simp at h⟩ ?_ rfl
  rintro x (⟨r, hr, -⟩ | ⟨q, hq, -⟩ | ⟨q, n, r, hf, hm, ha⟩)
  · simp [PoolEnt] at hr
  · simp [VsTable] at hq
  · obtain ⟨i, fr, at', hi, hq, hn⟩ := hf
    by_cases hid : i = ucast 9 ((slot &&& mask ptBits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      subst hq; subst hn
      exact Or.inr (hnew fr at' r hi _ hm _ ha)
    · rw [Function.update_of_ne hid] at hi
      exact Or.inl (Or.inr (Or.inr ⟨q, n, r, ⟨i, fr, at', hi, hq, hn⟩, hm, ha⟩))

/-- **A PDE written into a subject-owned page directory** (leaf: it is not a table link); the frame it maps is covered by the policy (`hnew`). -/
theorem storePde_map_step {s : State Z} (hp : PasRefined aag s) {slot b : ObjRef} (hb : slot &&& ~~~(mask pdBits) = b)
    {f : BitVec 9 → PDE} (hk : s.kheap b = some (.archObj (.pageDirectory f))) (hown : aag.objAbs b = aag.subject) {e : PDE}
    (hleaf : ∀ t at' r, e ≠ .pageTablePDE t at' r)
    (hnew : ∀ fr at' r', e = .largePagePDE fr at' r' → ∀ o ∈ ptrRange (ptrFromPAddr fr) 21, ∀ a ∈ vspaceCapRightsToAuth r',
      (aag.objAbs b, a, aag.objAbs o) ∈ aag.policy)
    {x : Unit × State Z} (hx : x ∈ ((storePde slot e : SMonad Z Unit) s).1) : PIVS aag s x.2 := by
  obtain ⟨t, hk', ex⟩ := storePde_mem hx
  rw [hb] at hk' ex
  obtain rfl : f = t := by simpa using hk.symm.trans hk'
  rw [ex]
  refine growStep hp hk hown ⟨⟨by simp [IsVsObj], by simp [IsVsObj]⟩, fun q hq => ?_,
    fun r hr => by simp [PoolEnt] at hr, fun f' f0 h1 h2 => by simp at h1 h2, fun f' h => by simp at h⟩ ?_ rfl
  · obtain ⟨i, t', at', r, hi, hq'⟩ := hq
    by_cases hid : i = ucast 9 ((slot &&& mask pdBits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      exact absurd hi (hleaf _ _ _)
    · rw [Function.update_of_ne hid] at hi
      exact ⟨i, t', at', r, hi, hq'⟩
  rintro x (⟨r, hr, -⟩ | ⟨q, hq, e1⟩ | ⟨q, n, r, hf, hm, ha⟩)
  · simp [PoolEnt] at hr
  · obtain ⟨i, t', at', r, hi, hq'⟩ := hq
    by_cases hid : i = ucast 9 ((slot &&& mask pdBits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      exact absurd hi (hleaf _ _ _)
    · rw [Function.update_of_ne hid] at hi
      exact Or.inl (Or.inr (Or.inl ⟨q, ⟨i, t', at', r, hi, hq'⟩, e1⟩))
  · obtain ⟨i, fr, at', hi, hq, hn⟩ := hf
    by_cases hid : i = ucast 9 ((slot &&& mask pdBits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      subst hq; subst hn
      exact Or.inr (hnew fr at' r hi _ hm _ ha)
    · rw [Function.update_of_ne hid] at hi
      exact Or.inl (Or.inr (Or.inr ⟨q, n, r, ⟨i, fr, at', hi, hq, hn⟩, hm, ha⟩))

/-- **A PDPTE written into a subject-owned pd pointer table** (leaf: it is not a table link); the frame it maps is covered by the policy (`hnew`). -/
theorem storePdpte_map_step {s : State Z} (hp : PasRefined aag s) {slot b : ObjRef} (hb : slot &&& ~~~(mask pdptBits) = b)
    {f : BitVec 9 → PDPTE} (hk : s.kheap b = some (.archObj (.pdPointerTable f))) (hown : aag.objAbs b = aag.subject) {e : PDPTE}
    (hleaf : ∀ t at' r, e ≠ .pageDirectoryPDPTE t at' r)
    (hnew : ∀ fr at' r', e = .hugePagePDPTE fr at' r' → ∀ o ∈ ptrRange (ptrFromPAddr fr) 30, ∀ a ∈ vspaceCapRightsToAuth r',
      (aag.objAbs b, a, aag.objAbs o) ∈ aag.policy)
    {x : Unit × State Z} (hx : x ∈ ((storePdpte slot e : SMonad Z Unit) s).1) : PIVS aag s x.2 := by
  obtain ⟨t, hk', ex⟩ := storePdpte_mem hx
  rw [hb] at hk' ex
  obtain rfl : f = t := by simpa using hk.symm.trans hk'
  rw [ex]
  refine growStep hp hk hown ⟨⟨by simp [IsVsObj], by simp [IsVsObj]⟩, fun q hq => ?_,
    fun r hr => by simp [PoolEnt] at hr, fun f' f0 h1 h2 => by simp at h1 h2, fun f' h => by simp at h⟩ ?_ rfl
  · obtain ⟨i, t', at', r, hi, hq'⟩ := hq
    by_cases hid : i = ucast 9 ((slot &&& mask pdptBits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      exact absurd hi (hleaf _ _ _)
    · rw [Function.update_of_ne hid] at hi
      exact ⟨i, t', at', r, hi, hq'⟩
  rintro x (⟨r, hr, -⟩ | ⟨q, hq, e1⟩ | ⟨q, n, r, hf, hm, ha⟩)
  · simp [PoolEnt] at hr
  · obtain ⟨i, t', at', r, hi, hq'⟩ := hq
    by_cases hid : i = ucast 9 ((slot &&& mask pdptBits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      exact absurd hi (hleaf _ _ _)
    · rw [Function.update_of_ne hid] at hi
      exact Or.inl (Or.inr (Or.inl ⟨q, ⟨i, t', at', r, hi, hq'⟩, e1⟩))
  · obtain ⟨i, fr, at', hi, hq, hn⟩ := hf
    by_cases hid : i = ucast 9 ((slot &&& mask pdptBits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      subst hq; subst hn
      exact Or.inr (hnew fr at' r hi _ hm _ ha)
    · rw [Function.update_of_ne hid] at hi
      exact Or.inl (Or.inr (Or.inr ⟨q, n, r, ⟨i, fr, at', hi, hq, hn⟩, hm, ha⟩))

/-- **The mapped cap's policy**: a page cap that gets its mapping data `(asid, v)` for an ASID of the subject stays `CapPolicyOk` (objects and rights are the
old cap's). -/
theorem capPolicy_mapped {σ : State Z} (hp : PasRefined aag σ) {ctSlot : CslotPtr} {dev : Bool} {base : ObjRef} {R : CapRights}
    {mt mt' : VMMapType} {sz : VMPageSize} {m0 : Option (Asid × VSpaceRef)} {asid : Asid} {v : VSpaceRef}
    (hs : aag.objAbs ctSlot.1 = aag.subject) (hasid : aag.asidAbs asid = aag.subject)
    (hc0 : capsOfState σ ctSlot = some (.archObjectCap (.pageCap dev base R mt sz m0))) :
    CapPolicyOk aag σ ctSlot.1 (.archObjectCap (.pageCap dev base R mt' sz (some (asid, v)))) := by
  have h0 := CapPolicyOk.of_slot hp hc0
  exact
    { objs := fun a o ho ha => h0.objs a o (by simpa [objRefsAc, archObjRefsAc] using ho)
        (by simpa [capAuthConferred, archCapAuthConferred] using ha)
      untyped := fun o ho => by simp [untypedRange] at ho
      reply := fun r r' rep t a hc => by cases hc
      replyLbl := fun r r' hc => by cases hc
      replyGrantOk := fun r r' hc => by cases hc
      asid := fun a asid' hc ha => by
        cases hc
        obtain ⟨v', hv'⟩ := ha
        have e : asid = asid' := (Prod.mk.inj (Option.some.inj hv')).1
        subst e
        rw [hs, hasid]
        exact hp.wf.2.1 _
      irq := fun i hi => by simp [capIrqsControlled] at hi
      io := fun f l o q hc => by cases hc }

/-- **`setCap` then the rest**: the first step of every map invocation. The rest gets `PasRefined` and the heap agreeing with `σ` off the slot's object. -/
theorem mapPrefix_step {σ : State Z} (hp : PasRefined aag σ) {cap : Cap} {ctSlot : CslotPtr}
    (hs : aag.objAbs ctSlot.1 = aag.subject) (hpol : CapPolicyOk aag σ ctSlot.1 cap) {β : Type} {R : SMonad Z β}
    (hR : ∀ s1 : State Z, PasRefined aag s1 → (∀ q, q ≠ ctSlot.1 → s1.kheap q = σ.kheap q) →
      ∀ y ∈ (R s1).1, Integrity aag s1 y.2 ∧ PasRefined aag y.2)
    {y : β × State Z} (h : y ∈ (((do setCap cap ctSlot; R) : SMonad Z β) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨I1, P1, -⟩ := setCap_step hp hs hpol h1
  obtain ⟨ko, ko', hk, hup, e⟩ := setCap_mem h1
  have hagree : ∀ q, q ≠ ctSlot.1 → s1.kheap q = σ.kheap q := fun q hq => by
    have := (Prod.mk.inj e).2
    rw [this]
    simp [updHeap, Function.update_of_ne hq]
  obtain ⟨I2, P2⟩ := hR s1 P1 hagree y h2
  exact ⟨Integrity.trans I1 I2, P2⟩

/-- The frame a leaf entry maps is covered by the cap `c0` in `ctSlot`: its policy edges (subject label on both sides). -/
theorem frameEdge_policy {σ : State Z} (hp : PasRefined aag σ) {ctSlot : CslotPtr} {c0 : Cap} {b q : ObjRef} {n : Nat} {r : CapRights}
    (hs : aag.objAbs ctSlot.1 = aag.subject) (hb : aag.objAbs b = aag.subject) (hc0 : capsOfState σ ctSlot = some c0)
    (hcov : ∀ o ∈ ptrRange q n, ∀ a ∈ vspaceCapRightsToAuth r, o ∈ objRefsAc c0 ∧ a ∈ capAuthConferred c0) :
    ∀ o ∈ ptrRange q n, ∀ a ∈ vspaceCapRightsToAuth r, (aag.objAbs b, a, aag.objAbs o) ∈ aag.policy := by
  intro o ho a ha
  obtain ⟨h1, h2⟩ := hcov o ho a ha
  have := hp.objs _ _ _ (.caps ctSlot c0 o a hc0 h1 h2)
  rwa [hs, ← hb] at this

/-- **What the decode gives about a mapping entry** (`[J-decode]`): the table the slot lies in is the subject's and of the entry's level, and the frame
the entry maps lies in the cap's object with rights the cap confers. -/
def MapEntryOk (aag : PASX L) (σ : State Z) (c0 : Cap) : VMPageEntry × ObjRef → Prop
  | (.vmPTE pte, slot) => ∃ f, σ.kheap (slot &&& ~~~(mask ptBits)) = some (.archObj (.pageTable f)) ∧
      aag.objAbs (slot &&& ~~~(mask ptBits)) = aag.subject ∧
      ∀ fr at' r', pte = .smallPagePTE fr at' r' → ∀ o ∈ ptrRange (ptrFromPAddr fr) 12, ∀ a ∈ vspaceCapRightsToAuth r',
        o ∈ objRefsAc c0 ∧ a ∈ capAuthConferred c0
  | (.vmPDE pde, slot) => ∃ f, σ.kheap (slot &&& ~~~(mask pdBits)) = some (.archObj (.pageDirectory f)) ∧
      aag.objAbs (slot &&& ~~~(mask pdBits)) = aag.subject ∧ (∀ t at' r, pde ≠ .pageTablePDE t at' r) ∧
      ∀ fr at' r', pde = .largePagePDE fr at' r' → ∀ o ∈ ptrRange (ptrFromPAddr fr) 21, ∀ a ∈ vspaceCapRightsToAuth r',
        o ∈ objRefsAc c0 ∧ a ∈ capAuthConferred c0
  | (.vmPDPTE pdpte, slot) => ∃ f, σ.kheap (slot &&& ~~~(mask pdptBits)) = some (.archObj (.pdPointerTable f)) ∧
      aag.objAbs (slot &&& ~~~(mask pdptBits)) = aag.subject ∧ (∀ t at' r, pdpte ≠ .pageDirectoryPDPTE t at' r) ∧
      ∀ fr at' r', pdpte = .hugePagePDPTE fr at' r' → ∀ o ∈ ptrRange (ptrFromPAddr fr) 30, ∀ a ∈ vspaceCapRightsToAuth r',
        o ∈ objRefsAc c0 ∧ a ∈ capAuthConferred c0

end

end Fl4Proofs.P4
