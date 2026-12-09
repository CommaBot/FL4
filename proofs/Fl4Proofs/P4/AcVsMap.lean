/-
P4 (DESIGN.md §9), S2f, x86 line `x86-AcVs-map`: **`PasRefined` across a map that adds leaf frames** (l4v `store_pte_pas_refined` for a PTE that maps a frame).

`PasRefined.of_vsLeaf`: replacing one VSpace object `ko` by `ko'` that has no more reach than `ko` (`VsObjReach`: no new table edge, no new pool entry) keeps
`PasRefined` when every new `VsEdge` (a frame the entry maps) is already in the policy at the table's label. The map direction of `AcVsShrink.of_vsGrow` for
the case that cannot change reachability; linking a table (a new `VsTable` edge) is separate and needs the decode's `FreshTab` (`[decode-out]`, provided by item 3).
-/
import Fl4Proofs.P4.AcInvArch
import Fl4Proofs.P4.AcUtInit
import Fl4Proofs.P3.VsMakePoolSpec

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
  exact ⟨Integrity.of_ownedUpd σ b ko' hown, hp.of_vsLeaf hold rfl rfl rfl rfl h hedge, VsKS.of_vsUpd hold h⟩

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
      io := fun f l o q hc => (by cases hc), ioCtl := fun hc => by cases hc }

/-- **`setCap` then the rest**: the first step of every map invocation. The rest gets `PasRefined` and the heap agreeing with `σ` off the slot's object. -/
theorem mapPrefix_step {σ : State Z} (hp : PasRefined aag σ) {cap : Cap} {ctSlot : CslotPtr}
    (hs : aag.objAbs ctSlot.1 = aag.subject) (hpol : CapPolicyOk aag σ ctSlot.1 cap) {β : Type} {R : SMonad Z β}
    (hR : ∀ s1 : State Z, PasRefined aag s1 → ((∀ q, q ≠ ctSlot.1 → s1.kheap q = σ.kheap q) ∧ s1.archState = σ.archState) →
      ∀ y ∈ (R s1).1, Integrity aag s1 y.2 ∧ PasRefined aag y.2)
    {y : β × State Z} (h : y ∈ (((do setCap cap ctSlot; R) : SMonad Z β) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨I1, P1, -⟩ := setCap_step hp hs hpol h1
  obtain ⟨ko, ko', hk, hup, e⟩ := setCap_mem h1
  have hagree : (∀ q, q ≠ ctSlot.1 → s1.kheap q = σ.kheap q) ∧ s1.archState = σ.archState := by
    have := (Prod.mk.inj e).2
    rw [this]
    exact ⟨fun q hq => by simp [updHeap, Function.update_of_ne hq], rfl⟩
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
def MapEntryOk (aag : PASX L) (c0 : Cap) : VMPageEntry × ObjRef → Prop
  | (.vmPTE pte, slot) => aag.objAbs (slot &&& ~~~(mask ptBits)) = aag.subject ∧
      ∀ fr at' r', pte = .smallPagePTE fr at' r' → ∀ o ∈ ptrRange (ptrFromPAddr fr) 12, ∀ a ∈ vspaceCapRightsToAuth r',
        o ∈ objRefsAc c0 ∧ a ∈ capAuthConferred c0
  | (.vmPDE pde, slot) => aag.objAbs (slot &&& ~~~(mask pdBits)) = aag.subject ∧ (∀ t at' r, pde ≠ .pageTablePDE t at' r) ∧
      ∀ fr at' r', pde = .largePagePDE fr at' r' → ∀ o ∈ ptrRange (ptrFromPAddr fr) 21, ∀ a ∈ vspaceCapRightsToAuth r',
        o ∈ objRefsAc c0 ∧ a ∈ capAuthConferred c0
  | (.vmPDPTE pdpte, slot) => aag.objAbs (slot &&& ~~~(mask pdptBits)) = aag.subject ∧ (∀ t at' r, pdpte ≠ .pageDirectoryPDPTE t at' r) ∧
      ∀ fr at' r', pdpte = .hugePagePDPTE fr at' r' → ∀ o ∈ ptrRange (ptrFromPAddr fr) 30, ∀ a ∈ vspaceCapRightsToAuth r',
        o ∈ objRefsAc c0 ∧ a ∈ capAuthConferred c0

theorem capsOfState_nonVs {σ : State Z} {p : CslotPtr} {c : Cap} (h : capsOfState σ p = some c) :
    ∃ ko, σ.kheap p.1 = some ko ∧ ¬ IsVsObj ko := by
  unfold capsOfState at h
  cases hk : σ.kheap p.1 with
  | none => rw [hk] at h; cases h
  | some ko => rw [hk] at h; exact ⟨ko, rfl, capOf_some_nonVs h⟩

/-- **`performPageInvocation` of a map** keeps `Integrity` and `PasRefined`: `setCap` of the mapped cap, one leaf store, the paging-cache flush.
Premises (`[J-decode]`, the decode's output): the cap in the slot is an unmapped page cap, the new cap is it with `(asid, v)` for an ASID of the subject,
and `MapEntryOk` for the entry. No new `[J]`: the hardware side is `VsMachP`. -/
theorem pageMap_step [VsMachP] {σ : State Z} (hp : PasRefined aag σ) {ctSlot : CslotPtr} {dev : Bool} {base : ObjRef} {R : CapRights}
    {mt mt' : VMMapType} {sz : VMPageSize} {m0 : Option (Asid × VSpaceRef)} {asid : Asid} {v : VSpaceRef}
    (hs : aag.objAbs ctSlot.1 = aag.subject) (hasid : aag.asidAbs asid = aag.subject)
    (hc0 : capsOfState σ ctSlot = some (.archObjectCap (.pageCap dev base R mt sz m0)))
    {entries : VMPageEntry × ObjRef} {vspace : ObjRef}
    (hent : MapEntryOk aag (.archObjectCap (.pageCap dev base R mt sz m0)) entries)
    {y : List Data × State Z}
    (h : y ∈ ((performPageInvocation (.pageMap (.archObjectCap (.pageCap dev base R mt' sz (some (asid, v)))) ctSlot entries vspace) :
      SMonad Z (List Data)) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold performPageInvocation at h
  dsimp only at h
  refine mapPrefix_step hp hs (capPolicy_mapped hp hs hasid hc0) ?_ h
  intro s1 P1 hagree y hy
  have tail : ∀ (s2 : State Z) (y : List Data × State Z), PIVS aag s1 s2 →
      y ∈ ((do let a ← (pure asid : SMonad Z Asid); invalidatePageStructureCacheAsid (addrFromPPtr vspace) a; pure [] :
        SMonad Z (List Data)) s2).1 → Integrity aag s1 y.2 ∧ PasRefined aag y.2 := by
    intro s2 y PS h4
    obtain ⟨⟨a1, s3⟩, h5, h6⟩ := bind_mem h4
    have hs3 : s3 = s2 := (Prod.mk.inj (pure_mem h5)).2
    rw [hs3] at h6
    obtain ⟨⟨u7, s7⟩, h7, h8⟩ := bind_mem h6
    have PS2 := psc_step PS.pas h7
    rw [pure_mem h8]
    exact ⟨Integrity.trans PS.int PS2.int, PS2.pas⟩
  rcases entries with ⟨e, slot⟩
  cases e with
  | vmPTE pte =>
    obtain ⟨hown, hcov⟩ := hent
    obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem hy
    obtain ⟨t, hk, -⟩ := storePte_mem h3
    exact tail s2 y (storePte_map_step P1 rfl hk hown
      (fun fr at' r' he => frameEdge_policy hp hs hown hc0 (hcov fr at' r' he)) h3) h4
  | vmPDE pde =>
    obtain ⟨hown, hleaf, hcov⟩ := hent
    obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem hy
    obtain ⟨t, hk, -⟩ := storePde_mem h3
    exact tail s2 y (storePde_map_step P1 rfl hk hown hleaf
      (fun fr at' r' he => frameEdge_policy hp hs hown hc0 (hcov fr at' r' he)) h3) h4
  | vmPDPTE pdpte =>
    obtain ⟨hown, hleaf, hcov⟩ := hent
    obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem hy
    obtain ⟨t, hk, -⟩ := storePdpte_mem h3
    exact tail s2 y (storePdpte_map_step P1 rfl hk hown hleaf
      (fun fr at' r' he => frameEdge_policy hp hs hown hc0 (hcov fr at' r' he)) h3) h4

/-! ### Assigning a PML4 to an ASID pool entry -/

/-- **The reach after adding one native pool entry `r`** (a PML4 with an empty user half): the old reach, and `r` itself. -/
theorem VsReach.of_poolAdd {σ σ' : State Z} {p0 : ObjRef} {f0 : AsidLowIndex → Option ObjRef} {lo : AsidLowIndex} {r : ObjRef}
    {fr : BitVec 9 → PML4E} (hold : σ.kheap p0 = some (.archObj (.asidPool f0)))
    (hk : σ'.kheap = Function.update σ.kheap p0 (some (.archObj (.asidPool (Function.update f0 lo (some r))))))
    (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable)
    (hrk : σ.kheap r = some (.archObj (.pageMapL4 fr))) (hrf : ∀ i, UserPml4 i → fr i = .invalidPML4E)
    {q : ObjRef} (h : VsReach σ' q) : VsReach σ q ∨ q = r := by
  have hne : p0 ≠ r := fun e => by rw [e, hrk] at hold; cases hold
  have hr' : σ'.kheap r = some (.archObj (.pageMapL4 fr)) := by rw [hk, Function.update_of_ne (Ne.symm hne)]; exact hrk
  induction h with
  | pool hi p f hp hf =>
    by_cases hpp : p = p0
    · subst hpp
      rw [hk, Function.update_self] at hf
      exact Or.inl (.pool hi p f0 (by rw [← ha]; exact hp) hold)
    · rw [hk, Function.update_of_ne hpp] at hf
      exact Or.inl (.pool hi p f (by rw [← ha]; exact hp) hf)
  | root pl r1 ko hpl hkpl hpe ih =>
    rcases ih with ih | ih
    · by_cases hpp : pl = p0
      · subst hpp
        rw [hk, Function.update_self] at hkpl
        cases hkpl
        obtain ⟨lo', hlo'⟩ := hpe
        by_cases hl : lo' = lo
        · subst hl
          rw [Function.update_self] at hlo'
          simp only [nativeAsidRoot] at hlo'
          split at hlo'
          · exact Or.inr (Option.some.inj hlo').symm
          · cases hlo'
        · rw [Function.update_of_ne hl] at hlo'
          exact Or.inl (.root pl r1 _ ih hold ⟨lo', hlo'⟩)
      · rw [hk, Function.update_of_ne hpp] at hkpl
        exact Or.inl (.root pl r1 ko ih hkpl hpe)
    · subst ih
      rw [hr'] at hkpl
      cases hkpl
      simp [PoolEnt] at hpe
  | child q' p ko hq' hkq ht ih =>
    rcases ih with ih | ih
    · by_cases hqq : q' = p0
      · subst hqq
        rw [hk, Function.update_self] at hkq
        cases hkq
        simp [VsTable] at ht
      · rw [hk, Function.update_of_ne hqq] at hkq
        exact Or.inl (.child q' p ko ih hkq ht)
    · subst ih
      rw [hr'] at hkq
      cases hkq
      obtain ⟨i, t, at', r', hu, hf, -⟩ := ht
      rw [hrf i hu] at hf
      cases hf

theorem storeAsidPoolEntry_mem {σ : State Z} {pool : ObjRef} {asid : Asid} {r : ObjRef} {x : Unit × State Z}
    (h : x ∈ ((storeAsidPoolEntry pool asid (some r) : SMonad Z Unit) σ).1) :
    ∃ f, σ.kheap pool = some (.archObj (.asidPool f)) ∧
      x = ((), updHeap σ pool (.archObj (.asidPool (Function.update f (asidLowBitsOf asid) (some r))))) := by
  unfold storeAsidPoolEntry at h
  obtain ⟨⟨f, s1⟩, hg, h1⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getAsidPool_mem hg
  dsimp only at hk es h1
  subst es
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  unfold setAsidPool at h2
  obtain ⟨old, hold, e5⟩ := setObject_memC h2
  exact ⟨f, hk, e5⟩

/-- **`PasRefined` after assigning the PML4 `r` (empty user half) to the ASID pool entry `lo` of `p0`**: the pool's new `control` edge to `r` and the
ASID labels that address the entry are in the policy. -/
theorem PasRefined.of_poolAssign {σ σ' : State Z} {p0 : ObjRef} {f0 : AsidLowIndex → Option ObjRef} {lo : AsidLowIndex} {r : ObjRef}
    {fr : BitVec 9 → PML4E} (hp : PasRefined aag σ) (hold : σ.kheap p0 = some (.archObj (.asidPool f0)))
    (hk : σ'.kheap = Function.update σ.kheap p0 (some (.archObj (.asidPool (Function.update f0 lo (some r))))))
    (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) (hc : σ'.cdt = σ.cdt)
    (hi : σ'.interruptIrqNode = σ.interruptIrqNode)
    (hrk : σ.kheap r = some (.archObj (.pageMapL4 fr))) (hrf : ∀ i, UserPml4 i → fr i = .invalidPML4E)
    (hedge : (aag.objAbs p0, Auth.control, aag.objAbs r) ∈ aag.policy)
    (hlook : ∀ a, σ.archState.x64AsidTable (asidHighBitsOf a) = some p0 → asidLowBitsOf a = lo →
      (aag.asidAbs a, Auth.control, aag.objAbs r) ∈ aag.policy) : PasRefined aag σ' := by
  have nv : NvEq σ σ' := fun q ko0 hn => by
    by_cases hq : q = p0
    · subst hq
      rw [hk, Function.update_self, hold]
      constructor
      · intro e; exact absurd (Option.some.inj e ▸ (show IsVsObj (.archObj (.asidPool _)) by simp [IsVsObj])) hn
      · intro e; exact absurd (Option.some.inj e ▸ (show IsVsObj (.archObj (.asidPool _)) by simp [IsVsObj])) hn
    · rw [hk, Function.update_of_ne hq]
  refine PasRefined.of_vsGrow hp nv hc hi (fun q x hx => ?_)
    (fun hi' p hp0 => Or.inl (by rw [← ha]; exact hp0)) (fun asid pp root f ht hf he => ?_)
  · obtain ⟨ko0, hr, hq, hxe⟩ := hx
    rcases VsReach.of_poolAdd hold hk ha hrk hrf hr with hr0 | hqr
    · by_cases hqp : q = p0
      · subst hqp
        rw [hk, Function.update_self] at hq
        cases hq
        rcases hxe with ⟨r1, ⟨lo', hlo'⟩, e1⟩ | ⟨p, hp', -⟩ | ⟨p, n, r2, hf, -⟩
        · by_cases hl : lo' = lo
          · subst hl
            rw [Function.update_self] at hlo'
            simp only [nativeAsidRoot] at hlo'
            split at hlo'
            · have e := Option.some.inj hlo'
              rw [e1]
              exact Or.inr (by simpa [← e] using hedge)
            · cases hlo'
          · rw [Function.update_of_ne hl] at hlo'
            exact Or.inl ⟨_, hr0, hold, Or.inl ⟨r1, ⟨lo', hlo'⟩, e1⟩⟩
        · simp [VsTable] at hp'
        · simp [VsFrame] at hf
      · rw [hk, Function.update_of_ne hqp] at hq
        exact Or.inl ⟨ko0, hr0, hq, hxe⟩
    · subst hqr
      have hr' : σ'.kheap q = some (.archObj (.pageMapL4 fr)) := by
        rw [hk, Function.update_of_ne (fun e => by rw [← e, hrk] at hold; cases hold)]; exact hrk
      rw [hr'] at hq
      cases hq
      rcases hxe with ⟨r1, hr1, -⟩ | ⟨p, ⟨i, t, at', r', hu, hf, -⟩, -⟩ | ⟨p, n, r2, hf, -⟩
      · simp [PoolEnt] at hr1
      · rw [hrf i hu] at hf; cases hf
      · simp [VsFrame] at hf
  · by_cases hpp : pp = p0
    · subst hpp
      rw [hk, Function.update_self] at hf
      have e := (Option.some.inj hf).symm
      cases e
      by_cases hl : asidLowBitsOf asid = lo
      · rw [hl, Function.update_self] at he
        simp only [nativeAsidRoot] at he
        split at he
        · have e := Option.some.inj he
          exact Or.inr (by rw [← e]; exact hlook asid (by rw [← ha]; exact ht) hl)
        · cases he
      · rw [Function.update_of_ne hl] at he
        exact Or.inl ⟨by rw [← ha]; exact ht, f0, hold, he⟩
    · rw [hk, Function.update_of_ne hpp] at hf
      exact Or.inl ⟨by rw [← ha]; exact ht, f, hf, he⟩

/-- **`AsidAbsClass`** (a well-formedness of the policy, not a `[J]`): the label `asidAbs` of an ASID depends only on its high 11 and low 9 bits, the bits
that address the ASID table and the pool (`findVspaceForAsid`). A64 needs no such clause: there `asidRepLen = 16 = 9 + 7`, so the high and low bits determine the ASID
(`asid_ext`, `AcVsAsidOk`). On x86 `asidRepLen = 64` and 44 bits do not enter the lookup, so `StateAsidsToPolicy.lookup` demands edges for every `Asid` that
shares the entry, which needs one label for them all. Only about `aag`; every witness policy with a constant `asidAbs` satisfies it. -/
def AsidAbsClass (aag : PASX L) : Prop :=
  ∀ a a', asidHighBitsOf a = asidHighBitsOf a' → asidLowBitsOf a = asidLowBitsOf a' → aag.asidAbs a = aag.asidAbs a'

/-- **`[J-asid-inj]`**: the ASID table is injective on pools (two high-bit entries never name the same pool). This is the x86 counterpart of A64's
`JStage3EntryA.tabInj`, which A64 P3 carries in its entry record and every step keeps; the x86 P3 record `JAtZ` does not carry it (only the EPT-side
`EptCore.PoolInj.tab`, in a different state type). It is therefore an entry-layer premise of P4, carried in from the P3 record; the witness discharges it
concretely (the initial table is empty). Recorded in DESIGN §9 and the x86 PR body. -/
def AsidTabInj (σ : State Z) : Prop :=
  ∀ hi hi' q, σ.archState.x64AsidTable hi = some q → σ.archState.x64AsidTable hi' = some q → hi = hi'

/-- **`performAsidPoolInvocation` (assign)** keeps `Integrity` and `PasRefined`: the PML4 cap gets its ASID (`setCap`), then the pool entry is stored.
Premises (`[J-decode]` / `[J-asid]`): the slot holds an unmapped PML4 cap, the pool, the PML4 and the ASID are the subject's, the PML4's user half is empty
(a fresh root), and every ASID addressing the pool entry has the subject's label (`hAbs` is derived: `hat` the table names the pool at the ASID's high bits, `[decode-out]`; `hinj` the ASID table is injective on pools,
`PoolInj.tab`, which P3's `VsRel` does not carry; `hfac` `asidAbs` depends on the ASID's high and low bits only, a well-formedness of the policy). -/
theorem asidAssign_step {σ : State Z} (hp : PasRefined aag σ) {asid : Asid} {pool : ObjRef} {ctSlot : CslotPtr} {pml4Base : ObjRef}
    {m0 : Option Asid} {f0 : AsidLowIndex → Option ObjRef} {fr : BitVec 9 → PML4E}
    (hs : aag.objAbs ctSlot.1 = aag.subject) (hpoolOwn : aag.objAbs pool = aag.subject) (hr : aag.objAbs pml4Base = aag.subject)
    (hasid : aag.asidAbs asid = aag.subject) (hc0 : capsOfState σ ctSlot = some (.archObjectCap (.pml4Cap pml4Base m0)))
    (hpool : σ.kheap pool = some (.archObj (.asidPool f0))) (hrk : σ.kheap pml4Base = some (.archObj (.pageMapL4 fr)))
    (hrf : ∀ i, UserPml4 i → fr i = .invalidPML4E)
    (hat : σ.archState.x64AsidTable (asidHighBitsOf asid) = some pool)
    (hinj : AsidTabInj σ)
    (hfac : AsidAbsClass aag)
    {y : Unit × State Z} (h : y ∈ ((performAsidPoolInvocation (.assign asid pool ctSlot) : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  have hAbs : ∀ a, σ.archState.x64AsidTable (asidHighBitsOf a) = some pool → asidLowBitsOf a = asidLowBitsOf asid →
      aag.asidAbs a = aag.subject := fun a hta hla => by
    rw [hfac a asid (hinj _ _ _ hta hat) hla]; exact hasid
  unfold performAsidPoolInvocation at h
  dsimp only at h
  obtain ⟨⟨c1, s0⟩, hg, h1⟩ := bind_mem h
  obtain ⟨hc, es⟩ := getCap_memC hg
  dsimp only at hc es h1
  subst es
  rw [hc0] at hc
  have hc1 := (Option.some.inj hc).symm
  subst hc1
  dsimp only at h1
  obtain ⟨ko, hko, hnv⟩ := capsOfState_nonVs hc0
  have hpne : pool ≠ ctSlot.1 := fun e => by
    rw [e, hko] at hpool; exact hnv (by cases Option.some.inj hpool; simp [IsVsObj])
  have hrne : pml4Base ≠ ctSlot.1 := fun e => by
    rw [e, hko] at hrk; exact hnv (by cases Option.some.inj hrk; simp [IsVsObj])
  have h0 := CapPolicyOk.of_slot hp hc0
  refine mapPrefix_step hp hs
    (cap := .archObjectCap (.pml4Cap pml4Base (some asid)))
    { objs := fun a o ho ha => h0.objs a o (by simpa [objRefsAc, archObjRefsAc, aobjRef] using ho)
        (by simpa [capAuthConferred, archCapAuthConferred] using ha)
      untyped := fun o ho => by simp [untypedRange] at ho
      reply := fun r r' rep t a hc => by cases hc
      replyLbl := fun r r' hc => by cases hc
      replyGrantOk := fun r r' hc => by cases hc
      asid := fun a asid' hc ha => by
        cases hc
        have e : asid = asid' := Option.some.inj ha
        subst e
        rw [hs, hasid]
        exact hp.wf.2.1 _
      irq := fun i hi => by simp [capIrqsControlled] at hi
      io := fun f l o q hc => (by cases hc), ioCtl := fun hc => by cases hc } ?_ h1
  intro s1 P1 hag y hy
  obtain ⟨f, hk, ey⟩ := storeAsidPoolEntry_mem hy
  have hk0 : s1.kheap pool = some (.archObj (.asidPool f0)) := by rw [hag.1 _ hpne]; exact hpool
  rw [hk0] at hk
  cases Option.some.inj hk
  have hrk1 : s1.kheap pml4Base = some (.archObj (.pageMapL4 fr)) := by rw [hag.1 _ hrne]; exact hrk
  rw [ey]
  refine ⟨Integrity.of_ownedUpd s1 pool _ hpoolOwn, PasRefined.of_poolAssign P1 hk0 rfl rfl rfl rfl hrk1 hrf ?_ ?_⟩
  · rw [hpoolOwn, hr]; exact P1.wf.2.1 _
  · intro a hta hla
    rw [hag.2] at hta
    rw [hAbs a hta hla, hr]
    exact P1.wf.2.1 _

/-! ### Linking a table (`FreshTab`, `[decode-out]`) -/

/-- The VSpace object `ko'` is `ko` with one more table edge, to `t'` (everything else is `VsObjReach`'s). -/
structure VsObjLink (ko ko' : KernelObject) (t' : ObjRef) : Prop where
  vs : IsVsObj ko ∧ IsVsObj ko'
  table : ∀ p, VsTable ko' p → VsTable ko p ∨ p = t'
  poolEnt : ∀ r, PoolEnt ko' r → PoolEnt ko r
  pool : ∀ f' f, ko' = .archObj (.asidPool f') → ko = .archObj (.asidPool f) → ∀ lo v, f' lo = some v → f lo = some v
  isPool : ∀ f', ko' = .archObj (.asidPool f') → ∃ f, ko = .archObj (.asidPool f)

/-- **`[decode-out]`, provided by item 3** (`decodeX64MMUInvocation` checks the linked cap is a fresh/unmapped table): the linked table `kot` has no table children and no pool entries (a fresh table), so linking it adds only itself to the reach. -/
def FreshTab (kot : KernelObject) : Prop := (∀ p, ¬ VsTable kot p) ∧ ∀ r, ¬ PoolEnt kot r

theorem VsReach.of_linkAdd {σ σ' : State Z} {b t' : ObjRef} {ko ko' kot : KernelObject} (hold : σ.kheap b = some ko)
    (hk : σ'.kheap = Function.update σ.kheap b (some ko')) (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable)
    (hne : b ≠ t') (hkt : σ.kheap t' = some kot) (hfr : FreshTab kot) (h : VsObjLink ko ko' t') {q : ObjRef}
    (hr : VsReach σ' q) : VsReach σ q ∨ q = t' := by
  have ht' : σ'.kheap t' = some kot := by rw [hk, Function.update_of_ne (Ne.symm hne)]; exact hkt
  induction hr with
  | pool hi p f hp hf =>
    by_cases hpp : p = b
    · subst hpp
      rw [hk, Function.update_self] at hf
      obtain ⟨f1, e1⟩ := h.isPool f (Option.some.inj hf).symm.symm
      exact Or.inl (.pool hi p f1 (by rw [← ha]; exact hp) (by rw [hold, e1]))
    · rw [hk, Function.update_of_ne hpp] at hf
      exact Or.inl (.pool hi p f (by rw [← ha]; exact hp) hf)
  | root pl r1 ko0 hpl hkpl hpe ih =>
    rcases ih with ih | ih
    · by_cases hpp : pl = b
      · subst hpp
        rw [hk, Function.update_self] at hkpl
        cases hkpl
        exact Or.inl (.root pl r1 ko ih hold (h.poolEnt r1 hpe))
      · rw [hk, Function.update_of_ne hpp] at hkpl
        exact Or.inl (.root pl r1 ko0 ih hkpl hpe)
    · subst ih
      rw [ht'] at hkpl
      cases hkpl
      exact absurd hpe (hfr.2 r1)
  | child q' p ko0 hq' hkq ht ih =>
    rcases ih with ih | ih
    · by_cases hqq : q' = b
      · subst hqq
        rw [hk, Function.update_self] at hkq
        cases hkq
        rcases h.table p ht with ht1 | ht1
        · exact Or.inl (.child q' p ko ih hold ht1)
        · exact Or.inr ht1
      · rw [hk, Function.update_of_ne hqq] at hkq
        exact Or.inl (.child q' p ko0 ih hkq ht)
    · subst ih
      rw [ht'] at hkq
      cases hkq
      exact absurd ht (hfr.1 p)

/-- **`PasRefined` after linking a fresh table `t'` into a subject table** (the map direction with a new table edge): the new `VsEdge`s of `ko'` and the edges of the
fresh table are in the policy at the right labels. -/
theorem PasRefined.of_vsLink {σ σ' : State Z} {b t' : ObjRef} {ko ko' kot : KernelObject} (hp : PasRefined aag σ)
    (hold : σ.kheap b = some ko) (hk : σ'.kheap = Function.update σ.kheap b (some ko'))
    (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) (hc : σ'.cdt = σ.cdt)
    (hi : σ'.interruptIrqNode = σ.interruptIrqNode) (hne : b ≠ t') (hkt : σ.kheap t' = some kot) (hfr : FreshTab kot)
    (h : VsObjLink ko ko' t')
    (hedge : ∀ x ∈ VsEdge ko', x ∈ VsEdge ko ∨ (aag.objAbs b, x.2, aag.objAbs x.1) ∈ aag.policy)
    (hlink : ∀ x ∈ VsEdge kot, (aag.objAbs t', x.2, aag.objAbs x.1) ∈ aag.policy) : PasRefined aag σ' := by
  have nv : NvEq σ σ' := fun q ko0 hn => by
    by_cases hq : q = b
    · subst hq
      rw [hk, Function.update_self, hold]
      constructor
      · intro e; exact absurd (Option.some.inj e ▸ h.vs.2) hn
      · intro e; exact absurd (Option.some.inj e ▸ h.vs.1) hn
    · rw [hk, Function.update_of_ne hq]
  have ht' : σ'.kheap t' = some kot := by rw [hk, Function.update_of_ne (Ne.symm hne)]; exact hkt
  refine PasRefined.of_vsGrow hp nv hc hi (fun q x hx => ?_)
    (fun hi' p0 hp0 => Or.inl (by rw [← ha]; exact hp0)) (fun asid pp root f ht hf he => ?_)
  · obtain ⟨ko0, hr, hq, hxe⟩ := hx
    rcases VsReach.of_linkAdd hold hk ha hne hkt hfr h hr with hr0 | hqt
    · by_cases hqp : q = b
      · subst hqp
        rw [hk, Function.update_self] at hq
        cases hq
        rcases hedge x hxe with h1 | h1
        · exact Or.inl ⟨ko, hr0, hold, h1⟩
        · exact Or.inr h1
      · rw [hk, Function.update_of_ne hqp] at hq
        exact Or.inl ⟨ko0, hr0, hq, hxe⟩
    · subst hqt
      rw [ht'] at hq
      cases hq
      exact Or.inr (hlink x hxe)
  · refine Or.inl ⟨by rw [← ha]; exact ht, ?_⟩
    by_cases hpp : pp = b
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

/-- **A pageTablePDE written into a subject-owned page directory**: the linked table is fresh (`FreshTab`, `[decode-out]`) and the policy covers the new table edge and the
fresh table's edges. -/
theorem storePde_link_step {s : State Z} (hp : PasRefined aag s) {slot b : ObjRef} (hb : slot &&& ~~~(mask pdBits) = b)
    {f : BitVec 9 → PDE} (hk : s.kheap b = some (.archObj (.pageDirectory f))) (hown : aag.objAbs b = aag.subject)
    {t : ObjRef} {at' : TableAttrs} {r : CapRights} {kot : KernelObject} (hne : b ≠ ptrFromPAddr t) (hkt : s.kheap (ptrFromPAddr t) = some kot)
    (hfr : FreshTab kot) (hedge : (aag.objAbs b, Auth.control, aag.objAbs (ptrFromPAddr t)) ∈ aag.policy)
    (hlink : ∀ x ∈ VsEdge kot, (aag.objAbs (ptrFromPAddr t), x.2, aag.objAbs x.1) ∈ aag.policy)
    {x : Unit × State Z} (hx : x ∈ ((storePde slot (.pageTablePDE t at' r) : SMonad Z Unit) s).1) :
    Integrity aag s x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨t0, hk', ex⟩ := storePde_mem hx
  rw [hb] at hk' ex
  obtain rfl : f = t0 := by simpa using hk.symm.trans hk'
  rw [ex]
  have hl : VsObjLink (.archObj (.pageDirectory f)) (.archObj (.pageDirectory (Function.update f (ucast 9 ((slot &&& mask pdBits) >>> wordSizeBits)) (.pageTablePDE t at' r)))) (ptrFromPAddr t) := by
    refine ⟨⟨by simp [IsVsObj], by simp [IsVsObj]⟩, fun q hq => ?_, fun r hr => by simp [PoolEnt] at hr,
      fun f' f0 h1 h2 => by simp at h1 h2, fun f' h => by simp at h⟩
    obtain ⟨i, t', at'', r', hi, hq'⟩ := hq
    by_cases hid : i = ucast 9 ((slot &&& mask pdBits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      cases hi
      exact Or.inr hq'
    · rw [Function.update_of_ne hid] at hi
      exact Or.inl ⟨i, t', at'', r', hi, hq'⟩
  refine ⟨Integrity.of_ownedUpd s b _ hown, hp.of_vsLink hk rfl rfl rfl rfl hne hkt hfr hl ?_ hlink⟩
  rintro x (⟨r1, hr1, -⟩ | ⟨q, hq, e1⟩ | ⟨q, n, r2, hf, hm, ha⟩)
  · simp [PoolEnt] at hr1
  · obtain ⟨i, t', at'', r', hi, hq'⟩ := hq
    by_cases hid : i = ucast 9 ((slot &&& mask pdBits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      cases hi
      subst hq'
      rw [e1]
      exact Or.inr hedge
    · rw [Function.update_of_ne hid] at hi
      exact Or.inl (Or.inr (Or.inl ⟨q, ⟨i, t', at'', r', hi, hq'⟩, e1⟩))
  · obtain ⟨i, fr, at'', hi, hq, hn⟩ := hf
    by_cases hid : i = ucast 9 ((slot &&& mask pdBits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      cases hi
    · rw [Function.update_of_ne hid] at hi
      exact Or.inl (Or.inr (Or.inr ⟨q, n, r2, ⟨i, fr, at'', hi, hq, hn⟩, hm, ha⟩))

/-- **A pageDirectoryPDPTE written into a subject-owned pd pointer table**: the linked table is fresh (`FreshTab`, `[decode-out]`) and the policy covers the new table edge and the
fresh table's edges. -/
theorem storePdpte_link_step {s : State Z} (hp : PasRefined aag s) {slot b : ObjRef} (hb : slot &&& ~~~(mask pdptBits) = b)
    {f : BitVec 9 → PDPTE} (hk : s.kheap b = some (.archObj (.pdPointerTable f))) (hown : aag.objAbs b = aag.subject)
    {t : ObjRef} {at' : TableAttrs} {r : CapRights} {kot : KernelObject} (hne : b ≠ ptrFromPAddr t) (hkt : s.kheap (ptrFromPAddr t) = some kot)
    (hfr : FreshTab kot) (hedge : (aag.objAbs b, Auth.control, aag.objAbs (ptrFromPAddr t)) ∈ aag.policy)
    (hlink : ∀ x ∈ VsEdge kot, (aag.objAbs (ptrFromPAddr t), x.2, aag.objAbs x.1) ∈ aag.policy)
    {x : Unit × State Z} (hx : x ∈ ((storePdpte slot (.pageDirectoryPDPTE t at' r) : SMonad Z Unit) s).1) :
    Integrity aag s x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨t0, hk', ex⟩ := storePdpte_mem hx
  rw [hb] at hk' ex
  obtain rfl : f = t0 := by simpa using hk.symm.trans hk'
  rw [ex]
  have hl : VsObjLink (.archObj (.pdPointerTable f)) (.archObj (.pdPointerTable (Function.update f (ucast 9 ((slot &&& mask pdptBits) >>> wordSizeBits)) (.pageDirectoryPDPTE t at' r)))) (ptrFromPAddr t) := by
    refine ⟨⟨by simp [IsVsObj], by simp [IsVsObj]⟩, fun q hq => ?_, fun r hr => by simp [PoolEnt] at hr,
      fun f' f0 h1 h2 => by simp at h1 h2, fun f' h => by simp at h⟩
    obtain ⟨i, t', at'', r', hi, hq'⟩ := hq
    by_cases hid : i = ucast 9 ((slot &&& mask pdptBits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      cases hi
      exact Or.inr hq'
    · rw [Function.update_of_ne hid] at hi
      exact Or.inl ⟨i, t', at'', r', hi, hq'⟩
  refine ⟨Integrity.of_ownedUpd s b _ hown, hp.of_vsLink hk rfl rfl rfl rfl hne hkt hfr hl ?_ hlink⟩
  rintro x (⟨r1, hr1, -⟩ | ⟨q, hq, e1⟩ | ⟨q, n, r2, hf, hm, ha⟩)
  · simp [PoolEnt] at hr1
  · obtain ⟨i, t', at'', r', hi, hq'⟩ := hq
    by_cases hid : i = ucast 9 ((slot &&& mask pdptBits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      cases hi
      subst hq'
      rw [e1]
      exact Or.inr hedge
    · rw [Function.update_of_ne hid] at hi
      exact Or.inl (Or.inr (Or.inl ⟨q, ⟨i, t', at'', r', hi, hq'⟩, e1⟩))
  · obtain ⟨i, fr, at'', hi, hq, hn⟩ := hf
    by_cases hid : i = ucast 9 ((slot &&& mask pdptBits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      cases hi
    · rw [Function.update_of_ne hid] at hi
      exact Or.inl (Or.inr (Or.inr ⟨q, n, r2, ⟨i, fr, at'', hi, hq, hn⟩, hm, ha⟩))


/-- **A pdPointerTablePML4E written into a subject-owned PML4**: the linked table is fresh (`FreshTab`, `[decode-out]`) and the policy covers the new table edge and the
fresh table's edges. -/
theorem storePml4e_link_step {s : State Z} (hp : PasRefined aag s) {slot b : ObjRef} (hb : slot &&& ~~~(mask pml4Bits) = b)
    {f : BitVec 9 → PML4E} (hk : s.kheap b = some (.archObj (.pageMapL4 f))) (hown : aag.objAbs b = aag.subject)
    {t : ObjRef} {at' : TableAttrs} {r : CapRights} {kot : KernelObject} (hne : b ≠ ptrFromPAddr t) (hkt : s.kheap (ptrFromPAddr t) = some kot)
    (hfr : FreshTab kot) (hedge : (aag.objAbs b, Auth.control, aag.objAbs (ptrFromPAddr t)) ∈ aag.policy)
    (hlink : ∀ x ∈ VsEdge kot, (aag.objAbs (ptrFromPAddr t), x.2, aag.objAbs x.1) ∈ aag.policy)
    {x : Unit × State Z} (hx : x ∈ ((storePml4e slot (.pdPointerTablePML4E t at' r) : SMonad Z Unit) s).1) :
    Integrity aag s x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨t0, hk', ex⟩ := storePml4e_mem hx
  rw [hb] at hk' ex
  obtain rfl : f = t0 := by simpa using hk.symm.trans hk'
  rw [ex]
  have hl : VsObjLink (.archObj (.pageMapL4 f)) (.archObj (.pageMapL4 (Function.update f (ucast 9 ((slot &&& mask pml4Bits) >>> wordSizeBits)) (.pdPointerTablePML4E t at' r)))) (ptrFromPAddr t) := by
    refine ⟨⟨by simp [IsVsObj], by simp [IsVsObj]⟩, fun q hq => ?_, fun r hr => by simp [PoolEnt] at hr,
      fun f' f0 h1 h2 => by simp at h1 h2, fun f' h => by simp at h⟩
    obtain ⟨i, t', at'', r', hu, hi, hq'⟩ := hq
    by_cases hid : i = ucast 9 ((slot &&& mask pml4Bits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      cases hi
      exact Or.inr hq'
    · rw [Function.update_of_ne hid] at hi
      exact Or.inl ⟨i, t', at'', r', hu, hi, hq'⟩
  refine ⟨Integrity.of_ownedUpd s b _ hown, hp.of_vsLink hk rfl rfl rfl rfl hne hkt hfr hl ?_ hlink⟩
  rintro x (⟨r1, hr1, -⟩ | ⟨q, hq, e1⟩ | ⟨q, n, r2, hf, hm, ha⟩)
  · simp [PoolEnt] at hr1
  · obtain ⟨i, t', at'', r', hu, hi, hq'⟩ := hq
    by_cases hid : i = ucast 9 ((slot &&& mask pml4Bits) >>> wordSizeBits)
    · subst hid
      rw [Function.update_self] at hi
      cases hi
      subst hq'
      rw [e1]
      exact Or.inr hedge
    · rw [Function.update_of_ne hid] at hi
      exact Or.inl (Or.inr (Or.inl ⟨q, ⟨i, t', at'', r', hu, hi, hq'⟩, e1⟩))
  · simp [VsFrame] at hf
/-- A cap rebuilt from the cap `c0` in the slot with the same objects and authority, and an ASID of the subject, is `CapPolicyOk` there. -/
theorem capPolicy_remap {σ : State Z} (hp : PasRefined aag σ) {ctSlot : CslotPtr} {c0 c : Cap}
    (hs : aag.objAbs ctSlot.1 = aag.subject) (hc0 : capsOfState σ ctSlot = some c0)
    (hobj : ∀ o, o ∈ objRefsAc c → o ∈ objRefsAc c0) (hauth : ∀ a, a ∈ capAuthConferred c → a ∈ capAuthConferred c0)
    (hun : ∀ o, o ∈ untypedRange c → o ∈ untypedRange c0) (hrep : ∀ r r', c ≠ .replyCap r r')
    (hio : ∀ f l o, c ≠ .archObjectCap (.ioPortCap f l o)) (hirq : capIrqsControlled c = ∅)
    (hasid : ∀ ar a, c = .archObjectCap ar → a ∈ acapAsid ar → aag.asidAbs a = aag.subject)
    (hioc : c ≠ .archObjectCap .ioPortControlCap := by intro h; cases h) :
    CapPolicyOk aag σ ctSlot.1 c := by
  have h0 := CapPolicyOk.of_slot hp hc0
  exact
    { objs := fun a o ho ha => h0.objs a o (hobj o ho) (hauth a ha)
      untyped := fun o ho => h0.untyped o (hun o ho)
      reply := fun r r' rep t a hc => absurd hc (hrep r r')
      replyLbl := fun r r' hc => absurd hc (hrep r r')
      replyGrantOk := fun r r' hc => absurd hc (hrep r r')
      asid := fun a asid' hc ha => by
        rw [hs, hasid a asid' hc ha]
        exact hp.wf.2.1 _
      irq := fun i hi => by rw [hirq] at hi; exact absurd hi (by simp)
      io := fun f l o q hc => absurd hc (hio f l o), ioCtl := fun hc => absurd hc hioc }


/-- **`performPageTableInvocation` of a map** keeps `Integrity` and `PasRefined`: `setCap`, one table link into a subject-owned page directory, the paging-cache flush.
Premise `[decode-out]` (item 3): the linked table is a VSpace object, fresh (`FreshTab`), distinct from the table written, and its edges are in the policy; the cap in the slot is the unmapped cap. -/
theorem pageTableMap_step [VsMachP] {σ : State Z} (hp : PasRefined aag σ) {ctSlot : CslotPtr} {p0 : ObjRef} {m0 : Option (Asid × VSpaceRef)}
    {asid : Asid} {v : VSpaceRef} {pdSlot : ObjRef} {vspace : ObjRef} {e : PDE}
    (hs : aag.objAbs ctSlot.1 = aag.subject) (hasid : aag.asidAbs asid = aag.subject)
    (hc0 : capsOfState σ ctSlot = some (.archObjectCap (.pageTableCap p0 m0)))
    (hlink : ∃ t at' r kot, e = .pageTablePDE t at' r ∧ ptrFromPAddr t = p0 ∧ σ.kheap p0 = some kot ∧ IsVsObj kot ∧ FreshTab kot ∧
      (∀ x ∈ VsEdge kot, (aag.objAbs p0, x.2, aag.objAbs x.1) ∈ aag.policy) ∧ pdSlot &&& ~~~(mask pdBits) ≠ p0)
    (htab : ∃ f, σ.kheap (pdSlot &&& ~~~(mask pdBits)) = some (.archObj (.pageDirectory f)) ∧
      aag.objAbs (pdSlot &&& ~~~(mask pdBits)) = aag.subject) {y : Unit × State Z}
    (h : y ∈ ((performPageTableInvocation (.pageTableMap (.archObjectCap (.pageTableCap p0 (some (asid, v)))) ctSlot e pdSlot vspace) : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold performPageTableInvocation at h
  dsimp only at h
  refine mapPrefix_step hp hs (capPolicy_remap hp hs hc0 (fun o ho => by simpa [objRefsAc, archObjRefsAc, aobjRef] using ho)
    (fun a ha => by simpa [capAuthConferred, archCapAuthConferred] using ha) (fun o ho => by simp [untypedRange] at ho)
    (fun r r' => by simp) (fun f l o => by simp) (by simp [capIrqsControlled])
    (fun ar a hc ha => by
      cases hc
      obtain ⟨v', hv'⟩ := ha
      rw [← (Prod.mk.inj (Option.some.inj hv')).1, hasid])) ?_ h
  intro s1 P1 hagree y hy
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem hy
  obtain ⟨t, at', r, kot, he, hpt, hkt, hvs, hfr, hlk, hne⟩ := hlink
  obtain ⟨f, hk, hown⟩ := htab
  obtain ⟨ko, hko, hnv⟩ := capsOfState_nonVs hc0
  have hbne : pdSlot &&& ~~~(mask pdBits) ≠ ctSlot.1 := fun e' => by
    rw [e', hko] at hk; exact hnv (by cases Option.some.inj hk; simp [IsVsObj])
  have hpne : p0 ≠ ctSlot.1 := fun e' => by
    rw [e', hko] at hkt; exact hnv (by cases Option.some.inj hkt; exact hvs)
  subst he
  have hkt1 : s1.kheap p0 = some kot := by rw [hagree.1 _ hpne]; exact hkt
  have hedge : (aag.objAbs (pdSlot &&& ~~~(mask pdBits)), Auth.control, aag.objAbs p0) ∈ aag.policy := by
    have := hp.objs _ _ _ (.caps ctSlot (.archObjectCap (.pageTableCap p0 m0)) p0 .control hc0
      (by simp [objRefsAc, archObjRefsAc, aobjRef]) (by simp [capAuthConferred, archCapAuthConferred]))
    rwa [hs, ← hown] at this
  have PS := storePde_link_step P1 rfl (by rw [hagree.1 _ hbne]; exact hk) hown (t := t) (by rw [hpt]; exact hne)
    (by rw [hpt]; exact hkt1) hfr (by rw [hpt]; exact hedge) (by rw [hpt]; exact hlk) h3
  obtain ⟨⟨a1, s3⟩, h5, h6⟩ := bind_mem h4
  have hs3 : s3 = s2 := (Prod.mk.inj (pure_mem h5)).2
  rw [hs3] at h6
  have PS2 := psc_step PS.2 h6
  exact ⟨Integrity.trans PS.1 PS2.int, PS2.pas⟩

/-- **`performPageDirectoryInvocation` of a map** keeps `Integrity` and `PasRefined`: `setCap`, one table link into a subject-owned pd pointer table, the paging-cache flush.
Premise `[decode-out]` (item 3): the linked table is a VSpace object, fresh (`FreshTab`), distinct from the table written, and its edges are in the policy; the cap in the slot is the unmapped cap. -/
theorem pageDirectoryMap_step [VsMachP] {σ : State Z} (hp : PasRefined aag σ) {ctSlot : CslotPtr} {p0 : ObjRef} {m0 : Option (Asid × VSpaceRef)}
    {asid : Asid} {v : VSpaceRef} {pdptSlot : ObjRef} {vspace : ObjRef} {e : PDPTE}
    (hs : aag.objAbs ctSlot.1 = aag.subject) (hasid : aag.asidAbs asid = aag.subject)
    (hc0 : capsOfState σ ctSlot = some (.archObjectCap (.pageDirectoryCap p0 m0)))
    (hlink : ∃ t at' r kot, e = .pageDirectoryPDPTE t at' r ∧ ptrFromPAddr t = p0 ∧ σ.kheap p0 = some kot ∧ IsVsObj kot ∧ FreshTab kot ∧
      (∀ x ∈ VsEdge kot, (aag.objAbs p0, x.2, aag.objAbs x.1) ∈ aag.policy) ∧ pdptSlot &&& ~~~(mask pdptBits) ≠ p0)
    (htab : ∃ f, σ.kheap (pdptSlot &&& ~~~(mask pdptBits)) = some (.archObj (.pdPointerTable f)) ∧
      aag.objAbs (pdptSlot &&& ~~~(mask pdptBits)) = aag.subject) {y : Unit × State Z}
    (h : y ∈ ((performPageDirectoryInvocation (.pageDirectoryMap (.archObjectCap (.pageDirectoryCap p0 (some (asid, v)))) ctSlot e pdptSlot vspace) : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold performPageDirectoryInvocation at h
  dsimp only at h
  refine mapPrefix_step hp hs (capPolicy_remap hp hs hc0 (fun o ho => by simpa [objRefsAc, archObjRefsAc, aobjRef] using ho)
    (fun a ha => by simpa [capAuthConferred, archCapAuthConferred] using ha) (fun o ho => by simp [untypedRange] at ho)
    (fun r r' => by simp) (fun f l o => by simp) (by simp [capIrqsControlled])
    (fun ar a hc ha => by
      cases hc
      obtain ⟨v', hv'⟩ := ha
      rw [← (Prod.mk.inj (Option.some.inj hv')).1, hasid])) ?_ h
  intro s1 P1 hagree y hy
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem hy
  obtain ⟨t, at', r, kot, he, hpt, hkt, hvs, hfr, hlk, hne⟩ := hlink
  obtain ⟨f, hk, hown⟩ := htab
  obtain ⟨ko, hko, hnv⟩ := capsOfState_nonVs hc0
  have hbne : pdptSlot &&& ~~~(mask pdptBits) ≠ ctSlot.1 := fun e' => by
    rw [e', hko] at hk; exact hnv (by cases Option.some.inj hk; simp [IsVsObj])
  have hpne : p0 ≠ ctSlot.1 := fun e' => by
    rw [e', hko] at hkt; exact hnv (by cases Option.some.inj hkt; exact hvs)
  subst he
  have hkt1 : s1.kheap p0 = some kot := by rw [hagree.1 _ hpne]; exact hkt
  have hedge : (aag.objAbs (pdptSlot &&& ~~~(mask pdptBits)), Auth.control, aag.objAbs p0) ∈ aag.policy := by
    have := hp.objs _ _ _ (.caps ctSlot (.archObjectCap (.pageDirectoryCap p0 m0)) p0 .control hc0
      (by simp [objRefsAc, archObjRefsAc, aobjRef]) (by simp [capAuthConferred, archCapAuthConferred]))
    rwa [hs, ← hown] at this
  have PS := storePdpte_link_step P1 rfl (by rw [hagree.1 _ hbne]; exact hk) hown (t := t) (by rw [hpt]; exact hne)
    (by rw [hpt]; exact hkt1) hfr (by rw [hpt]; exact hedge) (by rw [hpt]; exact hlk) h3
  obtain ⟨⟨a1, s3⟩, h5, h6⟩ := bind_mem h4
  have hs3 : s3 = s2 := (Prod.mk.inj (pure_mem h5)).2
  rw [hs3] at h6
  have PS2 := psc_step PS.2 h6
  exact ⟨Integrity.trans PS.1 PS2.int, PS2.pas⟩

/-- **`performPdptInvocation` of a map** keeps `Integrity` and `PasRefined`: `setCap`, one table link into a subject-owned PML4, the paging-cache flush.
Premise `[decode-out]` (item 3): the linked table is a VSpace object, fresh (`FreshTab`), distinct from the table written, and its edges are in the policy; the cap in the slot is the unmapped cap. -/
theorem pdptMap_step [VsMachP] {σ : State Z} (hp : PasRefined aag σ) {ctSlot : CslotPtr} {p0 : ObjRef} {m0 : Option (Asid × VSpaceRef)}
    {asid : Asid} {v : VSpaceRef} {pml4Slot : ObjRef} {vspace : ObjRef} {e : PML4E}
    (hs : aag.objAbs ctSlot.1 = aag.subject) (hasid : aag.asidAbs asid = aag.subject)
    (hc0 : capsOfState σ ctSlot = some (.archObjectCap (.pdPointerTableCap p0 m0)))
    (hlink : ∃ t at' r kot, e = .pdPointerTablePML4E t at' r ∧ ptrFromPAddr t = p0 ∧ σ.kheap p0 = some kot ∧ IsVsObj kot ∧ FreshTab kot ∧
      (∀ x ∈ VsEdge kot, (aag.objAbs p0, x.2, aag.objAbs x.1) ∈ aag.policy) ∧ pml4Slot &&& ~~~(mask pml4Bits) ≠ p0)
    (htab : ∃ f, σ.kheap (pml4Slot &&& ~~~(mask pml4Bits)) = some (.archObj (.pageMapL4 f)) ∧
      aag.objAbs (pml4Slot &&& ~~~(mask pml4Bits)) = aag.subject) {y : Unit × State Z}
    (h : y ∈ ((performPdptInvocation (.pdptMap (.archObjectCap (.pdPointerTableCap p0 (some (asid, v)))) ctSlot e pml4Slot vspace) : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold performPdptInvocation at h
  dsimp only at h
  refine mapPrefix_step hp hs (capPolicy_remap hp hs hc0 (fun o ho => by simpa [objRefsAc, archObjRefsAc, aobjRef] using ho)
    (fun a ha => by simpa [capAuthConferred, archCapAuthConferred] using ha) (fun o ho => by simp [untypedRange] at ho)
    (fun r r' => by simp) (fun f l o => by simp) (by simp [capIrqsControlled])
    (fun ar a hc ha => by
      cases hc
      obtain ⟨v', hv'⟩ := ha
      rw [← (Prod.mk.inj (Option.some.inj hv')).1, hasid])) ?_ h
  intro s1 P1 hagree y hy
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem hy
  obtain ⟨t, at', r, kot, he, hpt, hkt, hvs, hfr, hlk, hne⟩ := hlink
  obtain ⟨f, hk, hown⟩ := htab
  obtain ⟨ko, hko, hnv⟩ := capsOfState_nonVs hc0
  have hbne : pml4Slot &&& ~~~(mask pml4Bits) ≠ ctSlot.1 := fun e' => by
    rw [e', hko] at hk; exact hnv (by cases Option.some.inj hk; simp [IsVsObj])
  have hpne : p0 ≠ ctSlot.1 := fun e' => by
    rw [e', hko] at hkt; exact hnv (by cases Option.some.inj hkt; exact hvs)
  subst he
  have hkt1 : s1.kheap p0 = some kot := by rw [hagree.1 _ hpne]; exact hkt
  have hedge : (aag.objAbs (pml4Slot &&& ~~~(mask pml4Bits)), Auth.control, aag.objAbs p0) ∈ aag.policy := by
    have := hp.objs _ _ _ (.caps ctSlot (.archObjectCap (.pdPointerTableCap p0 m0)) p0 .control hc0
      (by simp [objRefsAc, archObjRefsAc, aobjRef]) (by simp [capAuthConferred, archCapAuthConferred]))
    rwa [hs, ← hown] at this
  have PS := storePml4e_link_step P1 rfl (by rw [hagree.1 _ hbne]; exact hk) hown (t := t) (by rw [hpt]; exact hne)
    (by rw [hpt]; exact hkt1) hfr (by rw [hpt]; exact hedge) (by rw [hpt]; exact hlk) h3
  obtain ⟨⟨a1, s3⟩, h5, h6⟩ := bind_mem h4
  have hs3 : s3 = s2 := (Prod.mk.inj (pure_mem h5)).2
  rw [hs3] at h6
  have PS2 := psc_step PS.2 h6
  exact ⟨Integrity.trans PS.1 PS2.int, PS2.pas⟩

/-! ### Unmapping a table: clear every slot -/

/-- **A loop of stores over the slots of one table** keeps `PIVS` (each store is a `storeStep` into the subject's table `p`). -/
theorem clearLoop {Tab : State Z → Prop} {p : ObjRef} {S : ObjRef → SMonad Z Unit} {L : List ObjRef}
    (hL : ∀ q ∈ L, p.toNat ≤ q.toNat ∧ q.toNat + 8 ≤ p.toNat + 4096)
    (hS : ∀ q, p.toNat ≤ q.toNat → q.toNat + 8 ≤ p.toNat + 4096 → ∀ s : State Z, PasRefined aag s → Tab s →
      ∀ y ∈ (S q s).1, PIVS aag s y.2 ∧ Tab y.2) {s : State Z} {y : Unit × State Z} (hp : PasRefined aag s) (ht : Tab s)
    (h : y ∈ ((NonDet.mapMx S L : SMonad Z Unit) s).1) : PIVS aag s y.2 ∧ Tab y.2 :=
  (mapMx_rel (P := fun q : ObjRef => p.toNat ≤ q.toNat ∧ q.toNat + 8 ≤ p.toNat + 4096)
    (R := fun s s' => PasRefined aag s → Tab s → PIVS aag s s' ∧ Tab s') (fun s hp ht => ⟨PIVS.refl hp, ht⟩)
    (fun a b c h1 h2 hp ht => by
      obtain ⟨p1, t1⟩ := h1 hp ht
      obtain ⟨p2, t2⟩ := h2 p1.pas t1
      exact ⟨p1.then p2, t2⟩)
    (fun q hq s x hx hp ht => hS q hq.1 hq.2 s hp ht x hx) L hL s y h) hp ht

theorem slot_in_table {p q : ObjRef} (hp : p.toNat % 4096 = 0) (hfit : p.toNat + 4096 ≤ 2 ^ 64) (h1 : p.toNat ≤ q.toNat)
    (h2 : q.toNat + 8 ≤ p.toNat + 4096) : q &&& ~~~(mask pml4Bits) = p := by
  have hq : q = p + (q - p) := by bv_omega
  rw [hq]
  exact Fl4Proofs.P3.pml4_base hp hfit (by rw [BitVec.toNat_sub]; omega)

/-- The slots a table unmap clears are the table's. -/
theorem unmap_slots {p : ObjRef} (hp : p.toNat % 8 = 0) (hfit : p.toNat + 4096 ≤ 2 ^ 64) {q : ObjRef}
    (hq : q ∈ uptoEnumStep p (p + ((1 : Word) <<< wordSizeBits)) (p + ((1 : Word) <<< ptBits) - 1)) :
    p.toNat ≤ q.toNat ∧ q.toNat + 8 ≤ p.toNat + 4096 := by
  have e1 : ((1 : Word) <<< ptBits) = 2 ^ 12 := by decide
  have e2 : ((1 : Word) <<< wordSizeBits) = BitVec.ofNat 64 wordSize := by decide
  rw [e1, e2] at hq
  exact Fl4Proofs.P3.Vs.uptoEnumStep_range (n := 12) (by omega) (by omega) hp hfit hq


/-- **The cap tail of a table unmap**: the mapping data of a table cap is cleared by `setCap` (`CapPolicyOk` of the cap with fewer ASIDs). -/
theorem unmapTail_step {σ : State Z} (hp : PasRefined aag σ) {ctSlot : CslotPtr} (hs : aag.objAbs ctSlot.1 = aag.subject)
    {p : ObjRef} {m : Option (Asid × VSpaceRef)} {ac : ArchCap}
    (hac : ac = .pageTableCap p m ∨ ac = .pageDirectoryCap p m ∨ ac = .pdPointerTableCap p m)
    (hcs1 : capsOfState σ ctSlot = some (.archObjectCap ac)) {y : Unit × State Z}
    (h : y ∈ ((NonDet.liftM Cap.theArchCap (getCap ctSlot) >>= fun cap => setCap (.archObjectCap (updateMapData cap none none)) ctSlot :
      SMonad Z Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨⟨c1, s5⟩, h9, h10⟩ := bind_mem h
  unfold NonDet.liftM at h9
  obtain ⟨⟨c0, s6⟩, hg, hr⟩ := bind_mem h9
  obtain ⟨hc0', e0⟩ := getCap_memC hg
  dsimp only at hc0' e0
  rw [hcs1] at hc0'
  have hc0'' := (Option.some.inj hc0').symm
  subst hc0''
  have e3 := pure_mem hr
  obtain ⟨hc1, hs5⟩ := Prod.mk.inj e3
  have hs5' : s5 = σ := hs5.trans e0
  rw [hs5'] at h10
  dsimp only at h10
  rw [hc1] at h10
  have hpol : CapPolicyOk aag σ ctSlot.1 (.archObjectCap (updateMapData ac none none)) := by
    rcases hac with rfl | rfl | rfl
    · exact capPolicy_remap hp hs hcs1 (fun o ho => by simpa [updateMapData, objRefsAc, archObjRefsAc, aobjRef] using ho)
        (fun a ha => by simpa [updateMapData, capAuthConferred, archCapAuthConferred] using ha) (fun o ho => by simp [untypedRange] at ho)
        (fun r r' => by simp [updateMapData]) (fun f l o => by simp [updateMapData]) (by simp [updateMapData, capIrqsControlled])
        (fun ar a hc ha => by
          cases hc
          simp [updateMapData, acapAsid] at ha)
    · exact capPolicy_remap hp hs hcs1 (fun o ho => by simpa [updateMapData, objRefsAc, archObjRefsAc, aobjRef] using ho)
        (fun a ha => by simpa [updateMapData, capAuthConferred, archCapAuthConferred] using ha) (fun o ho => by simp [untypedRange] at ho)
        (fun r r' => by simp [updateMapData]) (fun f l o => by simp [updateMapData]) (by simp [updateMapData, capIrqsControlled])
        (fun ar a hc ha => by
          cases hc
          simp [updateMapData, acapAsid] at ha)
    · exact capPolicy_remap hp hs hcs1 (fun o ho => by simpa [updateMapData, objRefsAc, archObjRefsAc, aobjRef] using ho)
        (fun a ha => by simpa [updateMapData, capAuthConferred, archCapAuthConferred] using ha) (fun o ho => by simp [untypedRange] at ho)
        (fun r r' => by simp [updateMapData]) (fun f l o => by simp [updateMapData]) (by simp [updateMapData, capIrqsControlled])
        (fun ar a hc ha => by
          cases hc
          simp [updateMapData, acapAsid] at ha)
  dsimp only [Cap.theArchCap] at h10
  obtain ⟨I2, P2, -⟩ := setCap_step hp hs hpol h10
  exact ⟨I2, P2⟩

set_option maxHeartbeats 1600000 in
/-- **`performPageTableInvocation` (unmap)** of a mapped page table the subject owns keeps `Integrity` and `PasRefined`: `unmapPageTable`, every slot of the table is cleared, the cap's mapping
data is cleared. Premises: the table is the subject's and 4 KiB aligned, the cap in the slot is the mapped cap, its ASID is the subject's and its address is in the
user half. -/
theorem pageTableUnmap_step [VsMachP] {σ : State Z} (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ) {ctSlot : CslotPtr} {p : ObjRef}
    {asid : Asid} {vaddr : VSpaceRef} (hs : aag.objAbs ctSlot.1 = aag.subject) (hasid : aag.asidAbs asid = aag.subject)
    (hu : UserPml4 (ucast 9 (getPml4Index vaddr))) (hown : aag.objAbs p = aag.subject) (hal4 : p.toNat % 4096 = 0)
    (hfit : p.toNat + 4096 ≤ 2 ^ 64)
    (hc0 : capsOfState σ ctSlot = some (.archObjectCap (.pageTableCap p (some (asid, vaddr))))) {y : Unit × State Z}
    (h : y ∈ ((performPageTableInvocation (.pageTableUnmap (.archObjectCap (.pageTableCap p (some (asid, vaddr)))) ctSlot) : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  simp only [performPageTableInvocation] at h
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h
  have P1 := unmapPageTable_piv (pt := p) hp hal hra hasid hu h3
  obtain ⟨⟨u3, s3⟩, h5, h6⟩ := bind_mem h4
  have hs3 : s3 = s2 := (Prod.mk.inj (pure_mem h5)).2
  have hu3 := (Prod.mk.inj (pure_mem h5)).1
  subst hu3
  rw [hs3] at h6
  obtain ⟨⟨u4, s4⟩, h7, h7'⟩ := bind_mem h6
  have hs4 : s4 = s2 := (Prod.mk.inj (pure_mem h7)).2
  have hu4 := (Prod.mk.inj (pure_mem h7)).1
  subst hu4
  rw [hs4] at h7'
  obtain ⟨⟨u1, s1⟩, h8, h2⟩ := bind_mem h7'
  dsimp only at h8
  have PL := clearLoop (Tab := fun _ => True) (p := p) (S := fun q => storePte q .invalidPTE)
    (fun q hq => unmap_slots (by omega) hfit hq)
    (fun q h1 h2 s hs' _ y hy => by
      obtain ⟨t, hk', e⟩ := storePte_mem hy
      have hb : q &&& ~~~mask ptBits = p := slot_in_table hal4 hfit h1 h2
      rw [hb] at hk'
      exact ⟨storePte_step hs' hb hk' hown hy, trivial⟩) P1.pas trivial h8
  have PS := P1.then PL.1
  have hcs1 : capsOfState s1 ctSlot = some (.archObjectCap (.pageTableCap p (some (asid, vaddr)))) := by
    rw [PS.ks.2.2.1 ctSlot]; exact hc0
  obtain ⟨I2, P2⟩ := unmapTail_step PS.pas hs (p := p) (m := some (asid, vaddr)) (Or.inl rfl) hcs1 h2
  exact ⟨Integrity.trans PS.int I2, P2⟩

set_option maxHeartbeats 1600000 in
/-- **`performPageDirectoryInvocation` (unmap)** of a mapped page directory the subject owns keeps `Integrity` and `PasRefined`: `unmapPd`, every slot of the table is cleared, the cap's mapping
data is cleared. Premises: the table is the subject's and 4 KiB aligned, the cap in the slot is the mapped cap, its ASID is the subject's and its address is in the
user half. -/
theorem pageDirectoryUnmap_step [VsMachP] {σ : State Z} (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ) {ctSlot : CslotPtr} {p : ObjRef}
    {asid : Asid} {vaddr : VSpaceRef} (hs : aag.objAbs ctSlot.1 = aag.subject) (hasid : aag.asidAbs asid = aag.subject)
    (hu : UserPml4 (ucast 9 (getPml4Index vaddr))) (hown : aag.objAbs p = aag.subject) (hal4 : p.toNat % 4096 = 0)
    (hfit : p.toNat + 4096 ≤ 2 ^ 64)
    (hc0 : capsOfState σ ctSlot = some (.archObjectCap (.pageDirectoryCap p (some (asid, vaddr))))) {y : Unit × State Z}
    (h : y ∈ ((performPageDirectoryInvocation (.pageDirectoryUnmap (.archObjectCap (.pageDirectoryCap p (some (asid, vaddr)))) ctSlot) : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  simp only [performPageDirectoryInvocation] at h
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h
  have P1 := unmapPd_piv (pd := p) hp hal hra hasid hu h3
  obtain ⟨⟨u3, s3⟩, h5, h6⟩ := bind_mem h4
  have hs3 : s3 = s2 := (Prod.mk.inj (pure_mem h5)).2
  have hu3 := (Prod.mk.inj (pure_mem h5)).1
  subst hu3
  rw [hs3] at h6
  obtain ⟨⟨u4, s4⟩, h7, h7'⟩ := bind_mem h6
  have hs4 : s4 = s2 := (Prod.mk.inj (pure_mem h7)).2
  have hu4 := (Prod.mk.inj (pure_mem h7)).1
  subst hu4
  rw [hs4] at h7'
  obtain ⟨⟨u1, s1⟩, h8, h2⟩ := bind_mem h7'
  dsimp only at h8
  rw [show pdBits = ptBits from rfl] at h8
  have PL := clearLoop (Tab := fun _ => True) (p := p) (S := fun q => storePde q .invalidPDE)
    (fun q hq => unmap_slots (by omega) hfit hq)
    (fun q h1 h2 s hs' _ y hy => by
      obtain ⟨t, hk', e⟩ := storePde_mem hy
      have hb : q &&& ~~~mask pdBits = p := slot_in_table hal4 hfit h1 h2
      rw [hb] at hk'
      exact ⟨storePde_step hs' hb hk' hown hy, trivial⟩) P1.pas trivial h8
  have PS := P1.then PL.1
  have hcs1 : capsOfState s1 ctSlot = some (.archObjectCap (.pageDirectoryCap p (some (asid, vaddr)))) := by
    rw [PS.ks.2.2.1 ctSlot]; exact hc0
  obtain ⟨I2, P2⟩ := unmapTail_step PS.pas hs (p := p) (m := some (asid, vaddr)) (Or.inr (Or.inl rfl)) hcs1 h2
  exact ⟨Integrity.trans PS.int I2, P2⟩

set_option maxHeartbeats 1600000 in
/-- **`performPdptInvocation` (unmap)** of a mapped PDPT the subject owns keeps `Integrity` and `PasRefined`: `unmapPdpt`, every slot of the table is cleared, the cap's mapping
data is cleared. Premises: the table is the subject's and 4 KiB aligned, the cap in the slot is the mapped cap, its ASID is the subject's and its address is in the
user half. -/
theorem pdptUnmap_step [VsMachP] {σ : State Z} (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ) {ctSlot : CslotPtr} {p : ObjRef}
    {asid : Asid} {vaddr : VSpaceRef} (hs : aag.objAbs ctSlot.1 = aag.subject) (hasid : aag.asidAbs asid = aag.subject)
    (hu : UserPml4 (ucast 9 (getPml4Index vaddr))) (hown : aag.objAbs p = aag.subject) (hal4 : p.toNat % 4096 = 0)
    (hfit : p.toNat + 4096 ≤ 2 ^ 64)
    (hc0 : capsOfState σ ctSlot = some (.archObjectCap (.pdPointerTableCap p (some (asid, vaddr))))) {y : Unit × State Z}
    (h : y ∈ ((performPdptInvocation (.pdptUnmap (.archObjectCap (.pdPointerTableCap p (some (asid, vaddr)))) ctSlot) : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  simp only [performPdptInvocation] at h
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h
  have P1 := unmapPdpt_piv (pdpt := p) hp hra hasid hu h3
  obtain ⟨⟨u3, s3⟩, h5, h6⟩ := bind_mem h4
  have hs3 : s3 = s2 := (Prod.mk.inj (pure_mem h5)).2
  have hu3 := (Prod.mk.inj (pure_mem h5)).1
  subst hu3
  rw [hs3] at h6
  obtain ⟨⟨u4, s4⟩, h7, h7'⟩ := bind_mem h6
  have hs4 : s4 = s2 := (Prod.mk.inj (pure_mem h7)).2
  have hu4 := (Prod.mk.inj (pure_mem h7)).1
  subst hu4
  rw [hs4] at h7'
  obtain ⟨⟨u1, s1⟩, h8, h2⟩ := bind_mem h7'
  dsimp only at h8
  rw [show pdptBits = ptBits from rfl] at h8
  have PL := clearLoop (Tab := fun _ => True) (p := p) (S := fun q => storePdpte q .invalidPDPTE)
    (fun q hq => unmap_slots (by omega) hfit hq)
    (fun q h1 h2 s hs' _ y hy => by
      obtain ⟨t, hk', e⟩ := storePdpte_mem hy
      have hb : q &&& ~~~mask pdptBits = p := slot_in_table hal4 hfit h1 h2
      rw [hb] at hk'
      exact ⟨storePdpte_step hs' hb hk' hown hy, trivial⟩) P1.pas trivial h8
  have PS := P1.then PL.1
  have hcs1 : capsOfState s1 ctSlot = some (.archObjectCap (.pdPointerTableCap p (some (asid, vaddr)))) := by
    rw [PS.ks.2.2.1 ctSlot]; exact hc0
  obtain ⟨I2, P2⟩ := unmapTail_step PS.pas hs (p := p) (m := some (asid, vaddr)) (Or.inr (Or.inr rfl)) hcs1 h2
  exact ⟨Integrity.trans PS.int I2, P2⟩

end

end Fl4Proofs.P4
