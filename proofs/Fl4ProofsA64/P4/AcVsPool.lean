/-
P4 (DESIGN.md §9), S4a, AArch64: **`performAsidPoolInvocation` (assign an ASID to a top-level page table) keeps
`Integrity` and `PasRefined`** (l4v `perform_asid_pool_invocation_pas_refined`).

* `storeAsidPoolEntry_mem`: the write replaces the pool object by itself with one entry updated.
* `PoolPre aag σ pl asid R` ([J-empty], [W-link]): the pool is the subject's; the pool and the ASID have `control` over the
  new root `R`; `R` is a page table with only invalid entries (an unassigned root is empty).
* `VsReach.of_poolGrow`, `stateVrefs_poolGrow`: after the write everything reached is reached before, or is `R`
  (which has no edges).
-/
import Fl4ProofsA64.P4.AcVsMapOps

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem getAsidPool_mem {σ : State Z} {b : ObjRef} {y : AsidPool × State Z}
    (h : y ∈ ((getAsidPool b : SMonad Z AsidPool) σ).1) : σ.kheap b = some (.archObj (.asidPool y.1)) ∧ y.2 = σ := by
  unfold getAsidPool NonDet.getsMap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (asidPoolsOf σ, σ) := hy1
  subst e1
  have hv : asidPoolsOf σ b = some y.1 ∧ y.2 = σ := by
    cases hh : asidPoolsOf σ b with
    | none => simp [hh, NonDet.assertOpt, NonDet.fail] at h1
    | some pp => simp [hh, NonDet.assertOpt, NonDet.pure] at h1; rw [h1]; exact ⟨rfl, rfl⟩
  refine ⟨?_, hv.2⟩
  have hh := hv.1
  unfold asidPoolsOf optMap aobjsOf aobjOf asidPoolOf at hh
  unfold optMap at hh
  cases hk : σ.kheap b with
  | none => rw [hk] at hh; simp at hh
  | some ko' =>
    rw [hk] at hh
    cases ko' with
    | archObj ao =>
      cases ao with
      | asidPool pp => simp at hh; subst hh; rfl
      | _ => simp at hh
    | _ => simp at hh

theorem storeAsidPoolEntry_mem {σ : State Z} {pl : ObjRef} {asid : Asid} {ent : Option AsidPoolEntry}
    {x : Unit × State Z} (h : x ∈ ((storeAsidPoolEntry pl asid ent : SMonad Z Unit) σ).1) :
    ∃ f, σ.kheap pl = some (.archObj (.asidPool f)) ∧
      x = ((), updHeap σ pl (.archObj (.asidPool (Function.update f (asidLowBitsOf asid) ent)))) := by
  unfold storeAsidPoolEntry at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨hk1, e1⟩ := getAsidPool_mem hy1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (Function.update y1.1 (asidLowBitsOf asid) ent, y1.2) := hy2
  subst e2
  unfold setAsidPool at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk3, e3⟩ := getAsidPool_mem hy3
  obtain ⟨old, hold, rfl⟩ := setObject_memC h3
  refine ⟨y1.1, hk1, ?_⟩
  show ((), updHeap y3.2 _ _) = _
  rw [e3, e1]

structure PoolPre (aag : PASA L) (σ : State Z) (pl : ObjRef) (asid : Asid) (R : ObjRef) : Prop where
  own : aag.objAbs pl = aag.subject
  edge : (aag.objAbs pl, Auth.control, aag.objAbs R) ∈ aag.policy
  lookup : ∀ a', asidLowBitsOf a' = asidLowBitsOf asid → σ.archState.armAsidTable (asidHighBitsOf a') = some pl →
    (aag.asidAbs a', Auth.control, aag.objAbs R) ∈ aag.policy
  root : ∃ pt0, σ.kheap R = some (.archObj (.pageTable pt0)) ∧
    ∀ e0, PteIn (.archObj (.pageTable pt0)) e0 → e0 = .invalidPTE

theorem PoolPre.of_keep {σ σ' : State Z} {pl : ObjRef} {asid : Asid} {R : ObjRef} (hK : VsKeepA σ σ')
    (hm : PoolPre aag σ pl asid R) : PoolPre aag σ' pl asid R where
  own := hm.own
  edge := hm.edge
  lookup a' h1 h2 := by
    have ha : σ'.archState.armAsidTable = σ.archState.armAsidTable := congrArg Prod.snd hK
    exact hm.lookup a' h1 (by rw [← ha]; exact h2)
  root := by
    obtain ⟨pt0, hpt0, hemp⟩ := hm.root
    refine ⟨pt0, ?_, hemp⟩
    have h1 : vsOf (σ'.kheap R) = vsOf (σ.kheap R) := congrFun (congrArg Prod.fst hK) R
    rw [hpt0] at h1
    have h2 : vsOf (some (.archObj (.pageTable pt0))) = some (.archObj (.pageTable pt0)) := by simp [vsOf, IsVsObj]
    rw [h2] at h1
    exact (vsOf_eq_some.mp h1).1

theorem VsReach.of_poolGrow {σ σ' : State Z} {pl R : ObjRef} {f : AsidPool} {lo : AsidLowIndex}
    {ent : AsidPoolEntry} (hold : σ.kheap pl = some (.archObj (.asidPool f)))
    (hk : σ'.kheap = Function.update σ.kheap pl (some (.archObj (.asidPool (Function.update f lo (some ent))))))
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hR : ∃ pt0, σ.kheap R = some (.archObj (.pageTable pt0)) ∧
      ∀ e0, PteIn (.archObj (.pageTable pt0)) e0 → e0 = .invalidPTE)
    (hent : ent = .asidPoolVSpace R) {q : ObjRef} {sh : Nat} (hr : VsReach σ' q sh) : VsReach σ q sh ∨ q = R := by
  obtain ⟨pt0, hpt0, hemp⟩ := hR
  have hRpl : R ≠ pl := by
    intro e; subst e; rw [hold] at hpt0; cases hpt0
  have back : ∀ q ko0, σ'.kheap q = some ko0 →
      (q ≠ pl ∧ σ.kheap q = some ko0) ∨ (q = pl ∧ ko0 = .archObj (.asidPool (Function.update f lo (some ent)))) := by
    intro q ko0 hq
    by_cases hqp : q = pl
    · subst hqp; rw [hk, Function.update_self] at hq; exact Or.inr ⟨rfl, (Option.some.inj hq).symm⟩
    · left; rw [hk, Function.update_of_ne hqp] at hq; exact ⟨hqp, hq⟩
  induction hr with
  | pool hi p0 f0 hp0 hf =>
    rcases back p0 _ hf with ⟨-, hf'⟩ | ⟨rfl, -⟩
    · exact Or.inl (.pool hi p0 f0 (by rw [← ha]; exact hp0) hf')
    · exact Or.inl (.pool hi p0 f (by rw [← ha]; exact hp0) hold)
  | root pl0 sh0 r ko0 hr' hk' hpe ih =>
    have hrs : rootShift (σ'.kheap r) = rootShift (σ.kheap r) := by
      by_cases hrp : r = pl
      · subst hrp; rw [hk, Function.update_self, hold]; simp [rootShift]
      · rw [hk, Function.update_of_ne hrp]
    by_cases hrR : r = R
    · exact Or.inr hrR
    · left
      rw [hrs]
      rcases back pl0 _ hk' with ⟨hne, hk''⟩ | ⟨hpl, e'⟩
      · rcases ih with ih | hq
        · exact .root pl0 sh0 r ko0 ih hk'' hpe
        · rw [hq, hpt0] at hk''; cases hk''; simp [PoolEnt] at hpe
      · subst e'
        have hold' : PoolEnt (.archObj (.asidPool f)) r := by
          obtain ⟨lo', hlo'⟩ := hpe
          by_cases hl : lo' = lo
          · subst hl
            simp at hlo'
            rw [hent] at hlo'
            simp at hlo'
            exact absurd hlo'.symm hrR
          · simp [Function.update_of_ne hl] at hlo'; exact ⟨lo', hlo'⟩
        rcases ih with ih | hq
        · exact .root pl0 sh0 r _ ih (by rw [hpl]; exact hold) hold'
        · exact absurd (hq.symm.trans hpl) hRpl
  | child q0 sh0 ko0 e0 p0 hr' hk' hpe ht2 hsh hpp ih =>
    rcases back q0 _ hk' with ⟨hne, hk''⟩ | ⟨hqp, e'⟩
    · rcases ih with ih | hq
      · exact Or.inl (.child q0 sh0 ko0 e0 p0 ih hk'' hpe ht2 hsh hpp)
      · rw [hq, hpt0] at hk''; cases hk''
        rw [hemp e0 hpe] at ht2
        simp [PTE.isPageTablePTE] at ht2
    · subst e'; simp [PteIn] at hpe

theorem stateVrefs_poolGrow {σ σ' : State Z} {pl R : ObjRef} {f : AsidPool} {asid : Asid}
    {ent : AsidPoolEntry} (hold : σ.kheap pl = some (.archObj (.asidPool f)))
    (hk : σ'.kheap = Function.update σ.kheap pl (some (.archObj (.asidPool (Function.update f (asidLowBitsOf asid) (some ent))))))
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) (hent : ent = .asidPoolVSpace R)
    (hm : PoolPre aag σ pl asid R) (q : ObjRef) (x : ObjRef × Auth) (hx : x ∈ stateVrefs σ' q) :
    x ∈ stateVrefs σ q ∨ (aag.objAbs q, x.2, aag.objAbs x.1) ∈ aag.policy := by
  obtain ⟨sh, ko, hr, hq, hx⟩ := hx
  have hR := hm.root
  rcases VsReach.of_poolGrow hold hk ha hR hent hr with hr0 | hqR
  · by_cases hqp : q = pl
    · subst hqp
      rw [hk, Function.update_self] at hq
      cases Option.some.inj hq
      simp only [VsEdge, Set.mem_setOf_eq] at hx
      rcases hx with ⟨r, hr', hxe⟩ | ⟨e0, hpe, -⟩
      · obtain ⟨lo', hlo'⟩ := hr'
        by_cases hl : lo' = asidLowBitsOf asid
        · subst hl
          simp at hlo'
          subst hent
          cases hlo'
          rw [hxe]
          exact Or.inr hm.edge
        · simp [Function.update_of_ne hl] at hlo'
          exact Or.inl ⟨sh, _, hr0, hold, Or.inl ⟨r, ⟨lo', hlo'⟩, hxe⟩⟩
      · simp [PteIn] at hpe
    · rw [hk, Function.update_of_ne hqp] at hq
      exact Or.inl ⟨sh, ko, hr0, hq, hx⟩
  · exfalso
    obtain ⟨pt0, hpt0, hemp⟩ := hR
    have hRpl : R ≠ pl := by
      intro e; subst e; rw [hold] at hpt0; cases hpt0
    subst hqR
    rw [hk, Function.update_of_ne hRpl, hpt0] at hq
    cases Option.some.inj hq
    simp only [VsEdge, Set.mem_setOf_eq] at hx
    rcases hx with ⟨r, hr', -⟩ | ⟨e0, hpe, hsh, hc⟩
    · simp [PoolEnt] at hr'
    · rw [hemp e0 hpe] at hc
      rcases hc with ⟨pa, sm, ab, rt, h1, -⟩ | ⟨h1, -⟩ <;> simp_all [PTE.isPageTablePTE]

/-- **Assigning `R` to `asid` in the subject's pool keeps `PasRefined`.** -/
theorem storeAsidPoolEntry_step {σ : State Z} (hp : PasRefined aag σ) {pl R : ObjRef} {asid : Asid}
    (hm : PoolPre aag σ pl asid R) {x : Unit × State Z}
    (h : x ∈ ((storeAsidPoolEntry pl asid (some (.asidPoolVSpace R)) : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨f, hk, rfl⟩ := storeAsidPoolEntry_mem h
  have hnv : NvEq σ (updHeap σ pl (.archObj (.asidPool (Function.update f (asidLowBitsOf asid) (some (.asidPoolVSpace R)))))) := by
    intro q ko hnv
    by_cases hq : q = pl
    · subst hq
      constructor
      · intro e
        simp only [updHeap, Function.update_self, Option.some.injEq] at e
        subst e
        exact absurd (by simp [IsVsObj]) hnv
      · intro e
        rw [hk] at e
        cases Option.some.inj e
        exact absurd (by simp [IsVsObj]) hnv
    · simp [updHeap, Function.update_of_ne hq]
  refine ⟨Integrity.of_ownedUpd σ _ _ hm.own, ?_⟩
  refine hp.of_vsGrow hnv rfl rfl (fun q y hy => ?_) (fun hi p0 hp0 => Or.inl hp0) (fun asid' pp root f' ht hf he => ?_)
  · exact stateVrefs_poolGrow (σ' := updHeap σ pl (.archObj (.asidPool (Function.update f (asidLowBitsOf asid) (some (.asidPoolVSpace R)))))) hk rfl rfl rfl hm q y hy
  · by_cases hpp : pp = pl
    · subst hpp
      simp only [updHeap, Function.update_self, Option.some.injEq] at hf
      cases hf
      by_cases hl : asidLowBitsOf asid' = asidLowBitsOf asid
      · rw [hl] at he
        simp at he
        subst he
        right
        exact hm.lookup asid' hl ht
      · left
        simp [Function.update_of_ne hl] at he
        exact ⟨ht, f, hk, he⟩
    · left
      simp only [updHeap, Function.update_of_ne hpp] at hf
      exact ⟨ht, f', hf, he⟩

/-- **`performAsidPoolInvocation` (assign) keeps `Integrity` and `PasRefined`.** Premises ([J-slot], [W-cap]): the slot
is the subject's and holds the page-table cap, and the cap with the ASID set satisfies `CapPolicyOk`. -/
theorem performAsidPoolInvocation_assign_step {σ : State Z} (hp : PasRefined aag σ) (asid : Asid) (poolPtr : ObjRef)
    (ctSlot : CslotPtr) (acap : ArchCap) (hown : aag.objAbs ctSlot.1 = aag.subject)
    (hslot : capsOfState σ ctSlot = some (.archObjectCap acap)) (hpc : acap.isPageTableCap = true)
    (hpol : CapPolicyOk aag σ ctSlot.1 (.archObjectCap (updateMapData acap (some (asid, 0)))))
    (hm : PoolPre aag σ poolPtr asid acap.acapObj) {x : Unit × State Z}
    (h : x ∈ ((performAsidPoolInvocation (.assign asid poolPtr ctSlot) : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨p, cref⟩ := ctSlot
  unfold performAsidPoolInvocation at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨hc1, e1⟩ := getCap_memC hy1
  have hc1' : y1.1 = .archObjectCap acap := by rw [hslot] at hc1; exact (Option.some.inj hc1).symm
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, e2⟩ := vsAssert_mem hy2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 : y3 = (Cap.theArchCap y1.1, y2.2) := hy3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨-, e4⟩ := vsAssert_mem hy4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  rw [e3, hc1'] at hy5
  have s5 : y4.2 = σ := by rw [e4, e3, e2, e1]
  rw [s5] at hy5
  have hacap : (Cap.archObjectCap acap).theArchCap = acap := rfl
  rw [hacap] at hy5
  obtain ⟨i1, p1, -⟩ := setCap_step hp hown hpol hy5
  have hK := setCap_vsKeep hy5
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  have e6 : y6 = (_, y5.2) := hy6
  rw [e6] at h6
  rw [e3, hc1', hacap] at h6
  obtain ⟨i2, p2⟩ := storeAsidPoolEntry_step p1 (hm.of_keep hK) h6
  exact ⟨Integrity.trans i1 i2, p2⟩

end

end Fl4ProofsA64.P4
