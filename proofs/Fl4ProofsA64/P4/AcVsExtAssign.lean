/-
P4 (DESIGN.md §9), S4c, AArch64: **`performExtVSpace .assign`: assigning an ASID to an FL4 root keeps `Integrity` and
`PasRefined`** (the Ext twin of S4a's `performAsidPoolInvocation_assign_step`): `setCap` of the root cap with its ASID
(`CapPolicyOk`, the decoder's authorization), then the pool entry naming the root (`storeAsidPoolEntry`).

* `PoolPreE aag σ pl asid R` ([J-empty], [W-link]): S4a's `PoolPre` for an Ext root: the pool is the subject's, the pool and
  the ASID have `control` over `R`, and `R` is an Ext root (Stage-2 root / HighVSpace window) with only invalid entries.
  S4b's 0-premise bridge from P3's `UnmPtSpecA` discharges the emptiness.
* `VsReach.of_poolGrowE`, `stateVrefs_poolGrowE`, `storeAsidPoolEntryE_step`: after the write everything reached is reached
  before, or is `R` (no edges).
-/
import Fl4ProofsA64.P4.AcVsPool
import Fl4ProofsA64.P4.AcVsExtMap

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

structure PoolPreE (aag : PASA L) (σ : State Z) (pl : ObjRef) (asid : Asid) (R : ObjRef) : Prop where
  own : aag.objAbs pl = aag.subject
  edge : (aag.objAbs pl, Auth.control, aag.objAbs R) ∈ aag.policy
  lookup : ∀ a', asidLowBitsOf a' = asidLowBitsOf asid → σ.archState.armAsidTable (asidHighBitsOf a') = some pl →
    (aag.asidAbs a', Auth.control, aag.objAbs R) ∈ aag.policy
  root : ∃ o0, σ.kheap R = some (.archObj (.ext o0)) ∧
    ∀ e0, PteIn (.archObj (.ext o0)) e0 → e0 = .invalidPTE

theorem PoolPreE.of_keep {σ σ' : State Z} {pl : ObjRef} {asid : Asid} {R : ObjRef} (hK : VsKeepA σ σ')
    (hm : PoolPreE aag σ pl asid R) : PoolPreE aag σ' pl asid R where
  own := hm.own
  edge := hm.edge
  lookup a' h1 h2 := by
    have ha : σ'.archState.armAsidTable = σ.archState.armAsidTable := congrArg Prod.snd hK
    exact hm.lookup a' h1 (by rw [← ha]; exact h2)
  root := by
    obtain ⟨o0, ho0, hemp⟩ := hm.root
    refine ⟨o0, ?_, hemp⟩
    have h1 : vsOf (σ'.kheap R) = vsOf (σ.kheap R) := congrFun (congrArg Prod.fst hK) R
    rw [ho0] at h1
    have h2 : vsOf (some (.archObj (.ext o0))) = some (.archObj (.ext o0)) := by simp [vsOf, IsVsObj]
    rw [h2] at h1
    exact (vsOf_eq_some.mp h1).1

theorem VsReach.of_poolGrowE {σ σ' : State Z} {pl R : ObjRef} {f : AsidPool} {lo : AsidLowIndex}
    {ent : AsidPoolEntry} (hold : σ.kheap pl = some (.archObj (.asidPool f)))
    (hk : σ'.kheap = Function.update σ.kheap pl (some (.archObj (.asidPool (Function.update f lo (some ent))))))
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hR : ∃ o0, σ.kheap R = some (.archObj (.ext o0)) ∧
      ∀ e0, PteIn (.archObj (.ext o0)) e0 → e0 = .invalidPTE)
    (hent : ent = .asidPoolVSpace R) {q : ObjRef} {sh : Nat} (hr : VsReach σ' q sh) : VsReach σ q sh ∨ q = R := by
  obtain ⟨o0, ho0, hemp⟩ := hR
  have hRpl : R ≠ pl := by
    intro e; subst e; rw [hold] at ho0; cases ho0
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
        · rw [hq, ho0] at hk''; cases hk''; simp [PoolEnt] at hpe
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
      · rw [hq, ho0] at hk''; cases hk''
        rw [hemp e0 hpe] at ht2
        simp [PTE.isPageTablePTE] at ht2
    · subst e'; simp [PteIn] at hpe

theorem stateVrefs_poolGrowE {σ σ' : State Z} {pl R : ObjRef} {f : AsidPool} {asid : Asid}
    {ent : AsidPoolEntry} (hold : σ.kheap pl = some (.archObj (.asidPool f)))
    (hk : σ'.kheap = Function.update σ.kheap pl (some (.archObj (.asidPool (Function.update f (asidLowBitsOf asid) (some ent))))))
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) (hent : ent = .asidPoolVSpace R)
    (hm : PoolPreE aag σ pl asid R) (q : ObjRef) (x : ObjRef × Auth) (hx : x ∈ stateVrefs σ' q) :
    x ∈ stateVrefs σ q ∨ (aag.objAbs q, x.2, aag.objAbs x.1) ∈ aag.policy := by
  obtain ⟨sh, ko, hr, hq, hx⟩ := hx
  have hR := hm.root
  rcases VsReach.of_poolGrowE hold hk ha hR hent hr with hr0 | hqR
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
    obtain ⟨o0, ho0, hemp⟩ := hR
    have hRpl : R ≠ pl := by
      intro e; subst e; rw [hold] at ho0; cases ho0
    subst hqR
    rw [hk, Function.update_of_ne hRpl, ho0] at hq
    cases Option.some.inj hq
    simp only [VsEdge, Set.mem_setOf_eq] at hx
    rcases hx with ⟨r, hr', -⟩ | ⟨e0, hpe, hsh, hc⟩
    · simp [PoolEnt] at hr'
    · rw [hemp e0 hpe] at hc
      rcases hc with ⟨pa, sm, ab, rt, h1, -⟩ | ⟨h1, -⟩ <;> simp_all [PTE.isPageTablePTE]

/-- **Assigning `R` to `asid` in the subject's pool keeps `PasRefined`.** -/
theorem storeAsidPoolEntryE_step {σ : State Z} (hp : PasRefined aag σ) {pl R : ObjRef} {asid : Asid}
    (hm : PoolPreE aag σ pl asid R) {x : Unit × State Z}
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
  · exact stateVrefs_poolGrowE (σ' := updHeap σ pl (.archObj (.asidPool (Function.update f (asidLowBitsOf asid) (some (.asidPoolVSpace R)))))) hk rfl rfl rfl hm q y hy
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

/-- **`performExtVSpace .assign`** of an Ext root cap the subject holds. -/
theorem performExtAssign_step {σ : State Z} (hp : PasRefined aag σ) {asid : Asid} {pool : ObjRef} {slot : CslotPtr}
    {c : ExtArchCap} (hown : aag.objAbs slot.1 = aag.subject)
    (hslot : capsOfState σ slot = some (.archObjectCap (.ext c)))
    (hpol : CapPolicyOk aag σ slot.1 (.archObjectCap (.ext (c.withMapData (some asid)))))
    (hm : PoolPreE aag σ pool asid c.objRef) {x : List Data × State Z}
    (h : x ∈ ((performExtVSpace (.assign asid pool slot) : SMonad Z (List Data)) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨p0, cref⟩ := slot
  unfold performExtVSpace at h
  obtain ⟨⟨c1, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨hc1, e1⟩ := getCap_memC h1
  have e1' : s1 = σ := e1
  have hc1' : c1 = .archObjectCap (.ext c) := by rw [hslot] at hc1; exact (Option.some.inj hc1).symm
  subst e1'
  rw [hc1'] at h2
  dsimp only at h2
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨i1, p1, -⟩ := setCap_step hp hown hpol h3
  have hK := setCap_vsKeep h3
  obtain ⟨⟨u3, s3⟩, h5, h6⟩ := bind_mem h4
  obtain ⟨i2, p2⟩ := storeAsidPoolEntryE_step p1 (hm.of_keep hK) h5
  have e6 : x = ([], s3) := pure_mem h6
  rw [e6]
  exact ⟨Integrity.trans i1 i2, p2⟩

end

end Fl4ProofsA64.P4
