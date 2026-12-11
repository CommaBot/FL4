/-
P4 (DESIGN.md §9), S4c, AArch64: **`.map` of FL4's roots: writing a PTE into an Ext root or an Ext `PageTable` slot of a
subject-owned table keeps `PasRefined`** (FL4's `storeExtSlot`, the descriptor write of `performExtVSpace .map`).
The Ext-root twin of S4a's `AcVsMap`: `VsReach.of_extGrow`, `stateVrefs_extGrow` (after the write everything reached is
reached before, or is the newly linked table, which has no edges: `MapPre`), and `storeExtSlot_map_step`; a `.pt` slot is
S4a's `storePte_map_step`, then `performExtMap_step` (`setCap` of the new cap, `CapPolicyOk` an authorization premise
of the decoder, then the descriptor write). `MapPre` is S4a's `[J-empty]`/`[W-link]` premise. No new premises.
-/
import Fl4ProofsA64.P4.AcVsMapOps
import Fl4ProofsA64.P4.AcVsExtOps

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem VsReach.of_extGrow {σ σ' : State Z} {Q : ObjRef} {o : ExtArchObj PTE} {i : Nat} {e : PTE}
    (hold : σ.kheap Q = some (.archObj (.ext o)))
    (hk : σ'.kheap = Function.update σ.kheap Q (some (.archObj (.ext (o.setEntry i e)))))
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hT : e.isPageTablePTE = true → ∃ pt0, σ.kheap (pptrFromPte e) = some (.archObj (.pageTable pt0)) ∧
      (∀ e0, PteIn (.archObj (.pageTable pt0)) e0 → e0 = .invalidPTE) ∧ pptrFromPte e ≠ Q)
    {q : ObjRef} {sh : Nat} (hr : VsReach σ' q sh) :
    VsReach σ q sh ∨ (e.isPageTablePTE = true ∧ q = pptrFromPte e ∧ ∃ sh0, VsReach σ Q sh0 ∧ pageBits < sh0 ∧ sh = sh0 - 9) := by
  have back : ∀ q ko0, σ'.kheap q = some ko0 →
      (q ≠ Q ∧ σ.kheap q = some ko0) ∨ (q = Q ∧ ko0 = .archObj (.ext (o.setEntry i e))) := by
    intro q ko0 hq
    by_cases hqp : q = Q
    · subst hqp; rw [hk, Function.update_self] at hq; exact Or.inr ⟨rfl, (Option.some.inj hq).symm⟩
    · left; rw [hk, Function.update_of_ne hqp] at hq; exact ⟨hqp, hq⟩
  have hrs : ∀ r, rootShift (σ'.kheap r) = rootShift (σ.kheap r) := by
    intro r
    by_cases hrp : r = Q
    · subst hrp; rw [hk, Function.update_self, hold]; exact rootShift_extSetEntry o i e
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
      rcases PteIn_extSetEntry hpe with rfl | hpe'
      · rcases ih with ih | ⟨ht, hq, -⟩
        · exact Or.inr ⟨ht2, hpp, sh0, ih, hsh, rfl⟩
        · exfalso
          obtain ⟨pt0, hpt0, -, hne2⟩ := hT ht
          exact hne2 hq.symm
      · rcases ih with ih | ⟨ht, hq, -⟩
        · exact Or.inl (.child q0 sh0 _ e0 p0 ih hold hpe' ht2 hsh hpp)
        · exfalso
          obtain ⟨pt0, hpt0, -, hne2⟩ := hT ht
          exact hne2 hq.symm

theorem stateVrefs_extGrow {σ σ' : State Z} {Q : ObjRef} {o : ExtArchObj PTE} {i : Nat} {e : PTE}
    (hold : σ.kheap Q = some (.archObj (.ext o)))
    (hk : σ'.kheap = Function.update σ.kheap Q (some (.archObj (.ext (o.setEntry i e)))))
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) (hm : MapPre aag σ Q e) (q : ObjRef)
    (x : ObjRef × Auth) (hx : x ∈ stateVrefs σ' q) :
    x ∈ stateVrefs σ q ∨ (aag.objAbs q, x.2, aag.objAbs x.1) ∈ aag.policy := by
  obtain ⟨sh, ko, hr, hq, hx⟩ := hx
  rcases VsReach.of_extGrow hold hk ha hm.newTbl hr with hr0 | ⟨ht, hq0, -⟩
  · by_cases hqQ : q = Q
    · subst hqQ
      rw [hk, Function.update_self] at hq
      cases Option.some.inj hq
      simp only [VsEdge, Set.mem_setOf_eq] at hx
      rcases hx with ⟨r, hr', -⟩ | ⟨e0, hpe, hsh, hc⟩
      · simp [PoolEnt] at hr'
      · rcases PteIn_extSetEntry hpe with rfl | hpe'
        · exact Or.inr (hm.edges sh x hr0 ⟨hsh, hc⟩)
        · exact Or.inl ⟨sh, _, hr0, hold, Or.inr ⟨e0, hpe', hsh, hc⟩⟩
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

/-- **`storeExtSlot` of a descriptor into a slot of a subject-owned table keeps `PasRefined`.** -/
theorem storeExtSlot_map_step {σ : State Z} (hp : PasRefined aag σ) {sl : ExtSlot} {e : PTE}
    (hown : aag.objAbs (extSlotObj sl) = aag.subject) (hm : MapPre aag σ (extSlotObj sl) e) {x : Unit × State Z}
    (h : x ∈ ((storeExtSlot sl e : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ VsStep σ x.2 := by
  cases sl with
  | root r i =>
    unfold storeExtSlot at h
    obtain ⟨⟨o, s1⟩, h1, h2⟩ := bind_mem h
    obtain ⟨hg, es⟩ := getsThe_mem' h1
    simp only at hg es
    rw [es] at h2
    have hk : σ.kheap r = some (.archObj (.ext o)) := by
      unfold extObjAt at hg
      split at hg
      · rename_i o' hk'
        cases hg
        exact hk'
      · cases hg
    obtain ⟨old, hold, ex⟩ := setObject_memC h2
    have hv : VsStep σ (updHeap σ r (.archObj (.ext (o.setEntry i e)))) :=
      ⟨NvEq.of_vsUpd hk (by simp [IsVsObj]) (by simp [IsVsObj]), rfl, rfl, rfl, rfl,
        RootAlignedA.write hk (fun _ h => by simp [PoolEnt] at h) (fun _ => ⟨_, rfl⟩)⟩
    rw [ex]
    refine ⟨Integrity.of_ownedUpd σ _ _ hown, ?_, hv⟩
    refine hp.of_vsGrow hv.nv hv.cdt hv.irq (fun q y hy => stateVrefs_extGrow (σ' := updHeap σ r (.archObj (.ext (o.setEntry i e)))) hk rfl rfl hm q y hy)
      (fun hi p0 hp0 => Or.inl hp0) (fun asid pp root f ht hf he => ?_)
    by_cases hpp : pp = r
    · subst hpp
      simp only [updHeap, Function.update_self, Option.some.injEq] at hf
      cases hf
    · simp only [updHeap, Function.update_of_ne hpp] at hf
      exact Or.inl ⟨ht, f, hf, he⟩
  | pt a => exact storePte_map_step hp hown hm h

theorem perform_map (cap : ArchCap) (slot : CslotPtr) (pte : PTE) (at_ : ExtSlot) :
    (performExtVSpace (Z := Z) (.map cap slot pte at_)) =
      (setCap (.archObjectCap cap) slot >>= fun _ => storeExtSlot at_ pte >>= fun _ =>
        (pure ([] : List Data) : SMonad Z (List Data))) := by
  first | rfl | simp [performExtVSpace]

/-- **`performExtVSpace .map`**: `setCap` of the new cap (the decoder's authorization: `hpol`), then the descriptor write
into a subject-owned table (`hat`), with S4a's `MapPre`. -/
theorem performExtMap_step {σ : State Z} (hp : PasRefined aag σ) {cap : ArchCap} {slot : CslotPtr} {pte : PTE}
    {at_ : ExtSlot} (hown : aag.objAbs slot.1 = aag.subject) (hpol : CapPolicyOk aag σ slot.1 (.archObjectCap cap))
    (hat : aag.objAbs (extSlotObj at_) = aag.subject) (hm : MapPre aag σ (extSlotObj at_) pte)
    {x : List Data × State Z} (h : x ∈ ((performExtVSpace (.map cap slot pte at_) : SMonad Z (List Data)) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  rw [perform_map] at h
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨⟨p0, cref⟩⟩ := slot
  obtain ⟨i1, p1, -⟩ := setCap_step hp hown hpol h1
  have hK := setCap_vsKeep h1
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨i2, p2, -⟩ := storeExtSlot_map_step p1 hat (hm.of_keep hK) h3
  have e4 : x = ([], s2) := pure_mem h4
  rw [e4]
  exact ⟨Integrity.trans i1 i2, p2⟩

end

end Fl4ProofsA64.P4
