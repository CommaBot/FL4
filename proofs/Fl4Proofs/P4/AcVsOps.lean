/-
P4 (DESIGN.md §9), S4a, x86: **the four unmap operations of the arch finaliser keep `Integrity` and `PasRefined`** (l4v `unmap_pdpt_pas_refined`,
`unmap_pd_…`, `unmap_page_table_pas_refined`, `unmap_page_pas_refined`): `unmapPdpt`, `unmapPd`, `unmapPageTable`, `unmapPage`.

Each walks the subject's VSpace (`AcVsWalk`), flushes through the machine, and clears one entry of a table the subject owns (`storeStep`).
Premises (state-wise, from `K` at the use site): `VsAligned σ`, `RootAlignedA σ`, the ASID's label is the subject (`hasid`), the unmapped
user address is below the kernel window (`UserPml4`), and `[H] VsMachP`.
-/
import Fl4Proofs.P4.AcVsWalk

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- The outcome of a step: `Integrity` from `σ` and `PasRefined` after. -/
def PIVS (aag : PASX L) (σ σ' : State Z) : Prop := Integrity aag σ σ' ∧ PasRefined aag σ'

theorem PIVS.refl {σ : State Z} (hp : PasRefined aag σ) : PIVS aag σ σ := ⟨Integrity.refl aag σ, hp⟩

theorem PIVS.then {σ s1 s2 : State Z} (h1 : PIVS aag σ s1) (h2 : PIVS aag s1 s2) : PIVS aag σ s2 :=
  ⟨Integrity.trans h1.1 h2.1, h2.2⟩

/-- Replacing a VSpace object of the subject by a shrunk one. -/
theorem storeStep {σ σ' : State Z} (hp : PasRefined aag σ) {b : ObjRef} {ko ko' : KernelObject}
    (hold : σ.kheap b = some ko) (hown : aag.objAbs b = aag.subject) (hsh : VsObjShrink ko ko')
    (he : σ' = updHeap σ b ko') : PIVS aag σ σ' := by
  subst he
  exact ⟨Integrity.of_ownedUpd σ b ko' hown, hp.of_vsObjShrink hold rfl rfl rfl rfl hsh⟩

theorem catch_ret_mem {ε : Type} {m : NonDetE (State Z) ε Unit} {σ : State Z} {x : Unit × State Z}
    (h : x ∈ (NonDetE.catch m (fun _ => (return () : SMonad Z Unit)) σ).1) :
    ∃ r s1, (r, s1) ∈ (m σ).1 ∧ x.2 = s1 := by
  unfold NonDetE.catch at h
  obtain ⟨⟨r, s1⟩, h1, h2⟩ := bind_mem h
  refine ⟨r, s1, h1, ?_⟩
  cases r with
  | ok a => rw [pure_mem h2]
  | error e => rw [pure_mem h2]

theorem flushAll_step [VsMachP] {σ : State Z} (hp : PasRefined aag σ) {v : ObjRef} {a : Asid} {x : Unit × State Z}
    (hx : x ∈ ((flushAll v a : SMonad Z Unit) σ).1) : HeapSame σ x.2 ∧ PIVS aag σ x.2 :=
  ⟨hwAsidInvalidate_kh a v σ x hx, hwAsidInvalidate_piv a v σ hp x hx⟩

theorem storePml4e_step {s : State Z} (hp : PasRefined aag s) {slot b : ObjRef} (hb : slot &&& ~~~(mask pml4Bits) = b)
    {f : BitVec 9 → PML4E} (hk : s.kheap b = some (.archObj (.pageMapL4 f))) (hown : aag.objAbs b = aag.subject)
    {x : Unit × State Z} (hx : x ∈ ((storePml4e slot .invalidPML4E : SMonad Z Unit) s).1) : PIVS aag s x.2 := by
  obtain ⟨t, hk', e⟩ := storePml4e_mem hx
  rw [hb] at hk' e
  obtain rfl : f = t := by simpa using hk.symm.trans hk'
  rw [e]
  exact storeStep hp hk hown (pageMapL4_clear_shrink f _) rfl

theorem unmapPdpt_piv [VsMachP] {σ : State Z} (hp : PasRefined aag σ) (hra : RootAlignedA σ)
    {asid : Asid} (hasid : aag.asidAbs asid = aag.subject) {vaddr : VSpaceRef} {pdpt : ObjRef}
    (hu : UserPml4 (ucast 9 (getPml4Index vaddr))) {x : Unit × State Z}
    (hx : x ∈ ((unmapPdpt asid vaddr pdpt : SMonad Z Unit) σ).1) : PIVS aag σ x.2 := by
  unfold unmapPdpt at hx
  obtain ⟨r, s1, h1, hs1⟩ := catch_ret_mem hx
  rw [hs1]
  rcases bindE_mem h1 with ⟨v, s2, h2, h3⟩ | ⟨e, s2, h2, hy2⟩
  · obtain ⟨hs2, hw⟩ := findVspaceForAsid_walk hp hra hasid h2
    have hs2' : s2 = σ := hs2
    have hwv := hw v rfl
    rw [hs2'] at h3
    have h4 := returnOk_bind_mem h3
    rcases bindE_mem h4 with ⟨pe, s3, h5, h6⟩ | ⟨e, s3, h5, hy3⟩
    · obtain ⟨pe', s4, hg, e4⟩ := liftE_mem h5
      have hi : (getPml4Index vaddr).toNat < 512 := idx_lt vaddr _
      obtain ⟨hs4, f, hk, hpe⟩ := getPml4e_at (v := v) (i := getPml4Index vaddr) hwv.al hi hg
      have hs3 : s3 = σ := (Prod.mk.inj e4).2.trans hs4
      have hpe' : pe = f (ucast 9 (getPml4Index vaddr)) := (Except.ok.inj (Prod.mk.inj e4).1).trans hpe
      rw [hs3] at h6
      cases pe with
      | pdPointerTablePML4E pt' at' r' =>
        dsimp only at h6
        by_cases hc : pt' = addrFromPPtr pdpt
        · rw [if_pos hc] at h6
          rcases bindE_mem h6 with ⟨u, s5, h7, h8⟩ | ⟨e, s5, h7, hy5⟩
          · have hs5 : s5 = σ := (Prod.mk.inj (returnOkE_mem h7)).2
            rw [hs5] at h8
            obtain ⟨a, s6, h9, e9⟩ := liftE_mem h8
            rw [(Prod.mk.inj e9).2]
            obtain ⟨⟨u2, sf⟩, hfl, hst⟩ := bind_mem h9
            obtain ⟨hh, hpf⟩ := flushAll_step hp hfl
            have hkb : sf.kheap v = some (.archObj (.pageMapL4 f)) := by rw [hh.1]; exact hk
            have hbase := slot_base (b := pml4Bits) rfl hwv.al hi
            exact hpf.then (storePml4e_step hpf.2 hbase hkb hwv.own hst)
          · exact absurd (returnOkE_mem h7) (by intro e; cases e)
        · rw [if_neg hc] at h6
          rcases bindE_mem h6 with ⟨u, s5, h7, h8⟩ | ⟨e, s5, h7, hy5⟩
          · exact absurd (throwE_mem h7) (by intro e; cases e)
          · rw [(Prod.mk.inj hy5).2, (Prod.mk.inj (throwE_mem h7)).2]; exact PIVS.refl hp
      | invalidPML4E =>
        dsimp only at h6
        rcases bindE_mem h6 with ⟨u, s5, h7, h8⟩ | ⟨e, s5, h7, hy5⟩
        · exact absurd (throwE_mem h7) (by intro e; cases e)
        · rw [(Prod.mk.inj hy5).2, (Prod.mk.inj (throwE_mem h7)).2]; exact PIVS.refl hp
    · obtain ⟨a, s', -, e'⟩ := liftE_mem h5
      cases e'
  · have hs : s2 = σ := (findVspaceForAsid_walk hp hra hasid h2).1
    rw [(Prod.mk.inj hy2).2, hs]; exact PIVS.refl hp

end

end Fl4Proofs.P4
