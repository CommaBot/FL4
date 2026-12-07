/-
P4 (DESIGN.md §9), S4b, AArch64: **the page-table map decode names a `VsArchInvOk`** (l4v `decode_pt_inv_map`).

`UnmTblOk σ p`: the facts about the table an *unmapped* page-table cap `p` names that `MapPre.newTbl` needs — the entry
`pageTablePTE (ppnFromPptr p)` names `p` again (`p` 4K-aligned and below 2^44), `p` is a page table of `σ` with only
invalid entries (`unmCap_empty_of_entry`), and `p` is not reached by any VSpace walk (so it is not the table written).
The premise `hunm` of `ptMap_ok` is that fact for the unmapped page-table caps of the subject's slots (`DecBridge`).
-/
import Fl4ProofsA64.P4.AcVsSpec3

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- What `MapPre.newTbl` needs of an unmapped page-table cap's table (module docstring). -/
def UnmTblOk (σ : State Z) (p : ObjRef) : Prop :=
  pptrFromPte (.pageTablePTE (ppnFromPptr p)) = p ∧
    (∃ pt0, σ.kheap p = some (.archObj (.pageTable pt0)) ∧ ∀ e, PteIn (.archObj (.pageTable pt0)) e → e = .invalidPTE) ∧
    ∀ q sh, VsReach σ q sh → q ≠ p

theorem CapPolicyOk.setPtMap {σ : State Z} {x : ObjRef} {p : ObjRef} {t : PtType} {m0 : Option (Asid × VSpaceRef)}
    (hp : PasRefined aag σ) (h : CapPolicyOk aag σ x (.archObjectCap (.pageTableCap p t m0)))
    (hx : aag.objAbs x = aag.subject) {asid : Asid} (ha : aag.asidAbs asid = aag.subject) (v : VSpaceRef) :
    CapPolicyOk aag σ x (.archObjectCap (.pageTableCap p t (some (asid, v)))) where
  objs a o ho hau := h.objs a o ho hau
  untyped o ho := h.untyped o ho
  reply r r' _ _ _ hc := by cases hc
  replyLbl r r' hc := by cases hc
  replyGrantOk r r' hc := by cases hc
  asid a asid' hc hm := by
    cases hc
    obtain ⟨v', hv'⟩ := hm
    have := (Prod.mk.inj (Option.some.inj hv')).1
    rw [← this, hx, ha]
    exact hp.wf.2.1 _
  irq i hi := h.irq i hi

/-- **The page-table map decode is authorised.** -/
theorem ptMap_ok {σ : State Unit} (hp : PasRefined aag σ) (hroot : RootAlignedA σ)
    (hunm : ∀ cte p, HeldAt aag σ cte (.archObjectCap (.pageTableCap p .normalPtT none)) → UnmTblOk σ p)
    {label : Data} {args : List Data} {cte : CslotPtr} {cap : ArchCap} {ex : List (Cap × CslotPtr)}
    {inv : ArchInvocation} {s' : State Unit} (hc : HeldAt aag σ cte (.archObjectCap cap))
    (hnorm : ∀ p t m, cap = ArchCap.pageTableCap p t m → t = PtType.normalPtT)
    (hex : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (h : (Except.ok inv, s') ∈ ((decodePtInvMap label args cte cap ex : SEMonad Unit ArchInvocation) σ).1) :
    VsArchInvOk aag σ inv := by
  obtain ⟨-, hl, p, t, asid, vaddr, pt, v0, level, slot, hcap, hex0, hv, hnx, hlk, -, -, hinv⟩ := decodePtInvMap_facts h
  subst hcap
  have hh := hex _ (the_getElem0_mem hl)
  rw [hex0] at hh
  have hasid := cap_asid_owned hp hh.cap hh.own (a := .pageTableCap pt .vsRootPtT (some (asid, v0))) (asid := asid) ⟨v0, rfl⟩
  obtain ⟨hQ, hQr⟩ := lookupSlot_owned hp hroot hv hnx hasid hlk
  have ht := hnorm p t none rfl
  subst ht
  obtain ⟨hpp, ⟨pt0, hk0, hemp⟩, hnr⟩ := hunm cte p hc
  have hpol := (CapPolicyOk.of_slot hp hc.cap).setPtMap hp hc.own hasid (vaddr &&& ~~~(mask (ptBitsLeft level)))
  rw [hinv]
  refine ⟨hc.own, hpol, hQ, ?_, ?_⟩
  · intro sh x hr hx
    obtain ⟨-, hx | ⟨-, hx⟩⟩ := hx
    · obtain ⟨pa, sm, ab, rt, he, -⟩ := hx
      cases he
    · subst hx
      rw [hpp, hQ, ← hc.own]
      exact hpol.objs .control p (by simp [objRefsAc, archObjRefsAc, aobjRef, ArchCap.acapObj]) (by simp [capAuthConferred, archCapAuthConferred])
  · intro _
    exact ⟨pt0, by rw [hpp]; exact hk0, hemp, by rw [hpp]; exact fun e => hnr _ _ hQr e.symm⟩

end

end Fl4ProofsA64.P4
