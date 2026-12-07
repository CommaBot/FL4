/-
P4 (DESIGN.md §9), S4b, AArch64: **the frame map decode names a `VsArchInvOk`** (l4v `decode_fr_inv_map` +
`make_user_pte`): the written entry's edges stay inside the frame cap's object range and rights (`pteAuth_mask`), the
mapped cap is `CapPolicyOk` (`CapPolicyOk.setFrameMap`), the table the lookup returns is the subject's (`lookupSlot_owned`).

Premises (arguments): `RootAlignedA σ` ([J-align], `rootAligned_of_entry`) and `lvUniq` (a table is reached at one shift;
`lvUniq_of_entry`, with [P] `s2IpaBits = 40`, delivered by the S3b-top executor).
-/
import Fl4ProofsA64.P4.AcVsSpec2
import Fl4ProofsA64.P4.AcVsUnmapOps
import Fl4ProofsA64.P4.AcPerformS3b

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- The table a successful `ptLookupSlot` from the subject's root returns is the subject's and is reached at the level's shift. -/
theorem lookupSlot_owned {σ : State Z} (hp : PasRefined aag σ) (hroot : RootAlignedA σ) {asid : Asid} {pt : ObjRef}
    (hv : vspaceForAsid asid σ = some pt) (hnx : ∀ e, σ.kheap pt ≠ some (.archObj (.ext e)))
    (hasid : aag.asidAbs asid = aag.subject) {vaddr : VSpaceRef} {lev : VmLevel} {slot : ObjRef}
    (hw : ptLookupSlot pt vaddr (ptesOf σ) = some (lev, slot)) :
    aag.objAbs (tableBase (levelType lev) slot) = aag.subject ∧ VsReach σ (tableBase (levelType lev) slot) (ptBitsLeft lev) := by
  obtain ⟨hreach, pl, f, hk, hpe, ht⟩ := vspaceForAsid_reach hv
  have hal := hroot _ pl _ pt ht hk hpe hnx
  rw [rootShift_noext hnx] at hreach
  obtain ⟨q, hq, hr, hP⟩ := ptLookupSlot_reach (fun q => aag.objAbs q = aag.subject)
    (fun q sh ko e hk hpe ht hr hsh hq => owned_child hp hr hk hpe ht hsh hq) hw hal hreach (vspaceForAsid_owned hp hv hasid)
  rw [hq]; exact ⟨hP, hr⟩

/-- A cap mapped at an ASID the subject holds has its edges in the policy when the unmapped cap has. -/
theorem CapPolicyOk.setFrameMap {σ : State Z} {x : ObjRef} {p : ObjRef} {R : CapRights} {sz : VMPageSize} {d : Bool}
    {m0 : Option (Asid × VSpaceRef)} (hp : PasRefined aag σ) (h : CapPolicyOk aag σ x (.archObjectCap (.frameCap p R sz d m0)))
    (hx : aag.objAbs x = aag.subject) {asid : Asid} (ha : aag.asidAbs asid = aag.subject) (v : VSpaceRef) :
    CapPolicyOk aag σ x (.archObjectCap (.frameCap p R sz d (some (asid, v)))) where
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

/-- **A `make_user_pte` entry's authority is the frame cap's** (read needs `Read` in the cap, execute is cleared without it). -/
theorem pteAuth_mask {R : CapRights} {rm : Data} {at' : VMAttributes} {a : Auth}
    (h : a ∈ pteAuth (maskVmRights R (dataToRights rm))
      ((at' \ ({VMAttribute.global} : VMAttributes)) \ (if Rights.allowRead ∉ R then ({VMAttribute.execute} : VMAttributes) else ∅))) :
    a ∈ vspaceCapRightsToAuth R := by
  have hr : ∀ r, r ∈ maskVmRights R (dataToRights rm) → r = Rights.allowRead ∨ r = Rights.allowWrite → r ∈ R := by
    intro r hm hr
    unfold maskVmRights validateVmRights at hm
    rcases hr with rfl | rfl <;> split_ifs at hm <;> simp_all [vmReadWrite, vmReadOnly, vmKernelOnly, Set.mem_inter_iff]
  rcases h with ⟨rfl, hw⟩ | ⟨rfl, hrd⟩
  · exact Or.inr ⟨rfl, hr _ hw (Or.inr rfl)⟩
  · refine Or.inl ⟨rfl, ?_⟩
    rcases hrd with hrd | hx
    · exact hr _ hrd (Or.inl rfl)
    · by_contra hn
      simp [hn] at hx

theorem ptrFromPAddr_addrFromPPtr (p : ObjRef) : ptrFromPAddr (addrFromPPtr p) = p := by
  simp [ptrFromPAddr, addrFromPPtr]

/-- **The frame map decode is authorised.** -/
theorem frameMap_ok {σ : State Unit} (hp : PasRefined aag σ) (hroot : RootAlignedA σ)
    (lvUniq : ∀ q sh sh', VsReach σ q sh → VsReach σ q sh' → sh = sh')
    {label : Data} {args : List Data} {cte : CslotPtr} {cap : ArchCap} {ex : List (Cap × CslotPtr)}
    {inv : ArchInvocation} {s' : State Unit} (hc : HeldAt aag σ cte (.archObjectCap cap))
    (hex : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (h : (Except.ok inv, s') ∈ ((decodeFrInvMap label args cte cap ex : SEMonad Unit ArchInvocation) σ).1) :
    VsArchInvOk aag σ inv := by
  obtain ⟨-, hl, p, R, sz, dev, md, asid, vaddr, pt, v0, level, slot, hcap, hex0, hv, hnx, hlk, hbits, rm, at', hinv⟩ :=
    decodeFrInvMap_facts h
  subst hcap
  have hh := hex _ (the_getElem0_mem hl)
  rw [hex0] at hh
  have hasid := cap_asid_owned hp hh.cap hh.own (a := .pageTableCap pt .vsRootPtT (some (asid, v0))) (asid := asid) ⟨v0, rfl⟩
  obtain ⟨hQ, hQr⟩ := lookupSlot_owned hp hroot hv hnx hasid hlk
  have hpol := (CapPolicyOk.of_slot hp hc.cap).setFrameMap hp hc.own hasid vaddr
  rw [hinv]
  refine ⟨hc.own, hpol, hQ, ?_, ?_⟩
  · intro sh x hr hx
    obtain ⟨-, hx | ⟨hpt, -⟩⟩ := hx
    · obtain ⟨pa, sm, ab, rt, he, hxr, hxa⟩ := hx
      simp only [makeUserPte, PTE.pagePTE.injEq] at he
      obtain ⟨rfl, -, rfl, rfl⟩ := he
      have hsh : sh = pageBitsForSize sz := (lvUniq _ _ _ hr hQr).trans hbits
      subst hsh
      rw [ptrFromPAddr_addrFromPPtr] at hxr
      rw [hQ, ← hc.own]
      exact hpol.objs x.2 x.1 (by simpa [objRefsAc, archObjRefsAc] using hxr)
        (by simpa [capAuthConferred, archCapAuthConferred] using pteAuth_mask hxa)
    · simp [makeUserPte, PTE.isPageTablePTE] at hpt
  · intro hpt
    simp [makeUserPte, PTE.isPageTablePTE] at hpt

end

end Fl4ProofsA64.P4
