/-
P4 (DESIGN.md §9), confidentiality **C8: witnesses with a real page-table walk and a real TLB invalidation**
(policy `gD`, `PolicyWfNI`).

**W2a, the fixture** `wV leaf o`: the family `jS (fBase o)` (the two states differ in the hidden notification `0`) with
an ASID table naming the pool `qA`, whose entry for ASID `1` is the VSpace root `vR`; the root's entry `0` points to the
table `tP`, whose entry `0` is `leaf`; ASID `1` holds the VMID `1`; slot `(4, [true])` holds the table's capability,
mapped at ASID `1`. Both states are `PasRefined` (the VSpace is reached, so its edges are checked), have
`RootAlignedA`, are equivalent and differ. No premises. No [J]/[P]/[W].

**W2b** `ptUnmap_walk_witness`: `performPtInvUnmap_rr` there; `unmapPageTable` finds `vR`, walks to the entry that points
at `tP`, clears it and invalidates by the VMID.

**W1** `pgMap_tlbi_witness`: `performPgInvMap_rr` over a live entry of `tP`, so the run invalidates that address by the VMID.
-/
import Fl4ProofsA64.P4.ConfWitArchUnmap
import Fl4ProofsA64.P4.ConfWitArchMap
import Fl4ProofsA64.P4.AcVsShrink

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

/-- The VSpace root and the table below it (kernel-window addresses, so that a PTE can name the table). -/
def vR : ObjRef := 0x8000004000
def tP : ObjRef := 0x8000001000
def rootPt : PT := .vsRootPT (Function.update (fun _ => .invalidPTE) 0 (.pageTablePTE 1))
def leafPt (leaf : PTE) : PT := .normalPT (Function.update (fun _ => .invalidPTE) 0 leaf)
def poolW : AsidPool := Function.update (fun _ => none) (asidLowBitsOf 1) (some (.asidPoolVSpace vR))
def capTP : Cap := .archObjectCap (.pageTableCap tP .normalPtT (some (1, 0)))
def wVt : AsidHighIndex → Option ObjRef := fun h => if h = asidHighBitsOf 1 then some qA else none
def wVm : Asid → Option Vmid := fun a => if a = 1 then some 1 else none

/-- The ASID table and the VMID map of the fixture. -/
def vsArch (σ : State DetExt) : State DetExt :=
  { σ with archState := { σ.archState with armAsidTable := wVt, armAsidMap := wVm } }

def vsS (leaf : PTE) (o : Notification) : State DetExt :=
  vsArch (updK (updK (updK (emb (jS (fBase o))) qA (.archObj (.asidPool poolW))) vR (.archObj (.pageTable rootPt)))
    tP (.archObj (.pageTable (leafPt leaf))))

/-- **The fixture.** -/
def wV (leaf : PTE) (o : Notification) : State DetExt :=
  updHeap (vsS leaf o) 4 (.cnode 1 (Function.update csF [true] (some capTP)))

/-- What the leaf entry must satisfy: no table below, and its frames (if a page) avoid the hidden object `0`. -/
structure LeafOk (leaf : PTE) : Prop where
  noPt : leaf.isPageTablePTE = false
  page : ∀ pa sm ab rt, leaf = .pagePTE pa sm ab rt → (0 : ObjRef) ∉ ptrRange (ptrFromPAddr pa) (ptBitsLeft maxPtLevel - 9)

theorem leafOk_invalid : LeafOk .invalidPTE := ⟨rfl, fun _ _ _ _ h => by cases h⟩

theorem vsS_kheap (leaf : PTE) (o : Notification) (x : ObjRef) : (vsS leaf o).kheap x =
    if x = tP then some (.archObj (.pageTable (leafPt leaf))) else if x = vR then some (.archObj (.pageTable rootPt))
    else if x = qA then some (.archObj (.asidPool poolW)) else jK (fBase o) x := by
  show Function.update (Function.update (Function.update (jK (fBase o)) qA _) vR _) tP _ x = _
  simp only [Function.update_apply]

theorem base_none (o : Notification) {x : ObjRef} (h : x = tP ∨ x = vR ∨ x = qA) : jK (fBase o) x = none := by
  rcases h with rfl | rfl | rfl <;> simp [jK, tP, vR, qA]

theorem k_t (leaf : PTE) (o : Notification) : (vsS leaf o).kheap tP = some (.archObj (.pageTable (leafPt leaf))) := by
  rw [vsS_kheap, if_pos rfl]
theorem k_r (leaf : PTE) (o : Notification) : (vsS leaf o).kheap vR = some (.archObj (.pageTable rootPt)) := by
  rw [vsS_kheap, if_neg (by decide), if_pos rfl]
theorem k_q (leaf : PTE) (o : Notification) : (vsS leaf o).kheap qA = some (.archObj (.asidPool poolW)) := by
  rw [vsS_kheap, if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem root_child : pptrFromPte (.pageTablePTE 1) = tP := by decide

theorem rootPt_in {e : PTE} (h : PteIn (.archObj (.pageTable rootPt)) e) : e = .pageTablePTE 1 ∨ e = .invalidPTE := by
  obtain ⟨i, hi⟩ := h
  rw [Function.update_apply] at hi
  split_ifs at hi
  · exact Or.inl hi.symm
  · exact Or.inr hi.symm

theorem leafPt_in {leaf e : PTE} (h : PteIn (.archObj (.pageTable (leafPt leaf))) e) : e = leaf ∨ e = .invalidPTE := by
  obtain ⟨i, hi⟩ := h
  rw [Function.update_apply] at hi
  split_ifs at hi
  · exact Or.inl hi.symm
  · exact Or.inr hi.symm

theorem poolW_ent {r : ObjRef} (h : PoolEnt (.archObj (.asidPool poolW)) r) : r = vR := by
  obtain ⟨lo, hl⟩ := h
  unfold poolW at hl
  rw [Function.update_apply] at hl
  split_ifs at hl
  cases hl; rfl

/-- The VSpace objects the ASID table reaches, with their shifts. -/
theorem vs_reach {leaf : PTE} (L : LeafOk leaf) (o : Notification) {p : ObjRef} {sh : Nat} (h : VsReach (vsS leaf o) p sh) :
    p = qA ∨ (p = vR ∧ sh = ptBitsLeft maxPtLevel) ∨ (p = tP ∧ sh = ptBitsLeft maxPtLevel - 9) := by
  induction h with
  | pool hi p f ht _ =>
    change wVt hi = some p at ht
    unfold wVt at ht
    split_ifs at ht
    cases ht; exact Or.inl rfl
  | root pl sh r ko _ hk hpe ih =>
    rcases ih with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [k_q] at hk; cases hk
      obtain rfl := poolW_ent hpe
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rw [k_r]; rfl
    · rw [k_r] at hk; cases hk; exact hpe.elim
    · rw [k_t] at hk; cases hk; exact hpe.elim
  | child q sh ko e p _ hk hin hpt _ hp ih =>
    rcases ih with rfl | ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · rw [k_q] at hk; cases hk; exact hin.elim
    · rw [k_r] at hk; cases hk
      rcases rootPt_in hin with rfl | rfl
      · exact Or.inr (Or.inr ⟨hp.trans root_child, rfl⟩)
      · cases hpt
    · rw [k_t] at hk; cases hk
      rcases leafPt_in hin with rfl | rfl
      · rw [L.noPt] at hpt; cases hpt
      · cases hpt

theorem lab_lo {x : ObjRef} (h : x ≠ 0) : aagP.objAbs x = ExL.lo := if_neg h

/-- **Every edge of the reached VSpace stays inside the subject's label.** -/
theorem vs_edges {leaf : PTE} (L : LeafOk leaf) (o : Notification) (p : ObjRef) (x : ObjRef × Auth)
    (h : x ∈ stateVrefs (vsS leaf o) p) : (aagP.objAbs p, x.2, aagP.objAbs x.1) ∈ aagP.policy := by
  obtain ⟨sh, ko, hr, hk, he⟩ := h
  suffices p ≠ 0 ∧ x.1 ≠ 0 by
    show aagP.objAbs p = aagP.objAbs x.1
    rw [lab_lo this.1, lab_lo this.2]
  rcases vs_reach L o hr with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [k_q] at hk; cases hk
    refine ⟨by decide, ?_⟩
    rcases he with ⟨r, hpe, rfl⟩ | ⟨e, hin, -⟩
    · obtain rfl := poolW_ent hpe; show vR ≠ 0; decide
    · exact hin.elim
  · rw [k_r] at hk; cases hk
    refine ⟨by decide, ?_⟩
    rcases he with ⟨r, hpe, -⟩ | ⟨e, hin, -, ⟨pa, sm, ab, rt, rfl, -⟩ | ⟨hpt, rfl⟩⟩
    · exact hpe.elim
    · rcases rootPt_in hin with h | h <;> cases h
    · rcases rootPt_in hin with rfl | rfl
      · show pptrFromPte (.pageTablePTE 1) ≠ 0; rw [root_child]; decide
      · cases hpt
  · rw [k_t] at hk; cases hk
    refine ⟨by decide, ?_⟩
    rcases he with ⟨r, hpe, -⟩ | ⟨e, hin, -, ⟨pa, sm, ab, rt, rfl, hx, -⟩ | ⟨hpt, -⟩⟩
    · exact hpe.elim
    · rcases leafPt_in hin with h | h
      · intro h0; rw [h0] at hx; exact L.page pa sm ab rt h.symm hx
      · cases h
    · rcases leafPt_in hin with rfl | rfl
      · rw [L.noPt] at hpt; cases hpt
      · cases hpt

theorem vs_refined {leaf : PTE} (L : LeafOk leaf) {o : Notification} (ho : o = nIdle ∨ o = nAct) :
    PasRefined aagP (vsS leaf o) := by
  have base : PasRefined aagP (emb (jS (fBase o))) := pasRefined_emb.2 (wit_refinedD (jS_witSt (fBase_ok o (ntfn_ok ho))))
  have nv : NvEq (emb (jS (fBase o))) (vsS leaf o) := fun q ko hv => by
    show (vsS leaf o).kheap q = some ko ↔ jK (fBase o) q = some ko
    by_cases hq : q = tP ∨ q = vR ∨ q = qA
    · rw [base_none o hq]
      refine ⟨fun h => absurd ?_ hv, fun h => by cases h⟩
      rcases hq with rfl | rfl | rfl
      · rw [k_t] at h; cases h; trivial
      · rw [k_r] at h; cases h; trivial
      · rw [k_q] at h; cases h; trivial
    · simp only [not_or] at hq
      rw [vsS_kheap, if_neg hq.1, if_neg hq.2.1, if_neg hq.2.2]
  refine PasRefined.of_vsGrow base nv rfl rfl (fun p x h => Or.inr (vs_edges L o p x h)) (fun hi p h => Or.inr ?_)
    (fun asid pp root f h hk he => Or.inr ?_)
  · change wVt hi = some p at h
    unfold wVt at h
    split_ifs at h
    cases h
    intro asid _ _
    show aagP.objAbs qA = ExL.lo
    exact lab_lo (by decide)
  · change wVt (asidHighBitsOf asid) = some pp at h
    unfold wVt at h
    split_ifs at h
    cases h
    rw [k_q] at hk; cases hk
    obtain rfl := poolW_ent (r := root) ⟨_, he⟩
    show ExL.lo = aagP.objAbs vR
    exact (lab_lo (by decide)).symm

theorem vsS_k4 (leaf : PTE) (o : Notification) : (vsS leaf o).kheap 4 = some (.cnode 1 csF) := by
  rw [vsS_kheap, if_neg (by decide), if_neg (by decide), if_neg (by decide)]; simp [jK, fBase]

theorem wV_refined {leaf : PTE} (L : LeafOk leaf) {o : Notification} (ho : o = nIdle ∨ o = nAct) :
    PasRefined aagP (wV leaf o) :=
  PasRefined.of_setCap (vs_refined L ho) (vsS_k4 leaf o) (cref := [true]) (c := capTP)
    (ko' := .cnode 1 (Function.update csF [true] (some capTP)))
    ⟨rfl, rfl, by simp [dom, csF]⟩
    ⟨fun a o' h _ => by
        have : o' = tP := by
          simp [objRefsAc, archObjRefsAc, aobjRef, capTP] at h
          first | exact h | exact h.symm
        subst this; simp [aagP, wAag, gD, tP],
      fun o' h => by simp [untypedRange, capTP] at h, fun r r' rep t a h => by simp [capTP] at h,
      fun r r' h => by simp [capTP] at h, fun r r' h => by simp [capTP] at h,
      fun _ _ _ _ => by simp [aagP, wAag, gD],
      fun i h => by simp [capIrqsControlled, capTP] at h⟩

theorem wV_kheap (leaf : PTE) (o : Notification) {x : ObjRef} (h : x ≠ 4) : (wV leaf o).kheap x = (vsS leaf o).kheap x := by
  show Function.update (vsS leaf o).kheap 4 (some (.cnode 1 (Function.update csF [true] (some capTP)))) x = _
  rw [Function.update_of_ne h]

theorem wV_rootAligned (leaf : PTE) (o : Notification) : RootAlignedA (wV leaf o) := by
  intro hi pl ko r h hk hpe _
  change wVt hi = some pl at h
  unfold wVt at h
  split_ifs at h
  cases h
  rw [wV_kheap _ _ (by decide), k_q] at hk
  cases hk
  obtain rfl := poolW_ent hpe
  unfold isAligned vR ptBits tableSize ptTranslationBits pteBits wordSizeBits
  first | decide | (simp; done) | simp [config_ARM_PA_SIZE_BITS_40]

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

/-- Installing the same ASID table (naming `qA`) in two equivalent states with the same pool object at `qA`. -/
theorem vsArch_same (h : StatesEquivFor P Q R S s t) (hq : s.kheap qA = t.kheap qA) :
    StatesEquivFor P Q R S (vsArch s) (vsArch t) :=
  { h with
    asids := fun a _ _ => ⟨rfl, fun p hp => by
      change wVt (asidHighBitsOf a) = some p at hp
      unfold wVt at hp
      split_ifs at hp
      cases hp
      have e : asidPoolOf (vsArch s) qA = asidPoolOf (vsArch t) qA := by
        show asidPoolOf s qA = asidPoolOf t qA
        unfold asidPoolOf
        rw [hq]
      rw [e]
      exact ⟨Iff.rfl, fun q q' h h' => by rw [h] at h'; cases h'; rfl⟩⟩ }

end StatesEquivFor

/-- **W2a: the two states of the fixture.** -/
theorem wV_pair {leaf : PTE} (L : LeafOk leaf) :
    PolicyWfNI aagP ∧ PasRefined aagP (wV leaf nIdle) ∧ PasRefined aagP (wV leaf nAct) ∧
    RootAlignedA (wV leaf nIdle) ∧ RootAlignedA (wV leaf nAct) ∧
    ReadsEquiv aagP (wV leaf nIdle) (wV leaf nAct) ∧ AffectsEquiv aagP ExL.lo (wV leaf nIdle) (wV leaf nAct) ∧
    wV leaf nIdle ≠ wV leaf nAct := by
  obtain ⟨hR, hA, -⟩ := jS_pair_gen aagP ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  replace hR : ReadsEquiv aagP (jS (fBase nIdle)) (jS (fBase nAct)) := hR
  replace hA : AffectsEquiv aagP ExL.lo (jS (fBase nIdle)) (jS (fBase nAct)) := hA
  have hR3 := (((ReadsEquiv.emb hR).write_same_pool qA poolW).write_same_pt vR rootPt).write_same_pt tP (leafPt leaf)
  have hA3 := (((AffectsEquiv.emb hA).write_same_pool qA poolW).write_same_pt vR rootPt).write_same_pt tP (leafPt leaf)
  have hq : ∀ s t : State DetExt,
      (updK (updK (updK s qA (.archObj (.asidPool poolW))) vR (.archObj (.pageTable rootPt))) tP
        (.archObj (.pageTable (leafPt leaf)))).kheap qA =
      (updK (updK (updK t qA (.archObj (.asidPool poolW))) vR (.archObj (.pageTable rootPt))) tP
        (.archObj (.pageTable (leafPt leaf)))).kheap qA := fun s t => by
    simp [updK, Function.update_apply]
  have hR4 : ReadsEquiv aagP (vsS leaf nIdle) (vsS leaf nAct) :=
    { hR3 with states := fun d hd => StatesEquivFor.vsArch_same (hR3.states d hd) (hq _ _) }
  have hA4 : AffectsEquiv aagP ExL.lo (vsS leaf nIdle) (vsS leaf nAct) :=
    fun hc => StatesEquivFor.vsArch_same (hA3 hc) (hq _ _)
  have k0 : ∀ o : Notification, (wV leaf o).kheap 0 = some (.notification o) := fun o => by
    rw [wV_kheap _ _ (by decide), vsS_kheap, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    simp [jK, fBase]
  refine ⟨gD_wfNI, wV_refined L (Or.inl rfl), wV_refined L (Or.inr rfl), wV_rootAligned _ _, wV_rootAligned _ _,
    hR4.write_same 4 (NonArch.cnode _ _), hA4.write_same 4 (NonArch.cnode _ _), fun e => pair_ne ?_⟩
  have := congrArg (fun s : State DetExt => s.kheap 0) e
  simp only [k0] at this
  simpa using this

/-! ## W2b: `performPtInvUnmap` walks from the root and clears the entry that points at the table -/

def tCapW : ArchCap := .pageTableCap tP .normalPtT (some (1, 0))
/-- The root with the walked entry cleared. -/
def rootClr : PT := ptUpd rootPt (tableIndex .vsRootPtT vR) .invalidPTE

theorem rootClr_ne : rootClr ≠ rootPt := fun h => by
  have hi : tableIndex .vsRootPtT vR = 0 := by decide
  unfold rootClr rootPt at h
  rw [hi] at h
  have := congrFun (PT.vsRootPT.inj h) 0
  simp at this

theorem liftE_memD {E α : Type} {m : NonDet (State DetExt) α} {s s1 : State DetExt} {a : α} (h : (a, s1) ∈ (m s).1) :
    ((Except.ok a : Except E α), s1) ∈ ((NonDetE.liftE m : NonDet (State DetExt) (Except E α)) s).1 := ⟨(a, s1), h, rfl⟩

theorem wV_find (leaf : PTE) (o : Notification) :
    (Except.ok vR, wV leaf o) ∈ ((findVspaceForAsid 1 : LFMonad DetExt ObjRef) (wV leaf o)).1 := by
  have kr : (wV leaf o).kheap vR = some (.archObj (.pageTable rootPt)) := by rw [wV_kheap _ _ (by decide), k_r]
  have kq : (wV leaf o).kheap qA = some (.archObj (.asidPool poolW)) := by rw [wV_kheap _ _ (by decide), k_q]
  have hv : vspaceForAsid 1 (wV leaf o) = some vR := by
    have ht : poolForAsid 1 (wV leaf o) = some qA := by
      show wVt (asidHighBitsOf 1) = some qA
      simp [wVt]
    have hp : asidPoolsOf (wV leaf o) qA = some poolW := by
      simp [asidPoolsOf, optMap, aobjsOf, aobjOf, Fl4SpecA64.asidPoolOf, kq]
    have e : entryForAsid 1 (wV leaf o) = some (.asidPoolVSpace vR) := by
      unfold entryForAsid
      rw [lookup_bind_eq, ht]
      show entryForPool qA 1 (asidPoolsOf (wV leaf o)) = _
      unfold entryForPool
      rw [lookup_bind_eq]
      simp [oapply, hp, poolW]
    unfold vspaceForAsid
    rw [lookup_bind_eq]
    simp [Lookup.oassert, lookup_bind_eq, Lookup.oreturn]
    exact (congrArg (fun z => z.bind fun a => some a.apVspace) e).trans rfl
  have hf : (vspaceForAsid 1 (wV leaf o)).filter
      (fun r => match (wV leaf o).kheap r with | some (.archObj (.ext _)) => false | _ => true) = some vR := by
    rw [hv]; simp [Option.filter, kr]
  unfold findVspaceForAsid
  refine ⟨(Except.ok (vspaceForAsid 1 (wV leaf o)), wV leaf o), liftE_memD rfl, ?_⟩
  refine ⟨(Except.ok (some vR), wV leaf o), liftE_memD ?_, rfl⟩
  show (some vR, wV leaf o) ∈ ({(_, wV leaf o)} : Set _)
  rw [← hf]; rfl

/-- **The walk**: from the root, one step to the entry that points at `tP`. -/
theorem wV_lookup (leaf : PTE) (o : Notification) :
    (Except.ok (vR, maxPtLevel), wV leaf o) ∈
      ((ptLookupFromLevel maxPtLevel vR 0 tP : LFMonad DetExt (Word × VmLevel)) (wV leaf o)).1 := by
  have kr : (wV leaf o).kheap vR = some (.archObj (.pageTable rootPt)) := by rw [wV_kheap _ _ (by decide), k_r]
  have hn : maxPtLevel.val = 2 + 1 := by decide
  have h0 : (0 : VmLevel) < maxPtLevel := by decide
  have hs : ptSlotOffset maxPtLevel vR 0 = vR := by simp [ptSlotOffset, ptIndex]
  have hl : levelType maxPtLevel = .vsRootPtT := by simp [levelType]
  have hpt : ptsOf (wV leaf o) vR = some rootPt := by simp [ptsOf, aobjsOf, optMap, kr, aobjOf, ptOf]
  have hb : tableBase .vsRootPtT vR = vR := by decide
  have hi : tableIndex .vsRootPtT vR = 0 := by decide
  have hal : isAligned vR pteBits := by unfold isAligned vR pteBits wordSizeBits; first | decide | (simp; done)
  have hp : ptesOf (wV leaf o) .vsRootPtT vR = some (.pageTablePTE 1) := by
    unfold ptesOf levelPteOf
    simp [lookup_bind_eq, Lookup.oassert, Lookup.oreturn, Lookup.ofail, oapply, hb, hi, hpt, hal, ptType, rootPt, ptApply]
  unfold ptLookupFromLevel
  rw [hn]
  unfold ptLookupFromLevelN
  refine ⟨(Except.ok (), wV leaf o), by simp [NonDetE.unlessE, h0]; rfl, ?_⟩
  refine ⟨(Except.ok vR, wV leaf o), by rw [hs]; rfl, ?_⟩
  refine ⟨(Except.ok (.pageTablePTE 1), wV leaf o), liftE_memD (assertOpt_some_memD (by rw [hl]; exact hp) _), ?_⟩
  refine ⟨(Except.ok (), wV leaf o), by simp [NonDetE.unlessE, PTE.isPageTablePTE]; rfl, ?_⟩
  refine ⟨(Except.ok tP, wV leaf o), by rw [root_child]; rfl, ?_⟩
  show (Except.ok (vR, maxPtLevel), wV leaf o) ∈
    ((if tP = tP then NonDetE.returnOk (vR, maxPtLevel) else ptLookupFromLevelN 2 (maxPtLevel - 1) tP 0 tP) (wV leaf o)).1
  rw [if_pos rfl]; rfl

theorem tP_slots_aligned {w : ObjRef}
    (hw : w ∈ uptoEnumStep tP (tP + ((1 : Word) <<< pteBits)) (tP + mask (ptBits .normalPtT))) : isAligned w pteBits := by
  have e : (tP + ((1 : Word) <<< pteBits) - tP : Word) = 8 := by unfold tP pteBits wordSizeBits; decide
  unfold uptoEnumStep at hw
  split_ifs at hw
  · simp at hw
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw
  rw [e]
  unfold isAligned pteBits wordSizeBits tP
  simp [BitVec.toNat_add, BitVec.toNat_mul]
  omega

theorem tP_aligned : isAligned tP (ptBits .normalPtT) := by
  unfold isAligned tP ptBits tableSize ptTranslationBits pteBits wordSizeBits; first | decide | simp

/-- Clearing slots of the table at `tP` has an outcome that changes only `tP`. -/
theorem clear_tP : ∀ (xs : List ObjRef), (∀ w ∈ xs, isAligned w pteBits ∧ tableBase .normalPtT w = tP) →
    ∀ (σ : State DetExt) (pt : PT), σ.kheap tP = some (.archObj (.pageTable pt)) → ptType pt = .normalPtT →
    ∃ s' : State DetExt, ((), s') ∈ ((NonDet.mapMx (fun a => storePte .normalPtT a .invalidPTE) xs : SMonad DetExt Unit) σ).1 ∧
      ∀ q, q ≠ tP → s'.kheap q = σ.kheap q
  | [], _, σ, _, _, _ => ⟨σ, rfl, fun _ _ => rfl⟩
  | a :: xs, h, σ, pt, hk, hty => by
    obtain ⟨hal, hb⟩ := h a List.mem_cons_self
    have st := storePte_memOf (σ := σ) (ptT := .normalPtT) (p := a) (pte := .invalidPTE) (pt := pt) hal (by rw [hb]; exact hk) hty
    rw [hb] at st
    obtain ⟨s', h', k'⟩ := clear_tP xs (fun w hw => h w (List.mem_cons_of_mem _ hw))
      (updK σ tP (.archObj (.pageTable (ptUpd pt (tableIndex .normalPtT a) .invalidPTE))))
      (ptUpd pt (tableIndex .normalPtT a) .invalidPTE) (by simp [updK]) (by cases pt <;> simpa [ptUpd, ptType] using hty)
    refine ⟨s', ⟨((), _), st, h'⟩, fun q hq => (k' q hq).trans ?_⟩
    simp [updK, Function.update_of_ne hq]

/-- A machine operation of the opaque rest has an outcome that keeps the heap and the arch state. -/
theorem dm_keep (f : MachineRestMonad Unit) (σ : State DetExt) :
    ∃ s' : State DetExt, ((), s') ∈ ((doMachineOp (machineOpLift f) : SMonad DetExt Unit) σ).1 ∧
      s'.kheap = σ.kheap ∧ s'.archState = σ.archState := by
  obtain ⟨⟨u, s'⟩, h⟩ := dm_ex f σ
  obtain ⟨mr, e⟩ := doMachineOp_lift_rest _ h
  change s' = restSet σ mr at e
  exact ⟨s', h, by rw [e]; rfl, by rw [e]; rfl⟩

/-- The unmap walks, clears the root entry and invalidates by the ASID's VMID. -/
theorem wV_unmapPt (leaf : PTE) (o : Notification) :
    ∃ s' : State DetExt, ((), s') ∈ ((unmapPageTable 1 0 tP : SMonad DetExt Unit) (wV leaf o)).1 ∧
      s'.kheap = Function.update (wV leaf o).kheap vR (some (.archObj (.pageTable rootClr))) := by
  have kr : (wV leaf o).kheap vR = some (.archObj (.pageTable rootPt)) := by rw [wV_kheap _ _ (by decide), k_r]
  have hl : levelType maxPtLevel = .vsRootPtT := by simp [levelType]
  have hb : tableBase .vsRootPtT vR = vR := by decide
  have hal : isAligned vR pteBits := by unfold isAligned vR pteBits wordSizeBits; first | decide | (simp; done)
  have st := storePte_memOf (σ := wV leaf o) (ptT := .vsRootPtT) (p := vR) (pte := .invalidPTE) (pt := rootPt) hal
    (by rw [hb]; exact kr) rfl
  rw [hb] at st
  obtain ⟨s2, h2, k2, a2⟩ := dm_keep (cleanByVA_PoUImpl vR (addrFromPPtr vR)) (updK (wV leaf o) vR (.archObj (.pageTable rootClr)))
  obtain ⟨s3, h3, k3, -⟩ := dm_keep (invalidateTranslationASIDImpl (ucast 64 (1 : Vmid))) s2
  have vm : (some (1 : Vmid), s2) ∈ ((loadVmid 1 : SMonad DetExt (Option Vmid)) s2).1 := by
    refine ⟨(asidMap s2, s2), rfl, ?_⟩
    have : asidMap s2 1 = some 1 := by
      show s2.archState.armAsidMap 1 = some 1
      rw [a2]
      show wVm 1 = some 1
      simp [wVm]
    rw [← this]; rfl
  have tlb : ((), s3) ∈ ((invalidateTlbByAsid 1 : SMonad DetExt Unit) s2).1 := ⟨(some 1, s2), vm, h3⟩
  refine ⟨s3, ?_, by rw [k3, k2]; rfl⟩
  unfold unmapPageTable NonDetE.catch
  refine ⟨(Except.ok (), s3), ?_, rfl⟩
  refine ⟨(Except.ok vR, wV leaf o), wV_find leaf o, ?_⟩
  refine ⟨(Except.ok (vR, maxPtLevel), wV leaf o), wV_lookup leaf o, ?_⟩
  refine ⟨(Except.ok (), _), liftE_memD (by rw [hl]; exact st), ?_⟩
  exact ⟨(Except.ok (), s2), liftE_memD h2, liftE_memD tlb⟩

theorem ptWalk_ex (leaf : PTE) (o : Notification) :
    NEatP (performPtInvUnmap tCapW (4, [true]) : SMonad DetExt Unit) (wV leaf o)
      (fun x => x.2.kheap 0 = (wV leaf o).kheap 0 ∧ x.2.kheap vR = some (.archObj (.pageTable rootClr))) := by
  obtain ⟨s0, h0, k0⟩ := wV_unmapPt leaf o
  have kt : s0.kheap tP = some (.archObj (.pageTable (leafPt leaf))) := by
    rw [k0, Function.update_of_ne (show tP ≠ vR by decide), wV_kheap _ _ (by decide), k_t]
  obtain ⟨s1, h1, k1⟩ := clear_tP _ (fun w hw => ⟨tP_slots_aligned hw, slots_tableBase tP_aligned hw⟩) s0 _ kt rfl
  obtain ⟨s2, h2, k2, -⟩ := dm_keep (cleanCacheRange_PoUImpl tP (tP + mask (ptBits .normalPtT)) (addrFromPPtr tP)) s1
  have far : ∀ q, q ≠ tP → q ≠ vR → s2.kheap q = (wV leaf o).kheap q := fun q a b => by
    rw [k2, k1 q a, k0, Function.update_of_ne b]
  have k4 : s2.kheap 4 = some (.cnode 1 (Function.update csF [true] (some capTP))) := by
    rw [far 4 (by decide) (by decide)]
    simp [wV, updHeap]
  have wf : wellFormedCnodeN 1 (Function.update csF [true] (some capTP)) := wf_updA _ csF_wf rfl
  have g : (capTP, s2) ∈ ((getCap (4, [true]) : SMonad DetExt Cap) s2).1 := getCap_cn_memD k4 wf (by simp)
  have set := setCap_cnode_memD (σ := s2) (p := 4) (idx := [true]) (.archObjectCap (updateMapData capTP.theArchCap none)) k4 wf rfl
  unfold performPtInvUnmap
  refine NEatP.bind_of () _ ⟨rfl, rfl⟩ ?_
  dsimp only [tCapW, ArchCap.acapMapData, ArchCap.acapObj, ArchCap.acapPtType]
  refine NEatP.bind_of tP _ (Set.mem_singleton _) ?_
  refine NEatP.bind_of () s0 h0 ?_
  refine NEatP.bind_of _ s0 (Set.mem_singleton _) ?_
  refine NEatP.bind_of () s1 h1 (NEatP.bind_of () s2 h2 ?_)
  refine NEatP.bind_of capTP.theArchCap s2 ⟨(capTP, s2), g, rfl⟩ ?_
  refine ⟨_, set, ?_, ?_⟩
  · dsimp only
    rw [Function.update_of_ne (show (0 : ObjRef) ≠ 4 by decide)]
    exact far 0 (by decide) (by decide)
  · dsimp only
    rw [Function.update_of_ne (show vR ≠ (4 : ObjRef) by decide), k2, k1 vR (by decide), k0, Function.update_self]

/-- **W2b: `performPtInvUnmap_rr` through a real page-table walk**: both runs clear the root entry that pointed at the
table (it was `rootPt`, it is `rootClr`), stay equivalent and stay different. -/
theorem ptUnmap_walk_witness {leaf : PTE} (L : LeafOk leaf) :
    PolicyWfNI aagP ∧ PasRefined aagP (wV leaf nIdle) ∧ PasRefined aagP (wV leaf nAct) ∧
    ∃ x y : Unit × State DetExt,
      x ∈ ((performPtInvUnmap tCapW (4, [true]) : SMonad DetExt Unit) (wV leaf nIdle)).1 ∧
      y ∈ ((performPtInvUnmap tCapW (4, [true]) : SMonad DetExt Unit) (wV leaf nAct)).1 ∧
      ReadsEquiv aagP x.2 y.2 ∧ AffectsEquiv aagP ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 ∧
      x.2.kheap vR = some (.archObj (.pageTable rootClr)) ∧ y.2.kheap vR = some (.archObj (.pageTable rootClr)) ∧
      rootClr ≠ rootPt := by
  obtain ⟨hn, p0, p1, a0, a1, hR, hA, -⟩ := wV_pair L
  have pre : ∀ o, PasRefined aagP (wV leaf o) → RootAlignedA (wV leaf o) → aagP.canRead (4, [true]).1 ∧
      ∀ a v, tCapW.acapMapData = some (a, v) → UnmapOk aagP a (wV leaf o) ∧ aagP.canRead tCapW.acapObj ∧
        isAligned tCapW.acapObj (ptBits tCapW.acapPtType) := fun o p a =>
    ⟨canRead_of_owned (by simp [aagP, wAag]), fun _ _ h => by
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨⟨rfl, p, a⟩, canRead_of_owned (by simp [aagP, wAag, tCapW, ArchCap.acapObj, tP]), tP_aligned⟩⟩
  obtain ⟨x, hx, x0, xr⟩ := ptWalk_ex leaf nIdle
  obtain ⟨y, hy, y0, yr⟩ := ptWalk_ex leaf nAct
  have r := performPtInvUnmap_rr aagP ExL.lo tCapW (4, [true]) _ _ hR hA (pre _ p0 a0) (pre _ p1 a1) x hx y hy
  have k : ∀ o : Notification, (wV leaf o).kheap 0 = some (.notification o) := fun o => by
    rw [wV_kheap _ _ (by decide), vsS_kheap, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    simp [jK, fBase]
  refine ⟨hn, p0, p1, x, y, hx, hy, r.2.1, r.2.2, fun e => pair_ne ?_, xr, yr, rootClr_ne⟩
  rw [e, y0, k, k] at x0
  simpa using x0.symm

/-! ## W1: `performPgInvMap` over a live entry invalidates by the ASID's VMID -/

/-- A page entry outside the hidden object. -/
def pgLeaf : PTE := .pagePTE 0x2000 true default default
def pgCap : ArchCap := .frameCap 8192 ∅ .armSmallPage false (some (1, 0))

theorem pgLeaf_ok : LeafOk pgLeaf := ⟨rfl, fun pa _ _ _ h => by
  cases h; exact fun hm => absurd hm.1 (by decide)⟩

/-- The entry that is overwritten is live, so the TLB branch is taken. -/
theorem wV_oldPte (o : Notification) : ptesOf (wV pgLeaf o) .normalPtT tP = some pgLeaf := by
  have kt : (wV pgLeaf o).kheap tP = some (.archObj (.pageTable (leafPt pgLeaf))) := by rw [wV_kheap _ _ (by decide), k_t]
  have hpt : ptsOf (wV pgLeaf o) tP = some (leafPt pgLeaf) := by simp [ptsOf, aobjsOf, optMap, kt, aobjOf, ptOf]
  have hb : tableBase .normalPtT tP = tP := by decide
  have hi : tableIndex .normalPtT tP = 0 := by decide
  have hal : isAligned tP pteBits := by unfold isAligned tP pteBits wordSizeBits; first | decide | (simp; done)
  unfold ptesOf levelPteOf
  simp [lookup_bind_eq, Lookup.oassert, Lookup.oreturn, Lookup.ofail, oapply, hb, hi, hpt, hal, ptType, leafPt, ptApply]

theorem pgWalk_ex (o : Notification) (pte : PTE) :
    NEatP (performPgInvMap pgCap (4, [true]) pte tP 0 : SMonad DetExt Unit) (wV pgLeaf o)
      (fun x => x.2.kheap 0 = (wV pgLeaf o).kheap 0 ∧
        x.2.kheap tP = some (.archObj (.pageTable (ptUpd (leafPt pgLeaf) (tableIndex .normalPtT tP) pte)))) := by
  have k4 : (wV pgLeaf o).kheap 4 = some (.cnode 1 (Function.update csF [true] (some capTP))) := by simp [wV, updHeap]
  have wf : wellFormedCnodeN 1 (Function.update csF [true] (some capTP)) := wf_updA _ csF_wf rfl
  have set := setCap_cnode_memD (σ := wV pgLeaf o) (p := 4) (idx := [true]) (.archObjectCap pgCap) k4 wf rfl
  generalize hs1 : ({ wV pgLeaf o with kheap := Function.update (wV pgLeaf o).kheap 4 (some (.cnode 1
    (Function.update (Function.update csF [true] (some capTP)) [true] (some (.archObjectCap pgCap))))) } : State DetExt) = s1 at set
  have f1 : ∀ q, q ≠ 4 → s1.kheap q = (wV pgLeaf o).kheap q := fun q h => by subst hs1; exact Function.update_of_ne h _ _
  have a1 : s1.archState.armAsidMap = wVm := by subst hs1; rfl
  have hb : tableBase .normalPtT tP = tP := by decide
  have hal : isAligned tP pteBits := by unfold isAligned tP pteBits wordSizeBits; first | decide | (simp; done)
  have st := storePte_memOf (σ := s1) (ptT := .normalPtT) (p := tP) (pte := pte) (pt := leafPt pgLeaf) hal
    (by rw [hb, f1 tP (by decide), wV_kheap _ _ (by decide), k_t]) rfl
  rw [hb] at st
  obtain ⟨s2, h2, k2, a2⟩ := dm_keep (cleanByVA_PoUImpl tP (addrFromPPtr tP))
    (updK s1 tP (.archObj (.pageTable (ptUpd (leafPt pgLeaf) (tableIndex .normalPtT tP) pte))))
  obtain ⟨s3, h3, k3, -⟩ := dm_keep (invalidateTranslationSingleImpl
    ((ucast 64 (1 : Vmid) <<< (wordBits - asidBits)) ||| ((0 : Word) >>> pageBits))) s2
  have vm : (some (1 : Vmid), s2) ∈ ((loadVmid 1 : SMonad DetExt (Option Vmid)) s2).1 := by
    refine ⟨(asidMap s2, s2), rfl, ?_⟩
    have : asidMap s2 1 = some 1 := by
      show s2.archState.armAsidMap 1 = some 1
      rw [a2]
      show s1.archState.armAsidMap 1 = some 1
      rw [a1]; simp [wVm]
    rw [← this]; rfl
  unfold performPgInvMap
  rw [lvl0]
  refine NEatP.bind_of pgLeaf _ (getPte_memOf (wV_oldPte o)) ?_
  refine NEatP.bind_of () s1 set (NEatP.bind_of () _ st (NEatP.bind_of () s2 h2 ?_))
  unfold NonDet.when
  rw [if_pos (show pgLeaf ≠ .invalidPTE by simp [pgLeaf])]
  refine NEatP.bind_of (1, 0) s2 (assertOpt_some_memD rfl _) ?_
  refine ⟨((), s3), ⟨(some 1, s2), vm, h3⟩, ?_, ?_⟩
  · show s3.kheap 0 = _
    rw [k3, k2]
    have h0 : (0 : ObjRef) ≠ tP := by decide
    simp only [updK, Function.update_of_ne h0]
    exact f1 0 (by decide)
  · show s3.kheap tP = _
    rw [k3, k2]
    simp only [updK, Function.update_self]

/-- **W1: `performPgInvMap_rr` with a real TLB invalidation**: the overwritten entry is live and ASID `1` holds a VMID,
so both runs go through `invalidateTranslationSingle`; they stay equivalent and stay different. -/
theorem pgMap_tlbi_witness (pte : PTE) :
    PolicyWfNI aagP ∧ PasRefined aagP (wV pgLeaf nIdle) ∧ PasRefined aagP (wV pgLeaf nAct) ∧
    (∀ o, ptesOf (wV pgLeaf o) .normalPtT tP = some pgLeaf ∧ asidMap (wV pgLeaf o) 1 = some 1) ∧
    pgLeaf ≠ .invalidPTE ∧
    ∃ x y : Unit × State DetExt,
      x ∈ ((performPgInvMap pgCap (4, [true]) pte tP 0 : SMonad DetExt Unit) (wV pgLeaf nIdle)).1 ∧
      y ∈ ((performPgInvMap pgCap (4, [true]) pte tP 0 : SMonad DetExt Unit) (wV pgLeaf nAct)).1 ∧
      ReadsEquiv aagP x.2 y.2 ∧ AffectsEquiv aagP ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨hn, p0, p1, -, -, hR, hA, -⟩ := wV_pair pgLeaf_ok
  have pre : aagP.canRead (4, [true]).1 ∧ aagP.canRead (tableBase (levelType (0 : VmLevel)) tP) :=
    ⟨canRead_of_owned (by simp [aagP, wAag]),
      by rw [lvl0, show tableBase .normalPtT tP = tP by decide]; exact canRead_of_owned (by simp [aagP, wAag, tP])⟩
  obtain ⟨x, hx, x0, -⟩ := pgWalk_ex nIdle pte
  obtain ⟨y, hy, y0, -⟩ := pgWalk_ex nAct pte
  have r := performPgInvMap_rr aagP ExL.lo pgCap (4, [true]) pte tP 0 _ _ hR hA pre pre x hx y hy
  have k : ∀ o : Notification, (wV pgLeaf o).kheap 0 = some (.notification o) := fun o => by
    rw [wV_kheap _ _ (by decide), vsS_kheap, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    simp [jK, fBase]
  refine ⟨hn, p0, p1, fun o => ⟨wV_oldPte o, show wVm 1 = some 1 by simp [wVm]⟩, by simp [pgLeaf],
    x, y, hx, hy, r.2.1, r.2.2, fun e => pair_ne ?_⟩
  rw [e, y0, k, k] at x0
  simpa using x0.symm

end

end Fl4ProofsA64.P4
