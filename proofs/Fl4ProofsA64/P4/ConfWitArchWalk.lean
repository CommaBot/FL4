/-
P4 (DESIGN.md §9), confidentiality **C8: witnesses with a real page-table walk and a real TLB invalidation**
(policy `gD`, `PolicyWfNI`).

**W2a, the fixture** `wV leaf o`: the family `jS (fBase o)` (the two states differ in the hidden notification `0`) with
an ASID table naming the pool `qA`, whose entry for ASID `1` is the VSpace root `vR`; the root's entry `0` points to the
table `tP`, whose entry `0` is `leaf`; ASID `1` holds the VMID `1`; slot `(4, [true])` holds the table's capability,
mapped at ASID `1`. Both states are `PasRefined` (the VSpace is reached, so its edges are checked), have
`RootAlignedA`, are equivalent and differ. No premises. No [J]/[P]/[W].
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
def wT : AsidHighIndex → Option ObjRef := fun h => if h = asidHighBitsOf 1 then some qA else none
def wM : Asid → Option Vmid := fun a => if a = 1 then some 1 else none

/-- The ASID table and the VMID map of the fixture. -/
def vsArch (σ : State DetExt) : State DetExt :=
  { σ with archState := { σ.archState with armAsidTable := wT, armAsidMap := wM } }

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
    change wT hi = some p at ht
    unfold wT at ht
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
  · change wT hi = some p at h
    unfold wT at h
    split_ifs at h
    cases h
    intro asid _ _
    show aagP.objAbs qA = ExL.lo
    exact lab_lo (by decide)
  · change wT (asidHighBitsOf asid) = some pp at h
    unfold wT at h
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
  change wT hi = some pl at h
  unfold wT at h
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
      change wT (asidHighBitsOf a) = some p at hp
      unfold wT at hp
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

end

end Fl4ProofsA64.P4
