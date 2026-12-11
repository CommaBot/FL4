/-
P4 (DESIGN.md §9), confidentiality **C7-A3, stage S2b-wit: the witness of the unmap invocations** (policy `gD`, `PolicyWfNI`).

`performPgInvUnmap_rr` and `performPtInvUnmap_rr` on the pair `pC o` (`ConfArchAsidPool`), with **mapped** capability arguments at ASID `1`.
**Scope:** the ASID table of `pC o` is empty, so `findVspaceForAsid` fails and `unmapPage` / `unmapPageTable` return at once: the page-table
walk is **not** exercised. The page-table arm still clears the 512 entries of the table at `pX`. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfArchUnmapPtInv
import Fl4ProofsA64.P4.ConfWitArchCtl

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

theorem pC_asid (o : Notification) (ho : o = nIdle ∨ o = nAct) : ∀ h, (pC o).archState.armAsidTable h = none :=
  (jS_witSt (fBase_ok o (ntfn_ok ho))).asid

theorem pC_unmapOk (o : Notification) (ho : o = nIdle ∨ o = nAct) : UnmapOk aagP 1 (pC o) :=
  ⟨rfl, pC_refined ho, fun hi pl ko r h => by rw [pC_asid o ho hi] at h; cases h⟩

theorem find_none {σ : State DetExt} (h : ∀ i, σ.archState.armAsidTable i = none) :
    (Except.error LookupFailure.invalidRoot, σ) ∈ ((findVspaceForAsid 1 : LFMonad DetExt ObjRef) σ).1 := by
  have hv : vspaceForAsid 1 σ = none := by
    have e : entryForAsid 1 σ = none := by
      show (σ.archState.armAsidTable (asidHighBitsOf 1)).bind _ = none
      rw [h]; rfl
    unfold vspaceForAsid
    rw [lookup_bind_eq]
    cases Lookup.oassert (0 < (1 : Asid)) σ <;> simp [lookup_bind_eq]
    intro x hx
    exact absurd (e.symm.trans hx) (by simp)
  unfold findVspaceForAsid
  refine ⟨(Except.ok (vspaceForAsid 1 σ), σ), ⟨(_, σ), rfl, rfl⟩, ?_⟩
  rw [hv]
  exact ⟨(Except.ok none, σ), ⟨(_, σ), rfl, rfl⟩, rfl⟩

theorem unmapPage_none {σ : State DetExt} (h : ∀ i, σ.archState.armAsidTable i = none) (sz : VMPageSize) (va : VSpaceRef) (p : ObjRef) :
    ((), σ) ∈ ((unmapPage sz 1 va p : SMonad DetExt Unit) σ).1 := by
  unfold unmapPage NonDetE.catch
  exact ⟨(Except.error .invalidRoot, σ), ⟨(Except.error .invalidRoot, σ), find_none h, rfl⟩, rfl⟩

theorem unmapPageTable_none {σ : State DetExt} (h : ∀ i, σ.archState.armAsidTable i = none) (va : VSpaceRef) (p : ObjRef) :
    ((), σ) ∈ ((unmapPageTable 1 va p : SMonad DetExt Unit) σ).1 := by
  unfold unmapPageTable NonDetE.catch
  exact ⟨(Except.error .invalidRoot, σ), ⟨(Except.error .invalidRoot, σ), find_none h, rfl⟩, rfl⟩

def fCap : ArchCap := .frameCap 8192 ∅ .armSmallPage false (some (1, 0))
def tCap : ArchCap := .pageTableCap pX .normalPtT (some (1, 0))
def cs4 : CnodeContents := Function.update csF [true] (some capPT)

theorem cs4_wf : wellFormedCnodeN 1 cs4 := wf_updA _ csF_wf rfl

theorem pC_kX (o : Notification) : (pC o).kheap pX = some (.archObj (.pageTable ptZ)) := by
  have a : pX ≠ (4 : ObjRef) := by decide
  have b : pX ≠ qA := by decide
  simp only [pC, updHeap, pP, updK, Function.update_of_ne a, Function.update_of_ne b]
  exact pW_kX o

/-- Reading the slot and clearing its map data has an outcome that keeps the object `0`. -/
theorem slot_ex {σ : State DetExt} (hk : σ.kheap 4 = some (.cnode 1 cs4)) (a : ArchCap) :
    ∃ s' : State DetExt, ((), s') ∈ ((setCap (.archObjectCap a) (4, [true]) : SMonad DetExt Unit) σ).1 ∧ s'.kheap 0 = σ.kheap 0 :=
  ⟨_, setCap_cnode_memD (σ := σ) (p := 4) (idx := [true]) (.archObjectCap a) hk cs4_wf rfl,
    Function.update_of_ne (show (0 : ObjRef) ≠ 4 by decide) (some (.cnode 1 (Function.update cs4 [true] (some (.archObjectCap a))))) σ.kheap⟩

theorem pgUnmap_ex (o : Notification) (ho : o = nIdle ∨ o = nAct) :
    NEatP (performPgInvUnmap fCap (4, [true]) : SMonad DetExt Unit) (pC o) (fun x => x.2.kheap 0 = (pC o).kheap 0) := by
  have g : (capPT, pC o) ∈ ((getCap (4, [true]) : SMonad DetExt Cap) (pC o)).1 := getCap_cn_memD (pC_k4 o) cs4_wf (by simp)
  obtain ⟨s', h, k⟩ := slot_ex (pC_k4 o) (updateMapData capPT.theArchCap none)
  unfold performPgInvUnmap
  refine NEatP.bind_of () (pC o) ⟨rfl, rfl⟩ ?_
  dsimp only [fCap, ArchCap.acapMapData]
  refine NEatP.bind_of () (pC o) (unmapPage_none (pC_asid o ho) _ _ _) ?_
  exact NEatP.bind_of capPT (pC o) g ⟨_, h, k⟩

/-- The witness shape: both states `PasRefined` and equivalent but different; the outcomes exist, stay equivalent and differ. -/
def UnmapWit (m : SMonad DetExt Unit) : Prop :=
  PasRefined aagP (pC nIdle) ∧ PasRefined aagP (pC nAct) ∧ ReadsEquiv aagP (pC nIdle) (pC nAct) ∧
  AffectsEquiv aagP ExL.lo (pC nIdle) (pC nAct) ∧ pC nIdle ≠ pC nAct ∧
  ∃ x y : Unit × State DetExt, x ∈ (m (pC nIdle)).1 ∧ y ∈ (m (pC nAct)).1 ∧
    ReadsEquiv aagP x.2 y.2 ∧ AffectsEquiv aagP ExL.lo x.2 y.2 ∧ x.2 ≠ y.2

theorem unmapWit_of {m : SMonad DetExt Unit} {P : State DetExt → Prop} (rr : ReadsRespects aagP ExL.lo P m)
    (hP : ∀ o, o = nIdle ∨ o = nAct → P (pC o))
    (ex : ∀ o, o = nIdle ∨ o = nAct → NEatP m (pC o) (fun x => x.2.kheap 0 = (pC o).kheap 0)) : UnmapWit m := by
  obtain ⟨hR, hA, -⟩ := pW_pair
  have hR' : ReadsEquiv aagP (pC nIdle) (pC nAct) := (hR.write_same_pool qA poolE).write_same 4 (NonArch.cnode _ _)
  have hA' : AffectsEquiv aagP ExL.lo (pC nIdle) (pC nAct) := (hA.write_same_pool qA poolE).write_same 4 (NonArch.cnode _ _)
  have k0 : ∀ o : Notification, (pC o).kheap 0 = some (.notification o) := fun o => by
    simp [pC, updHeap, pP, updK, Function.update_apply, qA, pW_kheap, jK, fBase, pX]
  have ne : ∀ {s t : State DetExt}, s.kheap 0 = (pC nIdle).kheap 0 → t.kheap 0 = (pC nAct).kheap 0 → s ≠ t := fun a b e => by
    rw [e, b, k0, k0] at a
    exact pair_ne (by simpa using a.symm)
  obtain ⟨x, hx, kx⟩ := ex nIdle (Or.inl rfl)
  obtain ⟨y, hy, ky⟩ := ex nAct (Or.inr rfl)
  have r := rr _ _ hR' hA' (hP _ (Or.inl rfl)) (hP _ (Or.inr rfl)) x hx y hy
  exact ⟨pC_refined (Or.inl rfl), pC_refined (Or.inr rfl), hR', hA', ne rfl rfl, x, y, hx, hy, r.2.1, r.2.2, ne kx ky⟩

/-- **`performPgInvUnmap_rr` at `DetExt`**: a mapped frame capability at ASID `1` (the walk is not reached). -/
theorem pgUnmap_witness : UnmapWit (performPgInvUnmap fCap (4, [true]) : SMonad DetExt Unit) :=
  unmapWit_of (performPgInvUnmap_rr aagP ExL.lo fCap (4, [true]))
    (fun o ho => ⟨canRead_of_owned (by simp [aagP, wAag]), fun a v h => by
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact pC_unmapOk o ho⟩) pgUnmap_ex

theorem pt_slots_aligned {w : ObjRef}
    (hw : w ∈ uptoEnumStep pX (pX + ((1 : Word) <<< pteBits)) (pX + mask (ptBits .normalPtT))) : isAligned w pteBits := by
  have e : (pX + ((1 : Word) <<< pteBits) - pX : Word) = 8 := by unfold pX pteBits wordSizeBits; decide
  unfold uptoEnumStep at hw
  split_ifs at hw
  · simp at hw
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw
  rw [e]
  unfold isAligned pteBits wordSizeBits pX
  simp [BitVec.toNat_add, BitVec.toNat_mul]
  omega

/-- Clearing slots of the normal table at `pX` has an outcome that changes only `pX`. -/
theorem clear_ex : ∀ (xs : List ObjRef), (∀ w ∈ xs, isAligned w pteBits ∧ tableBase .normalPtT w = pX) →
    ∀ (σ : State DetExt) (pt : PT), σ.kheap pX = some (.archObj (.pageTable pt)) → ptType pt = .normalPtT →
    ∃ s' : State DetExt, ((), s') ∈ ((NonDet.mapMx (fun a => storePte .normalPtT a .invalidPTE) xs : SMonad DetExt Unit) σ).1 ∧
      ∀ q, q ≠ pX → s'.kheap q = σ.kheap q
  | [], _, σ, _, _, _ => ⟨σ, rfl, fun _ _ => rfl⟩
  | a :: xs, h, σ, pt, hk, hty => by
    obtain ⟨hal, hb⟩ := h a List.mem_cons_self
    have st := storePte_memOf (σ := σ) (ptT := .normalPtT) (p := a) (pte := .invalidPTE) (pt := pt) hal (by rw [hb]; exact hk) hty
    rw [hb] at st
    obtain ⟨s', h', k'⟩ := clear_ex xs (fun w hw => h w (List.mem_cons_of_mem _ hw))
      (updK σ pX (.archObj (.pageTable (ptUpd pt (tableIndex .normalPtT a) .invalidPTE))))
      (ptUpd pt (tableIndex .normalPtT a) .invalidPTE) (by simp [updK]) (by cases pt <;> simpa [ptUpd, ptType] using hty)
    refine ⟨s', ⟨((), _), st, h'⟩, fun q hq => (k' q hq).trans ?_⟩
    simp [updK, Function.update_of_ne hq]

theorem ptUnmap_ex (o : Notification) (ho : o = nIdle ∨ o = nAct) :
    NEatP (performPtInvUnmap tCap (4, [true]) : SMonad DetExt Unit) (pC o) (fun x => x.2.kheap 0 = (pC o).kheap 0) := by
  have al : isAligned pX (ptBits .normalPtT) := by unfold isAligned pX ptBits tableSize ptTranslationBits pteBits wordSizeBits; simp
  obtain ⟨s1, h1, k1⟩ := clear_ex _ (fun w hw => ⟨pt_slots_aligned hw, slots_tableBase al hw⟩) (pC o) ptZ (pC_kX o) rfl
  obtain ⟨⟨u, s2⟩, h2⟩ := dm_ex (cleanCacheRange_PoUImpl pX (pX + mask (ptBits .normalPtT)) (addrFromPPtr pX)) s1
  obtain ⟨mr, e2⟩ := doMachineOp_lift_rest _ h2
  have k2 : ∀ q, q ≠ pX → s2.kheap q = (pC o).kheap q := fun q hq => by
    have : s2.kheap = s1.kheap := by rw [show s2 = restSet s1 mr from e2]; rfl
    rw [this]; exact k1 q hq
  have k4 : s2.kheap 4 = some (.cnode 1 cs4) := (k2 4 (by decide)).trans (pC_k4 o)
  have g : (capPT, s2) ∈ ((getCap (4, [true]) : SMonad DetExt Cap) s2).1 := getCap_cn_memD k4 cs4_wf (by simp [cs4])
  obtain ⟨s3, h3, k3⟩ := slot_ex k4 (updateMapData capPT.theArchCap none)
  unfold performPtInvUnmap
  refine NEatP.bind_of () (pC o) ⟨rfl, rfl⟩ ?_
  dsimp only [tCap, ArchCap.acapMapData, ArchCap.acapObj, ArchCap.acapPtType]
  refine NEatP.bind_of pX (pC o) (Set.mem_singleton _) ?_
  refine NEatP.bind_of () (pC o) (unmapPageTable_none (pC_asid o ho) _ _) ?_
  refine NEatP.bind_of _ (pC o) (Set.mem_singleton _) ?_
  refine NEatP.bind_of () s1 h1 (NEatP.bind_of () s2 h2 ?_)
  refine NEatP.bind_of capPT.theArchCap s2 ⟨(capPT, s2), g, rfl⟩ ?_
  exact ⟨_, h3, k3.trans (k2 0 (by decide))⟩

/-- **`performPtInvUnmap_rr` at `DetExt`**: a mapped page-table capability at ASID `1`; the 512 entries at `pX` are cleared. -/
theorem ptUnmap_witness : UnmapWit (performPtInvUnmap tCap (4, [true]) : SMonad DetExt Unit) :=
  unmapWit_of (performPtInvUnmap_rr aagP ExL.lo tCap (4, [true]))
    (fun o ho => ⟨canRead_of_owned (by simp [aagP, wAag]), fun a v h => by
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨pC_unmapOk o ho, canRead_of_owned (by simp [aagP, wAag, tCap, ArchCap.acapObj, pX]), ?_⟩
      show isAligned pX (ptBits .normalPtT)
      unfold isAligned pX ptBits tableSize ptTranslationBits pteBits wordSizeBits; simp⟩) ptUnmap_ex

end

end Fl4ProofsA64.P4
