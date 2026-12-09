/-
P3x (aarch64, a64p8 line W10-S3, V2 stage S3): **the arch invocations keep `NE`**, first part (`epa_*`).

* `epa_archObj_ok`: an arch object that is no `ext` object and no VCPU is `ObjOk` (it holds no cap); so the page-table /
  ASID-pool / frame objects the invocations write are extension-free (`NeObj` instances).
* `PI NeR` instances of the VSpace accessors (`getsMap`, `setAsidPool`, `setPt`, `storePte`, `storeAsidPoolEntry`).
* `performPtInvMap`, `performVspaceInvocation`, `performFlush`, `performSgiInvocation`,
  `performSmcInvocation`, `performPgInvGetAddr` keep `NE`.

* `epa_asidPool_ne`, `epa_asidControl_ne` (the latter through `epc_capInsert`, Slot 4's S2), `epa_unmapPage_ne`,
  `epa_unmapPageTable_ne`, `epa_pgInvMap_ne`.

Not in this module (remaining S3 work): `performPgInvUnmap` and `performPtInvUnmap`. Both write
`updateMapData (oldCap.theArchCap) none` of a cap read from `ctSlot` AFTER the unmapping; `theArchCap` of a non-arch cap
is `undefined`, so the preservation needs the decode carry [S] that `ctSlot` holds an arch cap (the decoded `cap`), i.e.
the `NoExtInv` of the decode side, plus a frame lemma that `unmapPage` leaves that slot alone.

Named premises: none. No [J]/[P]/[W]. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.ExtPresRtA
import Fl4ProofsA64.P3.ExtPresCapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

theorem epa_archObj_ok {a : ArchKernelObj} (h1 : ∀ o, a ≠ .ext o) (h2 : ∀ v, a ≠ .vcpu v) : ObjOk (.archObj a) :=
  ⟨epr_capsOf_none (fun _ _ e => by cases e) (fun _ e => by cases e), fun o e => h1 o (by cases e; rfl),
    fun v e => h2 v (by cases e; rfl), fun t e => by cases e⟩

instance (pool : AsidPool) : NeObj (.archObj (.asidPool pool)) :=
  ⟨epa_archObj_ok (fun _ e => by cases e) (fun _ e => by cases e)⟩

instance (pt : PT) : NeObj (.archObj (.pageTable pt)) :=
  ⟨epa_archObj_ok (fun _ e => by cases e) (fun _ e => by cases e)⟩

instance {α : Type} (f : State Unit → ObjRef → Option α) (p : ObjRef) : PI NeR (NonDet.getsMap f p : SMonad Unit α) :=
  ⟨by unfold NonDet.getsMap; pi⟩

instance (ptr : ObjRef) (pool : AsidPool) : PI NeR (setAsidPool (Z := Unit) ptr pool) := ⟨by unfold setAsidPool; pi⟩

instance (ptr : ObjRef) (pt : PT) : PI NeR (setPt (Z := Unit) ptr pt) := ⟨by unfold setPt; pi⟩

instance (ptT : PtType) (p : ObjRef) (pte : PTE) : PI NeR (storePte (Z := Unit) ptT p pte) := ⟨by unfold storePte; pi⟩

instance (pp : ObjRef) (asid : Asid) (e : Option AsidPoolEntry) : PI NeR (storeAsidPoolEntry (Z := Unit) pp asid e) :=
  ⟨by unfold storeAsidPoolEntry; pi⟩

instance (t : FlushType) (vs ve : VSpaceRef) (ps : Paddr) (sp : ObjRef) (a : Asid) :
    PI NeR (performFlush (Z := Unit) t vs ve ps sp a) := ⟨by unfold performFlush; pi⟩

theorem epa_ptInvMap_ne (cap : ArchCap) (hc : ¬ IsExtCap (.archObjectCap cap)) (ctSlot : CslotPtr) (pte : PTE) (slot : ObjRef)
    (level : VmLevel) : PresR NeR (performPtInvMap (Z := Unit) cap ctSlot pte slot level) := by
  haveI : NotExtC (.archObjectCap cap) := ⟨hc⟩
  unfold performPtInvMap
  pi

theorem epa_vspace_ne (iv : VSpaceInvocation) : PresR NeR (performVspaceInvocation (Z := Unit) iv) := by
  cases iv with
  | vspaceNothing => unfold performVspaceInvocation; pi
  | vspaceFlush t vs ve ps sp a => unfold performVspaceInvocation; pi

theorem epa_sgi_ne (iv : SgiSignalInvocation) : PresR NeR (performSgiInvocation (Z := Unit) iv) := by
  cases iv with
  | sgiSignalGenerate irq target => unfold performSgiInvocation; pi

theorem epa_smc_ne (iv : SmcInvocation) : PresR NeR (performSmcInvocation (Z := Unit) iv) := by
  cases iv with
  | smcCall args => unfold performSmcInvocation; pi

/-! ## State-aware pieces -/

theorem epa_assert_bind {α : Type} {P : Prop} {k : SMonad Unit α} (h : P → PresR NeR k) :
    PresR NeR (NonDet.assert P >>= fun _ => k) := by
  intro σ x hx hN
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := hx
  obtain ⟨hp, he⟩ := h1
  obtain ⟨-, e⟩ := Prod.mk.inj he
  subst e
  exact h hp _ x h2 hN

instance (p : ObjRef) (b : Asid) : NotExtC (.archObjectCap (.asidPoolCap p b)) := ⟨fun h => h⟩

theorem epa_asidPool_ne (iv : AsidPoolInvocation) : PresR NeR (performAsidPoolInvocation (Z := Unit) iv) := by
  cases iv with
  | assign asid poolPtr ctSlot =>
    unfold performAsidPoolInvocation
    refine PresV.toR (PresV.bind (getCap_noExt ctSlot) fun ptCap hc => PresV.of_R ?_)
    refine epa_assert_bind (fun _ => ?_)
    refine PresR.bind_pure _ _ ?_
    refine epa_assert_bind (fun hP => ?_)
    obtain ⟨p, t, m, e⟩ : ∃ p t m, ptCap.theArchCap = .pageTableCap p t m := by
      revert hP
      cases ptCap.theArchCap <;> simp [ArchCap.isPageTableCap]
    haveI : NotExtC (.archObjectCap (updateMapData ptCap.theArchCap (some (asid, 0)))) := by
      rw [e]; exact ⟨fun h => h⟩
    pi

theorem epa_asidControl_ne (iv : AsidControlInvocation) : PresR NeR (performAsidControlInvocation (Z := Unit) iv) := by
  cases iv with
  | makePool frame slot parent base =>
    unfold performAsidControlInvocation
    refine PresR.bind PI.pres (fun _ => ?_)
    refine PresV.toR (PresV.bind (getCap_noExt parent) fun pcap hc => PresV.of_R ?_)
    haveI : NotExtC (maxFreeIndexUpdate pcap) := ⟨by unfold maxFreeIndexUpdate; exact epc_freeIdx hc⟩
    haveI : PI NeR (retypeRegion (Z := Unit) frame 1 0 (.archObject .asidPoolObj) false) :=
      ⟨epr_retypeRegion_ne frame 1 0 (type := .archObject .asidPoolObj) trivial false⟩
    pi
    all_goals exact PresR.modify _ (fun _ hN => hN)

/-! ## Unmapping and the page invocations -/

instance (asid : Asid) : PI NeR (loadVmid (Z := Unit) asid) := ⟨by unfold loadVmid; pi⟩
instance (asid : Asid) : PI NeR (invalidateTlbByAsid (Z := Unit) asid) := ⟨by unfold invalidateTlbByAsid; pi⟩
instance (asid : Asid) (va : VSpaceRef) : PI NeR (invalidateTlbByAsidVa (Z := Unit) asid va) :=
  ⟨by unfold invalidateTlbByAsidVa; pi⟩
instance (asid : Asid) : PIE NeR (findVspaceForAsid (Z := Unit) asid) := ⟨by unfold findVspaceForAsid; pie⟩

theorem epa_unmapPageTable_ne (asid : Asid) (vaddr : VSpaceRef) (pt : ObjRef) :
    PresR NeR (unmapPageTable (Z := Unit) asid vaddr pt) := by
  unfold unmapPageTable
  refine PresE.catch' ?_ (fun _ => PresR.pure _)
  pie

theorem epa_unmapPage_ne (sz : VMPageSize) (asid : Asid) (vptr : VSpaceRef) (pptr : ObjRef) :
    PresR NeR (unmapPage (Z := Unit) sz asid vptr pptr) := by
  unfold unmapPage
  refine PresE.catch' ?_ (fun _ => PresR.pure _)
  pie

theorem epa_pgInvMap_ne (cap : ArchCap) (hc : ¬ IsExtCap (.archObjectCap cap)) (ctSlot : CslotPtr) (pte : PTE)
    (slot : ObjRef) (level : VmLevel) : PresR NeR (performPgInvMap (Z := Unit) cap ctSlot pte slot level) := by
  haveI : NotExtC (.archObjectCap cap) := ⟨hc⟩
  unfold performPgInvMap
  pi

end

end Fl4ProofsA64.P3.Sched
