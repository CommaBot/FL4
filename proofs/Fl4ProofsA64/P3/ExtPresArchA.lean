/-
P3x (aarch64, a64p8 line W10-S3, V2 stage S3): **the arch invocations keep `NE`**, first part (`epa_*`).

* `epa_archObj_ok`: an arch object that is no `ext` object and no VCPU is `ObjOk` (it holds no cap); so the page-table /
  ASID-pool / frame objects the invocations write are extension-free (`NeObj` instances).
* `PI NeR` instances of the VSpace accessors (`getsMap`, `setAsidPool`, `setPt`, `storePte`, `storeAsidPoolEntry`).
* `performPtInvMap`, `performVspaceInvocation`, `performFlush`, `performSgiInvocation`,
  `performSmcInvocation`, `performPgInvGetAddr` keep `NE`.

* `epa_asidPool_ne`, `epa_asidControl_ne` (through `epc_capInsert`, Slot 4's S2), `epa_unmapPage_ne`, `epa_unmapPageTable_ne`,
  `epa_pgInvMap_ne`.
* The slot-keeping frame calculus `SK sl` (`epa_setObject_sk`: `setObject` of an arch object never writes a cap-holding
  object, since `setObject` asserts equal `aType`; `epa_unmapPage_sk`, `epa_unmapPageTable_sk`).
* `epa_pgInvUnmap_ne`, `epa_ptInvUnmap_ne`: scope [S] (state-scoped, at the perform state `σ`): `ctSlot` holds the invoked
  cap (the decode carry). `¬ IsExtCap` of that cap comes from `NE σ`, not from a premise (`isFrameCap` is true of an
  `ext (stage2FrameCap ..)` cap, so it cannot be dropped).
* **`epa_archPerform_ne`** (scope `epa_ArchOk σ i`) and **`epa_fl4ArchPerform_ne`** (scope `epa_Fl4ArchOk σ i`): the
  whole arch perform keeps `NE`; the VCPU invocation, `extVSpace` (`ArmHighVSpace`) are excluded by the scope.

Named premises: the state-scoped [S] `epa_ArchOk` / `epa_Fl4ArchOk` of the invocation (caps written are not extension
caps, the slot of an unmap holds the invoked cap, no VCPU / `ArmHighVSpace` invocation). No [J]/[P]/[W]. New module; no existing statement changed.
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

/-! ## The slot a cap lives in is kept by the page-table writes -/

/-- The object holds cap slots. -/
def epa_CapObj : KernelObject → Prop
  | .cnode _ _ => True
  | .tcb _ => True
  | _ => False

/-- **The slot's object is kept** (when it holds cap slots). -/
def SK (sl : CslotPtr) (σ σ' : State Unit) : Prop :=
  (∃ k, σ.kheap sl.1 = some k ∧ epa_CapObj k) → σ'.kheap sl.1 = σ.kheap sl.1

instance (sl : CslotPtr) : PreO (SK sl) :=
  ⟨fun _ _ => rfl, fun h1 h2 h => by
    have e1 := h1 h
    obtain ⟨k, hk, hc⟩ := h
    exact (h2 ⟨k, by rw [e1]; exact hk, hc⟩).trans e1⟩

theorem SK.of_eq {sl : CslotPtr} {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) : SK sl σ σ' := fun _ => by rw [h]

theorem epa_aType_ne {k : KernelObject} (hc : epa_CapObj k) (a : ArchKernelObj) : aType k ≠ aType (.archObj a) := by
  cases k with
  | cnode sz cs => intro h; simp only [aType] at h; split_ifs at h <;> cases h
  | tcb t => intro h; cases h
  | _ => exact hc.elim

theorem epa_setObject_sk (sl : CslotPtr) (p : ObjRef) (a : ArchKernelObj) :
    PresR (SK sl) (setObject (Z := Unit) p (.archObj a)) := by
  intro σ x hx hcap
  unfold setObject at hx
  obtain ⟨⟨ko, s1⟩, h1, h2⟩ := hx
  obtain ⟨hs1, hk⟩ := getObjMem h1
  try simp only at hs1 hk h2
  have hs1' : σ = s1 := hs1.symm
  subst hs1'
  obtain ⟨⟨u, s2⟩, h3, h4⟩ := h2
  obtain ⟨hA, h3'⟩ := h3
  try simp only at hA h3' h4
  obtain ⟨-, e⟩ := Prod.mk.inj h3'
  obtain ⟨⟨s3, s4⟩, h5, h6⟩ := h4
  obtain ⟨e3, e4⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h5)
  try simp only at e3 e4
  obtain rfl := Set.mem_singleton_iff.1 h6
  by_cases hp : sl.1 = p
  · exfalso
    subst hp
    obtain ⟨k, hk', hc⟩ := hcap
    rw [hk] at hk'
    cases hk'
    exact epa_aType_ne hc a hA
  · show Function.update s3.kheap p (some (.archObj a)) sl.1 = σ.kheap sl.1
    rw [Function.update_of_ne hp, e3, e]

macro "pis" : tactic => `(tactic|
  repeat' (first
    | exact PIE.pres
    | exact PI.pres
    | refine PresE.bind ?_ (fun _ => ?_)
    | refine PresE.lift ?_
    | refine PresE.ite' ?_ ?_
    | refine PresE.catch' ?_ (fun _ => ?_)
    | exact PresE.throw _
    | exact PresE.throwOpt _ _
    | exact PresE.pure _
    | (simp only [NonDetE.unlessE, NonDetE.whenE, NonDetE.returnOk]; done)
    | simp only [NonDetE.unlessE, NonDetE.whenE]
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | exact PresR.modify _ (fun _ => SK.of_eq rfl)
    | dsimp only
    | split))

instance (sl : CslotPtr) (p : ObjRef) (a : ArchKernelObj) : PI (SK sl) (setObject (Z := Unit) p (.archObj a)) :=
  ⟨epa_setObject_sk sl p a⟩

instance (sl : CslotPtr) {α : Type} (f : State Unit → ObjRef → Option α) (p : ObjRef) :
    PI (SK sl) (NonDet.getsMap f p : SMonad Unit α) := ⟨by unfold NonDet.getsMap; pis⟩

instance (sl : CslotPtr) {α : Type} (mop : NonDet MachineState α) : PI (SK sl) (doMachineOp (Z := Unit) mop) :=
  ⟨by unfold doMachineOp; pis⟩

instance (sl : CslotPtr) (ptr : ObjRef) (pt : PT) : PI (SK sl) (setPt (Z := Unit) ptr pt) := ⟨by unfold setPt; pis⟩

instance (sl : CslotPtr) (ptT : PtType) (p : ObjRef) (pte : PTE) : PI (SK sl) (storePte (Z := Unit) ptT p pte) :=
  ⟨by unfold storePte; pis⟩

instance (sl : CslotPtr) (asid : Asid) : PI (SK sl) (loadVmid (Z := Unit) asid) := ⟨by unfold loadVmid; pis⟩
instance (sl : CslotPtr) (asid : Asid) : PI (SK sl) (invalidateTlbByAsid (Z := Unit) asid) :=
  ⟨by unfold invalidateTlbByAsid; pis⟩
instance (sl : CslotPtr) (asid : Asid) (va : VSpaceRef) : PI (SK sl) (invalidateTlbByAsidVa (Z := Unit) asid va) :=
  ⟨by unfold invalidateTlbByAsidVa; pis⟩
instance (sl : CslotPtr) (asid : Asid) : PIE (SK sl) (findVspaceForAsid (Z := Unit) asid) :=
  ⟨by unfold findVspaceForAsid; pis⟩

theorem epa_unmapPageTable_sk (sl : CslotPtr) (asid : Asid) (vaddr : VSpaceRef) (pt : ObjRef) :
    PresR (SK sl) (unmapPageTable (Z := Unit) asid vaddr pt) := by
  unfold unmapPageTable
  refine PresE.catch' ?_ (fun _ => PresR.pure _)
  pis

theorem epa_unmapPage_sk (sl : CslotPtr) (sz : VMPageSize) (asid : Asid) (vptr : VSpaceRef) (pptr : ObjRef) :
    PresR (SK sl) (unmapPage (Z := Unit) sz asid vptr pptr) := by
  unfold unmapPage
  refine PresE.catch' ?_ (fun _ => PresR.pure _)
  pis

/-! ## The unmap invocations (slot content as the run-scoped [S]) -/

theorem epa_capOf_capObj {o : KernelObject} {i : CnodeIndex} {c : Cap} (h : capOf o i = some c) : epa_CapObj o := by
  cases o <;> simp_all [capOf, epa_CapObj]

theorem epa_umd_noExt (cap : ArchCap) (hc : ¬ IsExtCap (.archObjectCap cap))
    (h : cap.isFrameCap = true ∨ cap.isPageTableCap = true) (m : Option (Asid × VSpaceRef)) :
    ¬ IsExtCap (.archObjectCap (updateMapData cap m)) := by
  cases cap <;> simp_all [ArchCap.isFrameCap, ArchCap.isPageTableCap, updateMapData, IsExtCap]

/-- The tail of the unmap invocations: read the slot's cap, write it back without its mapping. -/
theorem epa_unmapTail (cap : ArchCap) (ctSlot : CslotPtr) (σ s : State Unit) (hN : NE s)
    (hk : s.kheap ctSlot.1 = σ.kheap ctSlot.1)
    (hS : ∃ o, σ.kheap ctSlot.1 = some o ∧ capOf o ctSlot.2 = some (.archObjectCap cap))
    (hne : ¬ IsExtCap (.archObjectCap (updateMapData cap none))) :
    ∀ x ∈ ((do
      let oldCap ← getCap (Z := Unit) ctSlot
      setCap (.archObjectCap (updateMapData oldCap.theArchCap none)) ctSlot) s).1, NE x.2 := by
  intro x hx
  obtain ⟨o0, ho0, hc0⟩ := hS
  obtain ⟨⟨c, s3⟩, h3, hx⟩ := hx
  obtain ⟨e3, o3, ho3, hc3⟩ := getCap_memA h3
  try simp only at e3 hc3
  rw [hk, ho0] at ho3
  cases ho3
  rw [hc0] at hc3
  have hcc : c = .archObjectCap cap := (Option.some.inj hc3).symm
  have hN3 : NE s3 := by rw [e3]; exact hN
  rw [hcc] at hx
  exact setCap_ne hne ctSlot s3 x hx hN3

/-- **`performPgInvUnmap` keeps `NE`**, scope [S]: the slot holds the invoked cap at the perform state. -/
theorem epa_pgInvUnmap_ne (cap : ArchCap) (ctSlot : CslotPtr) (σ : State Unit) (hN : NE σ)
    (hS : ∃ o, σ.kheap ctSlot.1 = some o ∧ capOf o ctSlot.2 = some (.archObjectCap cap)) :
    ∀ x ∈ (performPgInvUnmap (Z := Unit) cap ctSlot σ).1, NE x.2 := by
  intro x hx
  obtain ⟨o0, ho0, hc0⟩ := hS
  have hcap : ∃ k, σ.kheap ctSlot.1 = some k ∧ epa_CapObj k := ⟨o0, ho0, epa_capOf_capObj hc0⟩
  have hext : ¬ IsExtCap (.archObjectCap cap) := (hN.1 _ _ ho0).1 _ ⟨ctSlot.2, hc0⟩
  cases hm : cap.acapMapData with
  | none =>
    simp only [performPgInvUnmap, hm] at hx
    obtain ⟨⟨u1, s1⟩, h1, hx⟩ := hx
    obtain ⟨hF, h1'⟩ := h1
    obtain ⟨-, e1⟩ := Prod.mk.inj h1'
    dsimp only at hx e1
    rw [e1] at hx
    exact epa_unmapTail cap ctSlot σ σ hN rfl ⟨o0, ho0, hc0⟩
      (epa_umd_noExt cap hext (Or.inl hF) none) x hx
  | some p =>
    obtain ⟨asid, vaddr⟩ := p
    simp only [performPgInvUnmap, hm] at hx
    obtain ⟨⟨u1, s1⟩, h1, hx⟩ := hx
    obtain ⟨hF, h1'⟩ := h1
    obtain ⟨-, e1⟩ := Prod.mk.inj h1'
    dsimp only at hx e1
    rw [e1] at hx
    obtain ⟨⟨u2, s2⟩, h2, hx⟩ := hx
    exact epa_unmapTail cap ctSlot σ s2 (epa_unmapPage_ne _ _ _ _ σ _ h2 hN)
      (epa_unmapPage_sk ctSlot _ _ _ _ σ _ h2 hcap) ⟨o0, ho0, hc0⟩
      (epa_umd_noExt cap hext (Or.inl hF) none) x hx

theorem epa_pureBind {α β : Type} (a : α) (f : α → SMonad Unit β) (s : State Unit) (x : β × State Unit)
    (h : x ∈ (((pure a : SMonad Unit α) >>= f) s).1) : x ∈ (f a s).1 := by
  obtain ⟨⟨u, s'⟩, h1, h2⟩ := h
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h1)
  try simp only at e1 e2
  subst e1
  subst e2
  exact h2

instance (asid : Asid) (vaddr : VSpaceRef) (pt : ObjRef) : PI NeR (unmapPageTable (Z := Unit) asid vaddr pt) :=
  ⟨epa_unmapPageTable_ne asid vaddr pt⟩

instance (sl : CslotPtr) (asid : Asid) (vaddr : VSpaceRef) (pt : ObjRef) :
    PI (SK sl) (unmapPageTable (Z := Unit) asid vaddr pt) := ⟨epa_unmapPageTable_sk sl asid vaddr pt⟩

/-- The tail of `performPtInvUnmap` (the slot's cap is read as an arch cap). -/
theorem epa_unmapTail2 (cap : ArchCap) (ctSlot : CslotPtr) (σ s : State Unit) (hN : NE s)
    (hk : s.kheap ctSlot.1 = σ.kheap ctSlot.1)
    (hS : ∃ o, σ.kheap ctSlot.1 = some o ∧ capOf o ctSlot.2 = some (.archObjectCap cap))
    (hne : ¬ IsExtCap (.archObjectCap (updateMapData cap none))) :
    ∀ x ∈ ((do
      let oldCap ← NonDet.liftM Cap.theArchCap (getCap (Z := Unit) ctSlot)
      setCap (.archObjectCap (updateMapData oldCap none)) ctSlot) s).1, NE x.2 := by
  intro x hx
  obtain ⟨o0, ho0, hc0⟩ := hS
  obtain ⟨⟨c', s3⟩, h3, hx⟩ := hx
  unfold NonDet.liftM at h3
  obtain ⟨⟨c, s5⟩, h5, h6⟩ := h3
  obtain ⟨e5, o3, ho3, hc3⟩ := getCap_memA h5
  obtain ⟨e6, e7⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h6)
  try simp only at e5 hc3 e6 e7
  rw [hk, ho0] at ho3
  cases ho3
  rw [hc0] at hc3
  have hcc : c = .archObjectCap cap := (Option.some.inj hc3).symm
  have hN3 : NE s3 := by rw [e7, e5]; exact hN
  have hc' : c' = cap := by rw [e6, hcc]; rfl
  rw [hc'] at hx
  exact setCap_ne hne ctSlot s3 x hx hN3

/-- **`performPtInvUnmap` keeps `NE`**, scope [S]: the slot holds the invoked cap at the perform state. -/
theorem epa_ptInvUnmap_ne (cap : ArchCap) (ctSlot : CslotPtr) (σ : State Unit) (hN : NE σ)
    (hS : ∃ o, σ.kheap ctSlot.1 = some o ∧ capOf o ctSlot.2 = some (.archObjectCap cap)) :
    ∀ x ∈ (performPtInvUnmap (Z := Unit) cap ctSlot σ).1, NE x.2 := by
  intro x hx
  obtain ⟨o0, ho0, hc0⟩ := hS
  have hcap : ∃ k, σ.kheap ctSlot.1 = some k ∧ epa_CapObj k := ⟨o0, ho0, epa_capOf_capObj hc0⟩
  have hext : ¬ IsExtCap (.archObjectCap cap) := (hN.1 _ _ ho0).1 _ ⟨ctSlot.2, hc0⟩
  cases hm : cap.acapMapData with
  | none =>
    simp only [performPtInvUnmap, hm] at hx
    obtain ⟨⟨u1, s1⟩, h1, hx⟩ := hx
    obtain ⟨hF, h1'⟩ := h1
    obtain ⟨-, e1⟩ := Prod.mk.inj h1'
    dsimp only at hx e1
    rw [e1] at hx
    exact epa_unmapTail2 cap ctSlot σ σ hN rfl ⟨o0, ho0, hc0⟩ (epa_umd_noExt cap hext (Or.inr hF) none) x hx
  | some p =>
    obtain ⟨asid, vaddr⟩ := p
    simp only [performPtInvUnmap, hm] at hx
    obtain ⟨⟨u1, s1⟩, h1, hx⟩ := hx
    obtain ⟨hF, h1'⟩ := h1
    obtain ⟨-, e1⟩ := Prod.mk.inj h1'
    dsimp only at hx e1
    rw [e1] at hx
    have hx1 := epa_pureBind _ _ _ x hx
    obtain ⟨⟨u2, s2⟩, h2, hx2⟩ := hx1
    have n2 : NE s2 := epa_unmapPageTable_ne _ _ _ σ _ h2 hN
    have k2 : s2.kheap ctSlot.1 = σ.kheap ctSlot.1 := epa_unmapPageTable_sk ctSlot _ _ _ σ _ h2 hcap
    have hx3 := epa_pureBind _ _ _ x hx2
    obtain ⟨⟨u3, s3⟩, h3, hx4⟩ := hx3
    have c2 : ∃ k, s2.kheap ctSlot.1 = some k ∧ epa_CapObj k := by rw [k2]; exact hcap
    have n3 : NE s3 := PI.pres (R := NeR) s2 _ h3 n2
    have k3 : s3.kheap ctSlot.1 = s2.kheap ctSlot.1 := PI.pres (R := SK ctSlot) s2 _ h3 c2
    obtain ⟨⟨u4, s4⟩, h4, hx5⟩ := hx4
    have c3 : ∃ k, s3.kheap ctSlot.1 = some k ∧ epa_CapObj k := by rw [k3]; exact c2
    have n4 : NE s4 := PI.pres (R := NeR) s3 _ h4 n3
    have k4 : s4.kheap ctSlot.1 = s3.kheap ctSlot.1 := PI.pres (R := SK ctSlot) s3 _ h4 c3
    exact epa_unmapTail2 cap ctSlot σ s4 n4 (by rw [k4, k3, k2]) ⟨o0, ho0, hc0⟩
      (epa_umd_noExt cap hext (Or.inr hF) none) x hx5

/-! ## The arch invocation dispatcher -/

/-- **The scope [S] of one arch invocation at the perform state**: the caps it writes are not extension caps, the
`ctSlot` of an unmap holds the invoked cap, and the VCPU invocation is excluded. -/
def epa_ArchOk (σ : State Unit) : ArchInvocation → Prop
  | .invokeVSpace _ => True
  | .invokePageTable (.pageTableMap cap _ _ _ _) => ¬ IsExtCap (.archObjectCap cap)
  | .invokePageTable (.pageTableUnmap cap sl) =>
      ∃ o, σ.kheap sl.1 = some o ∧ capOf o sl.2 = some (.archObjectCap cap)
  | .invokePage (.pageMap cap _ _) => ¬ IsExtCap (.archObjectCap cap)
  | .invokePage (.pageUnmap cap sl) => ∃ o, σ.kheap sl.1 = some o ∧ capOf o sl.2 = some (.archObjectCap cap)
  | .invokePage (.pageGetAddr _) => True
  | .invokePage (.pageFlush ..) => True
  | .invokeASIDControl _ => True
  | .invokeASIDPool _ => True
  | .invokeVCPU _ => False
  | .invokeSGISignal _ => True
  | .invokeSMCCall _ => True

theorem epa_liftE_ne {ε α : Type} {m : SMonad Unit α} {σ : State Unit} (h : ∀ z ∈ (m σ).1, NE z.2) :
    ∀ y ∈ ((NonDetE.liftE (ε := ε) m).run σ).1, NE y.2 := by
  intro y hy
  obtain ⟨z, hz, hy'⟩ := hy
  obtain rfl := Set.mem_singleton_iff.1 hy'
  exact h z hz

theorem epa_ret_ne {α : Type} {m : SMonad Unit Unit} {σ : State Unit} (a : α) (h : ∀ z ∈ (m σ).1, NE z.2) :
    ∀ y ∈ ((do m; return a : SMonad Unit α) σ).1, NE y.2 := by
  intro y hy
  obtain ⟨w, hw, hy'⟩ := hy
  obtain rfl := Set.mem_singleton_iff.1 hy'
  exact h w hw

/-- **`archPerformInvocation` keeps `NE`** (scope [S] `epa_ArchOk`). -/
theorem epa_archPerform_ne (σ : State Unit) (hN : NE σ) (i : ArchInvocation) (h : epa_ArchOk σ i) :
    ∀ y ∈ ((archPerformInvocation (Z := Unit) i).run σ).1, NE y.2 := by
  unfold archPerformInvocation
  apply epa_liftE_ne
  cases i with
  | invokeVSpace oper => exact epa_ret_ne [] (fun z hz => epa_vspace_ne oper σ z hz hN)
  | invokePageTable oper =>
    cases oper with
    | pageTableMap cap ctSlot pte slot level =>
      exact epa_ret_ne [] (fun z hz => epa_ptInvMap_ne cap h ctSlot pte slot level σ z (by exact hz) hN)
    | pageTableUnmap cap sl => exact epa_ret_ne [] (fun z hz => epa_ptInvUnmap_ne cap sl σ hN h z hz)
  | invokePage oper =>
    cases oper with
    | pageMap cap ctSlot a =>
      obtain ⟨pte, slot, level⟩ := a
      exact epa_ret_ne [] (fun z hz => epa_pgInvMap_ne cap h ctSlot pte slot level σ z hz hN)
    | pageUnmap cap sl => exact epa_ret_ne [] (fun z hz => epa_pgInvUnmap_ne cap sl σ hN h z hz)
    | pageGetAddr ptr =>
      intro z hz
      obtain rfl := Set.mem_singleton_iff.1 hz
      exact hN
    | pageFlush t vs ve ps sp a =>
      exact epa_ret_ne [] (fun z hz => (PI.pres : PresR NeR (performFlush (Z := Unit) t vs ve ps sp a)) σ z hz hN)
  | invokeASIDControl oper => exact epa_ret_ne [] (fun z hz => epa_asidControl_ne oper σ z hz hN)
  | invokeASIDPool oper => exact epa_ret_ne [] (fun z hz => epa_asidPool_ne oper σ z hz hN)
  | invokeVCPU oper => exact h.elim
  | invokeSGISignal oper => exact epa_ret_ne [] (fun z hz => epa_sgi_ne oper σ z hz hN)
  | invokeSMCCall oper => exact fun z hz => epa_smc_ne oper σ z hz hN

instance (p : ObjRef) (r : CapRights) (sz : VMPageSize) (dev : Bool) (m : Option (Asid × VSpaceRef)) :
    NotExtC (.archObjectCap (.frameCap p r sz dev m)) := ⟨fun h => h⟩

/-- The scope [S] of FL4's arch invocation: the spec arm's, and no VCPU / `ArmHighVSpace` invocation. -/
def epa_Fl4ArchOk (σ : State Unit) : Fl4ArchInvocation → Prop
  | .spec i => epa_ArchOk σ i
  | .deriveSubframe _ => True
  | .testAndClearAccessed _ => True
  | .extVSpace _ => False
  | .vcpu _ => False

/-- **FL4's `fl4ArchPerformInvocation` keeps `NE`** (scope [S] `epa_Fl4ArchOk`; module docstring). -/
theorem epa_fl4ArchPerform_ne (σ : State Unit) (hN : NE σ) (i : Fl4ArchInvocation) (h : epa_Fl4ArchOk σ i) :
    ∀ y ∈ ((fl4ArchPerformInvocation (Z := Unit) i).run σ).1, NE y.2 := by
  cases i with
  | spec i => exact epa_archPerform_ne σ hN i h
  | deriveSubframe iv =>
    unfold fl4ArchPerformInvocation
    apply epa_liftE_ne
    exact epa_ret_ne [] (fun z hz => (by unfold performDeriveSubframe; pi : PresR NeR (performDeriveSubframe (Z := Unit) iv))
      σ z hz hN)
  | testAndClearAccessed f =>
    unfold fl4ArchPerformInvocation
    apply epa_liftE_ne
    exact fun z hz => (by unfold performTestAndClearAccessed; pi : PresR NeR (performTestAndClearAccessed (Z := Unit) f)) σ z hz hN
  | extVSpace i => exact h.elim
  | vcpu i => exact h.elim

end

end Fl4ProofsA64.P3.Sched
