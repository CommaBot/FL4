/-
P3 (AArch64, delete hooks): **spec outcomes of l4v `delete_asid` and `delete_asid_pool`**.

`set_vm_root`, the TLB invalidations and the VMID bookkeeping change only the machine's opaque part and the three VMID
fields of the arch state (**`VmA`**): the heap, the ASID table and the user memory are kept. From that:

* **`setVmRoot_memA`**: `set_vm_root t`, `t` a TCB, has a `VmA` outcome;
* **`deleteAsid_noneA`** / **`deleteAsid_otherA`** / **`deleteAsid_hitA`**: no pool for the ASID, or another entry:
  nothing; the root's own entry: the entry is removed from the pool (up to `VmA`);
* **`deleteAsidPool_otherA`** / **`deleteAsidPool_hitA`**: another pool installed: nothing; the pool installed: its
  ASID-table entry is removed (up to `VmA`).

Only outcomes (membership) are stated: the delete hooks ask for one spec outcome. No named premise. New module.
-/
import Fl4ProofsA64.P3.VsUnmapA
import Fl4ProofsA64.P3.EpBufA
import Fl4ProofsA64.P3.SpecFrA
import Fl4ProofsA64.P3.ScSpecA
import Fl4ProofsA64.P3.VsFindA

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Sched

noncomputable section

/-- Only the machine's opaque part and the VMID bookkeeping differ (module docstring). -/
def VmA (σ σ' : State Unit) : Prop :=
  ∃ mr am vt nv, σ' = { σ with
    machineState := { σ.machineState with machineStateRest := mr }
    archState := { σ.archState with armAsidMap := am, armVmidTable := vt, armNextVmid := nv } }

theorem vmA_refl (σ : State Unit) : VmA σ σ := ⟨_, _, _, _, rfl⟩

theorem vmA_trans : ∀ a b c : State Unit, VmA a b → VmA b c → VmA a c := by
  rintro a b c ⟨m1, a1, v1, n1, rfl⟩ ⟨m2, a2, v2, n2, rfl⟩
  exact ⟨m2, a2, v2, n2, rfl⟩

theorem VmA.kheap {σ σ' : State Unit} (h : VmA σ σ') : σ'.kheap = σ.kheap := by
  obtain ⟨_, _, _, _, rfl⟩ := h; rfl

theorem VmA.asidTable {σ σ' : State Unit} (h : VmA σ σ') :
    σ'.archState.armAsidTable = σ.archState.armAsidTable := by
  obtain ⟨_, _, _, _, rfl⟩ := h; rfl

theorem VmA.curThread {σ σ' : State Unit} (h : VmA σ σ') : σ'.curThread = σ.curThread := by
  obtain ⟨_, _, _, _, rfl⟩ := h; rfl

/-- `machine_op_lift` changes only the opaque part of the machine state. -/
theorem machineOpLift_restA (g : MachineRestMonad Unit) :
    NdOkA (fun ms ms' : MachineState => ∃ mr, ms' = { ms with machineStateRest := mr }) (machineOpLift g) := by
  intro s
  unfold machineOpLift machineRestLift
  have ht : ∀ a b c : MachineState, (∃ mr, b = { a with machineStateRest := mr }) →
      (∃ mr, c = { b with machineStateRest := mr }) → ∃ mr, c = { a with machineStateRest := mr } := by
    rintro a b c ⟨m1, rfl⟩ ⟨m2, rfl⟩; exact ⟨m2, rfl⟩
  have hr : ∀ a : MachineState, ∃ mr, a = { a with machineStateRest := mr } := fun a => ⟨a.machineStateRest, rfl⟩
  exact (NdOkA.bind ht (NdOkA.gets hr _) fun mr =>
    NdOkA.bind ht (NdOkA.selectF hr ((ignoreFailure_okA g) mr).1 ((ignoreFailure_okA g) mr).2.1) fun x =>
      NdOkA.bind ht (NdOkA.modify fun _ => ⟨x.2, rfl⟩) fun _ => NdOkA.pure hr x.1) s

theorem doMachineOp_vmA (g : MachineRestMonad Unit) :
    NdOkA VmA (doMachineOp (Z := Unit) (machineOpLift g)) := by
  intro σ
  unfold doMachineOp
  have h := machineOpLift_restA g σ.machineState
  obtain ⟨hf, ⟨x, hx⟩, hq⟩ := h
  have e1 : (NonDet.gets (fun s : State Unit => s.machineState)) σ = ({(σ.machineState, σ)}, False) := rfl
  rw [nd_bind_oneSc e1]
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | ⟨y, -, h⟩)
    · exact hf h
    · rcases h with h | ⟨z, -, h⟩
      · exact h
      · exact h
  · refine ⟨((), { σ with machineState := x.2 }), ?_⟩
    refine mem_bindA.2 ⟨(x, σ), ⟨hx, rfl⟩, ?_⟩
    exact mem_bindA.2 ⟨((), { σ with machineState := x.2 }), rfl, rfl⟩
  · intro r hr
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
    obtain ⟨mr, hmr⟩ := hq _ hy1
    cases hz
    cases hr
    refine ⟨mr, σ.archState.armAsidMap, σ.archState.armVmidTable, σ.archState.armNextVmid, ?_⟩
    show { y.2 with machineState := y.1.2 } = _
    rw [hy2, hmr]

theorem loadVmid_vmA (asid : Asid) : NdOkA VmA (loadVmid (Z := Unit) asid) := by
  unfold loadVmid
  exact NdOkA.bind vmA_trans (NdOkA.gets vmA_refl _) fun _ => NdOkA.pure vmA_refl _

theorem updateAsidMap_vmA (asid : Asid) (v : Option Vmid) : NdOkA VmA (updateAsidMap (Z := Unit) asid v) := by
  unfold updateAsidMap
  exact NdOkA.bind vmA_trans (NdOkA.gets vmA_refl _) fun _ => NdOkA.bind vmA_trans (NdOkA.pure vmA_refl _) fun _ =>
    NdOkA.modify fun _ => ⟨_, _, _, _, rfl⟩

theorem invalidateVmidEntry_vmA (v : Vmid) : NdOkA VmA (invalidateVmidEntry (Z := Unit) v) := by
  unfold invalidateVmidEntry
  exact NdOkA.bind vmA_trans (NdOkA.gets vmA_refl _) fun _ => NdOkA.bind vmA_trans (NdOkA.pure vmA_refl _) fun _ =>
    NdOkA.modify fun _ => ⟨_, _, _, _, rfl⟩

theorem when_vmA {P : Prop} [Decidable P] {m : SMonad Unit Unit} (h : NdOkA VmA m) :
    NdOkA VmA (NonDet.when P m) := by
  unfold NonDet.when
  split
  · exact h
  · exact NdOkA.pure vmA_refl _

theorem invalidateAsidEntry_vmA (asid : Asid) : NdOkA VmA (invalidateAsidEntry (Z := Unit) asid) := by
  unfold invalidateAsidEntry invalidateAsid
  exact NdOkA.bind vmA_trans (loadVmid_vmA asid) fun _ =>
    NdOkA.bind vmA_trans (when_vmA (invalidateVmidEntry_vmA _)) fun _ => updateAsidMap_vmA _ _

theorem invalidateTlbByAsid_vmA (asid : Asid) : NdOkA VmA (invalidateTlbByAsid (Z := Unit) asid) := by
  unfold invalidateTlbByAsid
  refine NdOkA.bind vmA_trans (loadVmid_vmA asid) fun mv => ?_
  cases mv with
  | none => exact NdOkA.pure vmA_refl _
  | some vmid => exact doMachineOp_vmA _

theorem findFreeVmid_vmA : NdOkA VmA (findFreeVmid (Z := Unit)) := by
  unfold findFreeVmid
  refine NdOkA.bind vmA_trans (NdOkA.gets vmA_refl _) fun vt =>
    NdOkA.bind vmA_trans (NdOkA.gets vmA_refl _) fun nv =>
      NdOkA.bind vmA_trans (NdOkA.pure vmA_refl _) fun mv => ?_
  cases mv with
  | some v => exact NdOkA.pure vmA_refl _
  | none =>
    unfold invalidateAsid
    exact NdOkA.bind vmA_trans (updateAsidMap_vmA _ _) fun _ =>
      NdOkA.bind vmA_trans (doMachineOp_vmA _) fun _ =>
        NdOkA.bind vmA_trans (invalidateVmidEntry_vmA _) fun _ =>
          NdOkA.bind vmA_trans (NdOkA.pure vmA_refl _) fun _ =>
            NdOkA.bind vmA_trans (NdOkA.modify fun _ => ⟨_, _, _, _, rfl⟩) fun _ => NdOkA.pure vmA_refl _

theorem getVmid_vmA (asid : Asid) : NdOkA VmA (getVmid (Z := Unit) asid) := by
  unfold getVmid
  refine NdOkA.bind vmA_trans (loadVmid_vmA asid) fun mv => ?_
  cases mv with
  | some v => exact NdOkA.pure vmA_refl _
  | none =>
    refine NdOkA.bind vmA_trans findFreeVmid_vmA fun v => NdOkA.bind vmA_trans ?_ fun _ => NdOkA.pure vmA_refl _
    unfold storeVmid
    exact NdOkA.bind vmA_trans (updateAsidMap_vmA _ _) fun _ => NdOkA.bind vmA_trans (NdOkA.gets vmA_refl _) fun _ =>
      NdOkA.bind vmA_trans (NdOkA.pure vmA_refl _) fun _ => NdOkA.modify fun _ => ⟨_, _, _, _, rfl⟩

theorem armContextSwitch_vmA (p : ObjRef) (asid : Asid) : NdOkA VmA (armContextSwitch (Z := Unit) p asid) := by
  unfold armContextSwitch setVSpaceRoot
  exact NdOkA.bind vmA_trans (getVmid_vmA asid) fun _ => doMachineOp_vmA _

theorem setGlobalUserVspace_vmA : NdOkA VmA (setGlobalUserVspace (Z := Unit)) := by
  unfold setGlobalUserVspace setVSpaceRoot
  exact NdOkA.bind vmA_trans (NdOkA.gets vmA_refl _) fun _ => doMachineOp_vmA _

theorem findVspaceForAsid_vmA (asid : Asid) : NdOkA VmA (findVspaceForAsid (Z := Unit) asid).run := by
  unfold findVspaceForAsid
  refine NdOkA.runBind vmA_refl vmA_trans (NdOkA.liftE vmA_refl vmA_trans (NdOkA.gets vmA_refl _)) fun o =>
    NdOkA.runBind vmA_refl vmA_trans (NdOkA.liftE vmA_refl vmA_trans (NdOkA.gets vmA_refl _)) fun o' => ?_
  cases o' <;> exact NdOkA.pure vmA_refl _

/-- **`set_vm_root` of a TCB has an outcome**, changing only `VmA`'s parts. -/
theorem setVmRoot_memA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    ∃ σ', ((), σ') ∈ (setVmRoot (Z := Unit) t σ).1 ∧ VmA σ σ' := by
  have hc : tcbCnodeMap x (tcbCnodeIndex 1) = some x.tcbVtable := by
    unfold tcbCnodeMap
    simp +decide [Function.update_apply]
  unfold setVmRoot
  rw [nd_bind_oneSc (show (Pure.pure (t, tcbCnodeIndex 1) : SMonad Unit _) σ
    = ({((t, tcbCnodeIndex 1), σ)}, False) from rfl)]
  rw [nd_bind_oneSc (Endp.getCap_tcb_eqA hk hc)]
  have key : ∀ (m : NonDetE (State Unit) LookupFailure Unit) (h : LookupFailure → SMonad Unit Unit),
      NdOkA VmA m.run → (∀ e, NdOkA VmA (h e)) → ∃ σ', ((), σ') ∈ (NonDetE.catch m h σ).1 ∧ VmA σ σ' := by
    intro m h hm hh
    obtain ⟨-, ⟨⟨⟨⟩, σ'⟩, hx⟩, hq⟩ := NdOkA.catch vmA_refl vmA_trans hm hh σ
    exact ⟨σ', hx, hq _ hx⟩
  refine key _ _ ?_ fun _ => setGlobalUserVspace_vmA
  split
  · refine NdOkA.runBind vmA_refl vmA_trans (findVspaceForAsid_vmA _) fun p' =>
      NdOkA.runBind vmA_refl vmA_trans ?_ fun _ =>
        NdOkA.liftE vmA_refl vmA_trans (armContextSwitch_vmA _ _)
    unfold NonDetE.whenE
    split <;> exact NdOkA.pure vmA_refl _
  · exact NdOkA.pure vmA_refl _

/-! ## `delete_asid` -/

theorem deleteAsid_noneA {σ : State Unit} {asid : Asid} {pt : ObjRef} (h : poolForAsid asid σ = none) :
    ((), σ) ∈ (deleteAsid (Z := Unit) asid pt σ).1 := by
  unfold deleteAsid
  refine mem_bindA.2 ⟨(none, σ), ?_, rfl⟩
  show (none, σ) ∈ ({(poolForAsid asid σ, σ)} : Set _)
  rw [h]; rfl

theorem getAsidPool_eqA {σ : State Unit} {p : ObjRef} {pool : AsidPool}
    (h : σ.kheap p = some (.archObj (.asidPool pool))) :
    getAsidPool (Z := Unit) p σ = ({(pool, σ)}, False) := by
  show (NonDet.gets asidPoolsOf >>= fun m => NonDet.assertOpt (m p)) σ = _
  rw [nd_bind_oneSc (show NonDet.gets asidPoolsOf σ = ({(asidPoolsOf σ, σ)}, False) from rfl),
    asidPoolsOf_eqA h]
  rfl

theorem setAsidPool_eqA {σ : State Unit} {p : ObjRef} {pool pool' : AsidPool}
    (h : σ.kheap p = some (.archObj (.asidPool pool))) :
    setAsidPool (Z := Unit) p pool' σ = ({((), updKSc σ p (.archObj (.asidPool pool')))}, False) := by
  unfold setAsidPool
  rw [nd_bind_oneSc (getAsidPool_eqA h)]
  exact setObject_eqSc h rfl

theorem deleteAsid_otherA {σ : State Unit} {asid : Asid} {pt p : ObjRef} {pool : AsidPool}
    (hp : poolForAsid asid σ = some p) (hk : σ.kheap p = some (.archObj (.asidPool pool)))
    (he : pool (asidLowBitsOf asid) ≠ some (.asidPoolVSpace pt)) :
    ((), σ) ∈ (deleteAsid (Z := Unit) asid pt σ).1 := by
  unfold deleteAsid
  refine mem_bindA.2 ⟨(some p, σ), ?_, ?_⟩
  · show (some p, σ) ∈ ({(poolForAsid asid σ, σ)} : Set _)
    rw [hp]; rfl
  dsimp only
  rw [nd_bind_oneSc (getAsidPool_eqA hk)]
  unfold NonDet.when
  rw [if_neg he]
  rfl

/-- **`delete_asid` of the entry's own root removes the entry** (module docstring). -/
theorem deleteAsid_hitA {σ : State Unit} {asid : Asid} {pt p : ObjRef} {pool : AsidPool} {x : Tcb}
    (hp : poolForAsid asid σ = some p) (hk : σ.kheap p = some (.archObj (.asidPool pool)))
    (he : pool (asidLowBitsOf asid) = some (.asidPoolVSpace pt))
    (hcur : σ.kheap σ.curThread = some (.tcb x)) :
    ∃ σ', ((), σ') ∈ (deleteAsid (Z := Unit) asid pt σ).1 ∧
      VmA (updKSc σ p (.archObj (.asidPool (Function.update pool (asidLowBitsOf asid) none)))) σ' := by
  obtain ⟨-, ⟨⟨⟨⟩, σ1⟩, h1⟩, q1⟩ := invalidateTlbByAsid_vmA asid σ
  have v1 : VmA σ σ1 := q1 _ h1
  obtain ⟨-, ⟨⟨⟨⟩, σ2⟩, h2⟩, q2⟩ := invalidateAsidEntry_vmA asid σ1
  have v2 : VmA σ σ2 := vmA_trans _ _ _ v1 (q2 _ h2)
  have hk2 : σ2.kheap p = some (.archObj (.asidPool pool)) := by rw [v2.kheap]; exact hk
  set σ3 := updKSc σ2 p (.archObj (.asidPool (Function.update pool (asidLowBitsOf asid) none))) with h3
  have hcp : σ.curThread ≠ p := by
    intro e; rw [e, hk] at hcur; cases hcur
  have hc3 : σ3.kheap σ3.curThread = some (.tcb x) := by
    have e : σ3.curThread = σ.curThread := by rw [h3]; exact v2.curThread
    rw [e, h3, updKSc_kheap, Function.update_of_ne hcp, v2.kheap]
    exact hcur
  obtain ⟨σ4, h4, v4⟩ := setVmRoot_memA (t := σ3.curThread) hc3
  have vu : VmA (updKSc σ p (.archObj (.asidPool (Function.update pool (asidLowBitsOf asid) none)))) σ3 := by
    obtain ⟨mr, am, vt, nv, e⟩ := v2
    exact ⟨mr, am, vt, nv, by rw [h3, e]; rfl⟩
  refine ⟨σ4, ?_, vmA_trans _ _ _ vu v4⟩
  unfold deleteAsid
  refine mem_bindA.2 ⟨(some p, σ), ?_, ?_⟩
  · show (some p, σ) ∈ ({(poolForAsid asid σ, σ)} : Set _)
    rw [hp]; rfl
  dsimp only
  rw [nd_bind_oneSc (getAsidPool_eqA hk)]
  unfold NonDet.when
  rw [if_pos he]
  refine mem_bindA.2 ⟨((), σ1), h1, mem_bindA.2 ⟨((), σ2), h2, ?_⟩⟩
  dsimp only
  rw [nd_bind_oneSc (getAsidPool_eqA hk2),
    nd_bind_oneSc (show (Pure.pure (Function.update pool (asidLowBitsOf asid) none) : SMonad Unit _) σ2
      = ({(Function.update pool (asidLowBitsOf asid) none, σ2)}, False) from rfl)]
  rw [nd_bind_oneSc (setAsidPool_eqA (pool' := Function.update pool (asidLowBitsOf asid) none) hk2), ← h3,
    nd_bind_oneSc (show NonDet.gets (fun s : State Unit => s.curThread) σ3 = ({(σ3.curThread, σ3)}, False) from rfl)]
  exact h4

/-! ## `delete_asid_pool` -/

theorem mapM_vmA {α β : Type} {f : α → SMonad Unit β} (h : ∀ a, NdOkA VmA (f a)) :
    ∀ l : List α, NdOkA VmA (NonDet.mapM f l)
  | [] => NdOkA.pure vmA_refl _
  | a :: l => NdOkA.bind vmA_trans (h a) fun _ =>
      NdOkA.bind vmA_trans (mapM_vmA h l) fun _ => NdOkA.pure vmA_refl _

theorem deleteAsidPool_otherA {σ : State Unit} {base : Asid} {p : ObjRef} (hb : asidLowBitsOf base = 0)
    (h : σ.archState.armAsidTable (asidHighBitsOf base) ≠ some p) :
    ((), σ) ∈ (deleteAsidPool (Z := Unit) base p σ).1 := by
  unfold deleteAsidPool
  have e : NonDet.assert (asidLowBitsOf base = 0) σ = ({((), σ)}, False) := by
    simp [NonDet.assert, hb]
  rw [nd_bind_oneSc e, nd_bind_oneSc (show NonDet.gets (fun s : State Unit => asidTable s) σ
    = ({(asidTable σ, σ)}, False) from rfl)]
  unfold NonDet.when
  rw [if_neg (show ¬ asidTable σ (asidHighBitsOf base) = some p from h)]
  rfl

/-- The state with the ASID table's entry `hi` removed. -/
def dropPoolA (σ : State Unit) (hi : BitVec asidHighBits) : State Unit :=
  { σ with archState := { σ.archState with armAsidTable := Function.update σ.archState.armAsidTable hi none } }

/-- **`delete_asid_pool` of the installed pool removes its table entry** (module docstring). -/
theorem deleteAsidPool_hitA {σ : State Unit} {base : Asid} {p : ObjRef} {pool : AsidPool} {x : Tcb}
    (hb : asidLowBitsOf base = 0) (h : σ.archState.armAsidTable (asidHighBitsOf base) = some p)
    (hk : σ.kheap p = some (.archObj (.asidPool pool))) (hcur : σ.kheap σ.curThread = some (.tcb x)) :
    ∃ σ', ((), σ') ∈ (deleteAsidPool (Z := Unit) base p σ).1 ∧ VmA (dropPoolA σ (asidHighBitsOf base)) σ' := by
  have step : ∀ offset : Asid, NdOkA VmA (NonDet.when (pool (ucast asidLowLen offset) ≠ none) (do
      invalidateTlbByAsid (Z := Unit) (base + offset)
      invalidateAsidEntry (base + offset))) := fun offset =>
    when_vmA (NdOkA.bind vmA_trans (invalidateTlbByAsid_vmA _) fun _ => invalidateAsidEntry_vmA _)
  unfold deleteAsidPool
  generalize uptoEnum (0 : Asid) (mask asidLowBits) = l
  obtain ⟨-, ⟨⟨r, σ1⟩, h1⟩, q1⟩ := mapM_vmA step l σ
  have v1 : VmA σ σ1 := q1 _ h1
  set σ2 : State Unit :=
    { σ1 with archState := { σ1.archState with
        armAsidTable := Function.update σ.archState.armAsidTable (asidHighBitsOf base) none } } with h2
  have hc2 : σ2.kheap σ2.curThread = some (.tcb x) := by
    show σ1.kheap σ1.curThread = some (.tcb x)
    rw [v1.kheap, v1.curThread]; exact hcur
  obtain ⟨σ3, h3, v3⟩ := setVmRoot_memA (t := σ2.curThread) hc2
  have vu : VmA (dropPoolA σ (asidHighBitsOf base)) σ2 := by
    obtain ⟨mr, am, vt, nv, e⟩ := v1
    exact ⟨mr, am, vt, nv, by rw [h2, e]; rfl⟩
  refine ⟨σ3, ?_, vmA_trans _ _ _ vu v3⟩
  have e : NonDet.assert (asidLowBitsOf base = 0) σ = ({((), σ)}, False) := by
    simp [NonDet.assert, hb]
  rw [nd_bind_oneSc e, nd_bind_oneSc (show NonDet.gets (fun s : State Unit => asidTable s) σ
    = ({(asidTable σ, σ)}, False) from rfl)]
  unfold NonDet.when
  rw [if_pos (show asidTable σ (asidHighBitsOf base) = some p from h)]
  rw [nd_bind_oneSc (getAsidPool_eqA hk)]
  refine mem_bindA.2 ⟨(r, σ1), h1, ?_⟩
  dsimp only
  rw [nd_bind_oneSc (show (Pure.pure (Function.update (asidTable σ) (asidHighBitsOf base) none) : SMonad Unit _) σ1
    = ({(Function.update (asidTable σ) (asidHighBitsOf base) none, σ1)}, False) from rfl),
    nd_bind_oneSc (show NonDet.modify (fun s : State Unit => { s with archState := { s.archState with
        armAsidTable := Function.update (asidTable σ) (asidHighBitsOf base) none } }) σ1
      = ({((), σ2)}, False) from rfl),
    nd_bind_oneSc (show NonDet.gets (fun s : State Unit => s.curThread) σ2 = ({(σ2.curThread, σ2)}, False) from rfl)]
  exact h3

end

end Fl4ProofsA64.P3
