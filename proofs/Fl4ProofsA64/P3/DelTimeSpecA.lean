/-
P3 (AArch64, delete hooks, contract §39): **the VSpace finalisers keep the spec's time** (`FinTimeSpecA` for the six
VSpace kinds; `FinHookKA.timeA`'s spec side).

* `TmA σ σ'`: the current time and the machine's last time and time-oracle position are kept, and (Task 0) the
  current SC's entry facts (`CurKeepA`: a written object is no TCB or SC, or a TCB / SC write that keeps the SC
  binding / activity and head refill, `setObject_tmA`, `tcbW_tmA`); **`NdTmA m`**: every
  outcome of `m` is a `TmA` step (no failure claim, unlike `NdOkA`), with its closure lemmas (`bind`, the `NonDetE`
  `run` forms, `catch`, `mapM`) and `NdTmA.ofOk` from an `NdOkA` relation that implies `TmA` (`VmA`).
* `NdTmA` of the spec's VSpace operations (`unmapPage`, `unmapPageTable`, `deleteAsid`, `deleteAsidPool`,
  `extUnmapPage`, `extUnmapTable`, `setVmRoot`), **`fl4FinaliseCap_tmA`** on every arch cap but a VCPU's, and
  **`finTimeSpec_vsA`**: `FinTimeSpecA fl4FinaliseCap k` for the six VSpace kinds.

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelPpLiftA
import Fl4ProofsA64.P3.DelAsidSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64

noncomputable section

/-- **A step keeping the spec's time** (module docstring). -/
def TmA (σ σ' : State Unit) : Prop :=
  σ'.curTime = σ.curTime ∧ σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
    σ'.machineState.timeState = σ.machineState.timeState ∧ CurKeepA σ σ'

theorem tmA_refl (σ : State Unit) : TmA σ σ := ⟨rfl, rfl, rfl, CurKeepA.refl σ⟩

theorem tmA_trans {a b c : State Unit} (h1 : TmA a b) (h2 : TmA b c) : TmA a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

/-- A step keeping the time fields, the heap, the current SC, the consumed time and the release queue. -/
theorem tmA_eqA {σ σ' : State Unit} (h1 : σ'.curTime = σ.curTime)
    (h2 : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (h3 : σ'.machineState.timeState = σ.machineState.timeState) (hk : σ'.kheap = σ.kheap)
    (hc : σ'.curSc = σ.curSc) (hn : σ'.consumedTime = σ.consumedTime) (hr : σ'.releaseQueue = σ.releaseQueue) :
    TmA σ σ' := ⟨h1, h2, h3, CurKeepA.of_eq hk hc hn hr⟩

/-- (Task 0) **A heap write of a TCB** whose SC binding, if any, was the old TCB's. -/
theorem tcbW_tmA {σ : State Unit} {p : ObjRef} {x x' : Tcb} (hx : σ.kheap p = some (.tcb x))
    (hf : ∀ c, x'.tcbSchedContext = some c → x.tcbSchedContext = some c) :
    TmA σ { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } := by
  refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, fun _ h => h, fun y k h a => ?_, fun t x1 h e _ => ?_⟩⟩
  · dsimp only at h
    by_cases e : σ.curSc = p
    · rw [e, Function.update_self] at h; cases h
    · rw [Function.update_of_ne e] at h; exact ⟨y, k, h, a, rfl⟩
  · dsimp only at h
    by_cases e' : t = p
    · subst e'
      rw [Function.update_self] at h
      cases h
      exact ⟨x, hx, hf _ e⟩
    · rw [Function.update_of_ne e'] at h; exact ⟨x1, h, e⟩

/-- (Task 0) **A heap write of an SC** whose activity, if active, and head refill were the old SC's. -/
theorem scW_tmA {σ : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat} {y' : SchedContext}
    (hy : σ.kheap p = some (.schedContext y n))
    (hf : scActive y' = true → scActive y = true ∧ refillHd y = refillHd y') :
    TmA σ { σ with kheap := Function.update σ.kheap p (some (.schedContext y' n)) } := by
  refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, fun _ h => h, fun y1 k h a => ?_, fun t x1 h e _ => ?_⟩⟩
  · dsimp only at h
    by_cases e : σ.curSc = p
    · rw [e, Function.update_self] at h
      cases h
      rw [e]
      exact ⟨y, n, hy, (hf a).1, (hf a).2⟩
    · rw [Function.update_of_ne e] at h; exact ⟨y1, k, h, a, rfl⟩
  · dsimp only at h
    by_cases e' : t = p
    · subst e'; rw [Function.update_self] at h; cases h
    · rw [Function.update_of_ne e'] at h; exact ⟨x1, h, e⟩

/-- **Every outcome keeps the time** (module docstring). -/
def NdTmA {α : Type} (m : NonDet (State Unit) α) : Prop := ∀ σ r, r ∈ (m σ).1 → TmA σ r.2

section
variable {α β ε : Type}

theorem NdTmA.ro {m : NonDet (State Unit) α} (h : ∀ σ r, r ∈ (m σ).1 → r.2 = σ) : NdTmA m := fun σ r hr => by
  rw [h σ r hr]; exact tmA_refl σ

theorem NdTmA.pure (a : α) : NdTmA (Pure.pure a : NonDet (State Unit) α) :=
  NdTmA.ro fun _ _ h => by rw [Set.mem_singleton_iff.1 h]

theorem NdTmA.npure (a : α) : NdTmA (NonDet.pure a : NonDet (State Unit) α) := NdTmA.pure a

theorem NdTmA.bind {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : NdTmA m)
    (hf : ∀ a, NdTmA (f a)) : NdTmA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  exact tmA_trans (hm σ x hx) (hf x.1 x.2 r hr)

theorem NdTmA.nbind {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : NdTmA m)
    (hf : ∀ a, NdTmA (f a)) : NdTmA (NonDet.bind m f) := NdTmA.bind hm hf

theorem NdTmA.fail : NdTmA (NonDet.fail : NonDet (State Unit) α) := fun _ _ h => h.elim

theorem NdTmA.gets (g : State Unit → α) : NdTmA (NonDet.gets g) :=
  NdTmA.ro fun _ _ h => by rw [Set.mem_singleton_iff.1 h]

theorem NdTmA.get : NdTmA (NonDet.get : NonDet (State Unit) (State Unit)) :=
  NdTmA.ro fun _ _ h => by rw [Set.mem_singleton_iff.1 h]

theorem NdTmA.assert (P : Prop) : NdTmA (NonDet.assert P : NonDet (State Unit) Unit) :=
  NdTmA.ro fun _ _ h => by rw [h.2]

theorem NdTmA.assertOpt (o : Option α) : NdTmA (NonDet.assertOpt o : NonDet (State Unit) α) := by
  cases o
  · exact NdTmA.fail
  · exact NdTmA.npure _

theorem NdTmA.getsThe (g : State Unit → Option α) : NdTmA (NonDet.getsThe g) := fun σ r hr =>
  NdTmA.assertOpt (g σ) σ r hr

theorem NdTmA.getsMap {γ : Type} (g : State Unit → γ → Option α) (p : γ) : NdTmA (NonDet.getsMap g p) :=
  NdTmA.nbind (NdTmA.gets _) fun _ => NdTmA.assertOpt _

theorem NdTmA.selectF (S : Set α × Prop) : NdTmA (NonDet.selectF S : NonDet (State Unit) α) :=
  NdTmA.ro fun _ _ h => h.2

theorem NdTmA.modify {g : State Unit → State Unit} (h : ∀ σ, TmA σ (g σ)) : NdTmA (NonDet.modify g) :=
  fun σ r hr => by rw [Set.mem_singleton_iff.1 hr]; exact h σ

theorem NdTmA.when {P : Prop} {inst : Decidable P} {m : NonDet (State Unit) Unit} (h : NdTmA m) : NdTmA (NonDet.when P m) := by
  unfold NonDet.when; split
  · exact h
  · exact NdTmA.npure _

theorem NdTmA.mapM {f : α → NonDet (State Unit) β} (h : ∀ a, NdTmA (f a)) :
    ∀ l : List α, NdTmA (NonDet.mapM f l)
  | [] => NdTmA.npure _
  | a :: l => NdTmA.nbind (h a) fun _ => NdTmA.nbind (NdTmA.mapM h l) fun _ => NdTmA.npure _

theorem NdTmA.ofOk {Q : State Unit → State Unit → Prop} (hQ : ∀ a b, Q a b → TmA a b)
    {m : NonDet (State Unit) α} (h : NdOkA Q m) : NdTmA m := fun σ r hr => hQ _ _ ((h σ).2.2 r hr)

theorem VmA.tmA {σ σ' : State Unit} (h : VmA σ σ') : TmA σ σ' := by
  obtain ⟨mr, am, vt, nv, rfl⟩ := h; exact tmA_eqA rfl rfl rfl rfl rfl rfl rfl

/-! ### The `NonDetE` forms (on `run`) -/

theorem NdTmA.liftE {m : NonDet (State Unit) α} (h : NdTmA m) : NdTmA (NonDetE.liftE m : NonDetE (State Unit) ε α).run := by
  unfold NonDetE.liftE
  rw [ExceptT.run_lift]
  exact NdTmA.bind h fun _ => NdTmA.pure _

theorem NdTmA.runBind {x : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β} (hx : NdTmA x.run)
    (hf : ∀ a, NdTmA (f a).run) : NdTmA (x >>= f).run := by
  rw [ExceptT.run_bind]
  refine NdTmA.bind hx fun r => ?_
  cases r with
  | error e => exact NdTmA.pure _
  | ok a => exact hf a

theorem NdTmA.runPure (a : α) : NdTmA (Pure.pure a : NonDetE (State Unit) ε α).run := by
  rw [ExceptT.run_pure]; exact NdTmA.pure _

theorem NdTmA.returnOk (a : α) : NdTmA (NonDetE.returnOk a : NonDetE (State Unit) ε α).run := NdTmA.runPure a

theorem NdTmA.throwError (e : ε) : NdTmA (NonDetE.throwError e : NonDetE (State Unit) ε α).run := by
  unfold NonDetE.throwError
  show NdTmA (ExceptT.run (throw e : ExceptT ε (NonDet (State Unit)) α))
  exact NdTmA.pure _

theorem NdTmA.throwOpt (e : ε) (o : Option α) : NdTmA (NonDetE.throwOpt e o : NonDetE (State Unit) ε α).run := by
  cases o
  · exact NdTmA.throwError e
  · exact NdTmA.runPure _

theorem NdTmA.unlessE {P : Prop} {inst : Decidable P} {m : NonDetE (State Unit) ε Unit} (h : NdTmA m.run) :
    NdTmA (NonDetE.unlessE P m).run := by
  unfold NonDetE.unlessE; split
  · exact NdTmA.runPure _
  · exact h

theorem NdTmA.whenE {P : Prop} {inst : Decidable P} {m : NonDetE (State Unit) ε Unit} (h : NdTmA m.run) :
    NdTmA (NonDetE.whenE P m).run := by
  unfold NonDetE.whenE; split
  · exact h
  · exact NdTmA.runPure _

theorem NdTmA.catch {m : NonDetE (State Unit) ε α} {h : ε → NonDet (State Unit) α} (hm : NdTmA m.run)
    (hh : ∀ e, NdTmA (h e)) : NdTmA (NonDetE.catch m h) := by
  unfold NonDetE.catch
  refine NdTmA.nbind hm fun r => ?_
  cases r with
  | error e => exact hh e
  | ok a => exact NdTmA.npure a

end

/-! ## The spec's VSpace operations -/

theorem getObject_tmA (p : ObjRef) : NdTmA (getObject (Z := Unit) p) := NdTmA.ro fun _ _ h => (getObject_mem h).1

/-- (Task 0: a write of no TCB and no SC.) -/
theorem setObject_tmA (p : ObjRef) (o : KernelObject) (ht : ∀ x, o ≠ .tcb x) (hs : ∀ y n, o ≠ .schedContext y n) :
    NdTmA (setObject (Z := Unit) p o) := fun σ r hr => by
  obtain ⟨_, -, h⟩ := setObject_mem hr; rw [h]
  refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, fun _ h => h, fun y k h a => ?_, fun t x1 h e _ => ?_⟩⟩
  · dsimp only at h
    by_cases e : σ.curSc = p
    · rw [e, Function.update_self] at h; exact absurd (Option.some.inj h) (hs y k)
    · rw [Function.update_of_ne e] at h; exact ⟨y, k, h, a, rfl⟩
  · dsimp only at h
    by_cases e' : t = p
    · subst e'; rw [Function.update_self] at h; exact absurd (Option.some.inj h) (ht x1)
    · rw [Function.update_of_ne e'] at h; exact ⟨x1, h, e⟩

macro "tm_auto" : tactic => `(tactic| repeat' first
  | exact NdTmA.pure _ | exact NdTmA.npure _ | exact NdTmA.gets _ | exact NdTmA.get | exact NdTmA.assert _
  | exact NdTmA.assertOpt _ | exact NdTmA.getsThe _ | exact NdTmA.getsMap _ _ | exact NdTmA.selectF _
  | exact NdTmA.fail | exact getObject_tmA _ | exact setObject_tmA _ _ (fun _ h => nomatch h) (fun _ _ h => nomatch h)
  | exact NdTmA.runPure _ | exact NdTmA.returnOk _ | exact NdTmA.throwError _ | exact NdTmA.throwOpt _ _
  | exact NdTmA.modify (fun _ => tmA_eqA rfl rfl rfl rfl rfl rfl rfl)
  | refine NdTmA.liftE ?_ | refine NdTmA.unlessE ?_ | refine NdTmA.whenE ?_ | refine NdTmA.when ?_
  | refine NdTmA.catch ?_ (fun _ => ?_)
  | refine NdTmA.runBind ?_ (fun _ => ?_)
  | refine NdTmA.bind ?_ (fun _ => ?_) | refine NdTmA.nbind ?_ (fun _ => ?_)
  | split)

theorem doMachineOp_tmA (g : MachineRestMonad Unit) : NdTmA (doMachineOp (Z := Unit) (machineOpLift g)) :=
  NdTmA.ofOk (fun _ _ h => VmA.tmA h) (doMachineOp_vmA g)

theorem invalidateTlbByAsid_tmA (asid : Asid) : NdTmA (invalidateTlbByAsid (Z := Unit) asid) :=
  NdTmA.ofOk (fun _ _ h => VmA.tmA h) (invalidateTlbByAsid_vmA asid)

theorem invalidateAsidEntry_tmA (asid : Asid) : NdTmA (invalidateAsidEntry (Z := Unit) asid) :=
  NdTmA.ofOk (fun _ _ h => VmA.tmA h) (invalidateAsidEntry_vmA asid)

theorem invalidateTlbByAsidVa_tmA (asid : Asid) (v : VSpaceRef) : NdTmA (invalidateTlbByAsidVa (Z := Unit) asid v) := by
  unfold invalidateTlbByAsidVa
  refine NdTmA.bind (NdTmA.ofOk (fun _ _ h => VmA.tmA h) (loadVmid_vmA asid)) fun mv => ?_
  cases mv with
  | none => exact NdTmA.pure _
  | some vmid => exact doMachineOp_tmA _

theorem findVspaceForAsid_tmA (asid : Asid) : NdTmA (findVspaceForAsid (Z := Unit) asid).run :=
  NdTmA.ofOk (fun _ _ h => VmA.tmA h) (findVspaceForAsid_vmA asid)

theorem getCap_tmA (sl : CslotPtr) : NdTmA (getCap (Z := Unit) sl) := by
  obtain ⟨oref, cref⟩ := sl
  unfold getCap
  tm_auto

theorem setVmRoot_tmA (t : ObjRef) : NdTmA (setVmRoot (Z := Unit) t) := by
  unfold setVmRoot
  refine NdTmA.bind (NdTmA.pure _) fun _ => NdTmA.bind (getCap_tmA _) fun c => ?_
  refine NdTmA.catch ?_ fun _ => NdTmA.ofOk (fun _ _ h => VmA.tmA h) setGlobalUserVspace_vmA
  split
  · refine NdTmA.runBind (findVspaceForAsid_tmA _) fun _ => NdTmA.runBind ?_ fun _ =>
      NdTmA.liftE (NdTmA.ofOk (fun _ _ h => VmA.tmA h) (armContextSwitch_vmA _ _))
    exact NdTmA.whenE (NdTmA.throwError _)
  · exact NdTmA.throwError _

theorem setAsidPool_tmA (p : ObjRef) (pool : AsidPool) : NdTmA (setAsidPool (Z := Unit) p pool) := by
  unfold setAsidPool; tm_auto

theorem storePte_tmA (t : PtType) (p : ObjRef) (pte : PTE) : NdTmA (storePte (Z := Unit) t p pte) := by
  unfold storePte setPt; tm_auto

theorem ptLookupFromLevelN_tmA : ∀ (n : Nat) (lv : VmLevel) (p : ObjRef) (v : VSpaceRef) (t : ObjRef),
    NdTmA (ptLookupFromLevelN (Z := Unit) n lv p v t).run
  | 0, lv, p, v, t => by unfold ptLookupFromLevelN; tm_auto
  | n + 1, lv, p, v, t => by
    unfold ptLookupFromLevelN
    tm_auto
    all_goals exact ptLookupFromLevelN_tmA n _ _ _ _

theorem deleteAsid_tmA (asid : Asid) (pt : ObjRef) : NdTmA (deleteAsid (Z := Unit) asid pt) := by
  unfold deleteAsid
  refine NdTmA.bind (NdTmA.gets _) fun o => ?_
  split
  · exact NdTmA.pure _
  · refine NdTmA.bind (NdTmA.getsMap _ _) fun _ => NdTmA.when ?_
    exact NdTmA.bind (invalidateTlbByAsid_tmA _) fun _ => NdTmA.bind (invalidateAsidEntry_tmA _) fun _ =>
      NdTmA.bind (NdTmA.getsMap _ _) fun _ => NdTmA.bind (NdTmA.pure _) fun _ =>
        NdTmA.bind (setAsidPool_tmA _ _) fun _ => NdTmA.bind (NdTmA.gets _) fun _ => setVmRoot_tmA _

theorem deleteAsidPool_tmA (base : Asid) (ptr : ObjRef) : NdTmA (deleteAsidPool (Z := Unit) base ptr) := by
  unfold deleteAsidPool
  refine NdTmA.bind (NdTmA.assert _) fun _ => NdTmA.bind (NdTmA.gets _) fun _ => NdTmA.when ?_
  refine NdTmA.bind (NdTmA.getsMap _ _) fun _ => NdTmA.bind (NdTmA.mapM (fun _ => NdTmA.when ?_) _) fun _ =>
    NdTmA.bind (NdTmA.pure _) fun _ => NdTmA.bind (NdTmA.modify fun _ => tmA_eqA rfl rfl rfl rfl rfl rfl rfl) fun _ =>
      NdTmA.bind (NdTmA.gets _) fun _ => setVmRoot_tmA _
  exact NdTmA.bind (invalidateTlbByAsid_tmA _) fun _ => invalidateAsidEntry_tmA _

theorem unmapPageTable_tmA (asid : Asid) (v : VSpaceRef) (pt : ObjRef) :
    NdTmA (unmapPageTable (Z := Unit) asid v pt) := by
  unfold unmapPageTable
  refine NdTmA.catch ?_ fun _ => NdTmA.pure _
  refine NdTmA.runBind (findVspaceForAsid_tmA _) fun _ => NdTmA.runBind ?_ fun x => ?_
  · unfold ptLookupFromLevel; exact ptLookupFromLevelN_tmA _ _ _ _ _
  · obtain ⟨sl, lv⟩ := x
    exact NdTmA.runBind (NdTmA.liftE (storePte_tmA _ _ _)) fun _ =>
      NdTmA.runBind (NdTmA.liftE (doMachineOp_tmA _)) fun _ => NdTmA.liftE (invalidateTlbByAsid_tmA _)

theorem unmapPage_tmA (sz : VMPageSize) (asid : Asid) (v : VSpaceRef) (p : ObjRef) :
    NdTmA (unmapPage (Z := Unit) sz asid v p) := by
  unfold unmapPage
  refine NdTmA.catch ?_ fun _ => NdTmA.pure _
  refine NdTmA.runBind (findVspaceForAsid_tmA _) fun _ => NdTmA.runBind (NdTmA.liftE (NdTmA.getsThe _)) fun x => ?_
  obtain ⟨lv, sl⟩ := x
  exact NdTmA.runBind (NdTmA.unlessE (NdTmA.throwError _)) fun _ =>
    NdTmA.runBind (NdTmA.liftE (NdTmA.getsMap _ _)) fun _ =>
      NdTmA.runBind (NdTmA.unlessE (NdTmA.throwError _)) fun _ =>
        NdTmA.runBind (NdTmA.liftE (storePte_tmA _ _ _)) fun _ =>
          NdTmA.runBind (NdTmA.liftE (doMachineOp_tmA _)) fun _ => NdTmA.liftE (invalidateTlbByAsidVa_tmA _ _)

theorem storeExtSlot_tmA (sl : ExtSlot) (pte : PTE) : NdTmA (storeExtSlot (Z := Unit) sl pte) := by
  cases sl with
  | root r i => unfold storeExtSlot; tm_auto
  | pt p => exact storePte_tmA _ _ _

theorem findExtRoot_tmA (k : ExtRootKind) (asid : Asid) : NdTmA (findExtRoot (Z := Unit) k asid).run := by
  unfold findExtRoot findAnyRootForAsid; tm_auto

theorem extUnmapPage_tmA (k : ExtRootKind) (sz : VMPageSize) (asid : Asid) (v : VSpaceRef) (p : ObjRef) :
    NdTmA (extUnmapPage (Z := Unit) k sz asid v p) := by
  unfold extUnmapPage
  refine NdTmA.catch ?_ fun _ => NdTmA.pure _
  refine NdTmA.runBind (NdTmA.unlessE (NdTmA.throwError _)) fun _ => NdTmA.runBind (findExtRoot_tmA _ _) fun _ => ?_
  exact NdTmA.runBind (NdTmA.liftE (NdTmA.gets _)) fun _ => NdTmA.runBind (NdTmA.unlessE (NdTmA.throwError _)) fun _ =>
    NdTmA.runBind (NdTmA.liftE (NdTmA.gets _)) fun _ => NdTmA.runBind (NdTmA.unlessE (NdTmA.throwError _)) fun _ =>
      NdTmA.liftE (storeExtSlot_tmA _ _)

theorem extUnmapTable_tmA (k : ExtRootKind) (asid : Asid) (v : VSpaceRef) (pt : ObjRef) :
    NdTmA (extUnmapTable (Z := Unit) k asid v pt) := by
  unfold extUnmapTable
  refine NdTmA.catch ?_ fun _ => NdTmA.pure _
  refine NdTmA.runBind (findExtRoot_tmA _ _) fun _ => NdTmA.runBind (NdTmA.liftE (NdTmA.gets _)) fun o => ?_
  cases o with
  | some sl => exact NdTmA.liftE (storeExtSlot_tmA _ _)
  | none => exact NdTmA.returnOk _

theorem extKindOfAsid_tmA (asid : Asid) : NdTmA (extKindOfAsid (Z := Unit) asid) := by
  unfold extKindOfAsid; tm_auto

/-- **`archFinaliseCap` keeps the time** on every arch cap but a VCPU's. -/
theorem archFinaliseCap_tmA (c : ArchCap) (hc : ∀ v, c ≠ .vcpuCap v) (d : Bool) :
    NdTmA (archFinaliseCap (Z := Unit) c d) := by
  unfold archFinaliseCap
  split
  · exact NdTmA.bind (deleteAsidPool_tmA _ _) fun _ => NdTmA.pure _
  · exact NdTmA.bind (deleteAsid_tmA _ _) fun _ => NdTmA.pure _
  · exact NdTmA.bind (unmapPageTable_tmA _ _ _) fun _ => NdTmA.pure _
  · exact NdTmA.bind (unmapPage_tmA _ _ _ _) fun _ => NdTmA.pure _
  all_goals first | exact NdTmA.pure _ | exact absurd rfl (hc _) | (exfalso; simp_all)

/-- **`fl4FinaliseCap` keeps the time** on every arch cap but a VCPU's (module docstring). -/
theorem fl4FinaliseCap_tmA (c : ArchCap) (hc : ∀ v, c ≠ .vcpuCap v) (d : Bool) :
    NdTmA (fl4FinaliseCap (Z := Unit) (.archObjectCap c) d) := by
  have hF : NdTmA (finaliseCap (Z := Unit) (.archObjectCap c) d) := by
    unfold finaliseCap; exact archFinaliseCap_tmA c hc d
  unfold fl4FinaliseCap
  split
  all_goals first
    | exact hF
    | (refine NdTmA.bind (extKindOfAsid_tmA _) fun k => ?_; split
       all_goals first
         | exact hF
         | exact NdTmA.pure _
         | exact NdTmA.bind (extUnmapPage_tmA _ _ _ _ _) fun _ => NdTmA.pure _
         | (split
            · exact NdTmA.bind (extUnmapTable_tmA _ _ _ _) fun _ => NdTmA.pure _
            · exact NdTmA.pure _))
    | exact NdTmA.bind (extUnmapPage_tmA _ _ _ _ _) fun _ => NdTmA.pure _
    | (split
       · split
         · exact NdTmA.bind (deleteAsid_tmA _ _) fun _ => NdTmA.pure _
         · exact NdTmA.pure _
       · exact NdTmA.pure _)
    | (exfalso; simp_all)


/-- **`FinTimeSpecA` for the six VSpace kinds** (module docstring). -/
theorem finTimeSpec_vsA {k : FinKindA}
    (hk : k = .frame ∨ k = .pageTable ∨ k = .pml4 ∨ k = .highVSpace ∨ k = .ept ∨ k = .asidPool) :
    FinTimeSpecA fl4FinaliseCap k := by
  intro c ac d σ x σ' hck hac hmem
  have hA : ∃ y, ac = .archObjectCap y ∧ ∀ v, y ≠ .vcpuCap v := by
    rcases hac.eq_or_pt with e | ⟨p', a', v', e⟩
    · subst e
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> cases c <;> simp [finKindA] at hck <;>
        first
          | exact ⟨_, rfl, fun v h => by cases h⟩
          | exact ⟨_, rfl, fun v h => by unfold absFrameE at h; split at h <;> cases h⟩
    · exact ⟨_, e, fun v h => by cases h⟩
  obtain ⟨y, rfl, hy⟩ := hA
  exact fl4FinaliseCap_tmA y hy d σ (x, σ') hmem

end

end Fl4ProofsA64.P3
