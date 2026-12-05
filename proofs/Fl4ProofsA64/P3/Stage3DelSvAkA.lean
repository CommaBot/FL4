/-
P3 (AArch64, delete hooks, contract §87): **spec steps that keep the scheduler's data** (`AkA`: queues, action,
current/idle thread, current SC, and every heap object except `ArchObj`s), and their consequences:

* **`SchedValidA.ofAk`**; `NdAkA m` (every outcome of `m` is an `AkA` step) with its closure lemmas (the `NdTmA`
  framework of `P3/DelTimeSpecA` at another relation);
* **`fl4FinaliseCap_akA`** on every arch cap but a VCPU's, **`preemptionPoint_akA`**, **`postCapDeletionIrq_akA`**.

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelTimeSpecA
import Fl4ProofsA64.P3.Stage3SchedValidA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64

noncomputable section

/-- **A step keeping the scheduler's data** (module docstring). -/
structure AkA (σ σ' : State Unit) : Prop where
  rq : σ'.readyQueues = σ.readyQueues
  rls : σ'.releaseQueue = σ.releaseQueue
  act : σ'.schedulerAction = σ.schedulerAction
  cur : σ'.curThread = σ.curThread
  idle : σ'.idleThread = σ.idleThread
  csc : σ'.curSc = σ.curSc
  kh : ∀ p, σ'.kheap p = σ.kheap p ∨ ∃ a a', σ.kheap p = some (.archObj a) ∧ σ'.kheap p = some (.archObj a')

theorem akA_refl (σ : State Unit) : AkA σ σ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Or.inl rfl⟩

theorem akA_trans {a b c : State Unit} (h1 : AkA a b) (h2 : AkA b c) : AkA a c := by
  refine ⟨h2.rq.trans h1.rq, h2.rls.trans h1.rls, h2.act.trans h1.act, h2.cur.trans h1.cur, h2.idle.trans h1.idle,
    h2.csc.trans h1.csc, fun p => ?_⟩
  rcases h2.kh p with e2 | ⟨x, y, e2, e2'⟩
  · rcases h1.kh p with e1 | ⟨x, y, e1, e1'⟩
    · exact Or.inl (e2.trans e1)
    · exact Or.inr ⟨x, y, e1, by rw [e2]; exact e1'⟩
  · rcases h1.kh p with e1 | ⟨x', y', e1, -⟩
    · exact Or.inr ⟨x, y, by rw [← e1]; exact e2, e2'⟩
    · exact Or.inr ⟨x', y, e1, e2'⟩

theorem SchedValidA.ofAk {σ σ' : State Unit} (h : SchedValidA σ) (H : AkA σ σ') : SchedValidA σ' := by
  have keep : ∀ p o, (∀ a, o ≠ .archObj a) → σ.kheap p = some o → σ'.kheap p = some o := by
    intro p o ho e
    rcases H.kh p with e1 | ⟨a, a', e1, -⟩
    · rw [e1]; exact e
    · rw [e] at e1; exact absurd (Option.some.inj e1) (ho a)
  have back : ∀ p o, (∀ a, o ≠ .archObj a) → σ'.kheap p = some o → σ.kheap p = some o := by
    intro p o ho e
    rcases H.kh p with e1 | ⟨a, a', -, e1⟩
    · rw [← e1]; exact e
    · rw [e] at e1; exact absurd (Option.some.inj e1) (ho a')
  exact h.congr H.rq H.rls H.act H.cur H.idle H.csc (fun p y k e => keep p _ (fun a h => by cases h) e)
    (fun t x e => ⟨x, keep t _ (fun a h => by cases h) e, rfl⟩)
    (fun t x e => ⟨x, back t _ (fun a h => by cases h) e, rfl, rfl⟩)

theorem VmA.akA {σ σ' : State Unit} (h : VmA σ σ') : AkA σ σ' := by
  obtain ⟨mr, am, vt, nv, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Or.inl rfl⟩

/-- **Every outcome keeps `AkA`** (module docstring). -/
def NdAkA {α : Type} (m : NonDet (State Unit) α) : Prop := ∀ σ r, r ∈ (m σ).1 → AkA σ r.2

section
variable {α β ε : Type}

theorem NdAkA.ro {m : NonDet (State Unit) α} (h : ∀ σ r, r ∈ (m σ).1 → r.2 = σ) : NdAkA m := fun σ r hr => by
  rw [h σ r hr]; exact akA_refl σ

theorem NdAkA.pure (a : α) : NdAkA (Pure.pure a : NonDet (State Unit) α) :=
  NdAkA.ro fun _ _ h => by rw [Set.mem_singleton_iff.1 h]

theorem NdAkA.npure (a : α) : NdAkA (NonDet.pure a : NonDet (State Unit) α) := NdAkA.pure a

theorem NdAkA.bind {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : NdAkA m)
    (hf : ∀ a, NdAkA (f a)) : NdAkA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  exact akA_trans (hm σ x hx) (hf x.1 x.2 r hr)

theorem NdAkA.nbind {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : NdAkA m)
    (hf : ∀ a, NdAkA (f a)) : NdAkA (NonDet.bind m f) := NdAkA.bind hm hf

theorem NdAkA.fail : NdAkA (NonDet.fail : NonDet (State Unit) α) := fun _ _ h => h.elim

theorem NdAkA.gets (g : State Unit → α) : NdAkA (NonDet.gets g) :=
  NdAkA.ro fun _ _ h => by rw [Set.mem_singleton_iff.1 h]

theorem NdAkA.get : NdAkA (NonDet.get : NonDet (State Unit) (State Unit)) :=
  NdAkA.ro fun _ _ h => by rw [Set.mem_singleton_iff.1 h]

theorem NdAkA.assert (P : Prop) : NdAkA (NonDet.assert P : NonDet (State Unit) Unit) :=
  NdAkA.ro fun _ _ h => by rw [h.2]

theorem NdAkA.assertOpt (o : Option α) : NdAkA (NonDet.assertOpt o : NonDet (State Unit) α) := by
  cases o
  · exact NdAkA.fail
  · exact NdAkA.npure _

theorem NdAkA.getsThe (g : State Unit → Option α) : NdAkA (NonDet.getsThe g) := fun σ r hr =>
  NdAkA.assertOpt (g σ) σ r hr

theorem NdAkA.getsMap {γ : Type} (g : State Unit → γ → Option α) (p : γ) : NdAkA (NonDet.getsMap g p) :=
  NdAkA.nbind (NdAkA.gets _) fun _ => NdAkA.assertOpt _

theorem NdAkA.selectF (S : Set α × Prop) : NdAkA (NonDet.selectF S : NonDet (State Unit) α) :=
  NdAkA.ro fun _ _ h => h.2

theorem NdAkA.modify {g : State Unit → State Unit} (h : ∀ σ, AkA σ (g σ)) : NdAkA (NonDet.modify g) :=
  fun σ r hr => by rw [Set.mem_singleton_iff.1 hr]; exact h σ

theorem NdAkA.when {P : Prop} {inst : Decidable P} {m : NonDet (State Unit) Unit} (h : NdAkA m) : NdAkA (NonDet.when P m) := by
  unfold NonDet.when; split
  · exact h
  · exact NdAkA.npure _

theorem NdAkA.mapM {f : α → NonDet (State Unit) β} (h : ∀ a, NdAkA (f a)) :
    ∀ l : List α, NdAkA (NonDet.mapM f l)
  | [] => NdAkA.npure _
  | a :: l => NdAkA.nbind (h a) fun _ => NdAkA.nbind (NdAkA.mapM h l) fun _ => NdAkA.npure _

theorem NdAkA.ofOk {Q : State Unit → State Unit → Prop} (hQ : ∀ a b, Q a b → AkA a b)
    {m : NonDet (State Unit) α} (h : NdOkA Q m) : NdAkA m := fun σ r hr => hQ _ _ ((h σ).2.2 r hr)

/-! ### The `NonDetE` forms (on `run`) -/

theorem NdAkA.liftE {m : NonDet (State Unit) α} (h : NdAkA m) : NdAkA (NonDetE.liftE m : NonDetE (State Unit) ε α).run := by
  unfold NonDetE.liftE
  rw [ExceptT.run_lift]
  exact NdAkA.bind h fun _ => NdAkA.pure _

theorem NdAkA.runBind {x : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β} (hx : NdAkA x.run)
    (hf : ∀ a, NdAkA (f a).run) : NdAkA (x >>= f).run := by
  rw [ExceptT.run_bind]
  refine NdAkA.bind hx fun r => ?_
  cases r with
  | error e => exact NdAkA.pure _
  | ok a => exact hf a

theorem NdAkA.runPure (a : α) : NdAkA (Pure.pure a : NonDetE (State Unit) ε α).run := by
  rw [ExceptT.run_pure]; exact NdAkA.pure _

theorem NdAkA.returnOk (a : α) : NdAkA (NonDetE.returnOk a : NonDetE (State Unit) ε α).run := NdAkA.runPure a

theorem NdAkA.throwError (e : ε) : NdAkA (NonDetE.throwError e : NonDetE (State Unit) ε α).run := by
  unfold NonDetE.throwError
  show NdAkA (ExceptT.run (throw e : ExceptT ε (NonDet (State Unit)) α))
  exact NdAkA.pure _

theorem NdAkA.throwOpt (e : ε) (o : Option α) : NdAkA (NonDetE.throwOpt e o : NonDetE (State Unit) ε α).run := by
  cases o
  · exact NdAkA.throwError e
  · exact NdAkA.runPure _

theorem NdAkA.unlessE {P : Prop} {inst : Decidable P} {m : NonDetE (State Unit) ε Unit} (h : NdAkA m.run) :
    NdAkA (NonDetE.unlessE P m).run := by
  unfold NonDetE.unlessE; split
  · exact NdAkA.runPure _
  · exact h

theorem NdAkA.whenE {P : Prop} {inst : Decidable P} {m : NonDetE (State Unit) ε Unit} (h : NdAkA m.run) :
    NdAkA (NonDetE.whenE P m).run := by
  unfold NonDetE.whenE; split
  · exact h
  · exact NdAkA.runPure _

theorem NdAkA.catch {m : NonDetE (State Unit) ε α} {h : ε → NonDet (State Unit) α} (hm : NdAkA m.run)
    (hh : ∀ e, NdAkA (h e)) : NdAkA (NonDetE.catch m h) := by
  unfold NonDetE.catch
  refine NdAkA.nbind hm fun r => ?_
  cases r with
  | error e => exact hh e
  | ok a => exact NdAkA.npure a

end

/-! ## The spec's VSpace operations -/

theorem getObject_akA (p : ObjRef) : NdAkA (getObject (Z := Unit) p) := NdAkA.ro fun _ _ h => (getObject_mem h).1

/-- Writing an arch object keeps `AkA` (`set_object` asserts the object's type). -/
theorem setObject_akA (p : ObjRef) (a : ArchKernelObj) : NdAkA (setObject (Z := Unit) p (.archObj a)) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, e2⟩ := getObject_mem hx
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain ⟨ht, hy⟩ := hy
  rw [hy] at hr
  obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
  obtain rfl : z = (x.2, x.2) := hz
  obtain rfl : r = ((), { x.2 with kheap := Function.update x.2.kheap p (some (.archObj a)) }) := hr
  rw [e1]
  obtain ⟨a0, h0⟩ : ∃ a0, x.1 = .archObj a0 := by
    generalize x.1 = o at ht
    cases o with
    | archObj a0 => exact ⟨a0, rfl⟩
    | _ => simp only [aType] at ht; (try split at ht) <;> cases ht
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q => ?_⟩
  by_cases e : q = p
  · subst e
    exact Or.inr ⟨a0, a, by rw [e2, h0], Function.update_self ..⟩
  · exact Or.inl (Function.update_of_ne e ..)

theorem doMachineOp_akA {α : Type} (g : NonDet MachineState α) : NdAkA (doMachineOp (Z := Unit) g) := by
  unfold doMachineOp
  refine NdAkA.bind (NdAkA.gets _) fun _ => NdAkA.bind (NdAkA.selectF _) fun x => ?_
  exact NdAkA.bind (NdAkA.modify fun σ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Or.inl rfl⟩) fun _ => NdAkA.pure _

macro "ak_auto" : tactic => `(tactic| repeat' first
  | exact NdAkA.pure _ | exact NdAkA.npure _ | exact NdAkA.gets _ | exact NdAkA.get | exact NdAkA.assert _
  | exact NdAkA.assertOpt _ | exact NdAkA.getsThe _ | exact NdAkA.getsMap _ _ | exact NdAkA.selectF _
  | exact NdAkA.fail | exact getObject_akA _ | exact setObject_akA _ _ | exact doMachineOp_akA _
  | exact NdAkA.runPure _ | exact NdAkA.returnOk _ | exact NdAkA.throwError _ | exact NdAkA.throwOpt _ _
  | exact NdAkA.modify (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Or.inl rfl⟩)
  | refine NdAkA.liftE ?_ | refine NdAkA.unlessE ?_ | refine NdAkA.whenE ?_ | refine NdAkA.when ?_
  | refine NdAkA.catch ?_ (fun _ => ?_)
  | refine NdAkA.runBind ?_ (fun _ => ?_)
  | refine NdAkA.bind ?_ (fun _ => ?_) | refine NdAkA.nbind ?_ (fun _ => ?_)
  | split)

theorem invalidateTlbByAsid_akA (asid : Asid) : NdAkA (invalidateTlbByAsid (Z := Unit) asid) :=
  NdAkA.ofOk (fun _ _ h => VmA.akA h) (invalidateTlbByAsid_vmA asid)

theorem invalidateAsidEntry_akA (asid : Asid) : NdAkA (invalidateAsidEntry (Z := Unit) asid) :=
  NdAkA.ofOk (fun _ _ h => VmA.akA h) (invalidateAsidEntry_vmA asid)

theorem invalidateTlbByAsidVa_akA (asid : Asid) (v : VSpaceRef) : NdAkA (invalidateTlbByAsidVa (Z := Unit) asid v) := by
  unfold invalidateTlbByAsidVa
  refine NdAkA.bind (NdAkA.ofOk (fun _ _ h => VmA.akA h) (loadVmid_vmA asid)) fun mv => ?_
  cases mv with
  | none => exact NdAkA.pure _
  | some vmid => exact doMachineOp_akA _

theorem findVspaceForAsid_akA (asid : Asid) : NdAkA (findVspaceForAsid (Z := Unit) asid).run :=
  NdAkA.ofOk (fun _ _ h => VmA.akA h) (findVspaceForAsid_vmA asid)

theorem getCap_akA (sl : CslotPtr) : NdAkA (getCap (Z := Unit) sl) := by
  obtain ⟨oref, cref⟩ := sl
  unfold getCap
  ak_auto

theorem setVmRoot_akA (t : ObjRef) : NdAkA (setVmRoot (Z := Unit) t) := by
  unfold setVmRoot
  refine NdAkA.bind (NdAkA.pure _) fun _ => NdAkA.bind (getCap_akA _) fun c => ?_
  refine NdAkA.catch ?_ fun _ => NdAkA.ofOk (fun _ _ h => VmA.akA h) setGlobalUserVspace_vmA
  split
  · refine NdAkA.runBind (findVspaceForAsid_akA _) fun _ => NdAkA.runBind ?_ fun _ =>
      NdAkA.liftE (NdAkA.ofOk (fun _ _ h => VmA.akA h) (armContextSwitch_vmA _ _))
    exact NdAkA.whenE (NdAkA.throwError _)
  · exact NdAkA.throwError _

theorem setAsidPool_akA (p : ObjRef) (pool : AsidPool) : NdAkA (setAsidPool (Z := Unit) p pool) := by
  unfold setAsidPool; ak_auto

theorem storePte_akA (t : PtType) (p : ObjRef) (pte : PTE) : NdAkA (storePte (Z := Unit) t p pte) := by
  unfold storePte setPt; ak_auto

theorem ptLookupFromLevelN_akA : ∀ (n : Nat) (lv : VmLevel) (p : ObjRef) (v : VSpaceRef) (t : ObjRef),
    NdAkA (ptLookupFromLevelN (Z := Unit) n lv p v t).run
  | 0, lv, p, v, t => by unfold ptLookupFromLevelN; ak_auto
  | n + 1, lv, p, v, t => by
    unfold ptLookupFromLevelN
    ak_auto
    all_goals exact ptLookupFromLevelN_akA n _ _ _ _

theorem deleteAsid_akA (asid : Asid) (pt : ObjRef) : NdAkA (deleteAsid (Z := Unit) asid pt) := by
  unfold deleteAsid
  refine NdAkA.bind (NdAkA.gets _) fun o => ?_
  split
  · exact NdAkA.pure _
  · refine NdAkA.bind (NdAkA.getsMap _ _) fun _ => NdAkA.when ?_
    exact NdAkA.bind (invalidateTlbByAsid_akA _) fun _ => NdAkA.bind (invalidateAsidEntry_akA _) fun _ =>
      NdAkA.bind (NdAkA.getsMap _ _) fun _ => NdAkA.bind (NdAkA.pure _) fun _ =>
        NdAkA.bind (setAsidPool_akA _ _) fun _ => NdAkA.bind (NdAkA.gets _) fun _ => setVmRoot_akA _

theorem deleteAsidPool_akA (base : Asid) (ptr : ObjRef) : NdAkA (deleteAsidPool (Z := Unit) base ptr) := by
  unfold deleteAsidPool
  refine NdAkA.bind (NdAkA.assert _) fun _ => NdAkA.bind (NdAkA.gets _) fun _ => NdAkA.when ?_
  refine NdAkA.bind (NdAkA.getsMap _ _) fun _ => NdAkA.bind (NdAkA.mapM (fun _ => NdAkA.when ?_) _) fun _ =>
    NdAkA.bind (NdAkA.pure _) fun _ => NdAkA.bind (NdAkA.modify fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Or.inl rfl⟩) fun _ =>
      NdAkA.bind (NdAkA.gets _) fun _ => setVmRoot_akA _
  exact NdAkA.bind (invalidateTlbByAsid_akA _) fun _ => invalidateAsidEntry_akA _

theorem unmapPageTable_akA (asid : Asid) (v : VSpaceRef) (pt : ObjRef) :
    NdAkA (unmapPageTable (Z := Unit) asid v pt) := by
  unfold unmapPageTable
  refine NdAkA.catch ?_ fun _ => NdAkA.pure _
  refine NdAkA.runBind (findVspaceForAsid_akA _) fun _ => NdAkA.runBind ?_ fun x => ?_
  · unfold ptLookupFromLevel; exact ptLookupFromLevelN_akA _ _ _ _ _
  · obtain ⟨sl, lv⟩ := x
    exact NdAkA.runBind (NdAkA.liftE (storePte_akA _ _ _)) fun _ =>
      NdAkA.runBind (NdAkA.liftE (doMachineOp_akA _)) fun _ => NdAkA.liftE (invalidateTlbByAsid_akA _)

theorem unmapPage_akA (sz : VMPageSize) (asid : Asid) (v : VSpaceRef) (p : ObjRef) :
    NdAkA (unmapPage (Z := Unit) sz asid v p) := by
  unfold unmapPage
  refine NdAkA.catch ?_ fun _ => NdAkA.pure _
  refine NdAkA.runBind (findVspaceForAsid_akA _) fun _ => NdAkA.runBind (NdAkA.liftE (NdAkA.getsThe _)) fun x => ?_
  obtain ⟨lv, sl⟩ := x
  exact NdAkA.runBind (NdAkA.unlessE (NdAkA.throwError _)) fun _ =>
    NdAkA.runBind (NdAkA.liftE (NdAkA.getsMap _ _)) fun _ =>
      NdAkA.runBind (NdAkA.unlessE (NdAkA.throwError _)) fun _ =>
        NdAkA.runBind (NdAkA.liftE (storePte_akA _ _ _)) fun _ =>
          NdAkA.runBind (NdAkA.liftE (doMachineOp_akA _)) fun _ => NdAkA.liftE (invalidateTlbByAsidVa_akA _ _)

theorem storeExtSlot_akA (sl : ExtSlot) (pte : PTE) : NdAkA (storeExtSlot (Z := Unit) sl pte) := by
  cases sl with
  | root r i => unfold storeExtSlot; ak_auto
  | pt p => exact storePte_akA _ _ _

theorem findExtRoot_akA (k : ExtRootKind) (asid : Asid) : NdAkA (findExtRoot (Z := Unit) k asid).run := by
  unfold findExtRoot findAnyRootForAsid; ak_auto

theorem extUnmapPage_akA (k : ExtRootKind) (sz : VMPageSize) (asid : Asid) (v : VSpaceRef) (p : ObjRef) :
    NdAkA (extUnmapPage (Z := Unit) k sz asid v p) := by
  unfold extUnmapPage
  refine NdAkA.catch ?_ fun _ => NdAkA.pure _
  refine NdAkA.runBind (NdAkA.unlessE (NdAkA.throwError _)) fun _ => NdAkA.runBind (findExtRoot_akA _ _) fun _ => ?_
  exact NdAkA.runBind (NdAkA.liftE (NdAkA.gets _)) fun _ => NdAkA.runBind (NdAkA.unlessE (NdAkA.throwError _)) fun _ =>
    NdAkA.runBind (NdAkA.liftE (NdAkA.gets _)) fun _ => NdAkA.runBind (NdAkA.unlessE (NdAkA.throwError _)) fun _ =>
      NdAkA.liftE (storeExtSlot_akA _ _)

theorem extUnmapTable_akA (k : ExtRootKind) (asid : Asid) (v : VSpaceRef) (pt : ObjRef) :
    NdAkA (extUnmapTable (Z := Unit) k asid v pt) := by
  unfold extUnmapTable
  refine NdAkA.catch ?_ fun _ => NdAkA.pure _
  refine NdAkA.runBind (findExtRoot_akA _ _) fun _ => NdAkA.runBind (NdAkA.liftE (NdAkA.gets _)) fun o => ?_
  cases o with
  | some sl => exact NdAkA.liftE (storeExtSlot_akA _ _)
  | none => exact NdAkA.returnOk _

theorem extKindOfAsid_akA (asid : Asid) : NdAkA (extKindOfAsid (Z := Unit) asid) := by
  unfold extKindOfAsid; ak_auto

/-- **`archFinaliseCap` keeps `AkA`** on every arch cap but a VCPU's. -/
theorem archFinaliseCap_akA (c : ArchCap) (hc : ∀ v, c ≠ .vcpuCap v) (d : Bool) :
    NdAkA (archFinaliseCap (Z := Unit) c d) := by
  unfold archFinaliseCap
  split
  · exact NdAkA.bind (deleteAsidPool_akA _ _) fun _ => NdAkA.pure _
  · exact NdAkA.bind (deleteAsid_akA _ _) fun _ => NdAkA.pure _
  · exact NdAkA.bind (unmapPageTable_akA _ _ _) fun _ => NdAkA.pure _
  · exact NdAkA.bind (unmapPage_akA _ _ _ _) fun _ => NdAkA.pure _
  all_goals first | exact NdAkA.pure _ | exact absurd rfl (hc _) | (exfalso; simp_all)

/-- **`fl4FinaliseCap` keeps `AkA`** on every arch cap but a VCPU's (module docstring). -/
theorem fl4FinaliseCap_akA (c : ArchCap) (hc : ∀ v, c ≠ .vcpuCap v) (d : Bool) :
    NdAkA (fl4FinaliseCap (Z := Unit) (.archObjectCap c) d) := by
  have hF : NdAkA (finaliseCap (Z := Unit) (.archObjectCap c) d) := by
    unfold finaliseCap; exact archFinaliseCap_akA c hc d
  unfold fl4FinaliseCap
  split
  all_goals first
    | exact hF
    | (refine NdAkA.bind (extKindOfAsid_akA _) fun k => ?_; split
       all_goals first
         | exact hF
         | exact NdAkA.pure _
         | exact NdAkA.bind (extUnmapPage_akA _ _ _ _ _) fun _ => NdAkA.pure _
         | (split
            · exact NdAkA.bind (extUnmapTable_akA _ _ _ _) fun _ => NdAkA.pure _
            · exact NdAkA.pure _))
    | exact NdAkA.bind (extUnmapPage_akA _ _ _ _ _) fun _ => NdAkA.pure _
    | (split
       · split
         · exact NdAkA.bind (deleteAsid_akA _ _) fun _ => NdAkA.pure _
         · exact NdAkA.pure _
       · exact NdAkA.pure _)
    | (exfalso; simp_all)


theorem getScActive_akA (p : ObjRef) : NdAkA (getScActive (Z := Unit) p) := by
  unfold getScActive
  ak_auto

theorem preemptionPoint_akA : NdAkA (preemptionPoint (Z := Unit)).run := by
  have m : ∀ g : State Unit → State Unit, (∀ σ, AkA σ (g σ)) → NdAkA (NonDet.modify g) := fun g h => NdAkA.modify h
  have k : ∀ σ : State Unit, ∀ τ : State Unit, τ.readyQueues = σ.readyQueues → τ.releaseQueue = σ.releaseQueue →
      τ.schedulerAction = σ.schedulerAction → τ.curThread = σ.curThread → τ.idleThread = σ.idleThread →
      τ.curSc = σ.curSc → τ.kheap = σ.kheap → AkA σ τ :=
    fun _ _ a b c d e f g => ⟨a, b, c, d, e, f, fun _ => Or.inl (by rw [g])⟩
  have u : NdAkA (updateTimeStamp (Z := Unit)) := by
    unfold updateTimeStamp
    refine NdAkA.bind (NdAkA.gets _) fun _ => NdAkA.bind (doMachineOp_akA _) fun _ =>
      NdAkA.bind (NdAkA.pure _) fun _ => ?_
    refine NdAkA.bind (m _ fun σ => k _ _ rfl rfl rfl rfl rfl rfl rfl) fun _ => ?_
    refine NdAkA.bind (m _ fun σ => k _ _ rfl rfl rfl rfl rfl rfl rfl) fun _ => ?_
    refine NdAkA.bind (NdAkA.gets _) fun _ => NdAkA.when ?_
    split <;> exact m _ fun σ => k _ _ rfl rfl rfl rfl rfl rfl rfl
  have x : ∀ e, NdAkA (doExtendedOp (Z := Unit) e) := fun e => by
    unfold doExtendedOp
    exact NdAkA.bind NdAkA.get fun _ => NdAkA.bind (NdAkA.selectF _) fun _ => m _ fun σ => k _ _ rfl rfl rfl rfl rfl rfl rfl
  unfold preemptionPoint orChoiceE
  repeat' first
    | exact x _ | exact u | exact doMachineOp_akA _ | exact NdAkA.get | exact NdAkA.gets _ | exact NdAkA.selectF _
    | exact NdAkA.returnOk _ | exact NdAkA.throwError _
    | exact getScActive_akA _
    | refine NdAkA.liftE ?_ | refine NdAkA.whenE ?_
    | refine NdAkA.runBind ?_ (fun _ => ?_)
    | split

theorem postCapDeletionIrq_akA (irq : Irq) : NdAkA (postCapDeletion (Z := Unit) (.irqHandlerCap irq)) := by
  show NdAkA (setIrqState (Z := Unit) .irqInactive irq)
  unfold setIrqState
  exact NdAkA.bind (NdAkA.modify fun σ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Or.inl rfl⟩) fun _ => doMachineOp_akA _

end

end Fl4ProofsA64.P3
