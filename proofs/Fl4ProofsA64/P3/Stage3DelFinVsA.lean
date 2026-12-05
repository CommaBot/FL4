/-
P3 (AArch64, A64-P3 DelBodyA slice 1): **the spec finaliser's body frame, arch-VSpace kinds** (`FinBodySpecA` for
the six VSpace kinds).

`DlA σ σ'`: current thread / SC, time fields, consumed time, release queue and scheduler action kept; every TCB of `σ'`
was a TCB of `σ` with the same state, every SC of `σ'` is the same object of `σ`. The spec's VSpace operations are `DlA`
steps (the closure calculus mirrors `DelTimeSpecA`'s).

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelTimeSpecA
import Fl4ProofsA64.P3.Stage3DelBodyHookA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64

noncomputable section

/-- **The strong body frame** (module docstring). -/
structure DlA (σ σ' : State Unit) : Prop where
  cur : σ'.curThread = σ.curThread
  time : σ'.curTime = σ.curTime
  last : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  csc : σ'.curSc = σ.curSc
  cons : σ'.consumedTime = σ.consumedTime
  rel : σ'.releaseQueue = σ.releaseQueue
  act : σ'.schedulerAction = σ.schedulerAction
  tcb : ∀ p x', σ'.kheap p = some (.tcb x') → ∃ x, σ.kheap p = some (.tcb x) ∧ x'.tcbState = x.tcbState
  /-- (chg) every TCB keeps its fault. -/
  flt : ∀ p x', σ'.kheap p = some (.tcb x') → ∃ x, σ.kheap p = some (.tcb x) ∧ x'.tcbFault = x.tcbFault
  sc : ∀ p y k, σ'.kheap p = some (.schedContext y k) → σ.kheap p = some (.schedContext y k)
  /-- (slice 2) forward: every SC of `σ` is still the same object in `σ'` (no step of the closure replaces or erases an SC). -/
  scf : ∀ p y k, σ.kheap p = some (.schedContext y k) → σ'.kheap p = some (.schedContext y k)
  off : CtOffA σ.curThread σ → CtOffA σ.curThread σ'
  ctSc : CtScKA σ.curThread σ σ'

theorem dlA_refl (σ : State Unit) : DlA σ σ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ x h => ⟨x, h, rfl⟩, fun _ x h => ⟨x, h, rfl⟩, fun _ _ _ h => h,
    fun _ _ _ h => h, id, CtScKA.refl _ _⟩

theorem dlA_trans {a b c : State Unit} (h1 : DlA a b) (h2 : DlA b c) : DlA a c :=
  ⟨h2.cur.trans h1.cur, h2.time.trans h1.time, h2.last.trans h1.last, h2.csc.trans h1.csc, h2.cons.trans h1.cons,
    h2.rel.trans h1.rel, h2.act.trans h1.act, fun p x h => by
      obtain ⟨y, hy, e⟩ := h2.tcb p x h
      obtain ⟨z, hz, f⟩ := h1.tcb p y hy
      exact ⟨z, hz, e.trans f⟩, fun p x h => by
      obtain ⟨y, hy, e⟩ := h2.flt p x h
      obtain ⟨z, hz, f⟩ := h1.flt p y hy
      exact ⟨z, hz, e.trans f⟩, fun p y k h => h1.sc p y k (h2.sc p y k h),
    fun p y k h => h2.scf p y k (h1.scf p y k h), CtOffA.trans h1.cur h1.off h2.off,
    h1.ctSc.trans (h1.cur ▸ h2.ctSc)⟩

theorem dlA_eqA {σ σ' : State Unit} (h1 : σ'.curThread = σ.curThread) (h2 : σ'.curTime = σ.curTime)
    (h3 : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime) (h4 : σ'.curSc = σ.curSc)
    (h5 : σ'.consumedTime = σ.consumedTime) (h6 : σ'.releaseQueue = σ.releaseQueue)
    (h7 : σ'.schedulerAction = σ.schedulerAction) (hk : σ'.kheap = σ.kheap)
    (hr : σ'.readyQueues = σ.readyQueues) : DlA σ σ' :=
  ⟨h1, h2, h3, h4, h5, h6, h7, fun p x h => ⟨x, hk ▸ h, rfl⟩, fun p x h => ⟨x, hk ▸ h, rfl⟩, fun p y k h => hk ▸ h,
    fun p y k h => by rw [hk]; exact h, CtOffA.keep hr (Or.inl h7), CtScKA.ofEq hk⟩

/-- (chg) A `DlA` step keeps the current SC chargeable. -/
theorem DlA.ch {σ σ' : State Unit} (h : DlA σ σ') : ChKA σ σ' := by
  refine ⟨h.cur, h.csc, fun p x' hx' => ?_, fun y' n o hy ho => Or.inl ⟨y', n, h.sc _ _ _ hy, ho⟩⟩
  obtain ⟨x, hx, es⟩ := h.tcb p x' hx'
  obtain ⟨x2, hx2, ef⟩ := h.flt p x' hx'
  rw [hx] at hx2
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hx2)
  exact ⟨x, hx, fun c => by rw [es, ef] at c; exact c, fun q => by rw [es] at q; exact q⟩

/-- A `DlA` step is a `DelStepA` step. -/
theorem DlA.step {σ σ' : State Unit} (h : DlA σ σ') : DelStepCA σ σ' :=
  ⟨⟨h.cur, h.time, h.last, h.csc, h.cons, fun t ht => h.rel ▸ ht,
    fun y' k hy => ⟨y', h.sc _ _ _ hy, Or.inl ⟨rfl, rfl, rfl⟩⟩, Or.inl h.act, fun _ x hx => h.tcb _ _ hx, h.off, h.ctSc⟩,
    h.ch⟩

/-- **Every outcome** (module docstring). -/
def NdDlA {α : Type} (m : NonDet (State Unit) α) : Prop := ∀ σ r, r ∈ (m σ).1 → DlA σ r.2

section
variable {α β ε : Type}

theorem NdDlA.ro {m : NonDet (State Unit) α} (h : ∀ σ r, r ∈ (m σ).1 → r.2 = σ) : NdDlA m := fun σ r hr => by
  rw [h σ r hr]; exact dlA_refl σ

theorem NdDlA.pure (a : α) : NdDlA (Pure.pure a : NonDet (State Unit) α) :=
  NdDlA.ro fun _ _ h => by rw [Set.mem_singleton_iff.1 h]

theorem NdDlA.npure (a : α) : NdDlA (NonDet.pure a : NonDet (State Unit) α) := NdDlA.pure a

theorem NdDlA.bind {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : NdDlA m)
    (hf : ∀ a, NdDlA (f a)) : NdDlA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  exact dlA_trans (hm σ x hx) (hf x.1 x.2 r hr)

theorem NdDlA.nbind {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : NdDlA m)
    (hf : ∀ a, NdDlA (f a)) : NdDlA (NonDet.bind m f) := NdDlA.bind hm hf

theorem NdDlA.fail : NdDlA (NonDet.fail : NonDet (State Unit) α) := fun _ _ h => h.elim

theorem NdDlA.gets (g : State Unit → α) : NdDlA (NonDet.gets g) :=
  NdDlA.ro fun _ _ h => by rw [Set.mem_singleton_iff.1 h]

theorem NdDlA.get : NdDlA (NonDet.get : NonDet (State Unit) (State Unit)) :=
  NdDlA.ro fun _ _ h => by rw [Set.mem_singleton_iff.1 h]

theorem NdDlA.assert (P : Prop) : NdDlA (NonDet.assert P : NonDet (State Unit) Unit) :=
  NdDlA.ro fun _ _ h => by rw [h.2]

theorem NdDlA.assertOpt (o : Option α) : NdDlA (NonDet.assertOpt o : NonDet (State Unit) α) := by
  cases o
  · exact NdDlA.fail
  · exact NdDlA.npure _

theorem NdDlA.getsThe (g : State Unit → Option α) : NdDlA (NonDet.getsThe g) := fun σ r hr =>
  NdDlA.assertOpt (g σ) σ r hr

theorem NdDlA.getsMap {γ : Type} (g : State Unit → γ → Option α) (p : γ) : NdDlA (NonDet.getsMap g p) :=
  NdDlA.nbind (NdDlA.gets _) fun _ => NdDlA.assertOpt _

theorem NdDlA.selectF (S : Set α × Prop) : NdDlA (NonDet.selectF S : NonDet (State Unit) α) :=
  NdDlA.ro fun _ _ h => h.2

theorem NdDlA.modify {g : State Unit → State Unit} (h : ∀ σ, DlA σ (g σ)) : NdDlA (NonDet.modify g) :=
  fun σ r hr => by rw [Set.mem_singleton_iff.1 hr]; exact h σ

theorem NdDlA.when {P : Prop} {inst : Decidable P} {m : NonDet (State Unit) Unit} (h : NdDlA m) : NdDlA (NonDet.when P m) := by
  unfold NonDet.when; split
  · exact h
  · exact NdDlA.npure _

theorem NdDlA.mapM {f : α → NonDet (State Unit) β} (h : ∀ a, NdDlA (f a)) :
    ∀ l : List α, NdDlA (NonDet.mapM f l)
  | [] => NdDlA.npure _
  | a :: l => NdDlA.nbind (h a) fun _ => NdDlA.nbind (NdDlA.mapM h l) fun _ => NdDlA.npure _

theorem NdDlA.ofOk {Q : State Unit → State Unit → Prop} (hQ : ∀ a b, Q a b → DlA a b)
    {m : NonDet (State Unit) α} (h : NdOkA Q m) : NdDlA m := fun σ r hr => hQ _ _ ((h σ).2.2 r hr)

theorem VmA.dlA {σ σ' : State Unit} (h : VmA σ σ') : DlA σ σ' := by
  obtain ⟨mr, am, vt, nv, rfl⟩ := h; exact dlA_eqA rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ### The `NonDetE` forms (on `run`) -/

theorem NdDlA.liftE {m : NonDet (State Unit) α} (h : NdDlA m) : NdDlA (NonDetE.liftE m : NonDetE (State Unit) ε α).run := by
  unfold NonDetE.liftE
  rw [ExceptT.run_lift]
  exact NdDlA.bind h fun _ => NdDlA.pure _

theorem NdDlA.runBind {x : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β} (hx : NdDlA x.run)
    (hf : ∀ a, NdDlA (f a).run) : NdDlA (x >>= f).run := by
  rw [ExceptT.run_bind]
  refine NdDlA.bind hx fun r => ?_
  cases r with
  | error e => exact NdDlA.pure _
  | ok a => exact hf a

theorem NdDlA.runPure (a : α) : NdDlA (Pure.pure a : NonDetE (State Unit) ε α).run := by
  rw [ExceptT.run_pure]; exact NdDlA.pure _

theorem NdDlA.returnOk (a : α) : NdDlA (NonDetE.returnOk a : NonDetE (State Unit) ε α).run := NdDlA.runPure a

theorem NdDlA.throwError (e : ε) : NdDlA (NonDetE.throwError e : NonDetE (State Unit) ε α).run := by
  unfold NonDetE.throwError
  show NdDlA (ExceptT.run (throw e : ExceptT ε (NonDet (State Unit)) α))
  exact NdDlA.pure _

theorem NdDlA.throwOpt (e : ε) (o : Option α) : NdDlA (NonDetE.throwOpt e o : NonDetE (State Unit) ε α).run := by
  cases o
  · exact NdDlA.throwError e
  · exact NdDlA.runPure _

theorem NdDlA.unlessE {P : Prop} {inst : Decidable P} {m : NonDetE (State Unit) ε Unit} (h : NdDlA m.run) :
    NdDlA (NonDetE.unlessE P m).run := by
  unfold NonDetE.unlessE; split
  · exact NdDlA.runPure _
  · exact h

theorem NdDlA.whenE {P : Prop} {inst : Decidable P} {m : NonDetE (State Unit) ε Unit} (h : NdDlA m.run) :
    NdDlA (NonDetE.whenE P m).run := by
  unfold NonDetE.whenE; split
  · exact h
  · exact NdDlA.runPure _

theorem NdDlA.catch {m : NonDetE (State Unit) ε α} {h : ε → NonDet (State Unit) α} (hm : NdDlA m.run)
    (hh : ∀ e, NdDlA (h e)) : NdDlA (NonDetE.catch m h) := by
  unfold NonDetE.catch
  refine NdDlA.nbind hm fun r => ?_
  cases r with
  | error e => exact hh e
  | ok a => exact NdDlA.npure a

end

/-! ## The spec's VSpace operations -/

theorem getObject_dlA (p : ObjRef) : NdDlA (getObject (Z := Unit) p) := NdDlA.ro fun _ _ h => (getObject_mem h).1

/-- `set_object`'s outcome with its type check: the old object at `p` has the new one's `a_type`. -/
theorem setObject_memT {p : ObjRef} {o : KernelObject} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (setObject (Z := Unit) p o σ).1) :
    ∃ o0, σ.kheap p = some o0 ∧ aType o0 = aType o ∧ r.2 = { σ with kheap := Function.update σ.kheap p (some o) } := by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, e2⟩ := getObject_mem hx
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain ⟨hT, hy⟩ := hy
  rw [hy] at hr
  obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
  obtain rfl : z = (x.2, x.2) := hz
  obtain rfl : r = ((), { x.2 with kheap := Function.update x.2.kheap p (some o) }) := hr
  rw [e1]
  exact ⟨x.1, e2, hT, rfl⟩

theorem aType_scA {o : KernelObject} {k : Nat} (h : aType o = .aSchedContext k) : ∃ y n, o = .schedContext y n := by
  cases o <;> simp only [aType] at h <;> first | exact ⟨_, _, rfl⟩ | (split at h <;> cases h) | cases h

/-- A write of no TCB and no SC (and no garbage type, so the replaced object was no SC either). -/
theorem setObject_dlA (p : ObjRef) (o : KernelObject) (ht : ∀ x, o ≠ .tcb x) (hs : ∀ y n, o ≠ .schedContext y n)
    (hg : ∀ g, aType o ≠ .aGarbage g) :
    NdDlA (setObject (Z := Unit) p o) := fun σ r hr => by
  obtain ⟨o0, h0, hT, h⟩ := setObject_memT hr; rw [h]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun q x hq => ?_, fun q x hq => ?_, fun q y k hq => ?_, fun q y k hq => ?_, id,
    CtScKA.ofUpd (o' := o) (p := p) rfl (fun x' e _ => absurd e (ht x'))⟩
  · dsimp only at hq
    by_cases e : q = p
    · subst e; rw [Function.update_self] at hq; exact absurd (Option.some.inj hq) (ht x)
    · rw [Function.update_of_ne e] at hq; exact ⟨x, hq, rfl⟩
  · dsimp only at hq
    by_cases e : q = p
    · subst e; rw [Function.update_self] at hq; exact absurd (Option.some.inj hq) (ht x)
    · rw [Function.update_of_ne e] at hq; exact ⟨x, hq, rfl⟩
  · dsimp only at hq
    by_cases e : q = p
    · subst e; rw [Function.update_self] at hq; exact absurd (Option.some.inj hq) (hs y k)
    · rw [Function.update_of_ne e] at hq; exact hq
  · dsimp only
    by_cases e : q = p
    · exfalso
      subst e
      rw [hq] at h0
      obtain rfl := Option.some.inj h0
      simp only [aType] at hT
      split at hT
      · obtain ⟨y', n', rfl⟩ := aType_scA hT.symm
        exact hs y' n' rfl
      · exact hg _ hT.symm
    · rw [Function.update_of_ne e]; exact hq

macro "dl_auto" : tactic => `(tactic| repeat' first
  | exact NdDlA.pure _ | exact NdDlA.npure _ | exact NdDlA.gets _ | exact NdDlA.get | exact NdDlA.assert _
  | exact NdDlA.assertOpt _ | exact NdDlA.getsThe _ | exact NdDlA.getsMap _ _ | exact NdDlA.selectF _
  | exact NdDlA.fail | exact getObject_dlA _ | exact setObject_dlA _ _ (fun _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ h => nomatch h)
  | exact NdDlA.runPure _ | exact NdDlA.returnOk _ | exact NdDlA.throwError _ | exact NdDlA.throwOpt _ _
  | exact NdDlA.modify (fun _ => dlA_eqA rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  | refine NdDlA.liftE ?_ | refine NdDlA.unlessE ?_ | refine NdDlA.whenE ?_ | refine NdDlA.when ?_
  | refine NdDlA.catch ?_ (fun _ => ?_)
  | refine NdDlA.runBind ?_ (fun _ => ?_)
  | refine NdDlA.bind ?_ (fun _ => ?_) | refine NdDlA.nbind ?_ (fun _ => ?_)
  | split)

theorem doMachineOp_dlA (g : MachineRestMonad Unit) : NdDlA (doMachineOp (Z := Unit) (machineOpLift g)) :=
  NdDlA.ofOk (fun _ _ h => VmA.dlA h) (doMachineOp_vmA g)

theorem invalidateTlbByAsid_dlA (asid : Asid) : NdDlA (invalidateTlbByAsid (Z := Unit) asid) :=
  NdDlA.ofOk (fun _ _ h => VmA.dlA h) (invalidateTlbByAsid_vmA asid)

theorem invalidateAsidEntry_dlA (asid : Asid) : NdDlA (invalidateAsidEntry (Z := Unit) asid) :=
  NdDlA.ofOk (fun _ _ h => VmA.dlA h) (invalidateAsidEntry_vmA asid)

theorem invalidateTlbByAsidVa_dlA (asid : Asid) (v : VSpaceRef) : NdDlA (invalidateTlbByAsidVa (Z := Unit) asid v) := by
  unfold invalidateTlbByAsidVa
  refine NdDlA.bind (NdDlA.ofOk (fun _ _ h => VmA.dlA h) (loadVmid_vmA asid)) fun mv => ?_
  cases mv with
  | none => exact NdDlA.pure _
  | some vmid => exact doMachineOp_dlA _

theorem findVspaceForAsid_dlA (asid : Asid) : NdDlA (findVspaceForAsid (Z := Unit) asid).run :=
  NdDlA.ofOk (fun _ _ h => VmA.dlA h) (findVspaceForAsid_vmA asid)

theorem getCap_dlA (sl : CslotPtr) : NdDlA (getCap (Z := Unit) sl) := by
  obtain ⟨oref, cref⟩ := sl
  unfold getCap
  dl_auto

theorem setVmRoot_dlA (t : ObjRef) : NdDlA (setVmRoot (Z := Unit) t) := by
  unfold setVmRoot
  refine NdDlA.bind (NdDlA.pure _) fun _ => NdDlA.bind (getCap_dlA _) fun c => ?_
  refine NdDlA.catch ?_ fun _ => NdDlA.ofOk (fun _ _ h => VmA.dlA h) setGlobalUserVspace_vmA
  split
  · refine NdDlA.runBind (findVspaceForAsid_dlA _) fun _ => NdDlA.runBind ?_ fun _ =>
      NdDlA.liftE (NdDlA.ofOk (fun _ _ h => VmA.dlA h) (armContextSwitch_vmA _ _))
    exact NdDlA.whenE (NdDlA.throwError _)
  · exact NdDlA.throwError _

theorem setAsidPool_dlA (p : ObjRef) (pool : AsidPool) : NdDlA (setAsidPool (Z := Unit) p pool) := by
  unfold setAsidPool; dl_auto

theorem storePte_dlA (t : PtType) (p : ObjRef) (pte : PTE) : NdDlA (storePte (Z := Unit) t p pte) := by
  unfold storePte setPt; dl_auto

theorem ptLookupFromLevelN_dlA : ∀ (n : Nat) (lv : VmLevel) (p : ObjRef) (v : VSpaceRef) (t : ObjRef),
    NdDlA (ptLookupFromLevelN (Z := Unit) n lv p v t).run
  | 0, lv, p, v, t => by unfold ptLookupFromLevelN; dl_auto
  | n + 1, lv, p, v, t => by
    unfold ptLookupFromLevelN
    dl_auto
    all_goals exact ptLookupFromLevelN_dlA n _ _ _ _

theorem deleteAsid_dlA (asid : Asid) (pt : ObjRef) : NdDlA (deleteAsid (Z := Unit) asid pt) := by
  unfold deleteAsid
  refine NdDlA.bind (NdDlA.gets _) fun o => ?_
  split
  · exact NdDlA.pure _
  · refine NdDlA.bind (NdDlA.getsMap _ _) fun _ => NdDlA.when ?_
    exact NdDlA.bind (invalidateTlbByAsid_dlA _) fun _ => NdDlA.bind (invalidateAsidEntry_dlA _) fun _ =>
      NdDlA.bind (NdDlA.getsMap _ _) fun _ => NdDlA.bind (NdDlA.pure _) fun _ =>
        NdDlA.bind (setAsidPool_dlA _ _) fun _ => NdDlA.bind (NdDlA.gets _) fun _ => setVmRoot_dlA _

theorem deleteAsidPool_dlA (base : Asid) (ptr : ObjRef) : NdDlA (deleteAsidPool (Z := Unit) base ptr) := by
  unfold deleteAsidPool
  refine NdDlA.bind (NdDlA.assert _) fun _ => NdDlA.bind (NdDlA.gets _) fun _ => NdDlA.when ?_
  refine NdDlA.bind (NdDlA.getsMap _ _) fun _ => NdDlA.bind (NdDlA.mapM (fun _ => NdDlA.when ?_) _) fun _ =>
    NdDlA.bind (NdDlA.pure _) fun _ => NdDlA.bind (NdDlA.modify fun _ => dlA_eqA rfl rfl rfl rfl rfl rfl rfl rfl rfl) fun _ =>
      NdDlA.bind (NdDlA.gets _) fun _ => setVmRoot_dlA _
  exact NdDlA.bind (invalidateTlbByAsid_dlA _) fun _ => invalidateAsidEntry_dlA _

theorem unmapPageTable_dlA (asid : Asid) (v : VSpaceRef) (pt : ObjRef) :
    NdDlA (unmapPageTable (Z := Unit) asid v pt) := by
  unfold unmapPageTable
  refine NdDlA.catch ?_ fun _ => NdDlA.pure _
  refine NdDlA.runBind (findVspaceForAsid_dlA _) fun _ => NdDlA.runBind ?_ fun x => ?_
  · unfold ptLookupFromLevel; exact ptLookupFromLevelN_dlA _ _ _ _ _
  · obtain ⟨sl, lv⟩ := x
    exact NdDlA.runBind (NdDlA.liftE (storePte_dlA _ _ _)) fun _ =>
      NdDlA.runBind (NdDlA.liftE (doMachineOp_dlA _)) fun _ => NdDlA.liftE (invalidateTlbByAsid_dlA _)

theorem unmapPage_dlA (sz : VMPageSize) (asid : Asid) (v : VSpaceRef) (p : ObjRef) :
    NdDlA (unmapPage (Z := Unit) sz asid v p) := by
  unfold unmapPage
  refine NdDlA.catch ?_ fun _ => NdDlA.pure _
  refine NdDlA.runBind (findVspaceForAsid_dlA _) fun _ => NdDlA.runBind (NdDlA.liftE (NdDlA.getsThe _)) fun x => ?_
  obtain ⟨lv, sl⟩ := x
  exact NdDlA.runBind (NdDlA.unlessE (NdDlA.throwError _)) fun _ =>
    NdDlA.runBind (NdDlA.liftE (NdDlA.getsMap _ _)) fun _ =>
      NdDlA.runBind (NdDlA.unlessE (NdDlA.throwError _)) fun _ =>
        NdDlA.runBind (NdDlA.liftE (storePte_dlA _ _ _)) fun _ =>
          NdDlA.runBind (NdDlA.liftE (doMachineOp_dlA _)) fun _ => NdDlA.liftE (invalidateTlbByAsidVa_dlA _ _)

theorem storeExtSlot_dlA (sl : ExtSlot) (pte : PTE) : NdDlA (storeExtSlot (Z := Unit) sl pte) := by
  cases sl with
  | root r i => unfold storeExtSlot; dl_auto
  | pt p => exact storePte_dlA _ _ _

theorem findExtRoot_dlA (k : ExtRootKind) (asid : Asid) : NdDlA (findExtRoot (Z := Unit) k asid).run := by
  unfold findExtRoot findAnyRootForAsid; dl_auto

theorem extUnmapPage_dlA (k : ExtRootKind) (sz : VMPageSize) (asid : Asid) (v : VSpaceRef) (p : ObjRef) :
    NdDlA (extUnmapPage (Z := Unit) k sz asid v p) := by
  unfold extUnmapPage
  refine NdDlA.catch ?_ fun _ => NdDlA.pure _
  refine NdDlA.runBind (NdDlA.unlessE (NdDlA.throwError _)) fun _ => NdDlA.runBind (findExtRoot_dlA _ _) fun _ => ?_
  exact NdDlA.runBind (NdDlA.liftE (NdDlA.gets _)) fun _ => NdDlA.runBind (NdDlA.unlessE (NdDlA.throwError _)) fun _ =>
    NdDlA.runBind (NdDlA.liftE (NdDlA.gets _)) fun _ => NdDlA.runBind (NdDlA.unlessE (NdDlA.throwError _)) fun _ =>
      NdDlA.liftE (storeExtSlot_dlA _ _)

theorem extUnmapTable_dlA (k : ExtRootKind) (asid : Asid) (v : VSpaceRef) (pt : ObjRef) :
    NdDlA (extUnmapTable (Z := Unit) k asid v pt) := by
  unfold extUnmapTable
  refine NdDlA.catch ?_ fun _ => NdDlA.pure _
  refine NdDlA.runBind (findExtRoot_dlA _ _) fun _ => NdDlA.runBind (NdDlA.liftE (NdDlA.gets _)) fun o => ?_
  cases o with
  | some sl => exact NdDlA.liftE (storeExtSlot_dlA _ _)
  | none => exact NdDlA.returnOk _

theorem extKindOfAsid_dlA (asid : Asid) : NdDlA (extKindOfAsid (Z := Unit) asid) := by
  unfold extKindOfAsid; dl_auto

/-- **`archFinaliseCap` is a `DlA` step** on every arch cap but a VCPU's. -/
theorem archFinaliseCap_dlA (c : ArchCap) (hc : ∀ v, c ≠ .vcpuCap v) (d : Bool) :
    NdDlA (archFinaliseCap (Z := Unit) c d) := by
  unfold archFinaliseCap
  split
  · exact NdDlA.bind (deleteAsidPool_dlA _ _) fun _ => NdDlA.pure _
  · exact NdDlA.bind (deleteAsid_dlA _ _) fun _ => NdDlA.pure _
  · exact NdDlA.bind (unmapPageTable_dlA _ _ _) fun _ => NdDlA.pure _
  · exact NdDlA.bind (unmapPage_dlA _ _ _ _) fun _ => NdDlA.pure _
  all_goals first | exact NdDlA.pure _ | exact absurd rfl (hc _) | (exfalso; simp_all)

/-- **`fl4FinaliseCap` is a `DlA` step** on every arch cap but a VCPU's (module docstring). -/
theorem fl4FinaliseCap_dlA (c : ArchCap) (hc : ∀ v, c ≠ .vcpuCap v) (d : Bool) :
    NdDlA (fl4FinaliseCap (Z := Unit) (.archObjectCap c) d) := by
  have hF : NdDlA (finaliseCap (Z := Unit) (.archObjectCap c) d) := by
    unfold finaliseCap; exact archFinaliseCap_dlA c hc d
  unfold fl4FinaliseCap
  split
  all_goals first
    | exact hF
    | (refine NdDlA.bind (extKindOfAsid_dlA _) fun k => ?_; split
       all_goals first
         | exact hF
         | exact NdDlA.pure _
         | exact NdDlA.bind (extUnmapPage_dlA _ _ _ _ _) fun _ => NdDlA.pure _
         | (split
            · exact NdDlA.bind (extUnmapTable_dlA _ _ _ _) fun _ => NdDlA.pure _
            · exact NdDlA.pure _))
    | exact NdDlA.bind (extUnmapPage_dlA _ _ _ _ _) fun _ => NdDlA.pure _
    | (split
       · split
         · exact NdDlA.bind (deleteAsid_dlA _ _) fun _ => NdDlA.pure _
         · exact NdDlA.pure _
       · exact NdDlA.pure _)
    | (exfalso; simp_all)


/-- **`FinBodySpecA` for the six VSpace kinds** (module docstring). -/
theorem finBodySpec_vsA {k : FinKindA} {ct : ObjRef} {m : McState} {Pr : State Unit → Prop}
    (hk : k = .frame ∨ k = .pageTable ∨ k = .pml4 ∨ k = .highVSpace ∨ k = .ept ∨ k = .asidPool) :
    FinBodySpecA fl4FinaliseCap k ct m Pr := by
  intro c ac d σ x σ' _ _ hck hac hmem
  have hA : ∃ y, ac = .archObjectCap y ∧ ∀ v, y ≠ .vcpuCap v := by
    rcases hac.eq_or_pt with e | ⟨p', a', v', e⟩
    · subst e
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> cases c <;> simp [finKindA] at hck <;>
        first
          | exact ⟨_, rfl, fun v h => by cases h⟩
          | exact ⟨_, rfl, fun v h => by unfold absFrameE at h; split at h <;> cases h⟩
    · exact ⟨_, e, fun v h => by cases h⟩
  obtain ⟨y, rfl, hy⟩ := hA
  exact (fl4FinaliseCap_dlA y hy d σ (x, σ') hmem).step

end

end Fl4ProofsA64.P3
