/-
P3 (aarch64, A64-P3 Lift 1b, Plan B merge): **the body-end facts across `deleting_irq_handler`** (the IRQ Handler
Clear and Set arms; the CNode Delete / Revoke arms need the same walk with their own finalisers).

The IRQ slot holds a notification cap or nothing. Deleting it is `cap_delete_one`: for a final notification cap
`sched_context_maybe_unbind_ntfn`, `unbind_maybe_notification`, `cancel_all_signals`, then `empty_slot`.

* `DWkA σ σ'`: the clock, the counter observation, the current thread and SC, the consumed time and the release queue
  are kept, and the current SC keeps its refills, refill maximum and TCB (its notification link may go).
* `DSkA σ σ'`: `DWkA`, the scheduler action kept, every TCB state kept.
* `deletingIrqHandler_bodyA`: the deletion is an `DSkA` step, or a `DWkA` step ending in `choose_new_thread`
  (`cancel_all_signals` with a waiter: its loop is `CKeepA`, `Stage3CancelBodyA`, and ends in `reschedule_required`).
* `BodyOKA.ofDel`: the body-end facts after `Restart` and either outcome, from the syscall-entry record.

Named premises: none.

New module.
-/
import Fl4ProofsA64.P3.Stage3CancelBodyA
import Fl4ProofsA64.P3.Stage3LiftBodyA
import Fl4ProofsA64.P3.DelSinvLoopA
import Fl4ProofsA64.P3.ReplyRemoveInvA
import Fl4ProofsA64.P3.Stage3DelSchedValidA
import Fl4ProofsA64.P3.Stage3VsZeroA
import Fl4ProofsA64.P3.Stage3DelSvIpcA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Classical

noncomputable section

/-- The current SC's refill data are kept (its notification link may change). -/
def DScWkA (σ σ' : State Unit) : Prop :=
  ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → ∃ y', σ'.kheap σ.curSc = some (.schedContext y' k) ∧
    y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧ y'.scTcb = y.scTcb

/-- **The weak delete frame** (module docstring). -/
structure DWkA (σ σ' : State Unit) : Prop where
  time : σ'.curTime = σ.curTime
  last : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  cur : σ'.curThread = σ.curThread
  csc : σ'.curSc = σ.curSc
  cons : σ'.consumedTime = σ.consumedTime
  rel : σ'.releaseQueue = σ.releaseQueue
  sc : DScWkA σ σ'
  off : CtOffA σ.curThread σ → CtOffA σ.curThread σ'
  ctSc : CtScKA σ.curThread σ σ'

instance : PreO DWkA where
  refl σ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun y k h => ⟨y, h, rfl, rfl, rfl⟩, id, CtScKA.refl _ _⟩
  trans {a b c} h1 h2 := ⟨h2.time.trans h1.time, h2.last.trans h1.last, h2.cur.trans h1.cur, h2.csc.trans h1.csc,
    h2.cons.trans h1.cons, h2.rel.trans h1.rel, fun y k hy => by
    obtain ⟨y1, h1', e1, e2, e3⟩ := h1.sc y k hy
    obtain ⟨y2, h2', f1, f2, f3⟩ := h2.sc y1 k (by rw [h1.csc]; exact h1')
    rw [h1.csc] at h2'
    exact ⟨y2, h2', f1.trans e1, f2.trans e2, f3.trans e3⟩, CtOffA.trans h1.cur h1.off h2.off,
    h1.ctSc.trans (h1.cur ▸ h2.ctSc)⟩

theorem CKeepA.toWk {σ σ' : State Unit} (h : CKeepA σ σ') : DWkA σ σ' :=
  ⟨h.time, by rw [h.ms], h.cur, h.csc, h.cons, h.rel, fun y k hy => ⟨y, h.sc y k hy, rfl, rfl, rfl⟩, h.off, h.ctSc⟩

/-- **The strong delete frame** (module docstring). -/
structure DSkB (σ σ' : State Unit) : Prop extends DWkA σ σ' where
  act : σ'.schedulerAction = σ.schedulerAction
  tcb : ∀ p x', σ'.kheap p = some (.tcb x') → ∃ x, σ.kheap p = some (.tcb x) ∧ x'.tcbState = x.tcbState

instance : PreO DSkB where
  refl σ := ⟨PreO.refl (R := DWkA) σ, rfl, fun _ x h => ⟨x, h, rfl⟩⟩
  trans {a b c} h1 h2 := ⟨PreO.trans (R := DWkA) h1.toDWkA h2.toDWkA, h2.act.trans h1.act, fun p x h => by
    obtain ⟨y, hy, e⟩ := h2.tcb p x h
    obtain ⟨z, hz, f⟩ := h1.tcb p y hy
    exact ⟨z, hz, e.trans f⟩⟩

/-- (chg) **The strong delete frame**: `DSkB`, every TCB keeps its fault, and an SC at the current SC pointer after
the step was one before with the same bound thread; so `ChKA` holds of it. -/
structure DSkA (σ σ' : State Unit) : Prop extends DSkB σ σ' where
  flt : ∀ p x', σ'.kheap p = some (.tcb x') → ∃ x, σ.kheap p = some (.tcb x) ∧ x'.tcbFault = x.tcbFault
  scb : ∀ y' k, σ'.kheap σ.curSc = some (.schedContext y' k) → ∃ y, σ.kheap σ.curSc = some (.schedContext y k) ∧
    y'.scTcb = y.scTcb

instance : PreO DSkA where
  refl σ := ⟨PreO.refl (R := DSkB) σ, fun _ x h => ⟨x, h, rfl⟩, fun y k h => ⟨y, h, rfl⟩⟩
  trans {a b c} h1 h2 := ⟨PreO.trans (R := DSkB) h1.toDSkB h2.toDSkB, fun p x h => by
    obtain ⟨y, hy, e⟩ := h2.flt p x h
    obtain ⟨z, hz, f⟩ := h1.flt p y hy
    exact ⟨z, hz, e.trans f⟩, fun y' k h => by
    obtain ⟨y1, h1', e1⟩ := h2.scb y' k (by rw [h1.csc]; exact h)
    rw [h1.csc] at h1'
    obtain ⟨y0, h0, e0⟩ := h1.scb y1 k h1'
    exact ⟨y0, h0, e1.trans e0⟩⟩

/-- (chg) A strong delete step keeps the current SC chargeable. -/
theorem DSkA.ch {σ σ' : State Unit} (h : DSkA σ σ') : ChKA σ σ' := by
  refine ⟨h.cur, h.csc, fun p x' hx' => ?_, fun y' n o hy ho => ?_⟩
  · obtain ⟨x, hx, es⟩ := h.tcb p x' hx'
    obtain ⟨x2, hx2, ef⟩ := h.flt p x' hx'
    rw [hx] at hx2
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx2)
    refine ⟨x, hx, fun c => ?_, fun q => ?_⟩
    · rw [es, ef] at c; exact c
    · rw [es] at q; exact q
  · obtain ⟨y, hy0, e⟩ := h.scb y' n hy
    exact Or.inl ⟨y, n, hy0, by rw [← e]; exact ho⟩

theorem DSkA.of_kheap {σ σ' : State Unit}
    (hc : σ'.curTime = σ.curTime ∧ σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
      σ'.curThread = σ.curThread ∧ σ'.curSc = σ.curSc ∧ σ'.consumedTime = σ.consumedTime ∧
      σ'.releaseQueue = σ.releaseQueue)
    (hk : σ'.kheap = σ.kheap) (ha : σ'.schedulerAction = σ.schedulerAction)
    (hr : σ'.readyQueues = σ.readyQueues) : DSkA σ σ' :=
  ⟨⟨⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, fun y k hy => ⟨y, by rw [hk]; exact hy, rfl, rfl, rfl⟩,
    CtOffA.keep hr (Or.inl ha), CtScKA.ofEq hk⟩,
    ha, fun p x h => ⟨x, by rw [← hk]; exact h, rfl⟩⟩,
    fun p x h => ⟨x, by rw [← hk]; exact h, rfl⟩,
    fun y k hy => ⟨y, by rw [← hk]; exact hy, rfl⟩⟩

/-- One object replaced: neither the old nor the new one is an SC, and a new TCB has an old TCB's state and fault. -/
theorem DSkA.upd {σ : State Unit} {p : ObjRef} {o o' : KernelObject} (h1 : σ.kheap p = some o)
    (hn : ∀ y k, o' ≠ .schedContext y k) (ho : ∀ y k, o ≠ .schedContext y k)
    (ht : ∀ x', o' = .tcb x' → ∃ x, o = .tcb x ∧ x'.tcbState = x.tcbState ∧
      (x'.tcbSchedContext = x.tcbSchedContext ∨ x'.tcbSchedContext = none) ∧ x'.tcbFault = x.tcbFault) :
    DSkA σ { σ with kheap := Function.update σ.kheap p (some o') } := by
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun y k hy => ?_, id, CtScKA.ofUpd (o' := o') (p := p) rfl (fun x' e _ => by
    obtain ⟨x, hx, -, hs, -⟩ := ht x' e
    exact ⟨x, by rw [h1, hx], hs⟩)⟩, rfl, fun q x' hq => ?_⟩, fun q x' hq => ?_, fun y' k hy' => ?_⟩
  · have ne : σ.curSc ≠ p := fun e => by rw [e, h1] at hy; exact ho y k (Option.some.inj hy)
    exact ⟨y, by show Function.update σ.kheap p _ σ.curSc = _; rw [Function.update_of_ne ne]; exact hy, rfl, rfl, rfl⟩
  · by_cases e : q = p
    · rw [e] at hq
      change Function.update σ.kheap p _ p = _ at hq
      rw [Function.update_self] at hq
      obtain ⟨x, hx, hs, -⟩ := ht x' (Option.some.inj hq)
      exact ⟨x, by rw [e, h1, hx], hs⟩
    · exact ⟨x', by change Function.update σ.kheap p _ q = _ at hq; rwa [Function.update_of_ne e] at hq, rfl⟩
  · by_cases e : q = p
    · rw [e] at hq
      change Function.update σ.kheap p _ p = _ at hq
      rw [Function.update_self] at hq
      obtain ⟨x, hx, -, -, hf⟩ := ht x' (Option.some.inj hq)
      exact ⟨x, by rw [e, h1, hx], hf⟩
    · exact ⟨x', by change Function.update σ.kheap p _ q = _ at hq; rwa [Function.update_of_ne e] at hq, rfl⟩
  · change Function.update σ.kheap p _ σ.curSc = _ at hy'
    have ne : σ.curSc ≠ p := fun e => by rw [e, Function.update_self] at hy'; exact hn y' k (Option.some.inj hy')
    rw [Function.update_of_ne ne] at hy'
    exact ⟨y', hy', rfl⟩

theorem threadSet_skA (f : Tcb → Tcb) (hf : ∀ x, (f x).tcbState = x.tcbState)
    (hsc : ∀ x, (f x).tcbSchedContext = x.tcbSchedContext ∨ (f x).tcbSchedContext = none)
    (hfl : ∀ x, (f x).tcbFault = x.tcbFault) (t : ObjRef) :
    PresR DSkA (threadSet (Z := Unit) f t) := by
  intro σ r hr
  obtain ⟨x, hx, hr2⟩ := threadSet_memA f t hr
  rw [hr2]
  exact DSkA.upd hx (fun y k h => by cases h) (fun y k h => by cases h)
    (fun x' h => ⟨x, rfl, by rw [← KernelObject.tcb.inj h]; exact hf x, by rw [← KernelObject.tcb.inj h]; exact hsc x,
      by rw [← KernelObject.tcb.inj h]; exact hfl x⟩)

/-- (chg) `threadSet` without the fault clause (the `DSkB` frame): the fault clear of `cancel_ipc`. -/
theorem threadSet_skB (f : Tcb → Tcb) (hf : ∀ x, (f x).tcbState = x.tcbState)
    (hsc : ∀ x, (f x).tcbSchedContext = x.tcbSchedContext ∨ (f x).tcbSchedContext = none) (t : ObjRef) :
    PresR DSkB (threadSet (Z := Unit) f t) := by
  intro σ r hr
  obtain ⟨x, hx, hr2⟩ := threadSet_memA f t hr
  rw [hr2]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun y k hy => ?_, id, CtScKA.ofUpd (o' := .tcb (f x)) (p := t) rfl (fun x' e _ =>
    ⟨x, hx, by rw [← KernelObject.tcb.inj e]; exact hsc x⟩)⟩, rfl, fun q x' hq => ?_⟩
  · have ne : σ.curSc ≠ t := fun e => by rw [e, hx] at hy; cases hy
    exact ⟨y, by show Function.update σ.kheap t _ σ.curSc = _; rw [Function.update_of_ne ne]; exact hy, rfl, rfl, rfl⟩
  · by_cases e : q = t
    · rw [e] at hq
      change Function.update σ.kheap t _ t = _ at hq
      rw [Function.update_self] at hq
      exact ⟨x, by rw [e, hx], by rw [← KernelObject.tcb.inj (Option.some.inj hq)]; exact hf x⟩
    · exact ⟨x', by change Function.update σ.kheap t _ q = _ at hq; rwa [Function.update_of_ne e] at hq, rfl⟩

theorem setNotification_skA (p : ObjRef) (a : Notification) : PresR DSkA (setNotification (Z := Unit) p a) := by
  intro σ r hr
  obtain ⟨y, hk, hr2⟩ := setSimpleKo_memA KernelObject.notification p a hr
  rw [hr2]
  exact DSkA.upd hk (fun y k h => by cases h) (fun y k h => by cases h) (fun x' h => by cases h)

theorem updateSchedContext_skA (p : ObjRef) (f : SchedContext → SchedContext)
    (hf : ∀ sc, (f sc).scRefills = sc.scRefills ∧ (f sc).scRefillMax = sc.scRefillMax ∧ (f sc).scTcb = sc.scTcb) :
    PresR DSkA (updateSchedContext (Z := Unit) p f) := by
  intro σ r hr
  obtain ⟨y1, hy1, h⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := hy1
  cases hk : σ.kheap p with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    cases ko with
    | schedContext sc n =>
      obtain ⟨ko', hko, hr2⟩ := setObject_memA h
      rw [hr2]
      refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun z k hz => ?_, id, CtScKA.ofUpd (p := p) rfl (fun x' e _ => by cases e)⟩, rfl, fun q x' hq => ?_⟩, fun q x' hq => ?_, fun y' k hy' => ?_⟩
      · by_cases e : σ.curSc = p
        · rw [e, hk] at hz
          obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
          exact ⟨f sc, by show Function.update σ.kheap p _ σ.curSc = _; rw [e, Function.update_self],
            (hf sc).1, (hf sc).2.1, (hf sc).2.2⟩
        · exact ⟨z, by show Function.update σ.kheap p _ σ.curSc = _; rw [Function.update_of_ne e]; exact hz,
            rfl, rfl, rfl⟩
      · by_cases e : q = p
        · rw [e] at hq
          change Function.update σ.kheap p _ p = _ at hq
          rw [Function.update_self] at hq
          exact absurd (Option.some.inj hq) (by intro h; cases h)
        · exact ⟨x', by change Function.update σ.kheap p _ q = _ at hq; rwa [Function.update_of_ne e] at hq, rfl⟩
      · by_cases e : q = p
        · rw [e] at hq
          change Function.update σ.kheap p _ p = _ at hq
          rw [Function.update_self] at hq
          exact absurd (Option.some.inj hq) (by intro h; cases h)
        · exact ⟨x', by change Function.update σ.kheap p _ q = _ at hq; rwa [Function.update_of_ne e] at hq, rfl⟩
      · by_cases e : σ.curSc = p
        · change Function.update σ.kheap p _ σ.curSc = _ at hy'
          rw [e, Function.update_self] at hy'
          obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj hy')
          exact ⟨sc, by rw [e]; exact hk, (hf sc).2.2⟩
        · change Function.update σ.kheap p _ σ.curSc = _ at hy'
          rw [Function.update_of_ne e] at hy'
          exact ⟨y', hy', rfl⟩
    | _ => exact absurd h (Set.notMem_empty _)

theorem getNotification_eqPres (p : ObjRef) : PresR (@Eq (State Unit)) (getNotification (Z := Unit) p) := by
  show PresR (@Eq (State Unit)) (getSimpleKo KernelObject.notification p)
  unfold getSimpleKo
  refine PresR.bind (getObject_eqPres p) (fun _ => ?_)
  eqpres

theorem getCap_eqPres (sl : CslotPtr) : PresR (@Eq (State Unit)) (getCap (Z := Unit) sl) := by
  obtain ⟨oref, cref⟩ := sl
  unfold getCap
  dsimp only
  refine PresR.bind (getObject_eqPres oref) (fun obj => ?_)
  eqpres

theorem setNtfnObjRef_skA (f : (Option ObjRef → Option ObjRef) → Notification → Notification) (ref : ObjRef)
    (new : Option ObjRef) : PresR DSkA (setNtfnObjRef (Z := Unit) f ref new) := by
  unfold setNtfnObjRef updateSkObjRef
  exact PresR.bind (PresR.ofEq' (getNotification_eqPres ref)) (fun _ => setNotification_skA _ _)

theorem doUnbindNtfnSc_skA (ntfn sc : ObjRef) : PresR DSkA (doUnbindNtfnSc (Z := Unit) ntfn sc) :=
  PresR.bind (setNtfnObjRef_skA _ _ _) (fun _ => updateSchedContext_skA _ _ (fun _ => ⟨rfl, rfl, rfl⟩))

theorem doUnbindNotification_skA (ntfn t : ObjRef) : PresR DSkA (doUnbindNotification (Z := Unit) ntfn t) :=
  PresR.bind (setNtfnObjRef_skA _ _ _) (fun _ => threadSet_skA (tcbBoundNotificationUpdate fun _ => none) (fun _ => rfl) (fun _ => Or.inl rfl) (fun _ => rfl) _)

theorem schedContextMaybeUnbindNtfn_skA (r : ObjRef) : PresR DSkA (schedContextMaybeUnbindNtfn (Z := Unit) r) := by
  unfold schedContextMaybeUnbindNtfn
  refine PresR.bind (PresR.ofEq' (getNtfnObjRef_eqPres _ _)) (fun o => ?_)
  cases o with
  | none => exact PresR.pure _
  | some sc => exact doUnbindNtfnSc_skA _ _

theorem unbindMaybeNotification_skA (r : ObjRef) : PresR DSkA (unbindMaybeNotification (Z := Unit) r) := by
  unfold unbindMaybeNotification
  refine PresR.bind (PresR.ofEq' (getNtfnObjRef_eqPres _ _)) (fun o => ?_)
  cases o with
  | none => exact PresR.pure _
  | some t => exact doUnbindNotification_skA _ _

theorem setCap_skA (cap : Cap) (sl : CslotPtr) : PresR DSkA (setCap (Z := Unit) cap sl) := by
  intro σ r hr
  obtain ⟨p, cref⟩ := sl
  obtain ⟨o, o', h1, h2, e⟩ := setCap_objA hr
  rw [e]
  cases o with
  | cnode sz cn =>
    simp only [setCapObjA] at h2
    split_ifs at h2
    cases h2
    exact DSkA.upd h1 (fun y k h => by cases h) (fun y k h => by cases h) (fun x' h => by cases h)
  | tcb t =>
    simp only [setCapObjA] at h2
    (repeat' split at h2) <;> cases h2 <;>
      exact DSkA.upd h1 (fun y k h => by cases h) (fun y k h => by cases h)
        (fun x' h => ⟨t, rfl, by cases h; rfl, Or.inl (by cases h; rfl), by cases h; rfl⟩)
  | _ => cases h2

theorem emptySlot_skA (sl : CslotPtr) : PresR DSkA (emptySlot (Z := Unit) sl .nullCap) := by
  intro σ r hr
  unfold emptySlot at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have ex : x.2 = σ := (getCap_eqPres sl σ x hx).symm
  rw [ex] at hr
  have rest : PresR DSkA (if x.1 = .nullCap then (pure () : SMonad Unit Unit) else do
      let slotP ← NonDet.gets fun s : State Unit => s.cdt sl
      let cdt ← NonDet.gets fun s : State Unit => s.cdt
      let parent ← pure (cdt sl)
      setCdt (Function.update (fun p => if cdt p = some sl then parent else cdt p) sl none)
      doExtendedOp (emptySlotExt sl slotP)
      setOriginal sl false
      setCap .nullCap sl
      postCapDeletion .nullCap) := by
    split
    · exact PresR.pure _
    refine PresR.bind (PresR.gets _) fun _ => PresR.bind (PresR.gets _) fun _ => PresR.bind (PresR.pure _) fun _ => ?_
    refine PresR.bind (fun σ r hr => ?_) fun _ => PresR.bind (fun σ r hr => ?_) fun _ =>
      PresR.bind (fun σ r hr => ?_) fun _ => PresR.bind (setCap_skA _ _) fun _ => ?_
    · unfold setCdt at hr
      obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
      obtain rfl : y = (σ, σ) := hy
      obtain rfl : r = ((), _) := hr
      exact DSkA.of_kheap ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
    · unfold doExtendedOp at hr
      refine (?_ : PresR DSkA (_ : SMonad Unit Unit)) σ r hr
      refine PresR.bind (fun σ r hr => ?_) fun _ => PresR.bind (fun σ r hr => ?_) fun x => ?_
      · obtain rfl : r = (σ, σ) := hr
        exact PreO.refl (R := DSkA) σ
      · have e : r.2 = σ := (PresR.selectF (R := @Eq (State Unit)) _ σ r hr).symm
        rw [e]
        exact PreO.refl (R := DSkA) σ
      · obtain ⟨u, es⟩ := x
        intro σ r hr
        obtain rfl : r = ((), _) := hr
        exact DSkA.of_kheap ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
    · unfold setOriginal at hr
      obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
      obtain rfl : y = (σ.isOriginalCap, σ) := hy
      obtain rfl : r = ((), _) := hr
      exact DSkA.of_kheap ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
    · exact PresR.pure _
  exact rest σ r hr

/-! ## `cancel_all_signals` -/

theorem getNotification_ckA (p : ObjRef) : CPresA (getNotification (Z := Unit) p) :=
  PresR.ofEq' (getNotification_eqPres p)

theorem setNotification_ckA (p : ObjRef) (a : Notification) : CPresA (setNotification (Z := Unit) p a) := by
  intro σ r hr
  obtain ⟨y, hk, hr2⟩ := setSimpleKo_memA KernelObject.notification p a hr
  rw [hr2]
  refine CKeepA.upd (fun z k e => ?_) (fun x' e => by cases e)
  rw [hk] at e
  cases e

theorem tcbNtfnDequeue_ckA (t n : ObjRef) : CPresA (tcbNtfnDequeue (Z := Unit) t n) := by
  unfold tcbNtfnDequeue
  refine PresR.bind (getNotification_ckA _) (fun _ => ?_)
  repeat' (first
    | exact setNotification_ckA _ _
    | exact PresR.pure _
    | exact PresR.assert _
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | dsimp only)

theorem removeAndRestartNtfn_ckA (t n : ObjRef) : PresR (CNeA t) (removeAndRestartNtfnQueuedThread (Z := Unit) t n) := by
  unfold removeAndRestartNtfnQueuedThread
  exact PresR.bind (cne_of (tcbNtfnDequeue_ckA _ _)) fun _ => PresR.bind (cne_of (setThreadState_ckA _ _)) fun _ =>
    PresR.bind (cne_of (getTcbObjRef_ckA _ _)) fun _ => PresR.bind (cne_of (ifSporadicAssert_ckA _)) fun _ =>
      possibleSwitchTo_ckA _

/-- **`cancel_all_signals` changes nothing, or is a `CKeepA` step ending in `choose_new_thread`.** -/
theorem cancelAllSignals_bodyA {p : ObjRef} {σ σ' : State Unit} (h : ((), σ') ∈ (cancelAllSignals (Z := Unit) p σ).1)
    (hq : NtfnQNeA p σ) :
    σ' = σ ∨ CKeepA σ σ' ∧ σ'.schedulerAction = .chooseNewThread := by
  unfold cancelAllSignals at h
  obtain ⟨⟨ntfn, σ1⟩, h1, h⟩ := mem_bindA.1 h
  have hk : σ.kheap p = some (.notification ntfn) := (getNotification_mem h1).1
  have e1 : σ1 = σ := (getNotification_mem h1).2
  rw [e1] at h
  cases hno : ntfn.ntfnObj with
  | waitingNtfn q =>
    refine Or.inr ?_
    simp only [hno] at h
    obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 h
    have loop : PresR (CNlA q) (NonDet.mapMx (fun t => removeAndRestartNtfnQueuedThread (Z := Unit) t p) q) :=
      mapMx_neA _ (fun t => removeAndRestartNtfn_ckA t p) q q fun _ h => h
    have k1 : CKeepA σ σ2 := (loop σ _ h2).2 (hq ntfn q hk hno)
    have k2 : CKeepA σ2 σ' := rescheduleRequired_ckA σ2 _ h3
    exact ⟨PreO.trans k1 k2, rescheduleRequired_chooseA h3⟩
  | _ =>
    simp only [hno] at h
    exact Or.inl (Prod.mk.inj h).2

/-- The two unbinds keep the notification's wait queue. -/
theorem _root_.Fl4ProofsA64.P3.NtfnQNeA.unbinds {p : ObjRef} {σ : State Unit} (h : NtfnQNeA p σ)
    {y : Unit × State Unit}
    (hy : y ∈ ((schedContextMaybeUnbindNtfn (Z := Unit) p >>= fun _ => unbindMaybeNotification p) σ).1)
    (hc : y.2.curThread = σ.curThread) : NtfnQNeA p y.2 := by
  intro z q hz hq
  obtain ⟨-, ko⟩ := unbinds_nkA p σ y hy
  obtain ⟨z0, hz0, hobj⟩ := ko z hz
  rw [hc]
  exact h z0 q hz0 (hobj ▸ hq)

/-! ## `deleting_irq_handler` -/

/-- (chg) **`deleting_irq_handler`, with the pieces of the `cancel_all_signals` case**: a strong prefix, the
cancel, a strong suffix. -/
theorem deletingIrqHandler_decompA {σ : State Unit} {irq : Irq}
    {ac0 : Cap} (hg : getCap (Z := Unit) (σ.interruptIrqNode irq, []) σ = ({(ac0, σ)}, False))
    (hac : ac0 = .nullCap ∨ ∃ r b rs, ac0 = .notificationCap r b rs)
    (hq : ∀ r b rs, ac0 = .notificationCap r b rs → NtfnQNeA r σ)
    {y : Unit × State Unit} (hy : y ∈ (deletingIrqHandler (Z := Unit) irq σ).1) :
    DSkA σ y.2 ∨ (DWkA σ y.2 ∧ y.2.schedulerAction = .chooseNewThread ∧
      ∃ (r : ObjRef) (b : Badge) (rs : CapRights) (σa σb : State Unit),
        ac0 = .notificationCap r b rs ∧ DSkA σ σa ∧ NKeepA r σ σa ∧ NtfnQNeA r σa ∧
        ((), σb) ∈ (cancelAllSignals (Z := Unit) r σa).1 ∧ DSkA σb y.2) := by
  unfold deletingIrqHandler at hy
  obtain ⟨q, hq, hy⟩ := mem_bindA.1 hy
  obtain rfl : q = (((σ.interruptIrqNode irq, []) : CslotPtr), σ) := hq
  dsimp only at hy
  unfold capDeleteOne at hy
  obtain ⟨c0, hc0, hy⟩ := mem_bindA.1 hy
  rw [hg] at hc0
  obtain rfl : c0 = (ac0, σ) := hc0
  dsimp only at hy
  by_cases hnull : ac0 = .nullCap
  · have ey : y = ((), σ) := by
      simp only [NonDet.unless, hnull, not_true_eq_false, ↓reduceIte] at hy
      exact hy
    rw [ey]
    exact Or.inl (PreO.refl σ)
  have hy2 : y ∈ ((isFinalCap (Z := Unit) ac0 >>= fun final => fastFinalise ac0 final >>=
      fun _ => emptySlot (σ.interruptIrqNode irq, []) .nullCap) σ).1 := by
    simpa only [NonDet.unless, hnull, not_false_eq_true, ↓reduceIte] using hy
  obtain ⟨fin, hfin, hy3⟩ := mem_bindA.1 hy2
  have efin : fin.2 = σ := (PresR.gets (R := @Eq (State Unit)) _ σ fin hfin).symm
  rw [efin] at hy3
  obtain ⟨w, hw', hy4⟩ := mem_bindA.1 hy3
  have es : DSkA w.2 y.2 := emptySlot_skA _ w.2 y hy4
  rcases hac with h | ⟨r, b, rs, rfl⟩
  · exact absurd h hnull
  unfold fastFinalise at hw'
  cases hf : fin.1
  · rw [hf] at hw'
    have ew : w = ((), σ) := hw'
    rw [ew] at es
    exact Or.inl es
  · rw [hf] at hw'
    obtain ⟨a1, ha1, hw2⟩ := mem_bindA.1 hw'
    obtain ⟨a2, ha2, hw3⟩ := mem_bindA.1 hw2
    have k1 : DSkA σ a1.2 := schedContextMaybeUnbindNtfn_skA _ σ a1 ha1
    have k2 : DSkA a1.2 a2.2 := unbindMaybeNotification_skA _ a1.2 a2 ha2
    obtain ⟨u, σ3⟩ := w
    have hw3' : ((), σ3) ∈ (cancelAllSignals (Z := Unit) r a2.2).1 := hw3
    have hq2 : NtfnQNeA r a2.2 :=
      (hq r b rs rfl).unbinds (mem_bindA.2 ⟨a1, ha1, ha2⟩) (k1.cur.symm ▸ k2.cur)
    rcases cancelAllSignals_bodyA hw3' hq2 with e | ⟨K, act⟩
    · left
      rw [e] at es
      exact PreO.trans (R := DSkA) k1 (PreO.trans (R := DSkA) k2 es)
    · right
      refine ⟨PreO.trans (R := DWkA) k1.toDWkA (PreO.trans (R := DWkA) k2.toDWkA
        (PreO.trans (R := DWkA) K.toWk es.toDWkA)), ?_, r, b, rs, a2.2, σ3, rfl, PreO.trans (R := DSkA) k1 k2,
        (unbinds_nkA r σ _ (mem_bindA.2 ⟨a1, ha1, ha2⟩)), hq2, hw3', es⟩
      rw [es.act]
      exact act

/-- **`deleting_irq_handler` of an IRQ slot holding a notification cap or nothing** (module docstring). -/
theorem deletingIrqHandler_bodyA {σ : State Unit} {irq : Irq}
    {ac0 : Cap} (hg : getCap (Z := Unit) (σ.interruptIrqNode irq, []) σ = ({(ac0, σ)}, False))
    (hac : ac0 = .nullCap ∨ ∃ r b rs, ac0 = .notificationCap r b rs)
    (hq : ∀ r b rs, ac0 = .notificationCap r b rs → NtfnQNeA r σ)
    {y : Unit × State Unit} (hy : y ∈ (deletingIrqHandler (Z := Unit) irq σ).1) :
    DSkA σ y.2 ∨ (DWkA σ y.2 ∧ y.2.schedulerAction = .chooseNewThread) :=
  (deletingIrqHandler_decompA hg hac hq hy).imp id fun h => ⟨h.1, h.2.1⟩

/-- (chg) The blocked-waiter premise of `cancel_all_signals` crosses the two unbinds. -/
theorem ntfnBlk_nkeepA {r : ObjRef} {σ σ' : State Unit} (k : NKeepA r σ σ')
    (hb : ∀ y q, σ.kheap r = some (.notification y) → y.ntfnObj = .waitingNtfn q → ∀ t ∈ q, NtfnBlockedA σ t) :
    ∀ y q, σ'.kheap r = some (.notification y) → y.ntfnObj = .waitingNtfn q → ∀ t ∈ q, NtfnBlockedA σ' t := by
  intro y q hy hq t hm
  obtain ⟨x0, hx0, ho⟩ := k.2 y hy
  obtain ⟨x, o, hx, hs⟩ := hb x0 q hx0 (ho ▸ hq) t hm
  obtain ⟨x', hx', -⟩ := k.1.2.2.2.2.2.2.1 t x hx
  obtain ⟨x2, hx2, -, hs2⟩ := k.1.2.2.2.2.2.1 t x' hx'
  rw [hx] at hx2
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hx2)
  exact ⟨x', o, hx', hs2.trans hs⟩

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}

/-- **The body-end facts after `Restart` and a deletion step** (module docstring). -/
theorem BodyOKA.ofDel (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x))
    (h : DSkA (stUpdA σ σ.curThread x .restart) σ' ∨
      (DWkA (stUpdA σ σ.curThread x .restart) σ' ∧ σ'.schedulerAction = .chooseNewThread)) :
    BodyOKA σ' m ∧ σ'.curThread = σ.curThread := by
  obtain ⟨y, j, hy⟩ := J.curInv.sc
  have ne : σ.curSc ≠ σ.curThread := fun e => by rw [e, hk] at hy; cases hy
  have h1 : (stUpdA σ σ.curThread x .restart).kheap σ.curSc = some (.schedContext y j) := by
    simp only [stUpdA, setObjA, Function.update_of_ne ne]; exact hy
  have hobj : ∀ (K : DWkA (stUpdA σ σ.curThread x .restart) σ') y' k, σ'.kheap σ.curSc = some (.schedContext y' k) →
      ∃ y0, σ.kheap σ.curSc = some (.schedContext y0 k) ∧ y'.scRefills = y0.scRefills ∧
        y'.scRefillMax = y0.scRefillMax ∧ y'.scTcb = y0.scTcb := by
    intro K y' k hy'
    obtain ⟨y2, h2, e1, e2, e3⟩ := K.sc y j h1
    have h2' : σ'.kheap σ.curSc = some (.schedContext y2 j) := h2
    rw [h2'] at hy'
    obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj hy')
    exact ⟨y, hy, e1, e2, e3⟩
  rcases h with K | ⟨K, act⟩
  · refine ⟨BodyOKA.ofEntry J (Or.inl K.act) K.time K.last K.cur K.csc K.cons K.rel (hobj K.toDWkA)
      (fun _ x' hx' => ?_), K.cur⟩
    obtain ⟨x0, hx0, e⟩ := K.tcb _ _ hx'
    simp only [stUpdA, setObjA, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hx0
    subst hx0
    exact Or.inr e
  · exact ⟨BodyOKA.ofEntry J (Or.inr act) K.time K.last K.cur K.csc K.cons K.rel (hobj K)
      (fun e => by rw [act] at e; cases e), K.cur⟩

end

end

end Fl4ProofsA64.P3.Sched
