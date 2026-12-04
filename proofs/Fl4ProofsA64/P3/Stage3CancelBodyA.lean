/-
P3 (aarch64, A64-P3 Stage 3, Plan B step 2): **the body-end facts after a badged cancel**.

`CKeepA σ σ'`: the clock, the counter observation, the current thread and SC, the consumed time and the release queue
are kept, and the current SC object is kept. The loop of `cancel_badged_sends` is such a step: its only refill write is
`refill_unblock_check` guarded to an SC that is not the current one. The closing `reschedule_required` leaves
`chooseNewThread`, so the switch-target and activation facts are vacuous.

* `cancelBadgedSends_bodyA`: on a send endpoint the cancel is a `CKeepA` step ending in `chooseNewThread`; on any
  other endpoint it changes nothing.
* `BodyOKA.ofCancel`: the body-end facts after `Restart` and the cancel, from the syscall-entry record.

Same method as the budget frame of `send_signal` (kernel-entry Plan A, `P3/Stage3SigBudgetA`), with the release queue
kept and without the signal's operations.

Named premises: none.

New module.
-/
import Fl4ProofsA64.P3.SpecFrameIpcA
import Fl4ProofsA64.P3.Stage3SigSchedValidA
import Fl4ProofsA64.P3.Stage3DelSchedValidA
import Fl4ProofsA64.P3.Stage3BodyOKA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Classical

noncomputable section

/-- The scalars of the cancel frame. -/
structure CScalA (σ σ' : State Unit) : Prop where
  time : σ'.curTime = σ.curTime
  ms : σ'.machineState = σ.machineState
  cur : σ'.curThread = σ.curThread
  csc : σ'.curSc = σ.curSc
  cons : σ'.consumedTime = σ.consumedTime
  rel : σ'.releaseQueue = σ.releaseQueue

theorem CScalA.refl (σ : State Unit) : CScalA σ σ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CScalA.trans {a b c : State Unit} (h1 : CScalA a b) (h2 : CScalA b c) : CScalA a c :=
  ⟨h2.time.trans h1.time, h2.ms.trans h1.ms, h2.cur.trans h1.cur, h2.csc.trans h1.csc, h2.cons.trans h1.cons,
    h2.rel.trans h1.rel⟩

/-- **The cancel frame** (module docstring). -/
structure CKeepA (σ σ' : State Unit) : Prop extends CScalA σ σ' where
  sc : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → σ'.kheap σ.curSc = some (.schedContext y k)

instance : PreO CKeepA where
  refl σ := ⟨CScalA.refl σ, fun _ _ h => h⟩
  trans h1 h2 := ⟨h1.toCScalA.trans h2.toCScalA, fun y k h => by
    have := h2.sc y k (by rw [h1.csc]; exact h1.sc y k h)
    rwa [h1.csc] at this⟩

/-- One object replaced that was not an SC. -/
theorem CKeepA.upd {σ : State Unit} {p : ObjRef} {o : KernelObject}
    (h : ∀ y k, σ.kheap p ≠ some (.schedContext y k)) :
    CKeepA σ { σ with kheap := Function.update σ.kheap p (some o) } := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun y k hy => ?_⟩
  have ne : σ.curSc ≠ p := fun e => h y k (e ▸ hy)
  simpa only [Function.update_of_ne ne] using hy

abbrev CPresA {α : Type} (m : SMonad Unit α) : Prop := PresR CKeepA m

theorem CPresA.modify_fix (f : State Unit → State Unit) (s : ∀ σ, CScalA σ (f σ))
    (hk : ∀ σ, (f σ).kheap = σ.kheap) : CPresA (NonDet.modify f : SMonad Unit Unit) :=
  PresR.modify f fun σ => ⟨s σ, fun y k h => by rw [hk]; exact h⟩

theorem threadSet_ckA (f : Tcb → Tcb) (t : ObjRef) : CPresA (threadSet (Z := Unit) f t) := by
  intro σ r hr
  obtain ⟨y1, hy1, h⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨ko, hko, hr2⟩ := setObject_memA h
    rw [hr2]
    refine CKeepA.upd (fun y k e => ?_)
    simp [getTcb, readObject, e] at hg

theorem setEndpoint_ckA (p : ObjRef) (a : Endpoint) : CPresA (setEndpoint (Z := Unit) p a) := by
  intro σ r hr
  obtain ⟨y, hk, hr2⟩ := setSimpleKo_memA KernelObject.endpoint p a hr
  rw [hr2]
  refine CKeepA.upd (fun z k e => ?_)
  rw [hk] at e
  cases e

macro "ckres" : tactic => `(tactic|
  repeat' (first
    | exact threadSet_ckA _ _
    | exact setEndpoint_ckA _ _
    | exact PresR.pure _
    | exact PresR.gets _
    | exact PresR.get
    | exact PresR.getsThe _
    | exact PresR.assertOpt _
    | exact PresR.assert _
    | exact PresR.fail
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | (refine CPresA.modify_fix _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun _ => rfl))
    | dsimp only
    | split))

theorem getObject_ckA (p : ObjRef) : CPresA (getObject (Z := Unit) p) := by unfold getObject; ckres

theorem threadGet_ckA {α : Type} (f : Tcb → α) (t : ObjRef) : CPresA (threadGet (Z := Unit) f t) := by
  unfold threadGet; ckres

theorem getThreadState_ckA (t : ObjRef) : CPresA (getThreadState (Z := Unit) t) := by
  unfold getThreadState; exact threadGet_ckA _ _

theorem getTcbObjRef_ckA (f : Tcb → Option ObjRef) (t : ObjRef) : CPresA (getTcbObjRef (Z := Unit) f t) := by
  unfold getTcbObjRef; exact threadGet_ckA _ _

theorem getSchedContext_ckA (p : ObjRef) : CPresA (getSchedContext (Z := Unit) p) := by
  unfold getSchedContext
  refine PresR.bind (getObject_ckA _) (fun _ => ?_)
  ckres

theorem getEndpoint_ckA (p : ObjRef) : CPresA (getEndpoint (Z := Unit) p) := by
  unfold getEndpoint getSimpleKo
  refine PresR.bind (getObject_ckA _) (fun _ => ?_)
  ckres

theorem tcbSchedAction_ckA (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) :
    CPresA (tcbSchedAction (Z := Unit) a t) := by
  unfold tcbSchedAction getTcbQueue setTcbQueue
  refine PresR.bind (threadGet_ckA _ _) (fun _ => PresR.bind (threadGet_ckA _ _) (fun _ => ?_))
  ckres

theorem setSchedulerAction_ckA (a : SchedulerAction) : CPresA (setSchedulerAction (Z := Unit) a) := by
  unfold setSchedulerAction; ckres

theorem getScRefillReady_ckA (p : ObjRef) : CPresA (getScRefillReady (Z := Unit) p) := by
  unfold getScRefillReady; ckres

theorem getScRefillSufficient_ckA (p : ObjRef) (u : Ticks) : CPresA (getScRefillSufficient (Z := Unit) p u) := by
  unfold getScRefillSufficient; ckres

theorem rescheduleRequired_ckA : CPresA (rescheduleRequired (Z := Unit)) := by
  unfold rescheduleRequired
  repeat' (first
    | exact threadGet_ckA _ _
    | exact tcbSchedAction_ckA _ _
    | exact setSchedulerAction_ckA _
    | exact getScRefillReady_ckA _
    | exact getScRefillSufficient_ckA _ _
    | exact PresR.gets _
    | exact PresR.pure _
    | exact PresR.assertOpt _
    | exact PresR.assert _
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | dsimp only
    | split)

theorem possibleSwitchTo_ckA (t : ObjRef) : CPresA (possibleSwitchTo (Z := Unit) t) := by
  unfold possibleSwitchTo
  repeat' (first
    | exact getTcbObjRef_ckA _ _
    | exact threadGet_ckA _ _
    | exact tcbSchedAction_ckA _ _
    | exact setSchedulerAction_ckA _
    | exact rescheduleRequired_ckA
    | exact PresR.gets _
    | exact PresR.pure _
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.ite' ?_ ?_
    | dsimp only
    | split)

/-! ## The guarded refill check -/

/-- Only the SC at `p`, the reprogram flag and nothing the cancel frame reads change. -/
structure OnlyCkA (p : ObjRef) (σ σ' : State Unit) : Prop extends CScalA σ σ' where
  other : ∀ q, q ≠ p → σ'.kheap q = σ.kheap q

instance (p : ObjRef) : PreO (OnlyCkA p) where
  refl σ := ⟨CScalA.refl σ, fun _ _ => rfl⟩
  trans h1 h2 := ⟨h1.toCScalA.trans h2.toCScalA, fun q h => (h2.other q h).trans (h1.other q h)⟩

theorem updateSchedContext_onlyCkA (p : ObjRef) (f : SchedContext → SchedContext) :
    PresR (OnlyCkA p) (updateSchedContext (Z := Unit) p f) := by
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
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun q e => Function.update_of_ne e _ _⟩
    | _ => exact absurd h (Set.notMem_empty _)

macro "ocres" : tactic => `(tactic|
  repeat' (first
    | exact updateSchedContext_onlyCkA _ _
    | exact PresR.pure _
    | exact PresR.gets _
    | exact PresR.get
    | exact PresR.getsThe _
    | exact PresR.assertOpt _
    | exact PresR.assert _
    | exact PresR.fail
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | (refine PresR.modify _ (fun _ => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩))
    | dsimp only
    | split))

theorem refillUnblockCheck_onlyCkA (p : ObjRef) : PresR (OnlyCkA p) (refillUnblockCheck (Z := Unit) p) := by
  have go : PresR (OnlyCkA p) (getObject (Z := Unit) p) := by unfold getObject; ocres
  have gs : PresR (OnlyCkA p) (getSchedContext (Z := Unit) p) := by
    unfold getSchedContext; refine PresR.bind go (fun _ => ?_); ocres
  have gr : PresR (OnlyCkA p) (getRefills (Z := Unit) p) := by
    unfold getRefills; repeat' (first | exact gs | refine PresR.bind ?_ (fun _ => ?_) | exact PresR.pure _ | dsimp only)
  have gh : PresR (OnlyCkA p) (getRefillHead (Z := Unit) p) := by
    unfold getRefillHead; exact PresR.getsThe _
  have rr : PresR (OnlyCkA p) (getScRefillReady (Z := Unit) p) := by unfold getScRefillReady; ocres
  have rb : PresR (OnlyCkA p) (isRoundRobin (Z := Unit) p) := by
    unfold isRoundRobin; repeat' (first | exact gs | refine PresR.bind ?_ (fun _ => ?_) | exact PresR.pure _ | dsimp only)
  have up : ∀ f, PresR (OnlyCkA p) (updateRefillHd (Z := Unit) p f) := fun f => by
    unfold updateRefillHd; ocres
  have pop : PresR (OnlyCkA p) (refillPopHead (Z := Unit) p) := by
    unfold refillPopHead
    repeat' (first | exact gh | exact gr | exact gs | exact updateSchedContext_onlyCkA _ _ | refine PresR.bind ?_ (fun _ => ?_) | exact PresR.pure _ | exact PresR.assert _ | dsimp only)
  have mo : PresR (OnlyCkA p) (mergeOverlappingRefills (Z := Unit) p) := by
    unfold mergeOverlappingRefills
    exact PresR.bind pop fun _ => up _
  have lp : PresR (OnlyCkA p) (refillHeadOverlappingLoop (Z := Unit) p) := by
    unfold refillHeadOverlappingLoop; exact PresR.whileLoop (fun _ => mo) _
  unfold refillUnblockCheck
  repeat' (first
    | exact rb
    | exact rr
    | exact up _
    | exact lp
    | exact PresR.gets _
    | exact PresR.pure _
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | (refine PresR.modify _ (fun _ => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩))
    | dsimp only)

/-- The sporadic check of a restart keeps the cancel frame: it is guarded to an SC that is not the current one. -/
theorem ifSporadicAssert_ckA (o : Option ObjRef) :
    CPresA (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) o) := by
  unfold ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck
  cases o with
  | none => exact PresR.pure _
  | some p =>
    intro σ r hr
    simp only [NonDet.maybeM] at hr
    obtain ⟨⟨sc, σ1⟩, h1, hr⟩ := mem_bindA.1 hr
    have e1 : σ1 = σ := (getSchedContext_mem h1).1
    rw [e1] at hr
    dsimp only at hr
    rw [nd_gets_bindSc, nd_pure_bindSc] at hr
    try dsimp only at hr
    unfold NonDet.when at hr
    split at hr
    · split at hr
      · rename_i c
        have ne : p ≠ σ.curSc := c rfl
        have h := refillUnblockCheck_onlyCkA p σ r hr
        exact ⟨h.toCScalA, fun y k hy => by rw [h.other _ (Ne.symm ne)]; exact hy⟩
      · have : r = ((), σ) := hr
        rw [this]; exact PreO.refl _
    · have : r = ((), σ) := hr
      rw [this]; exact PreO.refl _

theorem setThreadState_ckA (t : ObjRef) (s : ThreadState) : CPresA (setThreadState (Z := Unit) t s) := by
  unfold setThreadState setThreadStateAct
  repeat' (first
    | exact threadSet_ckA _ _
    | exact getThreadState_ckA _
    | exact rescheduleRequired_ckA
    | exact setSchedulerAction_ckA _
    | exact PresR.gets _
    | exact PresR.pure _
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.ite' ?_ ?_
    | dsimp only
    | split)

theorem removeAndRestartBadged_ckA (t e : ObjRef) (b : Badge) :
    CPresA (removeAndRestartBadgedThread (Z := Unit) t e b) := by
  have dq : CPresA (tcbEpDequeue (Z := Unit) t e) := by
    unfold tcbEpDequeue
    refine PresR.bind (getEndpoint_ckA _) (fun _ => ?_)
    ckres
  have rs : CPresA (restartThreadIfNoFault (Z := Unit) t) := by
    unfold restartThreadIfNoFault
    refine PresR.bind (threadGet_ckA _ _) (fun _ => PresR.ite' ?_ (setThreadState_ckA _ _))
    exact PresR.bind (setThreadState_ckA _ _) fun _ => PresR.bind (getTcbObjRef_ckA _ _) fun _ =>
      PresR.bind (ifSporadicAssert_ckA _) fun _ => possibleSwitchTo_ckA _
  unfold removeAndRestartBadgedThread
  exact PresR.bind (getThreadState_ckA _) fun _ => PresR.when (PresR.bind dq fun _ => rs)

/-- `reschedule_required` leaves `chooseNewThread`. -/
theorem rescheduleRequired_chooseA {σ σ' : State Unit} (h : ((), σ') ∈ (rescheduleRequired (Z := Unit) σ).1) :
    σ'.schedulerAction = .chooseNewThread := by
  have set : ∀ s s' : State Unit, ((), s') ∈ (setSchedulerAction (Z := Unit) .chooseNewThread s).1 →
      s'.schedulerAction = .chooseNewThread := fun s s' h => by
    have e : ((), s') = ((), { s with schedulerAction := .chooseNewThread }) := h
    rw [(Prod.mk.inj e).2]
  unfold rescheduleRequired at h
  obtain ⟨⟨action, s1⟩, -, h⟩ := mem_bindA.1 h
  cases action with
  | switchThread t =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := mem_bindA.1 h
    obtain ⟨_, -, h⟩ := mem_bindA.1 h
    exact set _ _ h
  | resumeCurThread =>
    dsimp only at h
    exact set _ _ h
  | chooseNewThread =>
    dsimp only at h
    exact set _ _ h

theorem mapMx_presCK {α β : Type} (f : α → SMonad Unit β) (hf : ∀ x, CPresA (f x)) :
    ∀ l : List α, CPresA (NonDet.mapMx f l)
  | [] => by unfold NonDet.mapMx; exact PresR.pure _
  | x :: l => by
    unfold NonDet.mapMx
    exact PresR.bind (hf x) fun _ => mapMx_presCK f hf l

/-- **The badged cancel is a kept step or ends rescheduling** (module docstring). -/
theorem cancelBadgedSends_bodyA {p : ObjRef} {b : Badge} {σ σ' : State Unit}
    (h : ((), σ') ∈ (cancelBadgedSends (Z := Unit) p b σ).1) :
    σ' = σ ∨ CKeepA σ σ' ∧ σ'.schedulerAction = .chooseNewThread := by
  unfold cancelBadgedSends at h
  obtain ⟨⟨ep, σ1⟩, h1, h⟩ := mem_bindA.1 h
  have e1 : σ1 = σ := (getEndpoint_mem h1).2
  rw [e1] at h
  cases ep with
  | sendEP q =>
    refine Or.inr ?_
    obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 h
    have loop : CPresA (NonDet.mapMx (fun t => removeAndRestartBadgedThread (Z := Unit) t p b) q) := by
      exact mapMx_presCK _ (fun t => removeAndRestartBadged_ckA t p b) _
    have k1 : CKeepA σ σ2 := loop σ _ h2
    have k2 : CKeepA σ2 σ' := rescheduleRequired_ckA σ2 _ h3
    exact ⟨PreO.trans k1 k2, rescheduleRequired_chooseA h3⟩
  | idleEP => exact Or.inl (Prod.mk.inj h).2
  | recvEP q => exact Or.inl (Prod.mk.inj h).2

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}

/-- **The body-end facts after `Restart` and a badged cancel**, at a syscall entry. -/
theorem BodyOKA.ofCancel (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {p : ObjRef} {b : Badge}
    (h : ((), σ') ∈ (cancelBadgedSends (Z := Unit) p b (stUpdA σ σ.curThread x .restart)).1) : BodyOKA σ' m ∧ σ'.curThread = σ.curThread := by
  rcases cancelBadgedSends_bodyA h with rfl | ⟨K, act⟩
  · exact BodyOKA.ofRestart J hk rfl
  · obtain ⟨y, j, hy⟩ := J.curInv.sc
    have ne : σ.curSc ≠ σ.curThread := fun e => by rw [e, hk] at hy; cases hy
    have h1 : (stUpdA σ σ.curThread x .restart).kheap σ.curSc = some (.schedContext y j) := by
      simp only [stUpdA, setObjA, Function.update_of_ne ne]; exact hy
    have h2 : σ'.kheap σ.curSc = some (.schedContext y j) := K.sc y j h1
    refine ⟨BodyOKA.ofEntry J (Or.inr act) K.time (by rw [K.ms]; rfl) K.cur K.csc K.cons K.rel (fun y' k e => ?_)
      (fun e => by rw [act] at e; cases e), K.cur⟩
    rw [h2] at e
    obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj e)
    exact ⟨_, hy, rfl, rfl, rfl⟩

end

end

end Fl4ProofsA64.P3.Sched
