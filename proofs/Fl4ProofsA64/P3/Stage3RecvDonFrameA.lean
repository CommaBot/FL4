/-
P3 (aarch64, A64-P3 Stage 3, RecvPreA line): **`maybe_donate_sc` leaves an SC other than the notification's alone**.

`DKA p σ σ'`: the scalars of the budget frame (`BScalA`) and every SC other than the one at `p` is kept (TCB writes
and queue edits are allowed). Instances in the style of `P3/Stage3SigBudgetA` (`KPresBInst`): the writers are
`threadSet` and `updateSchedContext p`. `maybeDonateSc_keepScA`: the spec donate-and-resume keeps the heap entry of an
SC `c` that is not the SC of the notification (the `scTcb` of the current SC across a donating receive tail).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SigBudgetA
import Fl4ProofsA64.P3.Stage3WakeInvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Classical Fl4ProofsA64.P3

noncomputable section

/-- Scalars kept and every SC other than `p` kept. -/
structure DKA (p : ObjRef) (σ σ' : State Unit) : Prop extends BScalA σ σ' where
  other : ∀ q, q ≠ p → ∀ y n, σ.kheap q = some (.schedContext y n) → σ'.kheap q = σ.kheap q

instance (p : ObjRef) : PreO (DKA p) where
  refl σ := ⟨BScalA.refl σ, fun _ _ _ _ _ => rfl⟩
  trans h1 h2 := ⟨h1.toBScalA.trans h2.toBScalA, fun q hq y n h =>
    have e1 := h1.other q hq y n h
    (h2.other q hq y n (by rw [e1]; exact h)).trans e1⟩

theorem DKA.of_kheap {p : ObjRef} {σ σ' : State Unit} (s : BScalA σ σ') (hk : σ'.kheap = σ.kheap) : DKA p σ σ' :=
  ⟨s, fun q _ _ _ _ => by rw [hk]⟩

/-- One object replaced: not an SC, or the SC at `p`. -/
theorem DKA.upd {σ : State Unit} {p ptr : ObjRef} {o : KernelObject}
    (h : ptr ≠ p → ∀ y n, σ.kheap ptr ≠ some (.schedContext y n)) :
    DKA p σ { σ with kheap := Function.update σ.kheap ptr (some o) } := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩, fun q hq y n hs => ?_⟩
  by_cases e : ptr = q
  · subst e; exact absurd hs (h hq y n)
  · exact Function.update_of_ne (fun h => e h.symm) _ _

variable {p : ObjRef}

abbrev DKPres (p : ObjRef) {α : Type} (m : SMonad Unit α) : Prop := PresR (DKA p) m

class DKInst (p : ObjRef) {α : Type} (m : SMonad Unit α) : Prop where
  pres : DKPres p m


instance {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : DKInst p m]
    [hf : ∀ a, DKInst p (f a)] : DKInst p (m >>= f) :=
  ⟨PresR.bind hm.pres fun a => (hf a).pres⟩

instance {α : Type} (a : α) : DKInst p (pure a : SMonad Unit α) := ⟨PresR.pure a⟩

instance {α : Type} (f : State Unit → α) : DKInst p (NonDet.gets f : SMonad Unit α) := ⟨PresR.gets f⟩

instance : DKInst p (NonDet.get : SMonad Unit (State Unit)) := ⟨PresR.get⟩

instance {α : Type} (f : State Unit → Option α) : DKInst p (NonDet.getsThe f : SMonad Unit α) :=
  ⟨PresR.getsThe f⟩

instance {α : Type} (o : Option α) : DKInst p (NonDet.assertOpt o : SMonad Unit α) := ⟨PresR.assertOpt o⟩

instance (P : Prop) : DKInst p (NonDet.assert P : SMonad Unit Unit) := ⟨PresR.assert P⟩

instance {α : Type} : DKInst p (NonDet.fail : SMonad Unit α) := ⟨PresR.fail⟩

instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : DKInst p m] :
    DKInst p (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩

instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : DKInst p m] :
    DKInst p (@NonDet.unless (State Unit) P d m) := ⟨PresR.unless' h.pres⟩

instance {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : DKInst p a] [hb : DKInst p b] :
    DKInst p (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩

instance {β γ : Type} {f : γ → SMonad Unit β} [hf : ∀ a, DKInst p (f a)] (l : List γ) :
    DKInst p (NonDet.mapM f l) := ⟨PresR.mapM (fun a => (hf a).pres) l⟩

instance {α : Type} {C : α → State Unit → Prop} {B : α → SMonad Unit α} [hB : ∀ a, DKInst p (B a)] (r : α) :
    DKInst p (NonDet.whileLoop C B r) := ⟨PresR.whileLoop (fun a => (hB a).pres) r⟩

instance {α : Type} (S : Set α × Prop) : DKInst p (NonDet.selectF S : SMonad Unit α) := ⟨PresR.selectF S⟩

instance {α : Type} {f : α → SMonad Unit Unit} [hf : ∀ a, DKInst p (f a)] (o : Option α) :
    DKInst p (NonDet.maybeM f o) := by
  cases o
  · exact ⟨PresR.pure _⟩
  · exact hf _


/-- A state modification that keeps the heap and the scalars. -/
theorem DKPres.modify_fix (f : State Unit → State Unit) (s : ∀ σ, BScalA σ (f σ))
    (hk : ∀ σ, (f σ).kheap = σ.kheap) : DKPres p (NonDet.modify f : SMonad Unit Unit) :=
  PresR.modify f fun σ => DKA.of_kheap (s σ) (hk σ)

theorem threadSet_dkA (f : Tcb → Tcb) (t : ObjRef) : DKPres p (threadSet (Z := Unit) f t) := by
  intro σ r hr
  obtain ⟨x, hx, e⟩ := threadSet_spec hr
  rw [e]
  exact DKA.upd (fun _ y n h => by rw [hx] at h; cases h)

theorem updateSchedContext_dkA (f : SchedContext → SchedContext) : DKPres p (updateSchedContext (Z := Unit) p f) := by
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
      exact DKA.upd (fun h => absurd rfl h)
    | _ => exact absurd h (Set.notMem_empty _)

theorem setSchedulerAction_dkA (a : SchedulerAction) (h : a ≠ .resumeCurThread) :
    DKPres p (setSchedulerAction (Z := Unit) a) := by
  unfold setSchedulerAction
  exact PresR.modify _ fun σ => DKA.of_kheap ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun e => absurd e h⟩ rfl

macro "dkres" : tactic => `(tactic|
  repeat' (first
    | exact DKInst.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | (refine PresR.modify _ (fun _ => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩, fun _ _ _ _ _ => rfl⟩))
    | dsimp only
    | split))

instance : DKInst p (setSchedulerAction (Z := Unit) .chooseNewThread) :=
  ⟨setSchedulerAction_dkA _ (by intro e; cases e)⟩
instance (t : ObjRef) : DKInst p (setSchedulerAction (Z := Unit) (.switchThread t)) :=
  ⟨setSchedulerAction_dkA _ (by intro e; cases e)⟩
instance (f : Tcb → Tcb) (t : ObjRef) : DKInst p (threadSet (Z := Unit) f t) := ⟨threadSet_dkA f t⟩
instance (f : SchedContext → SchedContext) : DKInst p (updateSchedContext (Z := Unit) p f) :=
  ⟨updateSchedContext_dkA f⟩
instance {α : Type} (a : α) : DKInst p (NonDet.pure a : SMonad Unit α) := ⟨PresR.pure a⟩

/-! ## Readers and small writers -/

instance {α : Type} (f : Tcb → α) (t : ObjRef) : DKInst p (threadGet (Z := Unit) f t) :=
  ⟨by unfold threadGet; dkres⟩
instance (f : Tcb → Option ObjRef) (r : ObjRef) : DKInst p (getTcbObjRef (Z := Unit) f r) :=
  ⟨by unfold getTcbObjRef; dkres⟩
instance (r : ObjRef) : DKInst p (getThreadState (Z := Unit) r) := ⟨by unfold getThreadState; dkres⟩
instance (d : Domain) (pr : Priority) : DKInst p (getTcbQueue (Z := Unit) d pr) := ⟨by unfold getTcbQueue; dkres⟩
instance (d : Domain) (pr : Priority) (q : ReadyQueue) : DKInst p (setTcbQueue (Z := Unit) d pr q) :=
  ⟨by unfold setTcbQueue; dkres⟩
instance (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) : DKInst p (tcbSchedAction (Z := Unit) a t) :=
  ⟨by unfold tcbSchedAction; dkres⟩
instance (t : ObjRef) : DKInst p (tcbReleaseRemove (Z := Unit) t) := ⟨by unfold tcbReleaseRemove; dkres⟩

instance (c : ObjRef) : DKInst p (getObject (Z := Unit) c) := ⟨by unfold getObject; dkres⟩
instance (c : ObjRef) : DKInst p (getSchedContext (Z := Unit) c) := ⟨by unfold getSchedContext; dkres⟩
instance (f : SchedContext → Option ObjRef) (c : ObjRef) : DKInst p (getScObjRef (Z := Unit) f c) :=
  ⟨by unfold getScObjRef; dkres⟩
instance (c : ObjRef) : DKInst p (getRefills (Z := Unit) c) := ⟨by unfold getRefills; dkres⟩
instance (c : ObjRef) : DKInst p (getRefillHead (Z := Unit) c) := ⟨by unfold getRefillHead; dkres⟩
instance (c : ObjRef) : DKInst p (getRefillTail (Z := Unit) c) := ⟨by unfold getRefillTail; dkres⟩
instance (c : ObjRef) : DKInst p (getScRefillReady (Z := Unit) c) := ⟨by unfold getScRefillReady; dkres⟩
instance (c : ObjRef) (u : Ticks) : DKInst p (getScRefillSufficient (Z := Unit) c u) :=
  ⟨by unfold getScRefillSufficient; dkres⟩
instance (c : ObjRef) (u : Ticks) : DKInst p (fl4GetScRefillSufficient (Z := Unit) c u) :=
  ⟨by unfold fl4GetScRefillSufficient; dkres⟩
instance (c : ObjRef) : DKInst p (getScActive (Z := Unit) c) := ⟨by unfold getScActive; dkres⟩
instance (c : ObjRef) : DKInst p (isRoundRobin (Z := Unit) c) := ⟨by unfold isRoundRobin; dkres⟩

theorem setSimpleKo_dkA {α : Type} [Nonempty α] (C : α → KernelObject) [SimpleCtorA C] (ptr : ObjRef) (a : α) :
    DKPres p (setSimpleKo (Z := Unit) C ptr a) := by
  intro σ r hr
  obtain ⟨y, hk, hr2⟩ := setSimpleKo_memA C ptr a hr
  rw [hr2]
  exact DKA.upd (fun _ y' n e => by rw [hk] at e; exact SimpleCtorA.nosc y y' n (Option.some.inj e))
  
instance {α : Type} [Nonempty α] (C : α → KernelObject) [SimpleCtorA C] (ptr : ObjRef) (a : α) :
    DKInst p (setSimpleKo (Z := Unit) C ptr a) := ⟨setSimpleKo_dkA C ptr a⟩
instance {α : Type} [Nonempty α] (C : α → KernelObject) (ptr : ObjRef) :
    DKInst p (getSimpleKo (Z := Unit) C ptr) := ⟨by unfold getSimpleKo; dkres⟩
instance {α : Type} [Nonempty α] (C : α → KernelObject) (f : α → Option ObjRef) (ptr : ObjRef) :
    DKInst p (getSkObjRef (Z := Unit) C f ptr) := ⟨by unfold getSkObjRef; dkres⟩
instance {α : Type} [Nonempty α] (C : α → KernelObject) [SimpleCtorA C]
    (f : (Option ObjRef → Option ObjRef) → α → α) (ref : ObjRef) (new : Option ObjRef) :
    DKInst p (updateSkObjRef (Z := Unit) C f ref new) := ⟨by unfold updateSkObjRef; dkres⟩

/-! ## Scheduler queues -/

instance : DKInst p (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; dkres⟩
instance (t : ObjRef) : DKInst p (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; dkres⟩



/-! ## Queue operations -/

instance {α β : Type} [Nonempty β] (t : α) (ts : List α) (f : α → RMonad Unit β) (R : β → β → Prop) :
    DKInst p (orderedInsert (Z := Unit) t ts f R) := ⟨by unfold orderedInsert; dkres⟩
instance (t : ObjRef) (qs : List ObjRef) : DKInst p (tcbAppend (Z := Unit) t qs) := ⟨by unfold tcbAppend; dkres⟩
instance (t e : ObjRef) : DKInst p (tcbEpDequeue (Z := Unit) t e) := ⟨by unfold tcbEpDequeue; dkres⟩
instance (t e : ObjRef) : DKInst p (tcbNtfnDequeue (Z := Unit) t e) := ⟨by unfold tcbNtfnDequeue; dkres⟩
instance (t e : ObjRef) (b : Bool) : DKInst p (tcbEpAppend (Z := Unit) t e b) := ⟨by unfold tcbEpAppend; dkres⟩
instance (t e : ObjRef) : DKInst p (tcbNtfnAppend (Z := Unit) t e) := ⟨by unfold tcbNtfnAppend; dkres⟩

/-! ## Scheduling-context donation and replies -/

instance (t : ObjRef) : DKInst p (tcbReleaseEnqueue (Z := Unit) t) := ⟨by unfold tcbReleaseEnqueue; dkres⟩
instance : DKInst p (postpone (Z := Unit) p) := ⟨by unfold postpone; dkres⟩
instance : DKInst p (schedContextResume (Z := Unit) p) := ⟨by unfold schedContextResume; dkres⟩
instance (t : ObjRef) : DKInst p (testReschedule (Z := Unit) t) := ⟨by unfold testReschedule; dkres⟩

instance (t : ObjRef) : DKInst p (schedContextDonate (Z := Unit) p t) :=
  ⟨by unfold schedContextDonate; dkres⟩

/-- **`maybe_donate_sc` keeps the heap entry of an SC that is not the notification's SC.** -/
theorem maybeDonateSc_keepScA (t np c : ObjRef) {σ : State Unit} {y : Notification}
    (hkn : σ.kheap np = some (.notification y)) (hne : ∀ q, y.ntfnSc = some q → q ≠ c) {y0 : SchedContext} {n0 : Nat}
    (hc : σ.kheap c = some (.schedContext y0 n0)) {r : Unit × State Unit}
    (hr : r ∈ (maybeDonateSc (Z := Unit) t np σ).1) : BScalA σ r.2 ∧ r.2.kheap c = σ.kheap c := by
  unfold maybeDonateSc at hr
  obtain ⟨scOpt, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have refl : r = ((), σ) → BScalA σ r.2 ∧ r.2.kheap c = σ.kheap c := fun e => by rw [e]; exact ⟨BScalA.refl σ, rfl⟩
  unfold NonDet.when at hr
  split_ifs at hr with h0
  · obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
    rw [getNtfnObjRef_eqA hkn] at hu
    have hu2 : u = (y.ntfnSc, σ) := hu
    subst hu2
    dsimp only at hr
    rcases e : y.ntfnSc with _ | scPtr
    · rw [e] at hr
      exact refl hr
    · rw [e] at hr
      have hp := hne scPtr e
      simp only [NonDet.maybeM] at hr
      have hgs : PresR (@Eq (State Unit)) (getScObjRef (Z := Unit) SchedContext.scTcb scPtr) := by
        unfold getScObjRef
        refine PresR.bind (getSchedContext_eqPres scPtr) (fun _ => ?_)
        eqpres
      obtain ⟨fo, hfo, hr⟩ := eqPres_mem hgs hr
      split_ifs at hr with h1
      · obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
        have D1 := (inferInstance : DKInst scPtr (schedContextDonate (Z := Unit) scPtr t)).pres σ u hu
        have D2 := (inferInstance : DKInst scPtr (schedContextResume (Z := Unit) scPtr)).pres u.2 r hr
        have e1 := D1.other c (Ne.symm hp) y0 n0 hc
        exact ⟨D1.toBScalA.trans D2.toBScalA, (D2.other c (Ne.symm hp) y0 n0 (by rw [e1]; exact hc)).trans e1⟩
      · exact refl hr
  · exact refl hr

end

end Fl4ProofsA64.P3.Sched
