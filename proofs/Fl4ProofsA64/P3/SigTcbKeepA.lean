/-
P3 (aarch64, delete hooks W3, contract §45 step 1, executor 18): **the TCB / endpoint / reply keep of
`cancel_all_signals`' steps**. `NtfnTcbKeepA σ σ'` is the second spec relation of the finaliser steps, beside
`NtfnSpecKeepA` (`P3/DelNtfnFrameA`, unchanged): endpoint and reply objects are equal, user memory is equal, and
every TCB keeps its arch, fault, bound notification and priority, with its state equal or going
`blockedOnNotification _` → `restart`. It is what `EpStateRel` reads of the spec (`P3/DelNtfnEpA`).

The spec's restart tail and `rescheduleRequired` change only sched-context objects (`ScOnlyA`), proved by a copy of
the `NKInst` calculus of `P3/SigKeepA`. No named premise; new module.
-/
import Fl4ProofsA64.P3.SigKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4SpecA64

/-- What a finaliser step keeps of one TCB. -/
def TcbKeepNA (x y : Tcb) : Prop :=
  y.tcbArch = x.tcbArch ∧ y.tcbFault = x.tcbFault ∧ y.tcbBoundNotification = x.tcbBoundNotification ∧
    y.tcbPriority = x.tcbPriority ∧
    (y.tcbState = x.tcbState ∨ (∃ n, x.tcbState = .blockedOnNotification n) ∧ y.tcbState = .restart)

theorem TcbKeepNA.refl (x : Tcb) : TcbKeepNA x x := ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩

theorem TcbKeepNA.trans {x y z : Tcb} (h1 : TcbKeepNA x y) (h2 : TcbKeepNA y z) : TcbKeepNA x z := by
  obtain ⟨a1, b1, c1, d1, e1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2⟩ := h2
  refine ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, ?_⟩
  rcases e1 with e1 | ⟨⟨n, hn⟩, e1⟩ <;> rcases e2 with e2 | ⟨⟨m, hm⟩, e2⟩
  · exact Or.inl (e2.trans e1)
  · exact Or.inr ⟨⟨m, e1.symm.trans hm⟩, e2⟩
  · exact Or.inr ⟨⟨n, hn⟩, e2.trans e1⟩
  · rw [e1] at hm; cases hm

/-- The second spec relation of the finaliser steps (module docstring). -/
structure NtfnTcbKeepA (σ σ' : State Unit) : Prop where
  ep : ∀ p x, σ.kheap p = some (.endpoint x) → σ'.kheap p = some (.endpoint x)
  reply : ∀ p x, σ.kheap p = some (.reply x) → σ'.kheap p = some (.reply x)
  tcb : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ TcbKeepNA x y
  um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory

theorem NtfnTcbKeepA.refl (σ : State Unit) : NtfnTcbKeepA σ σ :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ x h => ⟨x, h, TcbKeepNA.refl x⟩, rfl⟩

theorem NtfnTcbKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : NtfnTcbKeepA σ1 σ2) (h2 : NtfnTcbKeepA σ2 σ3) :
    NtfnTcbKeepA σ1 σ3 :=
  ⟨fun p x h => h2.ep p x (h1.ep p x h), fun p x h => h2.reply p x (h1.reply p x h),
    fun p x h => by
      obtain ⟨y, hy, k1⟩ := h1.tcb p x h
      obtain ⟨z, hz, k2⟩ := h2.tcb p y hy
      exact ⟨z, hz, k1.trans k2⟩,
    h2.um.trans h1.um⟩

/-- One notification replaced. -/
theorem NtfnTcbKeepA.of_ntfn {σ σ' : State Unit} {q : ObjRef} {o : Notification} {o' : KernelObject}
    (hq : σ.kheap q = some (.notification o)) (h : σ'.kheap = Function.update σ.kheap q (some o'))
    (hum : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) : NtfnTcbKeepA σ σ' := by
  have ne : ∀ p k, σ.kheap p = some k → (∀ z, k ≠ .notification z) → σ'.kheap p = some k := fun p k hp hk => by
    have : p ≠ q := fun e => by rw [e, hq] at hp; injection hp with hp; exact hk o hp.symm
    rw [h, Function.update_of_ne this, hp]
  exact ⟨fun p x hp => ne p _ hp (fun _ e => by cases e), fun p x hp => ne p _ hp (fun _ e => by cases e),
    fun p x hp => ⟨x, ne p _ hp (fun _ e => by cases e), TcbKeepNA.refl x⟩, hum⟩

/-- One TCB replaced. -/
theorem NtfnTcbKeepA.of_tcb {σ σ' : State Unit} {q : ObjRef} {x y : Tcb} (hq : σ.kheap q = some (.tcb x))
    (h : σ'.kheap = Function.update σ.kheap q (some (.tcb y))) (k : TcbKeepNA x y)
    (hum : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) : NtfnTcbKeepA σ σ' := by
  have ne : ∀ p k, σ.kheap p = some k → (∀ z, k ≠ .tcb z) → σ'.kheap p = some k := fun p k hp hk => by
    have : p ≠ q := fun e => by rw [e, hq] at hp; injection hp with hp; exact hk x hp.symm
    rw [h, Function.update_of_ne this, hp]
  refine ⟨fun p x hp => ne p _ hp (fun _ e => by cases e), fun p x hp => ne p _ hp (fun _ e => by cases e),
    fun p z hp => ?_, hum⟩
  by_cases e : p = q
  · subst e
    rw [hq] at hp; cases hp
    exact ⟨y, by rw [h, Function.update_self], k⟩
  · exact ⟨z, by rw [h, Function.update_of_ne e, hp], TcbKeepNA.refl z⟩

/-- Only sched-context objects change; user memory is kept. -/
def ScOnlyA (σ σ' : State Unit) : Prop :=
  (∀ p o, σ.kheap p = some o → (∀ sc n, o ≠ .schedContext sc n) → σ'.kheap p = some o) ∧
    σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory

theorem ScOnlyA.refl (σ : State Unit) : ScOnlyA σ σ := ⟨fun _ _ h _ => h, rfl⟩

theorem ScOnlyA.trans {σ1 σ2 σ3 : State Unit} (h1 : ScOnlyA σ1 σ2) (h2 : ScOnlyA σ2 σ3) : ScOnlyA σ1 σ3 :=
  ⟨fun p o h ho => h2.1 p o (h1.1 p o h ho) ho, h2.2.trans h1.2⟩

theorem NtfnTcbKeepA.of_scOnly {σ σ' : State Unit} (h : ScOnlyA σ σ') : NtfnTcbKeepA σ σ' :=
  ⟨fun p x hp => h.1 p _ hp (fun _ _ e => by cases e), fun p x hp => h.1 p _ hp (fun _ _ e => by cases e),
    fun p x hp => ⟨x, h.1 p _ hp (fun _ _ e => by cases e), TcbKeepNA.refl x⟩, h.2⟩

end Fl4ProofsA64.P3

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp

noncomputable section

instance : PreO ScOnlyA := ⟨fun σ => ScOnlyA.refl σ, fun h1 h2 => ScOnlyA.trans h1 h2⟩

/-- Preservation of `ScOnlyA` by a spec computation. -/
abbrev TKPresA {α : Type} (m : SMonad Unit α) : Prop := PresR ScOnlyA m

class TKInst {α : Type} (m : SMonad Unit α) : Prop where
  pres : TKPresA m

instance {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : TKInst m]
    [hf : ∀ a, TKInst (f a)] : TKInst (m >>= f) :=
  ⟨PresR.bind hm.pres fun a => (hf a).pres⟩

instance {α : Type} (a : α) : TKInst (pure a : SMonad Unit α) := ⟨PresR.pure a⟩

instance {α : Type} (f : State Unit → α) : TKInst (NonDet.gets f : SMonad Unit α) := ⟨PresR.gets f⟩

instance : TKInst (NonDet.get : SMonad Unit (State Unit)) := ⟨PresR.get⟩

instance {α : Type} (f : State Unit → Option α) : TKInst (NonDet.getsThe f : SMonad Unit α) :=
  ⟨PresR.getsThe f⟩

instance {α : Type} (o : Option α) : TKInst (NonDet.assertOpt o : SMonad Unit α) := ⟨PresR.assertOpt o⟩

instance (P : Prop) : TKInst (NonDet.assert P : SMonad Unit Unit) := ⟨PresR.assert P⟩

instance {α : Type} : TKInst (NonDet.fail : SMonad Unit α) := ⟨PresR.fail⟩

instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : TKInst m] :
    TKInst (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩

instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : TKInst m] :
    TKInst (@NonDet.unless (State Unit) P d m) := ⟨PresR.unless' h.pres⟩

instance {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : TKInst a] [hb : TKInst b] :
    TKInst (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩

instance {β γ : Type} {f : γ → SMonad Unit β} [hf : ∀ a, TKInst (f a)] (l : List γ) :
    TKInst (NonDet.mapM f l) := ⟨PresR.mapM (fun a => (hf a).pres) l⟩

instance {α : Type} {C : α → State Unit → Prop} {B : α → SMonad Unit α} [hB : ∀ a, TKInst (B a)] (r : α) :
    TKInst (NonDet.whileLoop C B r) := ⟨PresR.whileLoop (fun a => (hB a).pres) r⟩

instance {α : Type} (S : Set α × Prop) : TKInst (NonDet.selectF S : SMonad Unit α) := ⟨PresR.selectF S⟩

instance {α : Type} {f : α → SMonad Unit Unit} [hf : ∀ a, TKInst (f a)] (o : Option α) :
    TKInst (NonDet.maybeM f o) := by
  cases o
  · exact ⟨PresR.pure _⟩
  · exact hf _

/-- A state modification that keeps the heap and the machine state. -/
theorem TKPresA.modify_fix (f : State Unit → State Unit) (hk : ∀ σ, (f σ).kheap = σ.kheap)
    (hm : ∀ σ, (f σ).machineState.underlyingMemory = σ.machineState.underlyingMemory) :
    TKPresA (NonDet.modify f : SMonad Unit Unit) :=
  PresR.modify f fun σ => ⟨fun p o h _ => by rw [hk]; exact h, hm σ⟩

macro "tkpres" : tactic => `(tactic|
  repeat' (first
    | exact TKInst.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | (refine TKPresA.modify_fix _ (fun _ => rfl) (fun _ => rfl))
    | dsimp only
    | split))

theorem updateSchedContext_tkA (f : SchedContext → SchedContext) (p : ObjRef) :
    TKPresA (updateSchedContext (Z := Unit) p f) := by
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
      refine ⟨fun q o hq ho => ?_, rfl⟩
      have : q ≠ p := fun e => by rw [e, hk] at hq; injection hq with hq; exact ho sc n hq.symm
      exact (Function.update_of_ne this _ _).trans hq
    | _ => exact absurd h (Set.notMem_empty _)

instance (p : ObjRef) (f : SchedContext → SchedContext) : TKInst (updateSchedContext (Z := Unit) p f) :=
  ⟨updateSchedContext_tkA f p⟩

/-! ## Readers and small writers -/

instance {α : Type} (f : Tcb → α) (t : ObjRef) : TKInst (threadGet (Z := Unit) f t) :=
  ⟨by unfold threadGet; tkpres⟩
instance (f : Tcb → Option ObjRef) (r : ObjRef) : TKInst (getTcbObjRef (Z := Unit) f r) :=
  ⟨by unfold getTcbObjRef; tkpres⟩
instance (r : ObjRef) : TKInst (getThreadState (Z := Unit) r) := ⟨by unfold getThreadState; tkpres⟩
instance (d : Domain) (p : Priority) : TKInst (getTcbQueue (Z := Unit) d p) := ⟨by unfold getTcbQueue; tkpres⟩
instance (d : Domain) (p : Priority) (q : ReadyQueue) : TKInst (setTcbQueue (Z := Unit) d p q) :=
  ⟨by unfold setTcbQueue; tkpres⟩
instance (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) : TKInst (tcbSchedAction (Z := Unit) a t) :=
  ⟨by unfold tcbSchedAction; tkpres⟩
instance (a : SchedulerAction) : TKInst (setSchedulerAction (Z := Unit) a) :=
  ⟨by unfold setSchedulerAction; tkpres⟩
instance (t : ObjRef) : TKInst (tcbReleaseRemove (Z := Unit) t) := ⟨by unfold tcbReleaseRemove; tkpres⟩

instance (p : ObjRef) : TKInst (getObject (Z := Unit) p) := ⟨by unfold getObject; tkpres⟩
instance (p : ObjRef) : TKInst (getSchedContext (Z := Unit) p) := ⟨by unfold getSchedContext; tkpres⟩
instance (f : SchedContext → Option ObjRef) (p : ObjRef) : TKInst (getScObjRef (Z := Unit) f p) :=
  ⟨by unfold getScObjRef; tkpres⟩
instance (p : ObjRef) : TKInst (getRefills (Z := Unit) p) := ⟨by unfold getRefills; tkpres⟩
instance (p : ObjRef) : TKInst (getRefillHead (Z := Unit) p) := ⟨by unfold getRefillHead; tkpres⟩
instance (p : ObjRef) : TKInst (getRefillTail (Z := Unit) p) := ⟨by unfold getRefillTail; tkpres⟩
instance (p : ObjRef) : TKInst (getScRefillReady (Z := Unit) p) := ⟨by unfold getScRefillReady; tkpres⟩
instance (p : ObjRef) (u : Ticks) : TKInst (getScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold getScRefillSufficient; tkpres⟩
instance (p : ObjRef) (u : Ticks) : TKInst (fl4GetScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold fl4GetScRefillSufficient; tkpres⟩
instance (p : ObjRef) : TKInst (getScActive (Z := Unit) p) := ⟨by unfold getScActive; tkpres⟩
instance (p : ObjRef) : TKInst (isRoundRobin (Z := Unit) p) := ⟨by unfold isRoundRobin; tkpres⟩

/-! ## Scheduler queues -/

instance : TKInst (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; tkpres⟩
instance (t : ObjRef) : TKInst (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; tkpres⟩


/-! ### Refills -/

instance (p : ObjRef) (f : Refill → Refill) : TKInst (updateRefillHd (Z := Unit) p f) :=
  ⟨by unfold updateRefillHd; tkpres⟩
instance (p : ObjRef) (f : Refill → Refill) : TKInst (updateRefillTl (Z := Unit) p f) :=
  ⟨by unfold updateRefillTl; tkpres⟩
instance (p : ObjRef) (r : Refill) : TKInst (refillAddTail (Z := Unit) p r) := ⟨by unfold refillAddTail; tkpres⟩
instance (p : ObjRef) : TKInst (refillPopHead (Z := Unit) p) := ⟨by unfold refillPopHead; tkpres⟩
instance (p : ObjRef) : TKInst (refillSize (Z := Unit) p) := ⟨by unfold refillSize; tkpres⟩
instance (p : ObjRef) : TKInst (refillSingle (Z := Unit) p) := ⟨by unfold refillSingle; tkpres⟩
instance (p : ObjRef) : TKInst (refillFull (Z := Unit) p) := ⟨by unfold refillFull; tkpres⟩
instance (p : ObjRef) (r : Refill) : TKInst (scheduleUsed (Z := Unit) p r) := ⟨by unfold scheduleUsed; tkpres⟩
instance (p : ObjRef) : TKInst (mergeOverlappingRefills (Z := Unit) p) := ⟨by unfold mergeOverlappingRefills; tkpres⟩
instance (p : ObjRef) : TKInst (refillHeadOverlappingLoop (Z := Unit) p) :=
  ⟨by unfold refillHeadOverlappingLoop; tkpres⟩
instance (p : ObjRef) : TKInst (refillUnblockCheck (Z := Unit) p) := ⟨by unfold refillUnblockCheck; tkpres⟩
instance (o : Option ObjRef) (a b : Option Bool) : TKInst (ifCondRefillUnblockCheck (Z := Unit) o a b) :=
  ⟨by unfold ifCondRefillUnblockCheck; tkpres⟩
instance (p : ObjRef) : TKInst (mergeNonoverlappingHeadRefill (Z := Unit) p) :=
  ⟨by unfold mergeNonoverlappingHeadRefill; tkpres⟩
instance (m : Ticks) (p : ObjRef) : TKInst (headInsufficientLoopWith (Z := Unit) m p) :=
  ⟨by unfold headInsufficientLoopWith; tkpres⟩
instance (p : ObjRef) (u : Ticks) : TKInst (chargeEntireHeadRefill (Z := Unit) p u) :=
  ⟨by unfold chargeEntireHeadRefill; tkpres⟩
instance (l : Ticks) (p : ObjRef) (u : Ticks) : TKInst (handleOverrunWith (Z := Unit) l p u) :=
  ⟨by unfold handleOverrunWith; tkpres⟩
instance (l m u : Ticks) : TKInst (refillBudgetCheckWith (Z := Unit) l m u) :=
  ⟨by unfold refillBudgetCheckWith; tkpres⟩
instance (u : Ticks) : TKInst (fl4RefillBudgetCheck (Z := Unit) u) := ⟨by unfold fl4RefillBudgetCheck; tkpres⟩
instance (u : Ticks) : TKInst (refillBudgetCheckRoundRobin (Z := Unit) u) :=
  ⟨by unfold refillBudgetCheckRoundRobin; tkpres⟩


instance (t : ObjRef) : TKInst (setThreadStateAct (Z := Unit) t) := ⟨by unfold setThreadStateAct; tkpres⟩
instance : TKInst (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; tkpres⟩
instance (t : ObjRef) : TKInst (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; tkpres⟩

/-- **`rescheduleRequired` changes only sched contexts.** -/
theorem rescheduleRequired_tkA : TKPresA (rescheduleRequired (Z := Unit)) := TKInst.pres

/-- **The spec's restart tail changes only sched contexts.** -/
theorem specRestartTail_tkA (t : ObjRef) : TKPresA (specRestartTail t) := by
  unfold specRestartTail; tkpres

end

end Fl4ProofsA64.P3.Sched
