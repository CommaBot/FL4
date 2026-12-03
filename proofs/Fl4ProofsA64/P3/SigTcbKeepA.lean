/-
P3 (aarch64, delete hooks W3, contract §45 step 1, executor 18): **the TCB / endpoint / reply keep of
`cancel_all_signals`' steps**. `NtfnTcbKeepA σ σ'` is the second spec relation of the finaliser steps, beside
`NtfnSpecKeepA` (`P3/DelNtfnFrameA`, unchanged): endpoint and reply objects are equal, user memory is equal, and
every TCB keeps its arch, fault, bound notification, priority and IPC buffer fields, with its state equal or going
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
    y.tcbPriority = x.tcbPriority ∧ y.tcbIpcframe = x.tcbIpcframe ∧ y.tcbIpcBuffer = x.tcbIpcBuffer ∧
    (y.tcbState = x.tcbState ∨ (∃ n, x.tcbState = .blockedOnNotification n) ∧ y.tcbState = .restart)

theorem TcbKeepNA.refl (x : Tcb) : TcbKeepNA x x := ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩

theorem TcbKeepNA.trans {x y z : Tcb} (h1 : TcbKeepNA x y) (h2 : TcbKeepNA y z) : TcbKeepNA x z := by
  obtain ⟨a1, b1, c1, d1, f1, g1, e1⟩ := h1
  obtain ⟨a2, b2, c2, d2, f2, g2, e2⟩ := h2
  refine ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, f2.trans f1, g2.trans g1, ?_⟩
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
abbrev TcKPresA {α : Type} (m : SMonad Unit α) : Prop := PresR ScOnlyA m

class TcKInst {α : Type} (m : SMonad Unit α) : Prop where
  pres : TcKPresA m

instance {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : TcKInst m]
    [hf : ∀ a, TcKInst (f a)] : TcKInst (m >>= f) :=
  ⟨PresR.bind hm.pres fun a => (hf a).pres⟩

instance {α : Type} (a : α) : TcKInst (pure a : SMonad Unit α) := ⟨PresR.pure a⟩

instance {α : Type} (f : State Unit → α) : TcKInst (NonDet.gets f : SMonad Unit α) := ⟨PresR.gets f⟩

instance : TcKInst (NonDet.get : SMonad Unit (State Unit)) := ⟨PresR.get⟩

instance {α : Type} (f : State Unit → Option α) : TcKInst (NonDet.getsThe f : SMonad Unit α) :=
  ⟨PresR.getsThe f⟩

instance {α : Type} (o : Option α) : TcKInst (NonDet.assertOpt o : SMonad Unit α) := ⟨PresR.assertOpt o⟩

instance (P : Prop) : TcKInst (NonDet.assert P : SMonad Unit Unit) := ⟨PresR.assert P⟩

instance {α : Type} : TcKInst (NonDet.fail : SMonad Unit α) := ⟨PresR.fail⟩

instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : TcKInst m] :
    TcKInst (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩

instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : TcKInst m] :
    TcKInst (@NonDet.unless (State Unit) P d m) := ⟨PresR.unless' h.pres⟩

instance {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : TcKInst a] [hb : TcKInst b] :
    TcKInst (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩

instance {β γ : Type} {f : γ → SMonad Unit β} [hf : ∀ a, TcKInst (f a)] (l : List γ) :
    TcKInst (NonDet.mapM f l) := ⟨PresR.mapM (fun a => (hf a).pres) l⟩

instance {α : Type} {C : α → State Unit → Prop} {B : α → SMonad Unit α} [hB : ∀ a, TcKInst (B a)] (r : α) :
    TcKInst (NonDet.whileLoop C B r) := ⟨PresR.whileLoop (fun a => (hB a).pres) r⟩

instance {α : Type} (S : Set α × Prop) : TcKInst (NonDet.selectF S : SMonad Unit α) := ⟨PresR.selectF S⟩

instance {α : Type} {f : α → SMonad Unit Unit} [hf : ∀ a, TcKInst (f a)] (o : Option α) :
    TcKInst (NonDet.maybeM f o) := by
  cases o
  · exact ⟨PresR.pure _⟩
  · exact hf _

/-- A state modification that keeps the heap and the machine state. -/
theorem TcKPresA.modify_fix (f : State Unit → State Unit) (hk : ∀ σ, (f σ).kheap = σ.kheap)
    (hm : ∀ σ, (f σ).machineState.underlyingMemory = σ.machineState.underlyingMemory) :
    TcKPresA (NonDet.modify f : SMonad Unit Unit) :=
  PresR.modify f fun σ => ⟨fun p o h _ => by rw [hk]; exact h, hm σ⟩

macro "tckpres" : tactic => `(tactic|
  repeat' (first
    | exact TcKInst.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | (refine TcKPresA.modify_fix _ (fun _ => rfl) (fun _ => rfl))
    | dsimp only
    | split))

theorem updateSchedContext_tkA (f : SchedContext → SchedContext) (p : ObjRef) :
    TcKPresA (updateSchedContext (Z := Unit) p f) := by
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

instance (p : ObjRef) (f : SchedContext → SchedContext) : TcKInst (updateSchedContext (Z := Unit) p f) :=
  ⟨updateSchedContext_tkA f p⟩

/-! ## Readers and small writers -/

instance {α : Type} (f : Tcb → α) (t : ObjRef) : TcKInst (threadGet (Z := Unit) f t) :=
  ⟨by unfold threadGet; tckpres⟩
instance (f : Tcb → Option ObjRef) (r : ObjRef) : TcKInst (getTcbObjRef (Z := Unit) f r) :=
  ⟨by unfold getTcbObjRef; tckpres⟩
instance (r : ObjRef) : TcKInst (getThreadState (Z := Unit) r) := ⟨by unfold getThreadState; tckpres⟩
instance (d : Domain) (p : Priority) : TcKInst (getTcbQueue (Z := Unit) d p) := ⟨by unfold getTcbQueue; tckpres⟩
instance (d : Domain) (p : Priority) (q : ReadyQueue) : TcKInst (setTcbQueue (Z := Unit) d p q) :=
  ⟨by unfold setTcbQueue; tckpres⟩
instance (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) : TcKInst (tcbSchedAction (Z := Unit) a t) :=
  ⟨by unfold tcbSchedAction; tckpres⟩
instance (a : SchedulerAction) : TcKInst (setSchedulerAction (Z := Unit) a) :=
  ⟨by unfold setSchedulerAction; tckpres⟩
instance (t : ObjRef) : TcKInst (tcbReleaseRemove (Z := Unit) t) := ⟨by unfold tcbReleaseRemove; tckpres⟩

instance (p : ObjRef) : TcKInst (getObject (Z := Unit) p) := ⟨by unfold getObject; tckpres⟩
instance (p : ObjRef) : TcKInst (getSchedContext (Z := Unit) p) := ⟨by unfold getSchedContext; tckpres⟩
instance (f : SchedContext → Option ObjRef) (p : ObjRef) : TcKInst (getScObjRef (Z := Unit) f p) :=
  ⟨by unfold getScObjRef; tckpres⟩
instance (p : ObjRef) : TcKInst (getRefills (Z := Unit) p) := ⟨by unfold getRefills; tckpres⟩
instance (p : ObjRef) : TcKInst (getRefillHead (Z := Unit) p) := ⟨by unfold getRefillHead; tckpres⟩
instance (p : ObjRef) : TcKInst (getRefillTail (Z := Unit) p) := ⟨by unfold getRefillTail; tckpres⟩
instance (p : ObjRef) : TcKInst (getScRefillReady (Z := Unit) p) := ⟨by unfold getScRefillReady; tckpres⟩
instance (p : ObjRef) (u : Ticks) : TcKInst (getScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold getScRefillSufficient; tckpres⟩
instance (p : ObjRef) (u : Ticks) : TcKInst (fl4GetScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold fl4GetScRefillSufficient; tckpres⟩
instance (p : ObjRef) : TcKInst (getScActive (Z := Unit) p) := ⟨by unfold getScActive; tckpres⟩
instance (p : ObjRef) : TcKInst (isRoundRobin (Z := Unit) p) := ⟨by unfold isRoundRobin; tckpres⟩

/-! ## Scheduler queues -/

instance : TcKInst (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; tckpres⟩
instance (t : ObjRef) : TcKInst (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; tckpres⟩


/-! ### Refills -/

instance (p : ObjRef) (f : Refill → Refill) : TcKInst (updateRefillHd (Z := Unit) p f) :=
  ⟨by unfold updateRefillHd; tckpres⟩
instance (p : ObjRef) (f : Refill → Refill) : TcKInst (updateRefillTl (Z := Unit) p f) :=
  ⟨by unfold updateRefillTl; tckpres⟩
instance (p : ObjRef) (r : Refill) : TcKInst (refillAddTail (Z := Unit) p r) := ⟨by unfold refillAddTail; tckpres⟩
instance (p : ObjRef) : TcKInst (refillPopHead (Z := Unit) p) := ⟨by unfold refillPopHead; tckpres⟩
instance (p : ObjRef) : TcKInst (refillSize (Z := Unit) p) := ⟨by unfold refillSize; tckpres⟩
instance (p : ObjRef) : TcKInst (refillSingle (Z := Unit) p) := ⟨by unfold refillSingle; tckpres⟩
instance (p : ObjRef) : TcKInst (refillFull (Z := Unit) p) := ⟨by unfold refillFull; tckpres⟩
instance (p : ObjRef) (r : Refill) : TcKInst (scheduleUsed (Z := Unit) p r) := ⟨by unfold scheduleUsed; tckpres⟩
instance (p : ObjRef) : TcKInst (mergeOverlappingRefills (Z := Unit) p) := ⟨by unfold mergeOverlappingRefills; tckpres⟩
instance (p : ObjRef) : TcKInst (refillHeadOverlappingLoop (Z := Unit) p) :=
  ⟨by unfold refillHeadOverlappingLoop; tckpres⟩
instance (p : ObjRef) : TcKInst (refillUnblockCheck (Z := Unit) p) := ⟨by unfold refillUnblockCheck; tckpres⟩
instance (o : Option ObjRef) (a b : Option Bool) : TcKInst (ifCondRefillUnblockCheck (Z := Unit) o a b) :=
  ⟨by unfold ifCondRefillUnblockCheck; tckpres⟩
instance (p : ObjRef) : TcKInst (mergeNonoverlappingHeadRefill (Z := Unit) p) :=
  ⟨by unfold mergeNonoverlappingHeadRefill; tckpres⟩
instance (m : Ticks) (p : ObjRef) : TcKInst (headInsufficientLoopWith (Z := Unit) m p) :=
  ⟨by unfold headInsufficientLoopWith; tckpres⟩
instance (p : ObjRef) (u : Ticks) : TcKInst (chargeEntireHeadRefill (Z := Unit) p u) :=
  ⟨by unfold chargeEntireHeadRefill; tckpres⟩
instance (l : Ticks) (p : ObjRef) (u : Ticks) : TcKInst (handleOverrunWith (Z := Unit) l p u) :=
  ⟨by unfold handleOverrunWith; tckpres⟩
instance (l m u : Ticks) : TcKInst (refillBudgetCheckWith (Z := Unit) l m u) :=
  ⟨by unfold refillBudgetCheckWith; tckpres⟩
instance (u : Ticks) : TcKInst (fl4RefillBudgetCheck (Z := Unit) u) := ⟨by unfold fl4RefillBudgetCheck; tckpres⟩
instance (u : Ticks) : TcKInst (refillBudgetCheckRoundRobin (Z := Unit) u) :=
  ⟨by unfold refillBudgetCheckRoundRobin; tckpres⟩


instance (t : ObjRef) : TcKInst (setThreadStateAct (Z := Unit) t) := ⟨by unfold setThreadStateAct; tckpres⟩
instance : TcKInst (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; tckpres⟩
instance (t : ObjRef) : TcKInst (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; tckpres⟩

/-- **`rescheduleRequired` changes only sched contexts.** -/
theorem rescheduleRequired_tkA : TcKPresA (rescheduleRequired (Z := Unit)) := TcKInst.pres

/-- **The spec's restart tail changes only sched contexts.** -/
theorem specRestartTail_tkA (t : ObjRef) : TcKPresA (specRestartTail t) := by
  unfold specRestartTail; tckpres

end

end Fl4ProofsA64.P3.Sched
