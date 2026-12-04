/-
P3 (aarch64, A64-P3 Stage 3, Lift 2a): **the spec side of the wake tail** (`maybe_donate_sc`, `possible_switch_to`, the
sporadic check) for a Notification send waking a waiter.

`WkKeepA σ σ'` is `NtfnSpecKeepA σ σ'` (SC `scReplies` / `scYieldFrom`, TCB `mcp` / `yield-to` kept) together with
`TsOnlyA σ σ'` (every non-TCB, non-SC object kept; a TCB changes at most its SC pointer; an SC keeps its refill
maximum; user memory kept). The calculus is a copy of `P3/SigKeepA`'s `NKInst`, over `WkKeepA`; the new leaves are the
SC-pointer writers. `specWakeTail_wkA`: the tail keeps `WkKeepA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.SigKeepA
import Fl4ProofsA64.P3.SpecFrameIpcA
import Fl4ProofsA64.P3.SchedOpsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4SpecA64 Fl4Spec

/-- Non-TCB, non-SC objects kept; a TCB changes at most its SC pointer; an SC keeps its refill maximum; user memory
kept. -/
def TsOnlyA (σ σ' : State Unit) : Prop :=
  (∀ p o, σ.kheap p = some o → (∀ sc n, o ≠ .schedContext sc n) → (∀ x, o ≠ .tcb x) → σ'.kheap p = some o) ∧
    (∀ p o, σ'.kheap p = some o → (∀ sc n, o ≠ .schedContext sc n) → (∀ x, o ≠ .tcb x) → σ.kheap p = some o) ∧
    (∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧
      y = { x with tcbSchedContext := y.tcbSchedContext }) ∧
    (∀ p y, σ'.kheap p = some (.tcb y) → ∃ x, σ.kheap p = some (.tcb x)) ∧
    (∀ p y k, σ'.kheap p = some (.schedContext y k) → ∃ x, σ.kheap p = some (.schedContext x k) ∧
      y.scRefillMax = x.scRefillMax) ∧
    σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory

theorem TsOnlyA.refl (σ : State Unit) : TsOnlyA σ σ :=
  ⟨fun _ _ h _ _ => h, fun _ _ h _ _ => h, fun _ x h => ⟨x, h, rfl⟩, fun _ y h => ⟨y, h⟩,
    fun _ y k h => ⟨y, h, rfl⟩, rfl⟩

theorem TsOnlyA.trans {σ1 σ2 σ3 : State Unit} (h1 : TsOnlyA σ1 σ2) (h2 : TsOnlyA σ2 σ3) : TsOnlyA σ1 σ3 := by
  refine ⟨fun p o h a b => h2.1 p o (h1.1 p o h a b) a b, fun p o h a b => h1.2.1 p o (h2.2.1 p o h a b) a b,
    fun p x h => ?_, fun p y h => ?_, fun p y k h => ?_, h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩
  · obtain ⟨y, hy, ey⟩ := h1.2.2.1 p x h
    obtain ⟨z, hz, ez⟩ := h2.2.2.1 p y hy
    refine ⟨z, hz, ?_⟩
    rw [ey] at ez
    exact ez
  · obtain ⟨x, hx⟩ := h2.2.2.2.1 p y h
    exact h1.2.2.2.1 p x hx
  · obtain ⟨x, hx, ex⟩ := h2.2.2.2.2.1 p y k h
    obtain ⟨w, hw, ew⟩ := h1.2.2.2.2.1 p x k hx
    exact ⟨w, hw, ex.trans ew⟩

/-- **The wake tail's spec relation** (module docstring). -/
def WkKeepA (σ σ' : State Unit) : Prop := NtfnSpecKeepA σ σ' ∧ TsOnlyA σ σ'

namespace Sched
open Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp

instance : PreO TsOnlyA := ⟨fun σ => TsOnlyA.refl σ, fun h1 h2 => TsOnlyA.trans h1 h2⟩
instance : PreO WkKeepA :=
  ⟨fun σ => ⟨NtfnSpecKeepA.refl σ, TsOnlyA.refl σ⟩, fun h1 h2 => ⟨NtfnSpecKeepA.trans h1.1 h2.1, TsOnlyA.trans h1.2 h2.2⟩⟩

noncomputable section

abbrev WkPresA {α : Type} (m : SMonad Unit α) : Prop := PresR WkKeepA m

class WkInst {α : Type} (m : SMonad Unit α) : Prop where
  pres : WkPresA m

instance {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : WkInst m]
    [hf : ∀ a, WkInst (f a)] : WkInst (m >>= f) :=
  ⟨PresR.bind hm.pres fun a => (hf a).pres⟩

instance {α : Type} (a : α) : WkInst (pure a : SMonad Unit α) := ⟨PresR.pure a⟩
instance {α : Type} (f : State Unit → α) : WkInst (NonDet.gets f : SMonad Unit α) := ⟨PresR.gets f⟩
instance : WkInst (NonDet.get : SMonad Unit (State Unit)) := ⟨PresR.get⟩
instance {α : Type} (f : State Unit → Option α) : WkInst (NonDet.getsThe f : SMonad Unit α) :=
  ⟨PresR.getsThe f⟩
instance {α : Type} (o : Option α) : WkInst (NonDet.assertOpt o : SMonad Unit α) := ⟨PresR.assertOpt o⟩
instance (P : Prop) : WkInst (NonDet.assert P : SMonad Unit Unit) := ⟨PresR.assert P⟩
instance {α : Type} : WkInst (NonDet.fail : SMonad Unit α) := ⟨PresR.fail⟩

instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : WkInst m] :
    WkInst (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩
instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : WkInst m] :
    WkInst (@NonDet.unless (State Unit) P d m) := ⟨PresR.unless' h.pres⟩

instance {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : WkInst a] [hb : WkInst b] :
    WkInst (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩

instance {β γ : Type} {f : γ → SMonad Unit β} [hf : ∀ a, WkInst (f a)] (l : List γ) :
    WkInst (NonDet.mapM f l) := ⟨PresR.mapM (fun a => (hf a).pres) l⟩

instance {α : Type} {C : α → State Unit → Prop} {B : α → SMonad Unit α} [hB : ∀ a, WkInst (B a)] (r : α) :
    WkInst (NonDet.whileLoop C B r) := ⟨PresR.whileLoop (fun a => (hB a).pres) r⟩

instance {α : Type} (S : Set α × Prop) : WkInst (NonDet.selectF S : SMonad Unit α) := ⟨PresR.selectF S⟩

instance {α : Type} {f : α → SMonad Unit Unit} [hf : ∀ a, WkInst (f a)] (o : Option α) :
    WkInst (NonDet.maybeM f o) := by
  cases o
  · exact ⟨PresR.pure _⟩
  · exact hf _

/-- A state modification that keeps the heap and user memory. -/
theorem WkPresA.modify_fix (f : State Unit → State Unit) (hk : ∀ σ, (f σ).kheap = σ.kheap)
    (hm : ∀ σ, (f σ).machineState.underlyingMemory = σ.machineState.underlyingMemory) :
    WkPresA (NonDet.modify f : SMonad Unit Unit) :=
  PresR.modify f fun σ => ⟨fun p => Or.inl (by rw [hk]), fun p o h _ _ => by rw [hk]; exact h,
    fun p o h _ _ => by rw [hk] at h; exact h, fun p x h => ⟨x, by rw [hk]; exact h, rfl⟩,
    fun p y h => ⟨y, by rw [hk] at h; exact h⟩, fun p y k h => ⟨y, by rw [hk] at h; exact h, rfl⟩, hm σ⟩

macro "wkpres" : tactic => `(tactic|
  repeat' (first
    | exact WkInst.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | (refine WkPresA.modify_fix _ (fun _ => rfl) (fun _ => rfl))
    | dsimp only
    | split))

/-- A TCB function changing at most the SC pointer. -/
class WkTcbScFn (f : Tcb → Tcb) : Prop where
  sc : ∀ x, f x = { x with tcbSchedContext := (f x).tcbSchedContext }

/-- An SC function keeping the refill maximum. -/
class WkScRmFn (f : SchedContext → SchedContext) : Prop where
  keep : ∀ x, (f x).scRefillMax = x.scRefillMax

instance (g : Option ObjRef → Option ObjRef) : WkTcbScFn (tcbSchedContextUpdate g) := ⟨fun _ => rfl⟩
instance (g) : ScRyFn (scTcbUpdate g) := ⟨fun _ => ⟨rfl, rfl⟩⟩
instance (g) : WkScRmFn (scTcbUpdate g) := ⟨fun _ => rfl⟩
instance (g) : WkScRmFn (scRefillsUpdate g) := ⟨fun _ => rfl⟩

theorem threadSet_wkA (f : Tcb → Tcb) [TcbMyFn f] [WkTcbScFn f] (t : ObjRef) : WkPresA (threadSet (Z := Unit) f t) := by
  intro σ r hr
  refine ⟨threadSet_nkA f t σ r hr, ?_⟩
  obtain ⟨y1, hy1, h⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨ko, hko, hr2⟩ := setObject_memA h
    have hx := getTcb_kheapA hg
    rw [hr2]
    refine ⟨fun p o hp a b => ?_, fun p o hp a b => ?_, fun p z hp => ?_, fun p y hp => ?_, fun p y k hp => ?_, rfl⟩
    · have : p ≠ t := fun e => by rw [e, hx] at hp; injection hp with hp; exact b x hp.symm
      exact (Function.update_of_ne this _ _).trans hp
    · have : p ≠ t := fun e => by
        have h1 : (Function.update σ.kheap t (some (.tcb (f x)))) p = some o := hp
        rw [e, Function.update_self] at h1
        exact b _ (Option.some.inj h1).symm
      have h1 : (Function.update σ.kheap t (some (.tcb (f x)))) p = some o := hp
      rw [Function.update_of_ne this] at h1
      exact h1
    · by_cases e : p = t
      · subst e
        rw [hx] at hp
        cases hp
        exact ⟨_, by show Function.update σ.kheap p _ p = _; rw [Function.update_self], WkTcbScFn.sc _⟩
      · exact ⟨z, by show Function.update σ.kheap t _ p = _; rw [Function.update_of_ne e]; exact hp, rfl⟩
    · by_cases e : p = t
      · subst e; exact ⟨x, hx⟩
      · have h1 : (Function.update σ.kheap t (some (.tcb (f x)))) p = some (.tcb y) := hp
        rw [Function.update_of_ne e] at h1
        exact ⟨y, h1⟩
    · have : p ≠ t := fun e => by
        have h1 : (Function.update σ.kheap t (some (.tcb (f x)))) p = some (.schedContext y k) := hp
        rw [e, Function.update_self] at h1
        cases h1
      have h1 : (Function.update σ.kheap t (some (.tcb (f x)))) p = some (.schedContext y k) := hp
      rw [Function.update_of_ne this] at h1
      exact ⟨y, h1, rfl⟩

instance (f : Tcb → Tcb) [TcbMyFn f] [WkTcbScFn f] (t : ObjRef) : WkInst (threadSet (Z := Unit) f t) :=
  ⟨threadSet_wkA f t⟩

theorem updateSchedContext_wkA (f : SchedContext → SchedContext) [ScRyFn f] [WkScRmFn f] (p : ObjRef) :
    WkPresA (updateSchedContext (Z := Unit) p f) := by
  intro σ r hr
  refine ⟨updateSchedContext_nkA f p σ r hr, ?_⟩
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
      refine ⟨fun q o hq ho ht => ?_, fun q o hq ho ht => ?_, fun q x hq => ?_, fun q y hq => ?_,
        fun q y k hq => ?_, rfl⟩
      · have : q ≠ p := fun e => by rw [e, hk] at hq; injection hq with hq; exact ho sc n hq.symm
        exact (Function.update_of_ne this _ _).trans hq
      · have : q ≠ p := fun e => by
          have h1 : (Function.update σ.kheap p (some (.schedContext (f sc) n))) q = some o := hq
          rw [e, Function.update_self] at h1
          exact ho _ _ (Option.some.inj h1).symm
        have h1 : (Function.update σ.kheap p (some (.schedContext (f sc) n))) q = some o := hq
        rw [Function.update_of_ne this] at h1
        exact h1
      · have : q ≠ p := fun e => by rw [e, hk] at hq; cases hq
        exact ⟨x, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne this]; exact hq, rfl⟩
      · have : q ≠ p := fun e => by
          have h1 : (Function.update σ.kheap p (some (.schedContext (f sc) n))) q = some (.tcb y) := hq
          rw [e, Function.update_self] at h1
          cases h1
        have h1 : (Function.update σ.kheap p (some (.schedContext (f sc) n))) q = some (.tcb y) := hq
        rw [Function.update_of_ne this] at h1
        exact ⟨y, h1⟩
      · by_cases e : q = p
        · subst e
          have h1 : (Function.update σ.kheap q (some (.schedContext (f sc) n))) q = some (.schedContext y k) := hq
          rw [Function.update_self] at h1
          cases h1
          exact ⟨sc, hk, WkScRmFn.keep _⟩
        · have h1 : (Function.update σ.kheap p (some (.schedContext (f sc) n))) q = some (.schedContext y k) := hq
          rw [Function.update_of_ne e] at h1
          exact ⟨y, h1, rfl⟩
    | _ => exact absurd h (Set.notMem_empty _)

instance (p : ObjRef) (f : SchedContext → SchedContext) [ScRyFn f] [WkScRmFn f] : WkInst (updateSchedContext (Z := Unit) p f) :=
  ⟨updateSchedContext_wkA f p⟩

/-! ## Readers and small writers (copied from `P3/SigKeepA`) -/

instance {α : Type} (f : Tcb → α) (t : ObjRef) : WkInst (threadGet (Z := Unit) f t) :=
  ⟨by unfold threadGet; wkpres⟩
instance (f : Tcb → Option ObjRef) (r : ObjRef) : WkInst (getTcbObjRef (Z := Unit) f r) :=
  ⟨by unfold getTcbObjRef; wkpres⟩
instance (r : ObjRef) : WkInst (getThreadState (Z := Unit) r) := ⟨by unfold getThreadState; wkpres⟩
instance (d : Domain) (p : Priority) : WkInst (getTcbQueue (Z := Unit) d p) := ⟨by unfold getTcbQueue; wkpres⟩
instance (d : Domain) (p : Priority) (q : ReadyQueue) : WkInst (setTcbQueue (Z := Unit) d p q) :=
  ⟨by unfold setTcbQueue; wkpres⟩
instance (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) : WkInst (tcbSchedAction (Z := Unit) a t) :=
  ⟨by unfold tcbSchedAction; wkpres⟩
instance (a : SchedulerAction) : WkInst (setSchedulerAction (Z := Unit) a) :=
  ⟨by unfold setSchedulerAction; wkpres⟩
instance (t : ObjRef) : WkInst (tcbReleaseRemove (Z := Unit) t) := ⟨by unfold tcbReleaseRemove; wkpres⟩

instance (p : ObjRef) : WkInst (getObject (Z := Unit) p) := ⟨by unfold getObject; wkpres⟩
instance (p : ObjRef) : WkInst (getSchedContext (Z := Unit) p) := ⟨by unfold getSchedContext; wkpres⟩
instance (f : SchedContext → Option ObjRef) (p : ObjRef) : WkInst (getScObjRef (Z := Unit) f p) :=
  ⟨by unfold getScObjRef; wkpres⟩
instance (p : ObjRef) : WkInst (getRefills (Z := Unit) p) := ⟨by unfold getRefills; wkpres⟩
instance (p : ObjRef) : WkInst (getRefillHead (Z := Unit) p) := ⟨by unfold getRefillHead; wkpres⟩
instance (p : ObjRef) : WkInst (getRefillTail (Z := Unit) p) := ⟨by unfold getRefillTail; wkpres⟩
instance (p : ObjRef) : WkInst (getScRefillReady (Z := Unit) p) := ⟨by unfold getScRefillReady; wkpres⟩
instance (p : ObjRef) (u : Ticks) : WkInst (getScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold getScRefillSufficient; wkpres⟩
instance (p : ObjRef) (u : Ticks) : WkInst (fl4GetScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold fl4GetScRefillSufficient; wkpres⟩
instance (p : ObjRef) : WkInst (getScActive (Z := Unit) p) := ⟨by unfold getScActive; wkpres⟩
instance (p : ObjRef) : WkInst (isRoundRobin (Z := Unit) p) := ⟨by unfold isRoundRobin; wkpres⟩

/-! ## Scheduler queues -/

instance : WkInst (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; wkpres⟩
instance (t : ObjRef) : WkInst (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; wkpres⟩


/-! ### Refills -/

instance (p : ObjRef) (f : Refill → Refill) : WkInst (updateRefillHd (Z := Unit) p f) :=
  ⟨by unfold updateRefillHd; wkpres⟩
instance (p : ObjRef) (f : Refill → Refill) : WkInst (updateRefillTl (Z := Unit) p f) :=
  ⟨by unfold updateRefillTl; wkpres⟩
instance (p : ObjRef) (r : Refill) : WkInst (refillAddTail (Z := Unit) p r) := ⟨by unfold refillAddTail; wkpres⟩
instance (p : ObjRef) : WkInst (refillPopHead (Z := Unit) p) := ⟨by unfold refillPopHead; wkpres⟩
instance (p : ObjRef) : WkInst (refillSize (Z := Unit) p) := ⟨by unfold refillSize; wkpres⟩
instance (p : ObjRef) : WkInst (refillSingle (Z := Unit) p) := ⟨by unfold refillSingle; wkpres⟩
instance (p : ObjRef) : WkInst (refillFull (Z := Unit) p) := ⟨by unfold refillFull; wkpres⟩
instance (p : ObjRef) (r : Refill) : WkInst (scheduleUsed (Z := Unit) p r) := ⟨by unfold scheduleUsed; wkpres⟩
instance (p : ObjRef) : WkInst (mergeOverlappingRefills (Z := Unit) p) := ⟨by unfold mergeOverlappingRefills; wkpres⟩
instance (p : ObjRef) : WkInst (refillHeadOverlappingLoop (Z := Unit) p) :=
  ⟨by unfold refillHeadOverlappingLoop; wkpres⟩
instance (p : ObjRef) : WkInst (refillUnblockCheck (Z := Unit) p) := ⟨by unfold refillUnblockCheck; wkpres⟩
instance (o : Option ObjRef) (a b : Option Bool) : WkInst (ifCondRefillUnblockCheck (Z := Unit) o a b) :=
  ⟨by unfold ifCondRefillUnblockCheck; wkpres⟩
instance (p : ObjRef) : WkInst (mergeNonoverlappingHeadRefill (Z := Unit) p) :=
  ⟨by unfold mergeNonoverlappingHeadRefill; wkpres⟩
instance (m : Ticks) (p : ObjRef) : WkInst (headInsufficientLoopWith (Z := Unit) m p) :=
  ⟨by unfold headInsufficientLoopWith; wkpres⟩
instance (p : ObjRef) (u : Ticks) : WkInst (chargeEntireHeadRefill (Z := Unit) p u) :=
  ⟨by unfold chargeEntireHeadRefill; wkpres⟩
instance (l : Ticks) (p : ObjRef) (u : Ticks) : WkInst (handleOverrunWith (Z := Unit) l p u) :=
  ⟨by unfold handleOverrunWith; wkpres⟩
instance (l m u : Ticks) : WkInst (refillBudgetCheckWith (Z := Unit) l m u) :=
  ⟨by unfold refillBudgetCheckWith; wkpres⟩
instance (u : Ticks) : WkInst (fl4RefillBudgetCheck (Z := Unit) u) := ⟨by unfold fl4RefillBudgetCheck; wkpres⟩
instance (u : Ticks) : WkInst (refillBudgetCheckRoundRobin (Z := Unit) u) :=
  ⟨by unfold refillBudgetCheckRoundRobin; wkpres⟩


instance (t : ObjRef) : WkInst (setThreadStateAct (Z := Unit) t) := ⟨by unfold setThreadStateAct; wkpres⟩
instance : WkInst (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; wkpres⟩
instance (t : ObjRef) : WkInst (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; wkpres⟩


/-! ## The tail -/

instance {α β : Type} [Nonempty β] (t : α) (ts : List α) (f : α → RMonad Unit β) (R : β → β → Prop) :
    WkInst (orderedInsert (Z := Unit) t ts f R) := ⟨by unfold orderedInsert; wkpres⟩
instance (t : ObjRef) : WkInst (tcbReleaseEnqueue (Z := Unit) t) := ⟨by unfold tcbReleaseEnqueue; wkpres⟩
instance (p : ObjRef) : WkInst (postpone (Z := Unit) p) := ⟨by unfold postpone; wkpres⟩
instance (p : ObjRef) : WkInst (schedContextResume (Z := Unit) p) := ⟨by unfold schedContextResume; wkpres⟩
instance (t : ObjRef) : WkInst (testReschedule (Z := Unit) t) := ⟨by unfold testReschedule; wkpres⟩
instance (sc t : ObjRef) : WkInst (schedContextDonate (Z := Unit) sc t) := ⟨by unfold schedContextDonate; wkpres⟩
instance (t n : ObjRef) : WkInst (maybeDonateSc (Z := Unit) t n) := ⟨by unfold maybeDonateSc; wkpres⟩

/-- **The wake tail keeps `WkKeepA`.** -/
theorem specWakeTail_wkA (t n : ObjRef) : WkPresA (specWakeTail t n) := by
  unfold specWakeTail; wkpres

end

end Sched

end Fl4ProofsA64.P3
