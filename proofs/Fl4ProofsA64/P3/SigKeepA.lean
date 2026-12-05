/-
P3 (aarch64, delete hooks W3, contract §44): **the spec side of `cancel_all_signals`' loop tail**. `NtfnSpecKeepA σ σ'`
(`DelNtfnFrameA`: every object kept, or replaced by the same kind with the framed fields kept) is preserved by
the spec's restart tail (`Endp.specRestartTail`: the sporadic refill check, `possibleSwitchTo`) and by
`rescheduleRequired`. `SchedOpsA.restartTail` / `reschedule` export only `KView`, which says nothing of the MCP,
yield-to, reply-stack fields, so the keep is proved on the spec definitions by a copy of the `SPresInst` calculus
(`P3/SpecFrameCalcA`) at `NtfnSpecKeepA`. No named premise; new module.
-/
import Fl4ProofsA64.P3.DelNtfnFrameA
import Fl4ProofsA64.P3.SpecFrameSchedA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp

noncomputable section

instance : PreO NtfnSpecKeepA := ⟨fun σ => NtfnSpecKeepA.refl σ, fun h1 h2 => NtfnSpecKeepA.trans h1 h2⟩

/-- Preservation of `NtfnSpecKeepA` by a spec computation. -/
abbrev NKPresA {α : Type} (m : SMonad Unit α) : Prop := PresR NtfnSpecKeepA m

class NKInst {α : Type} (m : SMonad Unit α) : Prop where
  pres : NKPresA m

instance {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : NKInst m]
    [hf : ∀ a, NKInst (f a)] : NKInst (m >>= f) :=
  ⟨PresR.bind hm.pres fun a => (hf a).pres⟩

instance {α : Type} (a : α) : NKInst (pure a : SMonad Unit α) := ⟨PresR.pure a⟩

instance {α : Type} (f : State Unit → α) : NKInst (NonDet.gets f : SMonad Unit α) := ⟨PresR.gets f⟩

instance : NKInst (NonDet.get : SMonad Unit (State Unit)) := ⟨PresR.get⟩

instance {α : Type} (f : State Unit → Option α) : NKInst (NonDet.getsThe f : SMonad Unit α) :=
  ⟨PresR.getsThe f⟩

instance {α : Type} (o : Option α) : NKInst (NonDet.assertOpt o : SMonad Unit α) := ⟨PresR.assertOpt o⟩

instance (P : Prop) : NKInst (NonDet.assert P : SMonad Unit Unit) := ⟨PresR.assert P⟩

instance {α : Type} : NKInst (NonDet.fail : SMonad Unit α) := ⟨PresR.fail⟩

instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : NKInst m] :
    NKInst (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩

instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : NKInst m] :
    NKInst (@NonDet.unless (State Unit) P d m) := ⟨PresR.unless' h.pres⟩

instance {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : NKInst a] [hb : NKInst b] :
    NKInst (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩

instance {β γ : Type} {f : γ → SMonad Unit β} [hf : ∀ a, NKInst (f a)] (l : List γ) :
    NKInst (NonDet.mapM f l) := ⟨PresR.mapM (fun a => (hf a).pres) l⟩

instance {α : Type} {C : α → State Unit → Prop} {B : α → SMonad Unit α} [hB : ∀ a, NKInst (B a)] (r : α) :
    NKInst (NonDet.whileLoop C B r) := ⟨PresR.whileLoop (fun a => (hB a).pres) r⟩

instance {α : Type} (S : Set α × Prop) : NKInst (NonDet.selectF S : SMonad Unit α) := ⟨PresR.selectF S⟩

instance {α : Type} {f : α → SMonad Unit Unit} [hf : ∀ a, NKInst (f a)] (o : Option α) :
    NKInst (NonDet.maybeM f o) := by
  cases o
  · exact ⟨PresR.pure _⟩
  · exact hf _

/-- A TCB function keeping the framed fields. -/
class TcbMyFn (f : Tcb → Tcb) : Prop where
  keep : ∀ x, (f x).tcbMcpriority = x.tcbMcpriority ∧ (f x).tcbYieldTo = x.tcbYieldTo ∧
    (f x).tcbFlags = x.tcbFlags

/-- An SC function keeping the reply stack and the yield-from link. -/
class ScRyFn (f : SchedContext → SchedContext) : Prop where
  keep : ∀ x, (f x).scReplies = x.scReplies ∧ (f x).scYieldFrom = x.scYieldFrom

instance (ts : ThreadState) : TcbMyFn (fun tcb : Tcb => { tcb with tcbState := ts }) := ⟨fun _ => ⟨rfl, rfl, rfl⟩⟩
instance (g : Option ObjRef → Option ObjRef) : TcbMyFn (tcbSchedContextUpdate g) := ⟨fun _ => ⟨rfl, rfl, rfl⟩⟩

instance (g) : ScRyFn (scRefillsUpdate g) := ⟨fun _ => ⟨rfl, rfl⟩⟩
instance (g) : ScRyFn (scRefillMaxUpdate g) := ⟨fun _ => ⟨rfl, rfl⟩⟩

/-- A state modification that keeps the heap. -/
theorem NKPresA.modify_fix (f : State Unit → State Unit) (hk : ∀ σ, (f σ).kheap = σ.kheap) :
    NKPresA (NonDet.modify f : SMonad Unit Unit) :=
  PresR.modify f fun σ p => Or.inl (by rw [hk])

macro "nkpres" : tactic => `(tactic|
  repeat' (first
    | exact NKInst.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | (refine NKPresA.modify_fix _ (fun _ => rfl))
    | dsimp only
    | split))

theorem threadSet_nkA (f : Tcb → Tcb) [TcbMyFn f] (t : ObjRef) : NKPresA (threadSet (Z := Unit) f t) := by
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
    have hx := getTcb_kheapA hg
    rw [hr2]
    exact NtfnSpecKeepA.of_upd hx rfl ⟨_, rfl, (TcbMyFn.keep x).1, (TcbMyFn.keep x).2.1, (TcbMyFn.keep x).2.2⟩

theorem updateSchedContext_nkA (f : SchedContext → SchedContext) [ScRyFn f] (p : ObjRef) :
    NKPresA (updateSchedContext (Z := Unit) p f) := by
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
      exact NtfnSpecKeepA.of_upd hk rfl ⟨_, rfl, (ScRyFn.keep sc).1, (ScRyFn.keep sc).2⟩
    | _ => exact absurd h (Set.notMem_empty _)

instance (f : Tcb → Tcb) [TcbMyFn f] (t : ObjRef) : NKInst (threadSet (Z := Unit) f t) := ⟨threadSet_nkA f t⟩
instance (p : ObjRef) (f : SchedContext → SchedContext) [ScRyFn f] : NKInst (updateSchedContext (Z := Unit) p f) :=
  ⟨updateSchedContext_nkA f p⟩

/-! ## Readers and small writers -/

instance {α : Type} (f : Tcb → α) (t : ObjRef) : NKInst (threadGet (Z := Unit) f t) :=
  ⟨by unfold threadGet; nkpres⟩
instance (f : Tcb → Option ObjRef) (r : ObjRef) : NKInst (getTcbObjRef (Z := Unit) f r) :=
  ⟨by unfold getTcbObjRef; nkpres⟩
instance (r : ObjRef) : NKInst (getThreadState (Z := Unit) r) := ⟨by unfold getThreadState; nkpres⟩
instance (d : Domain) (p : Priority) : NKInst (getTcbQueue (Z := Unit) d p) := ⟨by unfold getTcbQueue; nkpres⟩
instance (d : Domain) (p : Priority) (q : ReadyQueue) : NKInst (setTcbQueue (Z := Unit) d p q) :=
  ⟨by unfold setTcbQueue; nkpres⟩
instance (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) : NKInst (tcbSchedAction (Z := Unit) a t) :=
  ⟨by unfold tcbSchedAction; nkpres⟩
instance (a : SchedulerAction) : NKInst (setSchedulerAction (Z := Unit) a) :=
  ⟨by unfold setSchedulerAction; nkpres⟩
instance (t : ObjRef) : NKInst (tcbReleaseRemove (Z := Unit) t) := ⟨by unfold tcbReleaseRemove; nkpres⟩

instance (p : ObjRef) : NKInst (getObject (Z := Unit) p) := ⟨by unfold getObject; nkpres⟩
instance (p : ObjRef) : NKInst (getSchedContext (Z := Unit) p) := ⟨by unfold getSchedContext; nkpres⟩
instance (f : SchedContext → Option ObjRef) (p : ObjRef) : NKInst (getScObjRef (Z := Unit) f p) :=
  ⟨by unfold getScObjRef; nkpres⟩
instance (p : ObjRef) : NKInst (getRefills (Z := Unit) p) := ⟨by unfold getRefills; nkpres⟩
instance (p : ObjRef) : NKInst (getRefillHead (Z := Unit) p) := ⟨by unfold getRefillHead; nkpres⟩
instance (p : ObjRef) : NKInst (getRefillTail (Z := Unit) p) := ⟨by unfold getRefillTail; nkpres⟩
instance (p : ObjRef) : NKInst (getScRefillReady (Z := Unit) p) := ⟨by unfold getScRefillReady; nkpres⟩
instance (p : ObjRef) (u : Ticks) : NKInst (getScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold getScRefillSufficient; nkpres⟩
instance (p : ObjRef) (u : Ticks) : NKInst (fl4GetScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold fl4GetScRefillSufficient; nkpres⟩
instance (p : ObjRef) : NKInst (getScActive (Z := Unit) p) := ⟨by unfold getScActive; nkpres⟩
instance (p : ObjRef) : NKInst (isRoundRobin (Z := Unit) p) := ⟨by unfold isRoundRobin; nkpres⟩

/-! ## Scheduler queues -/

instance : NKInst (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; nkpres⟩
instance (t : ObjRef) : NKInst (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; nkpres⟩


/-! ### Refills -/

instance (p : ObjRef) (f : Refill → Refill) : NKInst (updateRefillHd (Z := Unit) p f) :=
  ⟨by unfold updateRefillHd; nkpres⟩
instance (p : ObjRef) (f : Refill → Refill) : NKInst (updateRefillTl (Z := Unit) p f) :=
  ⟨by unfold updateRefillTl; nkpres⟩
instance (p : ObjRef) (r : Refill) : NKInst (refillAddTail (Z := Unit) p r) := ⟨by unfold refillAddTail; nkpres⟩
instance (p : ObjRef) : NKInst (refillPopHead (Z := Unit) p) := ⟨by unfold refillPopHead; nkpres⟩
instance (p : ObjRef) : NKInst (refillSize (Z := Unit) p) := ⟨by unfold refillSize; nkpres⟩
instance (p : ObjRef) : NKInst (refillSingle (Z := Unit) p) := ⟨by unfold refillSingle; nkpres⟩
instance (p : ObjRef) : NKInst (refillFull (Z := Unit) p) := ⟨by unfold refillFull; nkpres⟩
instance (p : ObjRef) (r : Refill) : NKInst (scheduleUsed (Z := Unit) p r) := ⟨by unfold scheduleUsed; nkpres⟩
instance (p : ObjRef) : NKInst (mergeOverlappingRefills (Z := Unit) p) := ⟨by unfold mergeOverlappingRefills; nkpres⟩
instance (p : ObjRef) : NKInst (refillHeadOverlappingLoop (Z := Unit) p) :=
  ⟨by unfold refillHeadOverlappingLoop; nkpres⟩
instance (p : ObjRef) : NKInst (refillUnblockCheck (Z := Unit) p) := ⟨by unfold refillUnblockCheck; nkpres⟩
instance (o : Option ObjRef) (a b : Option Bool) : NKInst (ifCondRefillUnblockCheck (Z := Unit) o a b) :=
  ⟨by unfold ifCondRefillUnblockCheck; nkpres⟩
instance (p : ObjRef) : NKInst (mergeNonoverlappingHeadRefill (Z := Unit) p) :=
  ⟨by unfold mergeNonoverlappingHeadRefill; nkpres⟩
instance (m : Ticks) (p : ObjRef) : NKInst (headInsufficientLoopWith (Z := Unit) m p) :=
  ⟨by unfold headInsufficientLoopWith; nkpres⟩
instance (p : ObjRef) (u : Ticks) : NKInst (chargeEntireHeadRefill (Z := Unit) p u) :=
  ⟨by unfold chargeEntireHeadRefill; nkpres⟩
instance (l : Ticks) (p : ObjRef) (u : Ticks) : NKInst (handleOverrunWith (Z := Unit) l p u) :=
  ⟨by unfold handleOverrunWith; nkpres⟩
instance (l m u : Ticks) : NKInst (refillBudgetCheckWith (Z := Unit) l m u) :=
  ⟨by unfold refillBudgetCheckWith; nkpres⟩
instance (u : Ticks) : NKInst (fl4RefillBudgetCheck (Z := Unit) u) := ⟨by unfold fl4RefillBudgetCheck; nkpres⟩
instance (u : Ticks) : NKInst (refillBudgetCheckRoundRobin (Z := Unit) u) :=
  ⟨by unfold refillBudgetCheckRoundRobin; nkpres⟩


instance (t : ObjRef) : NKInst (setThreadStateAct (Z := Unit) t) := ⟨by unfold setThreadStateAct; nkpres⟩
instance : NKInst (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; nkpres⟩
instance (t : ObjRef) : NKInst (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; nkpres⟩

/-- **`rescheduleRequired` keeps the framed fields.** -/
theorem rescheduleRequired_nkA : NKPresA (rescheduleRequired (Z := Unit)) := NKInst.pres

/-- **The spec's restart tail keeps the framed fields.** -/
theorem specRestartTail_nkA (t : ObjRef) : NKPresA (specRestartTail t) := by
  unfold specRestartTail; nkpres

instance (t : ObjRef) : SPresInst (specRestartTail t) := ⟨by unfold specRestartTail; spres⟩

/-- The spec's restart tail keeps the SC sizes. -/
theorem specRestartTail_ssz (t : ObjRef) {σ : State Unit} {x : Unit × State Unit}
    (hx : x ∈ (specRestartTail t σ).1) : SSzA σ x.2 :=
  ((inferInstance : SPresInst (specRestartTail t)).pres σ x hx).2.1

/-- `rescheduleRequired` keeps the SC sizes. -/
theorem rescheduleRequired_ssz {σ : State Unit} {x : Unit × State Unit}
    (hx : x ∈ (rescheduleRequired (Z := Unit) σ).1) : SSzA σ x.2 :=
  ((inferInstance : SPresInst (rescheduleRequired (Z := Unit))).pres σ x hx).2.1

end

end Fl4ProofsA64.P3.Sched
