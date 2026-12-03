/-
P3 (aarch64, A64-P3 Stage-3 integration; queue item 1): **the scheduler spec functions keep `SchedFrameA`**
(`P3/SpecFrameCalcA`): every result state of `fl4SelectAction`, `fl4SwitchSchedContext`, `fl4SetNextInterrupt`, `awaken`,
`checkDomainTime`, `fl4ActivateState`, ... differs from the start state only as `SpecSchedA` allows (TCBs with the same cap
slots and VCPU links, SCs of the same size), keeps the IRQ / ASID / CDT / original-cap state and the user memory.

Pure spec statements (independent of the concrete state). No premise; new module.
-/
import Fl4ProofsA64.P3.SpecFrameCalcA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

/-! ## Writing leaves -/

instance (ts : ThreadState) : TcbSlotFn (fun tcb : Tcb => { tcb with tcbState := ts }) := ⟨fun _ => ⟨rfl, rfl, rfl⟩⟩
instance (g : Option ObjRef → Option ObjRef) : TcbSlotFn (tcbSchedContextUpdate g) := ⟨fun _ => ⟨rfl, rfl, rfl⟩⟩
instance (g : Option ObjRef → Option ObjRef) : TcbSlotFn (tcbYieldToUpdate g) := ⟨fun _ => ⟨rfl, rfl, rfl⟩⟩

instance (f : Tcb → Tcb) [TcbSlotFn f] (t : ObjRef) : SPresInst (threadSet (Z := Unit) f t) :=
  ⟨threadSet_presA f t⟩

instance (p : ObjRef) (f : SchedContext → SchedContext) : SPresInst (updateSchedContext (Z := Unit) p f) :=
  ⟨updateSchedContext_presA f p⟩

instance {α : Type} (t : ObjRef) (f : UserMonad α) : SPresInst (asUser (Z := Unit) t f) := ⟨asUser_presA t f⟩

/-! ## Readers and small writers -/

instance {α : Type} (f : Tcb → α) (t : ObjRef) : SPresInst (threadGet (Z := Unit) f t) :=
  ⟨by unfold threadGet; spres⟩
instance (f : Tcb → Option ObjRef) (r : ObjRef) : SPresInst (getTcbObjRef (Z := Unit) f r) :=
  ⟨by unfold getTcbObjRef; spres⟩
instance (r : ObjRef) : SPresInst (getThreadState (Z := Unit) r) := ⟨by unfold getThreadState; spres⟩
instance (d : Domain) (p : Priority) : SPresInst (getTcbQueue (Z := Unit) d p) := ⟨by unfold getTcbQueue; spres⟩
instance (d : Domain) (p : Priority) (q : ReadyQueue) : SPresInst (setTcbQueue (Z := Unit) d p q) :=
  ⟨by unfold setTcbQueue; spres⟩
instance (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) : SPresInst (tcbSchedAction (Z := Unit) a t) :=
  ⟨by unfold tcbSchedAction; spres⟩
instance (a : SchedulerAction) : SPresInst (setSchedulerAction (Z := Unit) a) :=
  ⟨by unfold setSchedulerAction; spres⟩
instance (t : ObjRef) : SPresInst (tcbReleaseRemove (Z := Unit) t) := ⟨by unfold tcbReleaseRemove; spres⟩

instance (p : ObjRef) : SPresInst (getObject (Z := Unit) p) := ⟨by unfold getObject; spres⟩
instance (p : ObjRef) : SPresInst (getSchedContext (Z := Unit) p) := ⟨by unfold getSchedContext; spres⟩
instance (f : SchedContext → Option ObjRef) (p : ObjRef) : SPresInst (getScObjRef (Z := Unit) f p) :=
  ⟨by unfold getScObjRef; spres⟩
instance (p : ObjRef) : SPresInst (getRefills (Z := Unit) p) := ⟨by unfold getRefills; spres⟩
instance (p : ObjRef) : SPresInst (getRefillHead (Z := Unit) p) := ⟨by unfold getRefillHead; spres⟩
instance (p : ObjRef) : SPresInst (getRefillTail (Z := Unit) p) := ⟨by unfold getRefillTail; spres⟩
instance (p : ObjRef) : SPresInst (getScRefillReady (Z := Unit) p) := ⟨by unfold getScRefillReady; spres⟩
instance (p : ObjRef) (u : Ticks) : SPresInst (getScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold getScRefillSufficient; spres⟩
instance (p : ObjRef) (u : Ticks) : SPresInst (fl4GetScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold fl4GetScRefillSufficient; spres⟩
instance (p : ObjRef) : SPresInst (getScActive (Z := Unit) p) := ⟨by unfold getScActive; spres⟩
instance (p : ObjRef) : SPresInst (isRoundRobin (Z := Unit) p) := ⟨by unfold isRoundRobin; spres⟩

/-! ## Scheduler queues -/

instance : SPresInst (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; spres⟩
instance (t : ObjRef) : SPresInst (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; spres⟩


/-! ## Tops -/

instance : SPresInst (fl4ChooseThread (Z := Unit)) := ⟨by unfold fl4ChooseThread; spres⟩
instance (t : ObjRef) : SPresInst (fl4SwitchToThread (Z := Unit) t) := ⟨by unfold fl4SwitchToThread; spres⟩
instance (eop : DetExtMonad Unit) : SPresInst (doExtendedOp (Z := Unit) eop) := ⟨by unfold doExtendedOp; spres⟩
instance (limit : Nat) : SPresInst (fl4NextDomain (Z := Unit) limit) := ⟨by unfold fl4NextDomain; spres⟩
instance (limit : Nat) : SPresInst (fl4ChooseNewThread (Z := Unit) limit) := ⟨by unfold fl4ChooseNewThread; spres⟩
instance (limit : Nat) (c cu i : ObjRef) (d : Domain) (w : Bool) :
    SPresInst (fl4SelectCandidate (Z := Unit) limit c cu i d w) := ⟨by unfold fl4SelectCandidate; spres⟩

instance (p : CslotPtr) : SPresInst (getCap (Z := Unit) p) := ⟨by unfold getCap; spres⟩

/-! ### Refills -/

instance (p : ObjRef) (f : Refill → Refill) : SPresInst (updateRefillHd (Z := Unit) p f) :=
  ⟨by unfold updateRefillHd; spres⟩
instance (p : ObjRef) (f : Refill → Refill) : SPresInst (updateRefillTl (Z := Unit) p f) :=
  ⟨by unfold updateRefillTl; spres⟩
instance (p : ObjRef) (r : Refill) : SPresInst (refillAddTail (Z := Unit) p r) := ⟨by unfold refillAddTail; spres⟩
instance (p : ObjRef) : SPresInst (refillPopHead (Z := Unit) p) := ⟨by unfold refillPopHead; spres⟩
instance (p : ObjRef) : SPresInst (refillSize (Z := Unit) p) := ⟨by unfold refillSize; spres⟩
instance (p : ObjRef) : SPresInst (refillSingle (Z := Unit) p) := ⟨by unfold refillSingle; spres⟩
instance (p : ObjRef) : SPresInst (refillFull (Z := Unit) p) := ⟨by unfold refillFull; spres⟩
instance (p : ObjRef) (r : Refill) : SPresInst (scheduleUsed (Z := Unit) p r) := ⟨by unfold scheduleUsed; spres⟩
instance (p : ObjRef) : SPresInst (mergeOverlappingRefills (Z := Unit) p) := ⟨by unfold mergeOverlappingRefills; spres⟩
instance (p : ObjRef) : SPresInst (refillHeadOverlappingLoop (Z := Unit) p) :=
  ⟨by unfold refillHeadOverlappingLoop; spres⟩
instance (p : ObjRef) : SPresInst (refillUnblockCheck (Z := Unit) p) := ⟨by unfold refillUnblockCheck; spres⟩
instance (o : Option ObjRef) (a b : Option Bool) : SPresInst (ifCondRefillUnblockCheck (Z := Unit) o a b) :=
  ⟨by unfold ifCondRefillUnblockCheck; spres⟩
instance (p : ObjRef) : SPresInst (mergeNonoverlappingHeadRefill (Z := Unit) p) :=
  ⟨by unfold mergeNonoverlappingHeadRefill; spres⟩
instance (m : Ticks) (p : ObjRef) : SPresInst (headInsufficientLoopWith (Z := Unit) m p) :=
  ⟨by unfold headInsufficientLoopWith; spres⟩
instance (p : ObjRef) (u : Ticks) : SPresInst (chargeEntireHeadRefill (Z := Unit) p u) :=
  ⟨by unfold chargeEntireHeadRefill; spres⟩
instance (l : Ticks) (p : ObjRef) (u : Ticks) : SPresInst (handleOverrunWith (Z := Unit) l p u) :=
  ⟨by unfold handleOverrunWith; spres⟩
instance (l m u : Ticks) : SPresInst (refillBudgetCheckWith (Z := Unit) l m u) :=
  ⟨by unfold refillBudgetCheckWith; spres⟩
instance (u : Ticks) : SPresInst (fl4RefillBudgetCheck (Z := Unit) u) := ⟨by unfold fl4RefillBudgetCheck; spres⟩
instance (u : Ticks) : SPresInst (refillBudgetCheckRoundRobin (Z := Unit) u) :=
  ⟨by unfold refillBudgetCheckRoundRobin; spres⟩
instance : SPresInst (fl4CommitTime (Z := Unit)) := ⟨by unfold fl4CommitTime; spres⟩

/-! ### Switch, timer, awaken, domain -/

instance : SPresInst (fl4SwitchSchedContext (Z := Unit)) := ⟨by unfold fl4SwitchSchedContext; spres⟩

theorem setDeadline_presA (d : Word64) : SPresA (doMachineOp (Z := Unit) (setDeadline d)) :=
  doMachineOp_presA _ fun ms x hx => by
    unfold setDeadline machineOpLift at hx
    exact machineRestLift_umA _ ms x hx
instance (d : Word64) : SPresInst (doMachineOp (Z := Unit) (setDeadline d)) := ⟨setDeadline_presA d⟩

instance (q : List ObjRef) : SPresInst (fl4ReleaseDeadline (Z := Unit) q) := ⟨by unfold fl4ReleaseDeadline; spres⟩
instance (timer : State Unit → Fl4TimerView) : SPresInst (fl4SetNextInterrupt (Z := Unit) timer) :=
  ⟨by unfold fl4SetNextInterrupt; spres⟩
instance (timer : State Unit → Fl4TimerView) : SPresInst (fl4ScAndTimer (Z := Unit) timer) :=
  ⟨by unfold fl4ScAndTimer; spres⟩
instance : SPresInst (tcbReleaseDequeue (Z := Unit)) := ⟨by unfold tcbReleaseDequeue; spres⟩
instance : SPresInst (awaken (Z := Unit)) := ⟨by unfold awaken; spres⟩
instance : SPresInst (checkDomainTime (Z := Unit)) := ⟨by unfold checkDomainTime; spres⟩

theorem fl4SelectAction_presA (limit : Nat) : SPresA (fl4SelectAction (Z := Unit) limit) := by
  unfold fl4SelectAction; spres

theorem fl4SelectThread_presA (limit : Nat) : SPresA (fl4SelectThread (Z := Unit) limit) := by
  unfold fl4SelectThread; spres


theorem awaken_presA : SPresA (awaken (Z := Unit)) := (inferInstance : SPresInst (awaken (Z := Unit))).pres
theorem checkDomainTime_presA : SPresA (checkDomainTime (Z := Unit)) :=
  (inferInstance : SPresInst (checkDomainTime (Z := Unit))).pres
theorem fl4SwitchSchedContext_presA : SPresA (fl4SwitchSchedContext (Z := Unit)) :=
  (inferInstance : SPresInst (fl4SwitchSchedContext (Z := Unit))).pres
theorem fl4SetNextInterrupt_presA (timer : State Unit → Fl4TimerView) :
    SPresA (fl4SetNextInterrupt (Z := Unit) timer) :=
  (inferInstance : SPresInst (fl4SetNextInterrupt (Z := Unit) timer)).pres
theorem fl4ScAndTimer_presA (timer : State Unit → Fl4TimerView) : SPresA (fl4ScAndTimer (Z := Unit) timer) :=
  (inferInstance : SPresInst (fl4ScAndTimer (Z := Unit) timer)).pres

/-! ## Activation -/

theorem zipWithMx_nil_rightA {α β γ : Type} (f : α → β → NonDet (State Unit) γ) (l : List α) :
    NonDet.zipWithMx f l ([] : List β) = NonDet.pure () := by
  cases l <;> rfl

theorem mem_pureA {α σ : Type} {a : α} {s : σ} {y : α × σ} (h : y ∈ (NonDet.pure a s).1) : y = (a, s) := h

theorem setMrs_presA (thread : ObjRef) (buf : Option ObjRef) (msgs : List Message)
    (h : msgs.length ≤ msg_registers.length) : SPresA (setMrs (Z := Unit) thread buf msgs) := by
  intro σ r hr
  obtain ⟨y1, hy1, hr⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) thread σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) thread σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, hr⟩ := hr
    obtain rfl := mem_pureA hy2
    obtain ⟨y3, hy3, hr⟩ := hr
    obtain rfl := mem_pureA hy3
    obtain ⟨y4, hy4, hr⟩ := hr
    obtain ⟨ko, hko, hr4⟩ := setObject_memA hy4
    have hx := getTcb_kheapA hg
    have F : SchedFrameA σ y4.2 := by
      rw [hr4]; exact SchedFrameA.upd_tcb hx ⟨rfl, rfl, rfl⟩
    obtain ⟨y5, hy5, hr⟩ := hr
    obtain rfl := mem_pureA hy5
    have hd : msgs.drop msg_registers.length = [] := List.drop_eq_nil_of_le h
    have hr2 : r.2 = y4.2 := by
      cases buf with
      | none => rw [mem_pureA hr]
      | some pptr =>
        obtain ⟨y6, hy6, hr⟩ := hr
        dsimp only at hy6
        rw [hd, zipWithMx_nil_rightA] at hy6
        obtain rfl := mem_pureA hy6
        rw [mem_pureA hr]
    rw [hr2]; exact F

instance (thread : ObjRef) (buf : Option ObjRef) (c : Time) : SPresInst (setMrs (Z := Unit) thread buf (wordsFromTime c)) :=
  ⟨setMrs_presA _ _ _ (by simp [wordsFromTime, msg_registers, msgRegisters, Register.x2ToX5])⟩

instance (thread : ObjRef) (l : Data) (c : Time) : SPresInst (replyFromKernel (Z := Unit) thread (l, wordsFromTime c)) :=
  ⟨by unfold replyFromKernel setMessageInfo; spres⟩

instance (lookup : Bool) (t : ObjRef) : SPresInst (lookupIpcBuffer (Z := Unit) lookup t) :=
  ⟨by unfold lookupIpcBuffer; spres⟩

instance (scPtr : ObjRef) (cap : Ticks) (toUs : Ticks → Word64) :
    SPresInst (schedContextUpdateConsumedWith (Z := Unit) cap toUs scPtr) :=
  ⟨by unfold schedContextUpdateConsumedWith; spres⟩
instance (t : ObjRef) : SPresInst (schedContextCancelYieldTo (Z := Unit) t) :=
  ⟨by unfold schedContextCancelYieldTo; spres⟩
instance (cap : Ticks) (toUs : Ticks → Word64) (t : ObjRef) :
    SPresInst (completeYieldToWith (Z := Unit) cap toUs t) := ⟨by unfold completeYieldToWith; spres⟩
instance (t : ObjRef) : SPresInst (fl4CompleteYieldTo (Z := Unit) t) := ⟨by unfold fl4CompleteYieldTo; spres⟩

instance (t : ObjRef) : SPresInst (setThreadStateAct (Z := Unit) t) := ⟨by unfold setThreadStateAct; spres⟩
instance (r : ObjRef) (ts : ThreadState) : SPresInst (setThreadState (Z := Unit) r ts) :=
  ⟨by unfold setThreadState; spres⟩
instance (t : ObjRef) : SPresInst (archActivateIdleThread (Z := Unit) t) :=
  ⟨by unfold archActivateIdleThread; spres⟩
instance (t : ObjRef) : SPresInst (fl4ActivateState (Z := Unit) t) := ⟨by unfold fl4ActivateState; spres⟩
instance : SPresInst (fl4ActivateThread (Z := Unit)) := ⟨by unfold fl4ActivateThread; spres⟩

theorem fl4ActivateThread_presA : SPresA (fl4ActivateThread (Z := Unit)) :=
  (inferInstance : SPresInst (fl4ActivateThread (Z := Unit))).pres

end

end Fl4ProofsA64.P3.Sched
