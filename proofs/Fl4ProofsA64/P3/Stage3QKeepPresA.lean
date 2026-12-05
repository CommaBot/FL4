/-
P3 (aarch64, A64-P3 Stage 3, record edit #8c): **the spec calculus of the queue invariants' ingredients** (`QKeepA`:
TCB priorities kept, endpoint / notification queues shrunk to sublists, SC reply stacks not grown, SC activity kept,
no reply gains a caller). `QInst m`: every result of the spec computation `m` is `QKeepA`-related to its start state.
The instances cover the cancel and teardown bodies (`cancel_all_ipc`, `cancel_all_signals`, `cancel_badged_sends`,
`cancel_ipc`, the notification unbinds) and the timestamp / activation steps. The leaves that write an endpoint or a
notification are the two dequeues (`filter` of the queue just read).

No named premise. New module.
-/
import Fl4ProofsA64.P3.SpecFrameIpcA
import Fl4ProofsA64.P3.SchedOpsA
import Fl4ProofsA64.P3.SpecFrameSchedA
import Fl4ProofsA64.P3.ScActivateA
import Fl4ProofsA64.P3.Stage3SortA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4SpecA64 Fl4Spec

namespace Sched
open Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp

instance : PreO QKeepA := ⟨QKeepA.refl, QKeepA.trans⟩

noncomputable section

abbrev QPresA {α : Type} (m : SMonad Unit α) : Prop := PresR QKeepA m

class QInst {α : Type} (m : SMonad Unit α) : Prop where
  pres : QPresA m

instance {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : QInst m]
    [hf : ∀ a, QInst (f a)] : QInst (m >>= f) :=
  ⟨PresR.bind hm.pres fun a => (hf a).pres⟩

instance {α : Type} (a : α) : QInst (pure a : SMonad Unit α) := ⟨PresR.pure a⟩
instance {α : Type} (f : State Unit → α) : QInst (NonDet.gets f : SMonad Unit α) := ⟨PresR.gets f⟩
instance : QInst (NonDet.get : SMonad Unit (State Unit)) := ⟨PresR.get⟩
instance {α : Type} (f : State Unit → Option α) : QInst (NonDet.getsThe f : SMonad Unit α) :=
  ⟨PresR.getsThe f⟩
instance {α : Type} (o : Option α) : QInst (NonDet.assertOpt o : SMonad Unit α) := ⟨PresR.assertOpt o⟩
instance (P : Prop) : QInst (NonDet.assert P : SMonad Unit Unit) := ⟨PresR.assert P⟩
instance {α : Type} : QInst (NonDet.fail : SMonad Unit α) := ⟨PresR.fail⟩

instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : QInst m] :
    QInst (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩
instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : QInst m] :
    QInst (@NonDet.unless (State Unit) P d m) := ⟨PresR.unless' h.pres⟩

instance {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : QInst a] [hb : QInst b] :
    QInst (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩

instance {β γ : Type} {f : γ → SMonad Unit β} [hf : ∀ a, QInst (f a)] (l : List γ) :
    QInst (NonDet.mapM f l) := ⟨PresR.mapM (fun a => (hf a).pres) l⟩

instance {α : Type} {C : α → State Unit → Prop} {B : α → SMonad Unit α} [hB : ∀ a, QInst (B a)] (r : α) :
    QInst (NonDet.whileLoop C B r) := ⟨PresR.whileLoop (fun a => (hB a).pres) r⟩

instance {α : Type} (S : Set α × Prop) : QInst (NonDet.selectF S : SMonad Unit α) := ⟨PresR.selectF S⟩

instance {α : Type} {f : α → SMonad Unit Unit} [hf : ∀ a, QInst (f a)] (o : Option α) :
    QInst (NonDet.maybeM f o) := by
  cases o
  · exact ⟨PresR.pure _⟩
  · exact hf _

/-- A state modification that keeps the heap. -/
theorem QPresA.modify_fix (f : State Unit → State Unit) (hk : ∀ σ, (f σ).kheap = σ.kheap)
    (hd : ∀ σ, DomKeepA σ (f σ)) :
    QPresA (NonDet.modify f : SMonad Unit Unit) :=
  PresR.modify f fun σ => QKeepA.of_kheap (hk σ) (hd σ)

/-! ## Heap writers -/

theorem threadSet_qA (f : Tcb → Tcb) (hf : ∀ x, (f x).tcbPriority = x.tcbPriority) (t : ObjRef) :
    QPresA (threadSet (Z := Unit) f t) := by
  intro σ r hr
  obtain ⟨y1, hy1, h⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨ko, -, hr2⟩ := setObject_memA h
    rw [hr2]
    exact QKeepA.upd (getTcb_kheapA hg) (QObjA.ofTcb (hf x))

theorem updateSchedContext_qA (f : SchedContext → SchedContext)
    (hf : ∀ y, (f y).scReplies ≠ [] → y.scReplies ≠ [] ∧ (scActive y = true → scActive (f y) = true))
    (p : ObjRef) : QPresA (updateSchedContext (Z := Unit) p f) := by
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
      obtain ⟨ko', -, hr2⟩ := setObject_memA h
      rw [hr2]
      exact QKeepA.upd hk (QObjA.ofSc (hf sc))
    | _ => exact absurd h (Set.notMem_empty _)

theorem asUser_qA {α : Type} (t : ObjRef) (f : UserMonad α) : QPresA (asUser (Z := Unit) t f) := by
  intro σ r hr
  obtain ⟨y1, hy1, hr⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, hr⟩ := hr
    have e2 : y2 = (archTcbContextGet x.tcbArch, σ) := hy2
    subst e2
    obtain ⟨⟨⟨a, uc'⟩, s3⟩, hy3, hr⟩ := hr
    have e3 : s3 = σ := hy3.2
    subst e3
    obtain ⟨y4, hy4, hr⟩ := hr
    have e4 : y4 = ({ x with tcbArch := archTcbContextSet uc' x.tcbArch }, s3) := hy4
    subst e4
    obtain ⟨y5, hy5, hr⟩ := hr
    obtain ⟨ko, -, hr5⟩ := setObject_memA hy5
    have e6 : r = (a, y5.2) := hr
    rw [e6, hr5]
    exact QKeepA.upd (getTcb_kheapA hg) (QObjA.ofTcb rfl)

theorem doMachineOp_qA {α : Type} (mop : NonDet MachineState α) : QPresA (doMachineOp (Z := Unit) mop) := by
  intro σ r hr
  obtain ⟨y1, hy1, hr⟩ := hr
  have e1 : y1 = (σ.machineState, σ) := hy1
  subst e1
  obtain ⟨⟨⟨a, ms'⟩, s2⟩, hy2, hr⟩ := hr
  have e2 : s2 = σ := hy2.2
  subst e2
  obtain ⟨y3, hy3, hr⟩ := hr
  have e3 : y3 = ((), { s2 with machineState := ms' }) := hy3
  subst e3
  have e4 : r = (a, { s2 with machineState := ms' }) := hr
  rw [e4]
  exact QKeepA.of_kheap rfl ⟨rfl, rfl, rfl, rfl⟩

/-- What `get_simple_ko` returns. -/
theorem getSimpleKo_memQA {α : Type} [Nonempty α] (C : α → KernelObject) (hC : Function.Injective C) (ptr : ObjRef)
    {σ : State Unit} {r : α × State Unit} (h : r ∈ (getSimpleKo (Z := Unit) C ptr σ).1) :
    r.2 = σ ∧ σ.kheap ptr = some (C r.1) := by
  obtain ⟨y1, hy1, h⟩ := h
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap ptr) σ).1 := hy1
  cases hk : σ.kheap ptr with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, h⟩ := h
    have e2 : y2 = ((), σ) := hy2.2
    subst e2
    dsimp only at h
    cases hp : partialInv C ko with
    | none => rw [hp] at h; exact absurd h (Set.notMem_empty _)
    | some e =>
      rw [hp] at h
      have e3 : r = (e, σ) := h
      have hC' : C e = ko := by
        unfold partialInv at hp
        split_ifs at hp with hex
        cases hp
        unfold The
        rw [dif_pos hex]
        exact (Classical.choose_spec hex).1
      rw [e3]
      exact ⟨rfl, by rw [hC']⟩

/-- The write half: read an object of a simple type, then replace it. -/
theorem updateSkObjRef_qA {α : Type} [Nonempty α] (C : α → KernelObject) (hC : Function.Injective C)
    (f : (Option ObjRef → Option ObjRef) → α → α) (ref : ObjRef) (new : Option ObjRef)
    (hq : ∀ a, QObjA (C a) (C (f (fun _ => new) a))) : QPresA (updateSkObjRef (Z := Unit) C f ref new) := by
  intro σ r hr
  unfold updateSkObjRef at hr
  obtain ⟨y1, hy1, h⟩ := hr
  obtain ⟨e1, k1⟩ := getSimpleKo_memQA C hC ref hy1
  rw [e1] at h
  obtain ⟨y, hk, h2⟩ := setSimpleKo_memA C ref _ h
  rw [k1] at hk
  have := hC (Option.some.inj hk)
  rw [h2]
  exact QKeepA.upd k1 (hq _)

theorem injEndpointQA : Function.Injective KernelObject.endpoint := fun _ _ h => by injection h
theorem injNtfnQA : Function.Injective KernelObject.notification := fun _ _ h => by injection h
theorem injReplyQA : Function.Injective KernelObject.reply := fun _ _ h => by injection h

instance (r : ObjRef) : QInst (setReplyObjRef (Z := Unit) replyTcbUpdate r none) :=
  ⟨updateSkObjRef_qA _ injReplyQA _ _ _ fun _ => QObjA.ofReply fun _ => rfl⟩
instance (r : ObjRef) (n : Option ObjRef) : QInst (setReplyObjRef (Z := Unit) replyScUpdate r n) :=
  ⟨updateSkObjRef_qA _ injReplyQA _ _ _ fun _ => QObjA.ofReply id⟩
instance (r : ObjRef) (n : Option ObjRef) : QInst (setNtfnObjRef (Z := Unit) ntfnScUpdate r n) :=
  ⟨updateSkObjRef_qA _ injNtfnQA _ _ _ fun _ => QObjA.ofNtfn (List.Sublist.refl _)⟩
instance (r : ObjRef) (n : Option ObjRef) : QInst (setNtfnObjRef (Z := Unit) ntfnBoundTcbUpdate r n) :=
  ⟨updateSkObjRef_qA _ injNtfnQA _ _ _ fun _ => QObjA.ofNtfn (List.Sublist.refl _)⟩

instance {α : Type} (t : ObjRef) (f : UserMonad α) : QInst (asUser (Z := Unit) t f) := ⟨asUser_qA t f⟩
instance {α : Type} (mop : NonDet MachineState α) : QInst (doMachineOp (Z := Unit) mop) := ⟨doMachineOp_qA mop⟩

theorem qMapMxA {α β : Type} {f : α → SMonad Unit β} (hf : ∀ x, QPresA (f x)) : ∀ l : List α, QPresA (NonDet.mapMx f l)
  | [] => by unfold NonDet.mapMx; exact PresR.pure _
  | x :: l => by
    unfold NonDet.mapMx
    exact PresR.bind (hf x) fun _ => qMapMxA hf l

theorem qMaybeMA {α : Type} {f : α → SMonad Unit Unit} (hf : ∀ x, QPresA (f x)) (o : Option α) :
    QPresA (NonDet.maybeM f o) := by
  cases o
  · exact PresR.pure _
  · exact hf _

/-- The `QKeepA` side of an SC rewrite: reply stacks kept, popped, or emptied. -/
macro "qsc" : tactic => `(tactic| first
  | exact fun _ h => ⟨h, id⟩
  | exact fun y h => ⟨fun e => h (by simp [scRepliesUpdate, e]), id⟩
  | exact fun _ h => absurd rfl h)

macro "qpres" : tactic => `(tactic|
  repeat' (first
    | exact QInst.pres
    | (refine threadSet_qA _ (fun _ => ?_) _ <;> (first | rfl | done))
    | (refine updateSchedContext_qA _ ?_ _ <;> qsc)
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | exact PresR.pure _
    | refine qMapMxA (fun _ => ?_) _
    | refine qMaybeMA (fun _ => ?_) _
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | (refine QPresA.modify_fix _ (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl⟩))
    | dsimp only
    | split))

instance {α : Type} [Nonempty α] (C : α → KernelObject) (ptr : ObjRef) : QInst (getSimpleKo (Z := Unit) C ptr) :=
  ⟨by unfold getSimpleKo getObject; qpres⟩
instance {α : Type} [Nonempty α] (C : α → KernelObject) (f : α → Option ObjRef) (ptr : ObjRef) :
    QInst (getSkObjRef (Z := Unit) C f ptr) := ⟨by unfold getSkObjRef; qpres⟩

/-! ## Readers and small writers (copied from `P3/Stage3WkKeepA`) -/

instance {α : Type} (f : Tcb → α) (t : ObjRef) : QInst (threadGet (Z := Unit) f t) :=
  ⟨by unfold threadGet; qpres⟩
instance (f : Tcb → Option ObjRef) (r : ObjRef) : QInst (getTcbObjRef (Z := Unit) f r) :=
  ⟨by unfold getTcbObjRef; qpres⟩
instance (r : ObjRef) : QInst (getThreadState (Z := Unit) r) := ⟨by unfold getThreadState; qpres⟩
instance (d : Domain) (p : Priority) : QInst (getTcbQueue (Z := Unit) d p) := ⟨by unfold getTcbQueue; qpres⟩
instance (d : Domain) (p : Priority) (q : ReadyQueue) : QInst (setTcbQueue (Z := Unit) d p q) :=
  ⟨by unfold setTcbQueue; qpres⟩
instance (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) : QInst (tcbSchedAction (Z := Unit) a t) :=
  ⟨by unfold tcbSchedAction; qpres⟩
instance (a : SchedulerAction) : QInst (setSchedulerAction (Z := Unit) a) :=
  ⟨by unfold setSchedulerAction; qpres⟩
instance (t : ObjRef) : QInst (tcbReleaseRemove (Z := Unit) t) := ⟨by unfold tcbReleaseRemove; qpres⟩

instance (p : ObjRef) : QInst (getObject (Z := Unit) p) := ⟨by unfold getObject; qpres⟩
instance (p : ObjRef) : QInst (getSchedContext (Z := Unit) p) := ⟨by unfold getSchedContext; qpres⟩
instance (f : SchedContext → Option ObjRef) (p : ObjRef) : QInst (getScObjRef (Z := Unit) f p) :=
  ⟨by unfold getScObjRef; qpres⟩
instance (p : ObjRef) : QInst (getRefills (Z := Unit) p) := ⟨by unfold getRefills; qpres⟩
instance (p : ObjRef) : QInst (getRefillHead (Z := Unit) p) := ⟨by unfold getRefillHead; qpres⟩
instance (p : ObjRef) : QInst (getRefillTail (Z := Unit) p) := ⟨by unfold getRefillTail; qpres⟩
instance (p : ObjRef) : QInst (getScRefillReady (Z := Unit) p) := ⟨by unfold getScRefillReady; qpres⟩
instance (p : ObjRef) (u : Ticks) : QInst (getScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold getScRefillSufficient; qpres⟩
instance (p : ObjRef) (u : Ticks) : QInst (fl4GetScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold fl4GetScRefillSufficient; qpres⟩
instance (p : ObjRef) : QInst (getScActive (Z := Unit) p) := ⟨by unfold getScActive; qpres⟩
instance (p : ObjRef) : QInst (isRoundRobin (Z := Unit) p) := ⟨by unfold isRoundRobin; qpres⟩

/-! ## Scheduler queues -/

instance : QInst (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; qpres⟩
instance (t : ObjRef) : QInst (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; qpres⟩


/-! ### Refills -/

instance (p : ObjRef) (f : Refill → Refill) : QInst (updateRefillHd (Z := Unit) p f) :=
  ⟨by unfold updateRefillHd; qpres⟩
instance (p : ObjRef) (f : Refill → Refill) : QInst (updateRefillTl (Z := Unit) p f) :=
  ⟨by unfold updateRefillTl; qpres⟩
instance (p : ObjRef) (r : Refill) : QInst (refillAddTail (Z := Unit) p r) := ⟨by unfold refillAddTail; qpres⟩
instance (p : ObjRef) : QInst (refillPopHead (Z := Unit) p) := ⟨by unfold refillPopHead; qpres⟩
instance (p : ObjRef) : QInst (refillSize (Z := Unit) p) := ⟨by unfold refillSize; qpres⟩
instance (p : ObjRef) : QInst (refillSingle (Z := Unit) p) := ⟨by unfold refillSingle; qpres⟩
instance (p : ObjRef) : QInst (refillFull (Z := Unit) p) := ⟨by unfold refillFull; qpres⟩
instance (p : ObjRef) (r : Refill) : QInst (scheduleUsed (Z := Unit) p r) := ⟨by unfold scheduleUsed; qpres⟩
instance (p : ObjRef) : QInst (mergeOverlappingRefills (Z := Unit) p) := ⟨by unfold mergeOverlappingRefills; qpres⟩
instance (p : ObjRef) : QInst (refillHeadOverlappingLoop (Z := Unit) p) :=
  ⟨by unfold refillHeadOverlappingLoop; qpres⟩
instance (p : ObjRef) : QInst (refillUnblockCheck (Z := Unit) p) := ⟨by unfold refillUnblockCheck; qpres⟩
instance (o : Option ObjRef) (a b : Option Bool) : QInst (ifCondRefillUnblockCheck (Z := Unit) o a b) :=
  ⟨by unfold ifCondRefillUnblockCheck; qpres⟩
instance (p : ObjRef) : QInst (mergeNonoverlappingHeadRefill (Z := Unit) p) :=
  ⟨by unfold mergeNonoverlappingHeadRefill; qpres⟩
instance (m : Ticks) (p : ObjRef) : QInst (headInsufficientLoopWith (Z := Unit) m p) :=
  ⟨by unfold headInsufficientLoopWith; qpres⟩
instance (p : ObjRef) (u : Ticks) : QInst (chargeEntireHeadRefill (Z := Unit) p u) :=
  ⟨by unfold chargeEntireHeadRefill; qpres⟩
instance (l : Ticks) (p : ObjRef) (u : Ticks) : QInst (handleOverrunWith (Z := Unit) l p u) :=
  ⟨by unfold handleOverrunWith; qpres⟩
instance (l m u : Ticks) : QInst (refillBudgetCheckWith (Z := Unit) l m u) :=
  ⟨by unfold refillBudgetCheckWith; qpres⟩
instance (u : Ticks) : QInst (fl4RefillBudgetCheck (Z := Unit) u) := ⟨by unfold fl4RefillBudgetCheck; qpres⟩
instance (u : Ticks) : QInst (refillBudgetCheckRoundRobin (Z := Unit) u) :=
  ⟨by unfold refillBudgetCheckRoundRobin; qpres⟩


instance (t : ObjRef) : QInst (setThreadStateAct (Z := Unit) t) := ⟨by unfold setThreadStateAct; qpres⟩
instance : QInst (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; qpres⟩
instance (t : ObjRef) : QInst (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; qpres⟩


/-! ## The tail -/

instance {α β : Type} [Nonempty β] (t : α) (ts : List α) (f : α → RMonad Unit β) (R : β → β → Prop) :
    QInst (orderedInsert (Z := Unit) t ts f R) := ⟨by unfold orderedInsert; qpres⟩
instance (t : ObjRef) : QInst (tcbReleaseEnqueue (Z := Unit) t) := ⟨by unfold tcbReleaseEnqueue; qpres⟩
instance (p : ObjRef) : QInst (postpone (Z := Unit) p) := ⟨by unfold postpone; qpres⟩
instance (p : ObjRef) : QInst (schedContextResume (Z := Unit) p) := ⟨by unfold schedContextResume; qpres⟩
instance (t : ObjRef) : QInst (testReschedule (Z := Unit) t) := ⟨by unfold testReschedule; qpres⟩
instance (sc t : ObjRef) : QInst (schedContextDonate (Z := Unit) sc t) := ⟨by unfold schedContextDonate; qpres⟩
instance (t n : ObjRef) : QInst (maybeDonateSc (Z := Unit) t n) := ⟨by unfold maybeDonateSc; qpres⟩

/-! ## The dequeues -/

theorem tcbEpDequeue_qA (t e : ObjRef) : QPresA (tcbEpDequeue (Z := Unit) t e) := by
  intro σ r hr
  unfold tcbEpDequeue at hr
  obtain ⟨y1, hy1, h⟩ := hr
  obtain ⟨e1, k1⟩ := getSimpleKo_memQA _ injEndpointQA e hy1
  rw [e1] at h
  obtain ⟨y2, hy2, h⟩ := h
  have e2 : y2 = (y1.1.epQueue, σ) := hy2
  subst e2
  obtain ⟨y3, hy3, h⟩ := h
  have e3 : y3 = ((), σ) := hy3.2
  subst e3
  obtain ⟨y4, hy4, h⟩ := h
  have e4 : y4 = (removeAll t y1.1.epQueue, σ) := hy4
  subst e4
  obtain ⟨y5, hy5, h⟩ := h
  have e5 : y5 = ((match removeAll t y1.1.epQueue with
      | [] => Endpoint.idleEP
      | _ => updateEpQueue y1.1 (removeAll t y1.1.epQueue) true), σ) := hy5
  subst e5
  obtain ⟨y, hk, h2⟩ := setSimpleKo_memA _ e _ h
  rw [h2]
  refine QKeepA.upd k1 (QObjA.ofEp ?_)
  have sub : (removeAll t y1.1.epQueue).Sublist y1.1.epQueue := List.filter_sublist
  cases hq : removeAll t y1.1.epQueue with
  | nil => exact List.nil_sublist _
  | cons a l =>
    rw [hq] at sub
    cases hep : y1.1 with
    | idleEP => rw [hep] at sub; cases sub
    | sendEP q => rw [hep] at sub; exact sub
    | recvEP q => rw [hep] at sub; exact sub

instance (t e : ObjRef) : QInst (tcbEpDequeue (Z := Unit) t e) := ⟨tcbEpDequeue_qA t e⟩

theorem tcbNtfnDequeue_qA (t n : ObjRef) : QPresA (tcbNtfnDequeue (Z := Unit) t n) := by
  intro σ r hr
  unfold tcbNtfnDequeue at hr
  obtain ⟨y1, hy1, h⟩ := hr
  obtain ⟨e1, k1⟩ := getSimpleKo_memQA _ injNtfnQA n hy1
  rw [e1] at h
  obtain ⟨y2, hy2, h⟩ := h
  have e2 : y2 = (ntfnQueueOf y1.1, σ) := hy2
  subst e2
  obtain ⟨y3, hy3, h⟩ := h
  have e3 : y3 = ((), σ) := hy3.2
  subst e3
  obtain ⟨y4, hy4, h⟩ := h
  have e4 : y4 = (removeAll t (ntfnQueueOf y1.1), σ) := hy4
  subst e4
  obtain ⟨y5, hy5, h⟩ := h
  have e5 : y5 = (ntfnObjUpdate (fun _ => match removeAll t (ntfnQueueOf y1.1) with
      | [] => Ntfn.idleNtfn
      | _ => Ntfn.waitingNtfn (removeAll t (ntfnQueueOf y1.1))) y1.1, σ) := hy5
  subst e5
  obtain ⟨y, hk, h2⟩ := setSimpleKo_memA _ n _ h
  rw [h2]
  refine QKeepA.upd k1 (QObjA.ofNtfn ?_)
  have sub : (removeAll t (ntfnQueueOf y1.1)).Sublist (ntfnQueueOf y1.1) := List.filter_sublist
  have eq : ntfnQueueOf y1.1 = y1.1.ntfnObj.ntfnQueue := by
    unfold ntfnQueueOf; cases y1.1.ntfnObj <;> rfl
  rw [← eq]
  cases hq : removeAll t (ntfnQueueOf y1.1) with
  | nil => exact List.nil_sublist _
  | cons a l => rw [hq] at sub; exact sub

instance (t n : ObjRef) : QInst (tcbNtfnDequeue (Z := Unit) t n) := ⟨tcbNtfnDequeue_qA t n⟩

/-! ## Thread states, replies, the notification unbinds -/

instance (n sc : ObjRef) : QInst (doUnbindNtfnSc (Z := Unit) n sc) := ⟨by unfold doUnbindNtfnSc; qpres⟩
instance (n t : ObjRef) : QInst (doUnbindNotification (Z := Unit) n t) := ⟨by unfold doUnbindNotification; qpres⟩
instance (t : ObjRef) (s : ThreadState) : QInst (setThreadState (Z := Unit) t s) := ⟨by unfold setThreadState; qpres⟩
instance (t : ObjRef) (n : Option ObjRef) :
    QInst (setTcbObjRef (Z := Unit) tcbSchedContextUpdate t n) := ⟨by unfold setTcbObjRef; qpres⟩
instance (t : ObjRef) (n : Option ObjRef) : QInst (setTcbObjRef (Z := Unit) tcbBoundNotificationUpdate t n) :=
  ⟨by unfold setTcbObjRef; qpres⟩
instance (t r : ObjRef) : QInst (replyUnlinkTcb (Z := Unit) t r) := ⟨by unfold replyUnlinkTcb; qpres⟩
instance (sc r : ObjRef) : QInst (replyUnlinkSc (Z := Unit) sc r) := ⟨by unfold replyUnlinkSc; qpres⟩
instance (t r : ObjRef) : QInst (replyRemoveTcb (Z := Unit) t r) := ⟨by unfold replyRemoveTcb; qpres⟩
instance (s : ThreadState) : QInst (getBlockingObject (Z := Unit) s) := ⟨by unfold getBlockingObject; qpres⟩
instance (s : ThreadState) (t : ObjRef) (r : Option ObjRef) : QInst (blockedCancelIpc (Z := Unit) s t r) :=
  ⟨by unfold blockedCancelIpc; qpres⟩
instance (t n : ObjRef) : QInst (cancelSignal (Z := Unit) t n) := ⟨by unfold cancelSignal; qpres⟩
instance (t : ObjRef) : QInst (cancelIpc (Z := Unit) t) := ⟨by unfold cancelIpc; qpres⟩
instance (t : ObjRef) : QInst (restartThreadIfNoFault (Z := Unit) t) := ⟨by unfold restartThreadIfNoFault; qpres⟩
instance (t e : ObjRef) : QInst (removeAndRestartEpQueuedThread (Z := Unit) t e) :=
  ⟨by unfold removeAndRestartEpQueuedThread; qpres⟩
instance (t e : ObjRef) (b : Badge) : QInst (removeAndRestartBadgedThread (Z := Unit) t e b) :=
  ⟨by unfold removeAndRestartBadgedThread; qpres⟩
instance (t n : ObjRef) : QInst (removeAndRestartNtfnQueuedThread (Z := Unit) t n) :=
  ⟨by unfold removeAndRestartNtfnQueuedThread; qpres⟩
instance (e : ObjRef) : QInst (cancelAllIpc (Z := Unit) e) := ⟨by unfold cancelAllIpc; qpres⟩
instance (e : ObjRef) (b : Badge) : QInst (cancelBadgedSends (Z := Unit) e b) := ⟨by unfold cancelBadgedSends; qpres⟩
instance (n : ObjRef) : QInst (cancelAllSignals (Z := Unit) n) := ⟨by unfold cancelAllSignals; qpres⟩
instance (n : ObjRef) : QInst (schedContextMaybeUnbindNtfn (Z := Unit) n) :=
  ⟨by unfold schedContextMaybeUnbindNtfn; qpres⟩
instance (n : ObjRef) : QInst (unbindMaybeNotification (Z := Unit) n) := ⟨by unfold unbindMaybeNotification; qpres⟩

instance (c r : ObjRef) : QInst (replyRemove (Z := Unit) c r) := ⟨by unfold replyRemove; qpres⟩
instance (p : ObjRef) : QInst (schedContextUnbindTcb (Z := Unit) p) := ⟨by unfold schedContextUnbindTcb; qpres⟩
instance (p : ObjRef) : QInst (schedContextUnbindAllTcbs (Z := Unit) p) :=
  ⟨by unfold schedContextUnbindAllTcbs; qpres⟩
instance (p : ObjRef) : QInst (schedContextUnbindNtfn (Z := Unit) p) := ⟨by unfold schedContextUnbindNtfn; qpres⟩
instance (p : ObjRef) : QInst (schedContextUnbindReply (Z := Unit) p) := ⟨by unfold schedContextUnbindReply; qpres⟩

/-- `QKeepA` from a result of a computation with an instance. -/
theorem qk_of {α : Type} {m : SMonad Unit α} [h : QInst m] {σ σ' : State Unit} {a : α} (e : (a, σ') ∈ (m σ).1) :
    QKeepA σ σ' := h.pres σ _ e

/-! ## Timestamp and activation -/

/-- A one-word reply writes the TCB's message registers only. -/
theorem setMrs_qA (thread : ObjRef) (buf : Option ObjRef) (msgs : List Message)
    (h : msgs.length ≤ msg_registers.length) : QPresA (setMrs (Z := Unit) thread buf msgs) := by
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
    have F : QKeepA σ y4.2 := by
      rw [hr4]; exact QKeepA.upd (getTcb_kheapA hg) (QObjA.ofTcb rfl)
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

instance (thread : ObjRef) (buf : Option ObjRef) (c : Time) :
    QInst (setMrs (Z := Unit) thread buf (wordsFromTime c)) :=
  ⟨setMrs_qA _ _ _ (by simp [wordsFromTime, msg_registers, msgRegisters, Register.x2ToX5])⟩

instance (lookup : Bool) (t : ObjRef) : QInst (lookupIpcBuffer (Z := Unit) lookup t) :=
  ⟨by unfold lookupIpcBuffer; qpres⟩
instance (thread : ObjRef) (l : Data) (c : Time) : QInst (replyFromKernel (Z := Unit) thread (l, wordsFromTime c)) :=
  ⟨by unfold replyFromKernel setMessageInfo; qpres⟩
instance (scPtr : ObjRef) (cap : Ticks) (toUs : Ticks → Word64) :
    QInst (schedContextUpdateConsumedWith (Z := Unit) cap toUs scPtr) :=
  ⟨by unfold schedContextUpdateConsumedWith; qpres⟩
instance (t : ObjRef) : QInst (schedContextCancelYieldTo (Z := Unit) t) :=
  ⟨by unfold schedContextCancelYieldTo; qpres⟩
instance (cap : Ticks) (toUs : Ticks → Word64) (t : ObjRef) : QInst (completeYieldToWith (Z := Unit) cap toUs t) :=
  ⟨by unfold completeYieldToWith; qpres⟩
instance (t : ObjRef) : QInst (fl4CompleteYieldTo (Z := Unit) t) := ⟨by unfold fl4CompleteYieldTo; qpres⟩
instance (t : ObjRef) : QInst (archActivateIdleThread (Z := Unit) t) := ⟨by unfold archActivateIdleThread; qpres⟩


instance : QInst (updateTimeStamp (Z := Unit)) := ⟨by unfold updateTimeStamp; qpres⟩
instance (t : ObjRef) : QInst (activationYieldA t) := ⟨by unfold activationYieldA; qpres⟩
instance (t : ObjRef) : QInst (fl4ActivateState (Z := Unit) t) := ⟨by unfold fl4ActivateState; qpres⟩

instance (scPtr : ObjRef) : QInst (schedContextUpdateConsumed (Z := Unit) scPtr) :=
  ⟨by unfold schedContextUpdateConsumed; qpres⟩
instance (t : ObjRef) : QInst (completeYieldTo (Z := Unit) t) := ⟨by unfold completeYieldTo; qpres⟩
instance (p : ObjRef) : QInst (schedContextUnbindYieldFrom (Z := Unit) p) :=
  ⟨by unfold schedContextUnbindYieldFrom; qpres⟩
instance (t : ObjRef) : QInst (unbindFromSc (Z := Unit) t) := ⟨by unfold unbindFromSc; qpres⟩
instance (t : ObjRef) : QInst (updateRestartPc (Z := Unit) t) := ⟨by unfold updateRestartPc; qpres⟩
instance (t : ObjRef) : QInst (suspend (Z := Unit) t) := ⟨by unfold suspend; qpres⟩

/-- What `update_sched_context` does. -/
theorem updSc_memQA {f : SchedContext → SchedContext} {p : ObjRef} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (updateSchedContext (Z := Unit) p f σ).1) :
    ∃ a n, σ.kheap p = some (.schedContext a n) ∧
      r.2 = { σ with kheap := Function.update σ.kheap p (some (.schedContext (f a) n)) } := by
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
      obtain ⟨ko', -, hr2⟩ := setObject_memA h
      exact ⟨sc, n, rfl, hr2⟩
    | _ => exact absurd h (Set.notMem_empty _)

/-- One SC at `p` rewritten, its reply stack kept. -/
def ScRwA (p : ObjRef) (σ σ' : State Unit) : Prop :=
  ∃ a b n, σ.kheap p = some (.schedContext a n) ∧
    σ' = { σ with kheap := Function.update σ.kheap p (some (.schedContext b n)) } ∧ b.scReplies = a.scReplies

theorem ScRwA.of_upd {f : SchedContext → SchedContext} {p : ObjRef} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (updateSchedContext (Z := Unit) p f σ).1) (hf : ∀ y, (f y).scReplies = y.scReplies) : ScRwA p σ r.2 := by
  obtain ⟨a, n, k, e⟩ := updSc_memQA hr
  exact ⟨a, f a, n, k, e, hf a⟩

theorem ScRwA.trans {p : ObjRef} {σ1 σ2 σ3 : State Unit} (h1 : ScRwA p σ1 σ2) (h2 : ScRwA p σ2 σ3) :
    ScRwA p σ1 σ3 := by
  obtain ⟨a, b, n, k1, e1, r1⟩ := h1
  obtain ⟨a', b', n', k2, e2, r2⟩ := h2
  have k2' : some (KernelObject.schedContext b n) = some (.schedContext a' n') := by
    rw [e1] at k2
    exact (Function.update_self p _ σ1.kheap).symm.trans k2
  cases k2'
  refine ⟨a, b', n, k1, ?_, r2.trans r1⟩
  rw [e2, e1]
  simp only [Function.update_idem]

/-- **`sched_context_set_inactive` on an SC that ends with no replies** (the SC finaliser, after the reply unbinding). -/
theorem setInactive_qA {p : ObjRef} {σ σ' : State Unit} (h : ((), σ') ∈ (schedContextSetInactive (Z := Unit) p σ).1)
    (he : ∀ y k, σ'.kheap p = some (.schedContext y k) → y.scReplies = []) : QKeepA σ σ' := by
  unfold schedContextSetInactive at h
  obtain ⟨y1, h1, h⟩ := h
  obtain ⟨y2, h2, h⟩ := h
  obtain ⟨y3, h3, h4⟩ := h
  have W : ScRwA p σ σ' :=
    (((ScRwA.of_upd h1 (fun _ => rfl)).trans (ScRwA.of_upd h2 (fun _ => rfl))).trans
      (ScRwA.of_upd h3 (fun _ => rfl))).trans (ScRwA.of_upd h4 (fun _ => rfl))
  obtain ⟨a, b, n, k, e, r⟩ := W
  have eb : b.scReplies = [] := he b n (by rw [e]; exact Function.update_self p _ σ.kheap)
  rw [e]
  exact QKeepA.upd k (QObjA.ofSc fun c => absurd eb c)

end

end Sched

end Fl4ProofsA64.P3
