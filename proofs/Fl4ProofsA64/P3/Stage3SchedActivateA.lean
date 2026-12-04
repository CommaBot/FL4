/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8): **F8 across `activate_thread`**.

`TKeepA σ σ'`: the current thread, queues and idle thread are kept; the scheduler action is kept or becomes
`chooseNewThread` (`setThreadStateAct`); every TCB keeps its bound SC and a blocked state is not new; every SC object
stays one of the same activity. `fl4ActivateThread` (`fl4CompleteYieldTo`: SC consumed time, the yield link, message
registers; `fl4ActivateState`: `restart → running`) satisfies it, so it keeps `FIA` (`FIA.ofTKeep`,
`activate_fia`): the activation never needs `schedulable` for F8's sake (if `setThreadStateAct` flips the action, the
`act` clause is vacuous). A class `TPresInst` (leaves of the activation) parallels `P3/Stage3SchedActResA`.

No premise; new module.
-/
import Fl4ProofsA64.P3.Stage3SchedExitA
import Fl4ProofsA64.P3.SpecFrameSchedA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Classical

noncomputable section

def TKeepA (σ σ' : State Unit) : Prop :=
  σ'.curThread = σ.curThread ∧ σ'.releaseQueue = σ.releaseQueue ∧ σ'.readyQueues = σ.readyQueues ∧
    σ'.idleThread = σ.idleThread ∧
    (σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread) ∧
    (∀ t x', σ'.kheap t = some (.tcb x') → ∃ x, σ.kheap t = some (.tcb x) ∧
      x'.tcbSchedContext = x.tcbSchedContext ∧ (BlockedTsA x'.tcbState = true → x'.tcbState = x.tcbState)) ∧
    (∀ t x, σ.kheap t = some (.tcb x) → ∃ x', σ'.kheap t = some (.tcb x') ∧
      x'.tcbSchedContext = x.tcbSchedContext) ∧
    ∀ p y k, σ.kheap p = some (.schedContext y k) →
      ∃ y', σ'.kheap p = some (.schedContext y' k) ∧ scActive y' = scActive y

instance : PreO TKeepA where
  refl _ := ⟨rfl, rfl, rfl, rfl, Or.inl rfl, fun _ x h => ⟨x, h, rfl, fun _ => rfl⟩, fun _ x h => ⟨x, h, rfl⟩,
    fun _ y _ h => ⟨y, h, rfl⟩⟩
  trans {a b c} h1 h2 := by
    obtain ⟨c1, r1, q1, i1, a1, tb1, tf1, s1⟩ := h1
    obtain ⟨c2, r2, q2, i2, a2, tb2, tf2, s2⟩ := h2
    refine ⟨c2.trans c1, r2.trans r1, q2.trans q1, i2.trans i1, ?_, fun t x'' hx'' => ?_, fun t x hx => ?_,
      fun p y k hp => ?_⟩
    · rcases a2 with e | e
      · rcases a1 with e1 | e1
        · exact Or.inl (e.trans e1)
        · exact Or.inr (e.trans e1)
      · exact Or.inr e
    · obtain ⟨x', e', sc2, bl2⟩ := tb2 t x'' hx''
      obtain ⟨x, e, sc1, bl1⟩ := tb1 t x' e'
      refine ⟨x, e, sc2.trans sc1, fun hb => ?_⟩
      have h2 := bl2 hb
      rw [h2] at hb
      rw [h2]; exact bl1 hb
    · obtain ⟨x', e', sc1⟩ := tf1 t x hx
      obtain ⟨x'', e'', sc2⟩ := tf2 t x' e'
      exact ⟨x'', e'', sc2.trans sc1⟩
    · obtain ⟨y1, e1, a1⟩ := s1 p y k hp
      obtain ⟨y2, e2, a2⟩ := s2 p y1 k e1
      exact ⟨y2, e2, a2.trans a1⟩

/-- A TCB function keeping the bound SC and not producing a new blocked state. -/
class TcbScFn (f : Tcb → Tcb) : Prop where
  keep : ∀ x, (f x).tcbSchedContext = x.tcbSchedContext ∧
    (BlockedTsA (f x).tcbState = true → (f x).tcbState = x.tcbState)

/-- A thread state that is not a blocked one. -/
class NotBlkTs (ts : ThreadState) : Prop where
  not : BlockedTsA ts = false

instance : NotBlkTs .running := ⟨rfl⟩
instance : NotBlkTs .restart := ⟨rfl⟩
instance : NotBlkTs .inactive := ⟨rfl⟩

instance (ts : ThreadState) [h : NotBlkTs ts] : TcbScFn (fun tcb : Tcb => { tcb with tcbState := ts }) :=
  ⟨fun x => ⟨rfl, fun hb => absurd hb (by rw [h.not]; decide)⟩⟩
instance (g : Option ObjRef → Option ObjRef) : TcbScFn (tcbYieldToUpdate g) := ⟨fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem setObjTcb_tkeep {σ : State Unit} {p : ObjRef} {x x' : Tcb} (hx : σ.kheap p = some (.tcb x))
    (h1 : x'.tcbSchedContext = x.tcbSchedContext) (h2 : BlockedTsA x'.tcbState = true → x'.tcbState = x.tcbState) :
    TKeepA σ { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } := by
  refine ⟨rfl, rfl, rfl, rfl, Or.inl rfl, fun q y' hq => ?_, fun q y hq => ?_, fun q y k hq => ?_⟩
  · by_cases e : q = p
    · subst e
      have hq' : x' = y' := by simpa using hq
      subst hq'
      exact ⟨x, hx, h1, h2⟩
    · exact ⟨y', by simpa [Function.update_of_ne e] using hq, rfl, fun _ => rfl⟩
  · by_cases e : q = p
    · subst e
      rw [hx] at hq
      have hh := Option.some.inj hq
      injection hh with hh
      subst hh
      exact ⟨x', by simp, h1⟩
    · exact ⟨y, by simpa [Function.update_of_ne e] using hq, rfl⟩
  · by_cases e : q = p
    · subst e
      rw [hx] at hq
      cases hq
    · exact ⟨y, by simpa [Function.update_of_ne e] using hq, rfl⟩

theorem setObjSc_tkeep {σ : State Unit} {p : ObjRef} {y y' : SchedContext} {n : Nat}
    (hy : σ.kheap p = some (.schedContext y n)) (h : scActive y' = scActive y) :
    TKeepA σ { σ with kheap := Function.update σ.kheap p (some (.schedContext y' n)) } := by
  refine ⟨rfl, rfl, rfl, rfl, Or.inl rfl, fun q x' hq => ?_, fun q x hq => ?_, fun q z k hq => ?_⟩
  · by_cases e : q = p
    · subst e; simp at hq
    · exact ⟨x', by simpa [Function.update_of_ne e] using hq, rfl, fun _ => rfl⟩
  · by_cases e : q = p
    · subst e; rw [hy] at hq; cases hq
    · exact ⟨x, by simpa [Function.update_of_ne e] using hq, rfl⟩
  · by_cases e : q = p
    · subst e
      rw [hy] at hq
      have hh := Option.some.inj hq
      injection hh with e1 e2
      subst e1; subst e2
      exact ⟨y', by simp, h⟩
    · exact ⟨z, by simpa [Function.update_of_ne e] using hq, rfl⟩

/-- Preservation of `TKeepA` by a spec computation. -/
abbrev TPres {α : Type} (m : SMonad Unit α) : Prop := PresR TKeepA m

class TPresInst {α : Type} (m : SMonad Unit α) : Prop where
  pres : TPres m

instance {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : TPresInst m]
    [hf : ∀ a, TPresInst (f a)] : TPresInst (m >>= f) :=
  ⟨PresR.bind hm.pres fun a => (hf a).pres⟩
instance {α : Type} (a : α) : TPresInst (pure a : SMonad Unit α) := ⟨PresR.pure a⟩
instance {α : Type} (f : State Unit → α) : TPresInst (NonDet.gets f : SMonad Unit α) := ⟨PresR.gets f⟩
instance : TPresInst (NonDet.get : SMonad Unit (State Unit)) := ⟨PresR.get⟩
instance {α : Type} (f : State Unit → Option α) : TPresInst (NonDet.getsThe f : SMonad Unit α) :=
  ⟨PresR.getsThe f⟩
instance {α : Type} (o : Option α) : TPresInst (NonDet.assertOpt o : SMonad Unit α) := ⟨PresR.assertOpt o⟩
instance (P : Prop) : TPresInst (NonDet.assert P : SMonad Unit Unit) := ⟨PresR.assert P⟩
instance {α : Type} : TPresInst (NonDet.fail : SMonad Unit α) := ⟨PresR.fail⟩
instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : TPresInst m] :
    TPresInst (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩
instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : TPresInst m] :
    TPresInst (@NonDet.unless (State Unit) P d m) := ⟨PresR.unless' h.pres⟩
instance {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : TPresInst a] [hb : TPresInst b] :
    TPresInst (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩
instance {β γ : Type} {f : γ → SMonad Unit β} [hf : ∀ a, TPresInst (f a)] (l : List γ) :
    TPresInst (NonDet.mapM f l) := ⟨PresR.mapM (fun a => (hf a).pres) l⟩
instance {α : Type} {C : α → State Unit → Prop} {B : α → SMonad Unit α} [hB : ∀ a, TPresInst (B a)] (r : α) :
    TPresInst (NonDet.whileLoop C B r) := ⟨PresR.whileLoop (fun a => (hB a).pres) r⟩
instance {α : Type} (S : Set α × Prop) : TPresInst (NonDet.selectF S : SMonad Unit α) := ⟨PresR.selectF S⟩
instance {α : Type} {f : α → SMonad Unit Unit} [hf : ∀ a, TPresInst (f a)] (o : Option α) :
    TPresInst (NonDet.maybeM f o) := by
  cases o
  · exact ⟨PresR.pure _⟩
  · exact hf _

/-- A state modification off the scheduler action. -/
theorem TPres.modify_fix (f : State Unit → State Unit) (h : ∀ σ, TKeepA σ (f σ)) :
    TPres (NonDet.modify f : SMonad Unit Unit) := PresR.modify f h

macro "tpres" : tactic => `(tactic|
  repeat' (first
    | exact TPresInst.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | (refine TPres.modify_fix _ (fun _ => ⟨rfl, rfl, rfl, rfl, Or.inl rfl, fun _ x h => ⟨x, h, rfl, fun _ => rfl⟩, fun _ x h => ⟨x, h, rfl⟩, fun _ y _ h => ⟨y, h, rfl⟩⟩))
    | dsimp only
    | split))

/-! ## The writing primitives -/

theorem threadSet_tpres (f : Tcb → Tcb) [TcbScFn f] (t : ObjRef) : TPres (threadSet (Z := Unit) f t) := by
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
    exact setObjTcb_tkeep (getTcb_kheapA hg) (TcbScFn.keep x).1 (TcbScFn.keep x).2

instance (f : Tcb → Tcb) [TcbScFn f] (t : ObjRef) : TPresInst (threadSet (Z := Unit) f t) := ⟨threadSet_tpres f t⟩

theorem updateSchedContext_tpres (f : SchedContext → SchedContext) [ScActFn f] (p : ObjRef) :
    TPres (updateSchedContext (Z := Unit) p f) := by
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
      exact setObjSc_tkeep hk (ScActFn.act sc)
    | _ => exact absurd h (Set.notMem_empty _)

instance (p : ObjRef) (f : SchedContext → SchedContext) [ScActFn f] :
    TPresInst (updateSchedContext (Z := Unit) p f) := ⟨updateSchedContext_tpres f p⟩

theorem asUser_tpres {α : Type} (t : ObjRef) (f : UserMonad α) : TPres (asUser (Z := Unit) t f) := by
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
    obtain ⟨ko, hko, hr5⟩ := setObject_memA hy5
    have hx := getTcb_kheapA hg
    have e6 : r = (a, y5.2) := hr
    rw [e6, hr5]
    exact setObjTcb_tkeep hx rfl (fun _ => rfl)

instance {α : Type} (t : ObjRef) (f : UserMonad α) : TPresInst (asUser (Z := Unit) t f) := ⟨asUser_tpres t f⟩

theorem setMrs_tpres (thread : ObjRef) (buf : Option ObjRef) (msgs : List Message)
    (h : msgs.length ≤ msg_registers.length) : TPres (setMrs (Z := Unit) thread buf msgs) := by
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
    have F : TKeepA σ y4.2 := by
      rw [hr4]; exact setObjTcb_tkeep hx rfl (fun _ => rfl)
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

theorem doMachineOp_tpres {α : Type} (mop : NonDet MachineState α) : TPres (doMachineOp (Z := Unit) mop) := by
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
  exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl, fun _ x h => ⟨x, h, rfl, fun _ => rfl⟩, fun _ x h => ⟨x, h, rfl⟩,
    fun _ y _ h => ⟨y, h, rfl⟩⟩

instance {α : Type} (mop : NonDet MachineState α) : TPresInst (doMachineOp (Z := Unit) mop) := ⟨doMachineOp_tpres mop⟩

/-! ## Readers and small writers -/

instance {α : Type} (f : Tcb → α) (t : ObjRef) : TPresInst (threadGet (Z := Unit) f t) :=
  ⟨by unfold threadGet; tpres⟩
instance (f : Tcb → Option ObjRef) (r : ObjRef) : TPresInst (getTcbObjRef (Z := Unit) f r) :=
  ⟨by unfold getTcbObjRef; tpres⟩
instance (r : ObjRef) : TPresInst (getThreadState (Z := Unit) r) := ⟨by unfold getThreadState; tpres⟩
instance (d : Domain) (p : Priority) : TPresInst (getTcbQueue (Z := Unit) d p) := ⟨by unfold getTcbQueue; tpres⟩

instance (p : ObjRef) : TPresInst (getObject (Z := Unit) p) := ⟨by unfold getObject; tpres⟩
instance (p : ObjRef) : TPresInst (getSchedContext (Z := Unit) p) := ⟨by unfold getSchedContext; tpres⟩
instance (f : SchedContext → Option ObjRef) (p : ObjRef) : TPresInst (getScObjRef (Z := Unit) f p) :=
  ⟨by unfold getScObjRef; tpres⟩
instance (p : ObjRef) : TPresInst (getRefills (Z := Unit) p) := ⟨by unfold getRefills; tpres⟩
instance (p : ObjRef) : TPresInst (getRefillHead (Z := Unit) p) := ⟨by unfold getRefillHead; tpres⟩
instance (p : ObjRef) : TPresInst (getRefillTail (Z := Unit) p) := ⟨by unfold getRefillTail; tpres⟩
instance (p : ObjRef) : TPresInst (getScRefillReady (Z := Unit) p) := ⟨by unfold getScRefillReady; tpres⟩
instance (p : ObjRef) (u : Ticks) : TPresInst (getScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold getScRefillSufficient; tpres⟩
instance (p : ObjRef) (u : Ticks) : TPresInst (fl4GetScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold fl4GetScRefillSufficient; tpres⟩
instance (p : ObjRef) : TPresInst (getScActive (Z := Unit) p) := ⟨by unfold getScActive; tpres⟩
instance (p : ObjRef) : TPresInst (isRoundRobin (Z := Unit) p) := ⟨by unfold isRoundRobin; tpres⟩

/-! ## The activation leaves -/

instance (thread : ObjRef) (buf : Option ObjRef) (c : Time) :
    TPresInst (setMrs (Z := Unit) thread buf (wordsFromTime c)) :=
  ⟨setMrs_tpres _ _ _ (by simp [wordsFromTime, msg_registers, msgRegisters, Register.x2ToX5])⟩
instance (thread : ObjRef) (l : Data) (c : Time) : TPresInst (replyFromKernel (Z := Unit) thread (l, wordsFromTime c)) :=
  ⟨by unfold replyFromKernel setMessageInfo; tpres⟩
instance (lookup : Bool) (t : ObjRef) : TPresInst (lookupIpcBuffer (Z := Unit) lookup t) :=
  ⟨by unfold lookupIpcBuffer; tpres⟩
instance (scPtr : ObjRef) (cap : Ticks) (toUs : Ticks → Word64) :
    TPresInst (schedContextUpdateConsumedWith (Z := Unit) cap toUs scPtr) :=
  ⟨by unfold schedContextUpdateConsumedWith; tpres⟩
instance (t : ObjRef) : TPresInst (schedContextCancelYieldTo (Z := Unit) t) :=
  ⟨by unfold schedContextCancelYieldTo; tpres⟩
instance (cap : Ticks) (toUs : Ticks → Word64) (t : ObjRef) :
    TPresInst (completeYieldToWith (Z := Unit) cap toUs t) := ⟨by unfold completeYieldToWith; tpres⟩
instance (t : ObjRef) : TPresInst (fl4CompleteYieldTo (Z := Unit) t) := ⟨by unfold fl4CompleteYieldTo; tpres⟩

instance : TPresInst (setSchedulerAction (Z := Unit) .chooseNewThread) :=
  ⟨by
    unfold setSchedulerAction
    exact TPres.modify_fix _ fun σ =>
      ⟨rfl, rfl, rfl, rfl, Or.inr rfl, fun _ x h => ⟨x, h, rfl, fun _ => rfl⟩, fun _ x h => ⟨x, h, rfl⟩,
        fun _ y _ h => ⟨y, h, rfl⟩⟩⟩
instance (t : ObjRef) : TPresInst (setThreadStateAct (Z := Unit) t) := ⟨by unfold setThreadStateAct; tpres⟩
instance (r : ObjRef) (ts : ThreadState) [NotBlkTs ts] : TPresInst (setThreadState (Z := Unit) r ts) :=
  ⟨by unfold setThreadState; tpres⟩
instance (t : ObjRef) : TPresInst (archActivateIdleThread (Z := Unit) t) :=
  ⟨by unfold archActivateIdleThread; tpres⟩
instance (t : ObjRef) : TPresInst (fl4ActivateState (Z := Unit) t) := ⟨by unfold fl4ActivateState; tpres⟩
instance : TPresInst (fl4ActivateThread (Z := Unit)) := ⟨by unfold fl4ActivateThread; tpres⟩

theorem FIA.ofTKeep {σ σ' : State Unit} (h : FIA σ) (k : TKeepA σ σ') : FIA σ' := by
  obtain ⟨kc, kr, kq, ki, ka, kb, kf, ks⟩ := k
  have act : ∀ p, ScActiveAtA σ p → ScActiveAtA σ' p := fun p ⟨y, k, e, a⟩ => by
    obtain ⟨y', e', a'⟩ := ks p y k e
    exact ⟨y', k, e', a'.trans a⟩
  have actT : ∀ t, ActTcbA σ t → ActTcbA σ' t := fun t ⟨x, sc, e, es, a⟩ => by
    obtain ⟨x', e', sc'⟩ := kf t x e
    exact ⟨x', sc, e', sc'.trans es, act sc a⟩
  refine ⟨⟨fun d p t hm => ?_, fun e1 e2 => ?_, fun t x sc e1 e2 e3 => ?_⟩, fun t ht => ?_⟩
  · rw [kq] at hm
    obtain ⟨a, n⟩ := h.1.rq d p t hm
    exact ⟨actT t a, by rw [kr]; exact n⟩
  · have e1' : σ.schedulerAction = .resumeCurThread := by
      rcases ka with e | e
      · rw [← e]; exact e1
      · rw [e] at e1; cases e1
    rw [kc, ki] at e2
    obtain ⟨a, n⟩ := h.1.act e1' e2
    rw [kc]
    exact ⟨actT _ a, by rw [kr]; exact n⟩
  · obtain ⟨x0, e0, sc0, bl0⟩ := kb t x e1
    have := h.1.blk t x0 sc (e0) (by rw [← bl0 e2]; exact e2) (by rw [← sc0]; exact e3)
    exact act sc this
  · rw [kr] at ht
    exact actT t (h.2 t ht)

/-- **`activate_thread` keeps `FIA`.** -/
theorem activate_fia : HT FIA (fl4ActivateThread (Z := Unit)) (fun _ σ => FIA σ) :=
  fun σ hσ r hr => FIA.ofTKeep hσ ((inferInstance : TPresInst (fl4ActivateThread (Z := Unit))).pres σ r hr)

end

end Fl4ProofsA64.P3.Sched
