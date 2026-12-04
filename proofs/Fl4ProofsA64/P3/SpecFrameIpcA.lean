/-
P3 (aarch64, A64-P3 Stage-3 integration; queue item R1-R3, contract §10 (a)): **the IPC / notification spec functions keep
`SchedFrameA`**: `sendSignal`, `cancelIpc` (with `blockedCancelIpc`, `cancelSignal`, `replyRemoveTcb`), the queue
operations `tcbEpDequeue` / `tcbNtfnAppend` / ..., `replyPush`, `replyUnlinkTcb`, `schedContextDonate`, `maybeDonateSc`,
`updateWaitingNtfn`, `sendIpcBlocked`. Pure spec statements (no concrete state, no premise). New module.

The calculus of `P3/SpecFrameCalcA` already allows notification / endpoint / reply / SC replacement (`FrameStepA`) and
TCBs with the same cap slots; the new leaves are the simple-object accessors.
-/
import Fl4ProofsA64.P3.Stage3PartialSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

instance {α : Type} (a : α) : SPresInst (NonDet.pure a : SMonad Unit α) := ⟨PresR.pure a⟩

/-! ## Simple objects (endpoint / notification / reply) -/

/-- A simple-object constructor: replacing one by another of its kind is a `FrameStepA`. -/
class SimpleCtorA {α : Type} (C : α → KernelObject) : Prop where
  step : ∀ a b, FrameStepA (C a) (C b)
  nosc : ∀ a y n, C a ≠ .schedContext y n
  notcb : ∀ a x, C a ≠ .tcb x

instance : SimpleCtorA KernelObject.endpoint :=
  ⟨fun a b => Or.inr (Or.inr (Or.inl ⟨a, b, rfl, rfl⟩)), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
instance : SimpleCtorA KernelObject.notification :=
  ⟨fun a b => Or.inr (Or.inl ⟨a, b, rfl, rfl⟩), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
instance : SimpleCtorA KernelObject.reply :=
  ⟨fun a b => Or.inr (Or.inr (Or.inr ⟨a, b, rfl, rfl⟩)), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩

/-- Replace a non-SC object by one that is a `FrameStepA` successor and not an SC. -/
theorem SchedFrameA.upd_simple {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef}
    {o o' : Fl4SpecA64.KernelObject} (h : σ.kheap p = some o) (f : FrameStepA o o')
    (hn : ∀ y n, o' ≠ .schedContext y n) :
    SchedFrameA σ { σ with kheap := Function.update σ.kheap p (some o') } := by
  refine ⟨⟨fun q => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun q y n hq => ?_, rfl⟩
  · by_cases e : q = p
    · subst e
      exact Or.inr (Or.inr ⟨o, o', h, by simp, f⟩)
    · exact Or.inl (by simp [Function.update_of_ne e])
  · by_cases e : q = p
    · subst e
      have hq' : o' = .schedContext y n := by simpa using hq
      exact absurd hq' (hn y n)
    · exact ⟨y, by simpa [Function.update_of_ne e] using hq⟩

theorem setSimpleKo_memA {α : Type} [Nonempty α] (C : α → KernelObject) (ptr : ObjRef) (a : α)
    {σ : Fl4SpecA64.State Unit} {r : Unit × Fl4SpecA64.State Unit}
    (h : r ∈ (setSimpleKo (Z := Unit) C ptr a σ).1) :
    ∃ y, σ.kheap ptr = some (C y) ∧
      r.2 = { σ with kheap := Function.update σ.kheap ptr (some (C a)) } := by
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
    obtain ⟨y3, hy3, h⟩ := h
    have e3 : y3 = ((), σ) := hy3.2
    subst e3
    have hex : ∃ y, C y = ko := by
      by_contra hne
      apply hy3.1
      unfold partialInv
      rw [if_neg]
      rintro ⟨y, hy, -⟩
      exact hne ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := hex
    obtain ⟨ko', hko', hr2⟩ := setObject_memA h
    exact ⟨y, rfl, hr2⟩

theorem setSimpleKo_presA {α : Type} [Nonempty α] (C : α → KernelObject) [SimpleCtorA C] (ptr : ObjRef) (a : α) :
    SPresA (setSimpleKo (Z := Unit) C ptr a) := by
  intro σ r hr
  obtain ⟨y, hk, hr2⟩ := setSimpleKo_memA C ptr a hr
  rw [hr2]
  exact SchedFrameA.upd_simple hk (SimpleCtorA.step y a) (SimpleCtorA.nosc a)

instance {α : Type} [Nonempty α] (C : α → KernelObject) [SimpleCtorA C] (ptr : ObjRef) (a : α) :
    SPresInst (setSimpleKo (Z := Unit) C ptr a) := ⟨setSimpleKo_presA C ptr a⟩

instance {α : Type} [Nonempty α] (C : α → KernelObject) (ptr : ObjRef) :
    SPresInst (getSimpleKo (Z := Unit) C ptr) := ⟨by unfold getSimpleKo; spres⟩

instance {α : Type} [Nonempty α] (C : α → KernelObject) (f : α → Option ObjRef) (ptr : ObjRef) :
    SPresInst (getSkObjRef (Z := Unit) C f ptr) := ⟨by unfold getSkObjRef; spres⟩

instance {α : Type} [Nonempty α] (C : α → KernelObject) [SimpleCtorA C]
    (f : (Option ObjRef → Option ObjRef) → α → α) (ref : ObjRef) (new : Option ObjRef) :
    SPresInst (updateSkObjRef (Z := Unit) C f ref new) := ⟨by unfold updateSkObjRef; spres⟩

/-! ## TCB writers -/

instance (f : Option Fault) : TcbSlotFn (fun tcb : Tcb => { tcb with tcbFault := f }) := ⟨fun _ => ⟨rfl, rfl, rfl⟩⟩

/-! ## Queue operations -/

instance {α β : Type} [Nonempty β] (t : α) (ts : List α) (f : α → RMonad Unit β) (R : β → β → Prop) :
    SPresInst (orderedInsert (Z := Unit) t ts f R) := ⟨by unfold orderedInsert; spres⟩
instance (t : ObjRef) (qs : List ObjRef) : SPresInst (tcbAppend (Z := Unit) t qs) := ⟨by unfold tcbAppend; spres⟩
instance (t e : ObjRef) : SPresInst (tcbEpDequeue (Z := Unit) t e) := ⟨by unfold tcbEpDequeue; spres⟩
instance (t e : ObjRef) : SPresInst (tcbNtfnDequeue (Z := Unit) t e) := ⟨by unfold tcbNtfnDequeue; spres⟩
instance (t e : ObjRef) (b : Bool) : SPresInst (tcbEpAppend (Z := Unit) t e b) := ⟨by unfold tcbEpAppend; spres⟩
instance (t e : ObjRef) : SPresInst (tcbNtfnAppend (Z := Unit) t e) := ⟨by unfold tcbNtfnAppend; spres⟩

/-! ## Scheduling-context donation and replies -/

instance (t : ObjRef) : SPresInst (tcbReleaseEnqueue (Z := Unit) t) := ⟨by unfold tcbReleaseEnqueue; spres⟩
instance (p : ObjRef) : SPresInst (postpone (Z := Unit) p) := ⟨by unfold postpone; spres⟩
instance (p : ObjRef) : SPresInst (schedContextResume (Z := Unit) p) := ⟨by unfold schedContextResume; spres⟩
instance (t : ObjRef) : SPresInst (testReschedule (Z := Unit) t) := ⟨by unfold testReschedule; spres⟩
instance (sc t : ObjRef) : SPresInst (schedContextDonate (Z := Unit) sc t) :=
  ⟨by unfold schedContextDonate; spres⟩
instance (t n : ObjRef) : SPresInst (maybeDonateSc (Z := Unit) t n) := ⟨by unfold maybeDonateSc; spres⟩
instance (n t : ObjRef) : SPresInst (maybeReturnSc (Z := Unit) n t) := ⟨by unfold maybeReturnSc; spres⟩
instance (sc r : ObjRef) : SPresInst (replyUnlinkSc (Z := Unit) sc r) := ⟨by unfold replyUnlinkSc; spres⟩
instance (t r : ObjRef) : SPresInst (replyUnlinkTcb (Z := Unit) t r) := ⟨by unfold replyUnlinkTcb; spres⟩
instance (c r : ObjRef) : SPresInst (replyRemove (Z := Unit) c r) := ⟨by unfold replyRemove; spres⟩
instance (t r : ObjRef) : SPresInst (replyRemoveTcb (Z := Unit) t r) := ⟨by unfold replyRemoveTcb; spres⟩
instance (sc r : ObjRef) : SPresInst (bindScReply (Z := Unit) sc r) := ⟨by unfold bindScReply; spres⟩
instance (c e r : ObjRef) (d : Bool) : SPresInst (replyPush (Z := Unit) c e r d) :=
  ⟨by unfold replyPush; spres⟩

/-! ## Cancellation and signals -/

instance (s : ThreadState) : SPresInst (getBlockingObject (Z := Unit) s) := ⟨by unfold getBlockingObject; spres⟩
instance (s : ThreadState) (t : ObjRef) (r : Option ObjRef) : SPresInst (blockedCancelIpc (Z := Unit) s t r) :=
  ⟨by unfold blockedCancelIpc; spres⟩
instance (t n : ObjRef) : SPresInst (cancelSignal (Z := Unit) t n) := ⟨by unfold cancelSignal; spres⟩
instance (t : ObjRef) : SPresInst (cancelIpc (Z := Unit) t) := ⟨by unfold cancelIpc; spres⟩
instance (n : ObjRef) (q : List ObjRef) (b : Badge) : SPresInst (updateWaitingNtfn (Z := Unit) n q b) :=
  ⟨by unfold updateWaitingNtfn; spres⟩
instance (t e : ObjRef) (b : Badge) (g gr c : Bool) : SPresInst (sendIpcBlocked (Z := Unit) t e b g gr c) :=
  ⟨by unfold sendIpcBlocked; spres⟩

/-- **R1 (spec, signals).** `send_signal` keeps the scheduler frame. -/
instance (n : ObjRef) (b : Badge) : SPresInst (sendSignal (Z := Unit) n b) := ⟨by unfold sendSignal; spres⟩

theorem sendSignal_presA (n : ObjRef) (b : Badge) : SPresA (sendSignal (Z := Unit) n b) :=
  (inferInstance : SPresInst (sendSignal (Z := Unit) n b)).pres

theorem cancelIpc_presA (t : ObjRef) : SPresA (cancelIpc (Z := Unit) t) :=
  (inferInstance : SPresInst (cancelIpc (Z := Unit) t)).pres

instance (sc : ObjRef) : SPresInst (fl4SchedContextUpdateConsumed (Z := Unit) sc) :=
  ⟨by unfold fl4SchedContextUpdateConsumed; spres⟩
instance (t : ObjRef) : SPresInst (isValidTimeoutHandler (Z := Unit) t) :=
  ⟨by unfold isValidTimeoutHandler; spres⟩
instance (t : ObjRef) (i : MessageInfo) : SPresInst (setMessageInfo (Z := Unit) t i) :=
  ⟨by unfold setMessageInfo; spres⟩

/-! ## Conditional frames (the timeout send: the sender's fault is a timeout fault) -/

/-- Every result state of `m` is `R`-related to its start state, from start states satisfying `P`. -/
def PresRC {σ α : Type} (R : σ → σ → Prop) (P : σ → Prop) (m : NonDet σ α) : Prop :=
  ∀ s, P s → ∀ x ∈ (m s).1, R s x.2

namespace PresRC
variable {σ α β : Type} {R : σ → σ → Prop} [PreO R] {P : σ → Prop}

theorem of_pres {m : NonDet σ α} (h : PresR R m) : PresRC R P m := fun s _ x hx => h s x hx

theorem bind_last {m : NonDet σ α} {f : α → NonDet σ β} (hm : PresRC R P m) (hf : ∀ a, PresR R (f a)) :
    PresRC R P (NonDet.bind m f) := fun s hs x hx => by
  obtain ⟨y, hy, hx'⟩ := hx
  exact PreO.trans (hm s hs y hy) (hf y.1 y.2 x hx')

theorem bind_inv {m : NonDet σ α} {f : α → NonDet σ β}
    (hm : ∀ s, P s → ∀ x ∈ (m s).1, R s x.2 ∧ P x.2) (hf : ∀ a, PresRC R P (f a)) :
    PresRC R P (NonDet.bind m f) := fun s hs x hx => by
  obtain ⟨y, hy, hx'⟩ := hx
  obtain ⟨h1, h2⟩ := hm s hs y hy
  exact PreO.trans h1 (hf y.1 y.2 h2 x hx')

theorem bind_fail {f : α → NonDet σ β} : PresRC R P (NonDet.bind NonDet.fail f) := fun s _ x hx => by
  obtain ⟨y, hy, -⟩ := hx
  exact absurd hy (Set.notMem_empty _)

end PresRC

theorem PresR.bind_est {σ α β : Type} {R : σ → σ → Prop} [PreO R] {P : σ → Prop} {m : NonDet σ α}
    {f : α → NonDet σ β} (hm : PresR R m) (hP : ∀ s, ∀ x ∈ (m s).1, P x.2) (hf : ∀ a, PresRC R P (f a)) :
    PresR R (NonDet.bind m f) := fun s x hx => by
  obtain ⟨y, hy, hx'⟩ := hx
  exact PreO.trans (hm s y hy) (hf y.1 y.2 (hP s y hy) x hx')

theorem PresR.bind_val {σ α β : Type} {R : σ → σ → Prop} [PreO R] {Q : α → Prop} {m : NonDet σ α}
    {f : α → NonDet σ β} (hm : ∀ s, ∀ x ∈ (m s).1, R s x.2 ∧ Q x.1) (hf : ∀ a, Q a → PresR R (f a)) :
    PresR R (NonDet.bind m f) := fun s x hx => by
  obtain ⟨y, hy, hx'⟩ := hx
  obtain ⟨h1, h2⟩ := hm s y hy
  exact PreO.trans h1 (hf y.1 h2 y.2 x hx')

/-- TCBs are kept (up to nothing): every TCB of the start state is the same TCB afterwards. -/
def TcbKeepA (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  ∀ p y, σ.kheap p = some (.tcb y) → σ'.kheap p = some (.tcb y)

instance : PreO TcbKeepA := ⟨fun _ _ _ h => h, fun h1 h2 p y hy => h2 p y (h1 p y hy)⟩

/-- Instance form of `PresR TcbKeepA`. -/
class TKInst {α : Type} (m : SMonad Unit α) : Prop where
  pres : PresR TcbKeepA m

instance {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : TKInst m] [hf : ∀ a, TKInst (f a)] :
    TKInst (m >>= f) := ⟨PresR.bind hm.pres fun a => (hf a).pres⟩
instance {α : Type} (a : α) : TKInst (pure a : SMonad Unit α) := ⟨PresR.pure a⟩
instance {α : Type} (a : α) : TKInst (NonDet.pure a : SMonad Unit α) := ⟨PresR.pure a⟩
instance {α : Type} (f : State Unit → α) : TKInst (NonDet.gets f : SMonad Unit α) := ⟨PresR.gets f⟩
instance : TKInst (NonDet.get : SMonad Unit (State Unit)) := ⟨PresR.get⟩
instance {α : Type} (f : State Unit → Option α) : TKInst (NonDet.getsThe f : SMonad Unit α) := ⟨PresR.getsThe f⟩
instance {α : Type} (o : Option α) : TKInst (NonDet.assertOpt o : SMonad Unit α) := ⟨PresR.assertOpt o⟩
instance (P : Prop) : TKInst (NonDet.assert P : SMonad Unit Unit) := ⟨PresR.assert P⟩
instance {α : Type} : TKInst (NonDet.fail : SMonad Unit α) := ⟨PresR.fail⟩
instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : TKInst m] :
    TKInst (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩
instance {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : TKInst a] [hb : TKInst b] :
    TKInst (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩

macro "tkres" : tactic => `(tactic|
  repeat' (first
    | exact TKInst.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.ite' ?_ ?_
    | dsimp only
    | split))

instance (p : ObjRef) : TKInst (getObject (Z := Unit) p) := ⟨by unfold getObject; tkres⟩
instance {α : Type} [Nonempty α] (C : α → KernelObject) (ptr : ObjRef) :
    TKInst (getSimpleKo (Z := Unit) C ptr) := ⟨by unfold getSimpleKo; tkres⟩

theorem setSimpleKo_tkA {α : Type} [Nonempty α] (C : α → KernelObject) [SimpleCtorA C] (ptr : ObjRef) (a : α) :
    PresR TcbKeepA (setSimpleKo (Z := Unit) C ptr a) := by
  intro σ r hr p x hx
  obtain ⟨y, hk, hr2⟩ := setSimpleKo_memA C ptr a hr
  rw [hr2]
  have hne : p ≠ ptr := by
    rintro rfl
    rw [hk] at hx
    exact SimpleCtorA.notcb y x (Option.some.inj hx)
  simpa [Function.update_of_ne hne] using hx

instance {α : Type} [Nonempty α] (C : α → KernelObject) [SimpleCtorA C] (ptr : ObjRef) (a : α) :
    TKInst (setSimpleKo (Z := Unit) C ptr a) := ⟨setSimpleKo_tkA C ptr a⟩

instance {α : Type} (f : Tcb → α) (t : ObjRef) : TKInst (threadGet (Z := Unit) f t) :=
  ⟨by unfold threadGet; tkres⟩
instance (r : ObjRef) : TKInst (getThreadState (Z := Unit) r) := ⟨by unfold getThreadState; tkres⟩
instance (p : CslotPtr) : TKInst (getCap (Z := Unit) p) := ⟨by unfold getCap; tkres⟩
instance (lookup : Bool) (t : ObjRef) : TKInst (lookupIpcBuffer (Z := Unit) lookup t) :=
  ⟨by unfold lookupIpcBuffer; tkres⟩
instance (t e : ObjRef) : TKInst (tcbEpDequeue (Z := Unit) t e) := ⟨by unfold tcbEpDequeue; tkres⟩

/-- The sender's TCB carries a timeout fault. -/
def Pf (t : ObjRef) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∃ tcb, σ.kheap t = some (.tcb tcb) ∧ ∃ b, tcb.tcbFault = some (.timeout b)

theorem Pf.of_keep {t : ObjRef} {σ σ' : Fl4SpecA64.State Unit} (h : TcbKeepA σ σ') (hp : Pf t σ) : Pf t σ' := by
  obtain ⟨x, hx, b, hb⟩ := hp
  exact ⟨x, h t x hx, b, hb⟩

theorem inv_of {α : Type} (t : ObjRef) (m : SMonad Unit α) [hs : SPresInst m] [hk : TKInst m] :
    ∀ s, Pf t s → ∀ x ∈ (m s).1, SchedFrameA s x.2 ∧ Pf t x.2 :=
  fun s hp x hx => ⟨hs.pres s x hx, Pf.of_keep (hk.pres s x hx) hp⟩

theorem threadGet_valA {α : Type} (f : Tcb → α) {t : ObjRef} {σ : Fl4SpecA64.State Unit} {tcb : Tcb}
    (h : σ.kheap t = some (.tcb tcb)) {x : α × Fl4SpecA64.State Unit}
    (hx : x ∈ (threadGet (Z := Unit) f t σ).1) : x = (f tcb, σ) := by
  obtain ⟨y1, hy1, hx1⟩ := hx
  have hg : getTcb (Z := Unit) t σ = some tcb := by simp [getTcb, readObject, h]
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  rw [hg] at hy1'
  have e1 : y1 = (tcb, σ) := hy1'
  subst e1
  exact mem_pureA hx1

theorem PresRC.bind_threadGet {α β : Type} {P : Fl4SpecA64.State Unit → Prop} (f : Tcb → α) (t : ObjRef)
    {g : α → SMonad Unit β}
    (h : ∀ s, P s → ∃ tcb, s.kheap t = some (.tcb tcb) ∧ ∀ x ∈ ((g (f tcb)) s).1, SchedFrameA s x.2) :
    PresRC SchedFrameA P (NonDet.bind (threadGet (Z := Unit) f t) g) := fun s hs x hx => by
  obtain ⟨y1, hy1, hx1⟩ := hx
  obtain ⟨tcb, hk, H⟩ := h s hs
  have e := threadGet_valA f hk hy1
  subst e
  exact H x hx1

theorem PresRC.bind_threadGet' {α β : Type} {P : Fl4SpecA64.State Unit → Prop} (f : Tcb → α) (t : ObjRef)
    {g : α → SMonad Unit β}
    (h : ∀ s, P s → ∃ tcb, s.kheap t = some (.tcb tcb) ∧ PresR SchedFrameA (g (f tcb))) :
    PresRC SchedFrameA P (NonDet.bind (threadGet (Z := Unit) f t) g) :=
  PresRC.bind_threadGet f t fun s hs => by
    obtain ⟨tcb, hk, H⟩ := h s hs
    exact ⟨tcb, hk, fun x hx => H s x hx⟩

/-- The timeout fault message is short (at most 2 words) and keeps the frame. -/
theorem fl4MakeFaultMsg_timeout_valA (b : Data) (t : ObjRef) :
    ∀ σ, ∀ x ∈ (fl4MakeFaultMsg (Z := Unit) (.timeout b) t σ).1,
      SchedFrameA σ x.2 ∧ x.1.2.length ≤ 2 := by
  intro σ x hx
  unfold fl4MakeFaultMsg at hx
  dsimp only at hx
  obtain ⟨y1, hy1, hx1⟩ := hx
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some tcb =>
    rw [hg] at hy1'
    have e1 : y1 = (tcb, σ) := hy1'
    subst e1
    cases hsc : tcb.tcbSchedContext with
    | none =>
      simp only [hsc] at hx1
      have := mem_pureA hx1
      subst this
      exact ⟨PreO.refl σ, by simp⟩
    | some sc =>
      simp only [hsc] at hx1
      obtain ⟨y2, hy2, hx2⟩ := hx1
      have := mem_pureA hx2
      subst this
      exact ⟨(inferInstance : SPresInst (fl4SchedContextUpdateConsumed (Z := Unit) sc)).pres σ y2 hy2,
        by simp [wordsFromTime]⟩

theorem msg_registers_length_A : msg_registers.length = 4 := by
  simp [msg_registers, msgRegisters, Register.x2ToX5]

theorem fl4DoFaultTransfer_timeoutA (badge : Data) (sender receiver : ObjRef) (buf : Option ObjRef) :
    PresRC SchedFrameA (Pf sender) (fl4DoFaultTransfer (Z := Unit) badge sender receiver buf) := by
  unfold fl4DoFaultTransfer
  refine PresRC.bind_threadGet' _ _ ?_
  intro s hs
  obtain ⟨tcb, hk, b, hb⟩ := hs
  refine ⟨tcb, hk, ?_⟩
  simp only [hb]
  refine PresR.bind_pure _ _ ?_
  refine PresR.bind_val (Q := fun lm : Data × List Data => lm.2.length ≤ 2) (fl4MakeFaultMsg_timeout_valA b sender)
    (fun lm hlm => ?_)
  obtain ⟨label, msg⟩ := lm
  dsimp only at hlm ⊢
  haveI : SPresInst (setMrs (Z := Unit) receiver buf msg) :=
    ⟨setMrs_presA _ _ _ (by rw [msg_registers_length_A]; omega)⟩
  spres

theorem fl4DoIpcTransfer_timeoutC (sender : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (receiver : ObjRef) :
    PresRC SchedFrameA (Pf sender) (fl4DoIpcTransfer (Z := Unit) sender ep badge grant receiver) := by
  unfold fl4DoIpcTransfer
  refine PresRC.bind_inv (inv_of sender _) (fun rb => ?_)
  refine PresRC.bind_threadGet _ _ ?_
  intro s hs
  obtain ⟨tcb, hk, b, hb⟩ := hs
  refine ⟨tcb, hk, ?_⟩
  simp only [hb]
  intro x hx
  exact fl4DoFaultTransfer_timeoutA badge sender receiver rb s ⟨tcb, hk, b, hb⟩ x hx

theorem threadSet_fault_PfA (t : ObjRef) (b : Data) :
    ∀ σ, ∀ x ∈ (threadSet (Z := Unit) (fun tcb : Tcb => { tcb with tcbFault := some (.timeout b) }) t σ).1,
      Pf t x.2 := by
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
    exact ⟨{ x with tcbFault := some (.timeout b) }, by simp, b, rfl⟩

theorem fl4SendIpc_timeoutC (block call : Bool) (badge : Badge) (cg cgr cd : Bool) (thread epptr : ObjRef) :
    PresRC SchedFrameA (Pf thread) (fl4SendIpc (Z := Unit) block call badge cg cgr cd thread epptr) := by
  unfold fl4SendIpc
  refine PresRC.bind_inv (inv_of thread _) (fun ep => ?_)
  cases ep with
  | idleEP => cases block <;> exact PresRC.of_pres (by spres)
  | sendEP q => cases block <;> exact PresRC.of_pres (by spres)
  | recvEP q =>
    cases q with
    | nil => exact PresRC.of_pres (by spres)
    | cons dest q =>
      refine PresRC.bind_inv (inv_of thread _) (fun _ => ?_)
      refine PresRC.bind_inv (inv_of thread _) (fun recvState => ?_)
      cases recvState with
      | blockedOnReceive a r d =>
        dsimp only
        refine PresRC.bind_inv (inv_of thread _) (fun reply => ?_)
        refine PresRC.bind_last (fl4DoIpcTransfer_timeoutC _ _ _ _ _) (fun _ => ?_)
        spres
      | _ => dsimp only; exact PresRC.bind_fail

theorem fl4SendFaultIpc_timeoutA (tptr : ObjRef) (handlerCap : Cap) (b : Data) (canDonate : Bool) :
    SPresA (fl4SendFaultIpc (Z := Unit) tptr handlerCap (.timeout b) canDonate) := by
  unfold fl4SendFaultIpc
  cases handlerCap with
  | endpointCap r bd rights =>
    dsimp only
    refine PresR.bind_est (threadSet_presA _ tptr) (threadSet_fault_PfA tptr b) (fun _ => ?_)
    refine PresRC.bind_last (fl4SendIpc_timeoutC _ _ _ _ _ _ _ _) (fun _ => ?_)
    spres
  | nullCap => dsimp only; spres
  | _ => dsimp only; spres

/-- **R3 (spec, timeout send).** `fl4HandleTimeout t (.timeout b)` keeps the scheduler frame. -/
theorem fl4HandleTimeout_presA (t : ObjRef) (b : Data) : SPresA (fl4HandleTimeout (Z := Unit) t (.timeout b)) := by
  haveI : ∀ (c : Cap) (d : Bool), SPresInst (fl4SendFaultIpc (Z := Unit) t c (.timeout b) d) :=
    fun c d => ⟨fl4SendFaultIpc_timeoutA t c b d⟩
  unfold fl4HandleTimeout
  spres

/-! ## R2 (spec): the IRQ arm -/

/-- The machine's user memory is kept. -/
def UmKeepA (ms ms' : MachineState) : Prop := ms'.underlyingMemory = ms.underlyingMemory

instance : PreO UmKeepA := ⟨fun _ => rfl, fun h1 h2 => h2.trans h1⟩

theorem PresR.app {σ α : Type} {R : σ → σ → Prop} {m : NonDet σ α} (h : PresR R m) {s : σ} {x : α × σ}
    (hx : x ∈ (m s).1) : R s x.2 := h s x hx

theorem maskInterrupt_umA (m : Bool) (irq : Irq) : PresR UmKeepA (maskInterrupt m irq) := by
  unfold maskInterrupt
  exact PresR.modify _ (fun _ => rfl)

theorem ackInterrupt_umA (irq : Irq) : PresR UmKeepA (ackInterrupt irq) := by
  unfold ackInterrupt
  exact PresR.pure _

theorem ackDeadlineIRQ_umA : PresR UmKeepA ackDeadlineIRQ := by
  unfold ackDeadlineIRQ
  exact ackInterrupt_umA _

theorem getActiveIRQ_umA (b : Bool) : PresR UmKeepA (getActiveIRQ b) := by
  unfold getActiveIRQ
  refine PresR.bind (PresR.gets _) (fun _ => ?_)
  refine PresR.bind (PresR.modify _ (fun _ => rfl)) (fun _ => ?_)
  refine PresR.bind (PresR.gets _) (fun _ => ?_)
  exact PresR.ite' (PresR.pure _) (PresR.pure _)

instance (m : Bool) (irq : Irq) : SPresInst (doMachineOp (Z := Unit) (maskInterrupt m irq)) :=
  ⟨doMachineOp_presA _ (maskInterrupt_umA m irq)⟩
instance (irq : Irq) : SPresInst (doMachineOp (Z := Unit) (ackInterrupt irq)) :=
  ⟨doMachineOp_presA _ (ackInterrupt_umA irq)⟩
instance : SPresInst (doMachineOp (Z := Unit) ackDeadlineIRQ) := ⟨doMachineOp_presA _ ackDeadlineIRQ_umA⟩
instance (b : Bool) : SPresInst (doMachineOp (Z := Unit) (getActiveIRQ b)) :=
  ⟨doMachineOp_presA _ (getActiveIRQ_umA b)⟩

instance (irq : Irq) : SPresInst (getIrqSlot (Z := Unit) irq) := ⟨by unfold getIrqSlot; spres⟩
instance (irq : Irq) : SPresInst (archMaskIrqSignal (Z := Unit) irq) := ⟨by unfold archMaskIrqSignal; spres⟩

theorem PresRC.bind_gets {α β : Type} {P : Fl4SpecA64.State Unit → Prop} (f : Fl4SpecA64.State Unit → α)
    {g : α → SMonad Unit β} (h : ∀ s, P s → ∀ x ∈ ((g (f s)) s).1, SchedFrameA s x.2) :
    PresRC SchedFrameA P (NonDet.bind (NonDet.gets f) g) := fun s hs x hx => by
  obtain ⟨y1, hy1, hx1⟩ := hx
  have e : y1 = (f s, s) := hy1
  subst e
  exact h s hs x hx1

/-- **R2 (spec, IRQ arm).** `handle_interrupt irq` keeps the scheduler frame on a non-reserved line (the reserved
arm — `vgic_maintenance`, `vppi_event` — writes VCPU objects: S4's). -/
theorem handleInterrupt_presC (irq : Irq) :
    PresRC SchedFrameA (fun σ => σ.interruptStates irq ≠ .irqReserved) (handleInterrupt (Z := Unit) irq) := by
  unfold handleInterrupt
  split
  · exact PresRC.of_pres (doMachineOp_presA _ (PresR.bind (maskInterrupt_umA _ _) (fun _ => ackInterrupt_umA _)))
  · refine PresRC.bind_gets (fun s => s.interruptStates irq) (fun s hs x hx => ?_)
    revert hx hs
    cases hst : s.interruptStates irq with
    | irqSignal => intro hs hx; exact PresR.app (by spres) hx
    | irqTimer => intro hs hx; exact PresR.app (by spres) hx
    | irqInactive => intro hs hx; exact PresR.app (by spres) hx
    | irqReserved => intro hs; exact absurd rfl hs

end

end Fl4ProofsA64.P3.Sched
