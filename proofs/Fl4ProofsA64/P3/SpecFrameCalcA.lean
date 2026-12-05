/-
P3 (aarch64, A64-P3 Stage-3 integration; Gate-2 ruling 00:33Z A–C, queue item 1): **a frame calculus for the spec
monad**, so that the *spec* effect of a scheduler step needs no per-step explicit state.

* `PresR R m`: every result state of `m` is `R`-related to its start state (`PreO R`: `R` is a preorder). Closed under
  `pure`, `bind`, the state readers, `modify`, `when`, `ite`, `mapM` and `whileLoop` (`PresR.*`).
* `SchedFrameA σ σ'` = `SpecSchedA σ σ'` (`P3/Stage3SchedPresA`) ∧ `SSzA σ σ'` ∧ the machine's user memory is kept. It is a
  preorder (`SpecSchedA.trans`).
* `SPresA m` = `PresR SchedFrameA m`. The writing primitives: `updateSchedContext`, `threadSet` (TCB function
  keeping the cap slots and VCPU links: `TcbSlotFn`), `asUser`, `setSchedulerAction`, ready / release queue updates,
  `doExtendedOp`, and `doMachineOp` of a user-memory-preserving machine operation (`MPresA`).

No premise; new module, no existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3SchedPresA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

/-- A preorder (the frame relations below). -/
class PreO {σ : Type} (R : σ → σ → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ {a b c}, R a b → R b c → R a c

/-- Every result state of `m` is `R`-related to the start state. -/
def PresR {σ α : Type} (R : σ → σ → Prop) (m : NonDet σ α) : Prop :=
  ∀ s, ∀ x ∈ (m s).1, R s x.2

namespace PresR
variable {σ α β : Type} {R : σ → σ → Prop} [PreO R]

theorem of_keep {m : NonDet σ α} (h : ∀ s, ∀ x ∈ (m s).1, x.2 = s) : PresR R m := fun s x hx => by
  rw [h s x hx]; exact PreO.refl s

theorem pure (a : α) : PresR R (NonDet.pure a : NonDet σ α) :=
  of_keep fun s x hx => by
    have : x = (a, s) := hx
    rw [this]

theorem bind {m : NonDet σ α} {f : α → NonDet σ β} (hm : PresR R m) (hf : ∀ a, PresR R (f a)) :
    PresR R (NonDet.bind m f) := fun s x hx => by
  obtain ⟨y, hy, hx'⟩ := hx
  exact PreO.trans (hm s y hy) (hf y.1 y.2 x hx')

theorem bind_pure (a : α) (f : α → NonDet σ β) (h : PresR R (f a)) :
    PresR R (NonDet.bind (NonDet.pure a) f) := fun s x hx => by
  obtain ⟨y, hy, hx'⟩ := hx
  have e : y = (a, s) := hy
  subst e
  exact h s x hx'

theorem get : PresR R (NonDet.get : NonDet σ σ) :=
  of_keep fun s x hx => by
    have : x = (s, s) := hx
    rw [this]

theorem gets (f : σ → α) : PresR R (NonDet.gets f) :=
  of_keep fun s x hx => by
    have : x = (f s, s) := hx
    rw [this]

theorem fail : PresR R (NonDet.fail : NonDet σ α) := fun s x hx => absurd hx (Set.notMem_empty _)

theorem assert (P : Prop) : PresR R (NonDet.assert P : NonDet σ Unit) :=
  of_keep fun s x hx => by
    obtain ⟨-, h⟩ := hx
    rw [h]

theorem assertOpt (o : Option α) : PresR R (NonDet.assertOpt o : NonDet σ α) := by
  cases o
  · exact fail
  · exact pure _

theorem getsThe (f : σ → Option α) : PresR R (NonDet.getsThe f) :=
  fun s x hx => by
    change x ∈ (NonDet.assertOpt (f s) s).1 at hx
    exact (assertOpt (R := R) (f s)) s x hx

theorem selectF (S : Set α × Prop) : PresR R (NonDet.selectF S : NonDet σ α) :=
  of_keep fun s x hx => hx.2

theorem modify (f : σ → σ) (h : ∀ s, R s (f s)) : PresR R (NonDet.modify f) := fun s x hx => by
  have : x = ((), f s) := hx
  rw [this]; exact h s

theorem when {P : Prop} {d : Decidable P} {m : NonDet σ Unit} (h : PresR R m) :
    PresR R (@NonDet.when σ P d m) := by
  unfold NonDet.when
  by_cases hP : P
  · simp only [hP, if_true]; exact h
  · simp only [hP, if_false]; exact pure _

theorem unless' {P : Prop} {d : Decidable P} {m : NonDet σ Unit} (h : PresR R m) :
    PresR R (@NonDet.unless σ P d m) := by
  unfold NonDet.unless
  by_cases hP : P
  · simp only [hP, if_true]; exact pure _
  · simp only [hP, if_false]; exact h

theorem ite' {P : Prop} {d : Decidable P} {a b : NonDet σ α} (ha : PresR R a) (hb : PresR R b) :
    PresR R (@ite _ P d a b) := by
  by_cases hP : P
  · simp only [hP, if_true]; exact ha
  · simp only [hP, if_false]; exact hb

theorem mapM {γ : Type} {f : γ → NonDet σ β} (hf : ∀ a, PresR R (f a)) (l : List γ) :
    PresR R (NonDet.mapM f l) := by
  induction l with
  | nil => exact pure _
  | cons a l ih =>
    show PresR R (NonDet.bind (f a) fun b => NonDet.bind (NonDet.mapM f l) fun bs => NonDet.pure (b :: bs))
    exact bind (hf a) fun b => bind ih fun bs => pure _

theorem whileLoop {C : α → σ → Prop} {B : α → NonDet σ α} (hB : ∀ a, PresR R (B a)) (r : α) :
    PresR R (NonDet.whileLoop C B r) := by
  intro s x hx
  have key : ∀ r s x, NonDet.WhileResults C B r s x → R s x.2 := by
    intro r s x h
    induction h with
    | done _ => exact PreO.refl _
    | step hC hb _ ih => exact PreO.trans (hB _ _ _ hb) ih
  exact key r s x hx

end PresR

/-! ## The scheduler frame -/

theorem TcbSlotKeepA.refl (x : Fl4SpecA64.Tcb) : TcbSlotKeepA x x := ⟨rfl, rfl, rfl⟩

theorem TcbSlotKeepA.trans {x y z : Fl4SpecA64.Tcb} (h1 : TcbSlotKeepA x y) (h2 : TcbSlotKeepA y z) :
    TcbSlotKeepA x z := ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem SpecSchedA.refl (σ : Fl4SpecA64.State Unit) : SpecSchedA σ σ :=
  ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SpecSchedA.trans {σ1 σ2 σ3 : Fl4SpecA64.State Unit} (h1 : SpecSchedA σ1 σ2) (h2 : SpecSchedA σ2 σ3) :
    SpecSchedA σ1 σ3 where
  kh p := by
    rcases h1.kh p with e1 | ⟨x, x', a, b, k⟩ | ⟨o, o', a, b, f⟩
    · rcases h2.kh p with e2 | ⟨x, x', a, b, k⟩ | ⟨o, o', a, b, f⟩
      · exact Or.inl (e2.trans e1)
      · exact Or.inr (Or.inl ⟨x, x', by rw [← e1]; exact a, b, k⟩)
      · exact Or.inr (Or.inr ⟨o, o', by rw [← e1]; exact a, b, f⟩)
    · rcases h2.kh p with e2 | ⟨u, u', a2, b2, k2⟩ | ⟨o2, o3, a2, b2, f2⟩
      · exact Or.inr (Or.inl ⟨x, x', a, e2.trans b, k⟩)
      · rw [b] at a2
        obtain rfl : x' = u := by injection a2 with a2; injection a2
        exact Or.inr (Or.inl ⟨x, u', a, b2, k.trans k2⟩)
      · rw [b] at a2; cases a2; exact absurd f2.kind FrameKindA.tcb_not
    · rcases h2.kh p with e2 | ⟨u, u', a2, b2, k2⟩ | ⟨o2, o3, a2, b2, f2⟩
      · exact Or.inr (Or.inr ⟨o, o', a, e2.trans b, f⟩)
      · rw [b] at a2; cases a2; exact absurd f.kind' FrameKindA.tcb_not
      · rw [b] at a2; cases a2
        exact Or.inr (Or.inr ⟨o, o3, a, b2, f.trans f2⟩)
  irqS := h2.irqS.trans h1.irqS
  irqN := h2.irqN.trans h1.irqN
  asid := h2.asid.trans h1.asid
  vcur := h2.vcur.trans h1.vcur
  cdt := h2.cdt.trans h1.cdt
  orig := h2.orig.trans h1.orig

/-- **The scheduler spec frame**: `SpecSchedA`, SC sizes kept, user memory kept. -/
def SchedFrameA (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  SpecSchedA σ σ' ∧ SSzA σ σ' ∧ σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory

instance : PreO SchedFrameA where
  refl σ := ⟨SpecSchedA.refl σ, SSzA.refl σ, rfl⟩
  trans h1 h2 := ⟨h1.1.trans h2.1, SSzA.trans h1.2.1 h2.2.1, h2.2.2.trans h1.2.2⟩

/-- A step that changes no heap object, IRQ / ASID / CDT / original-cap state, or user memory. -/
theorem SchedFrameA.of_eq {σ σ' : Fl4SpecA64.State Unit} (hk : σ'.kheap = σ.kheap)
    (h1 : σ'.interruptStates = σ.interruptStates) (h2 : σ'.interruptIrqNode = σ.interruptIrqNode)
    (h3 : σ'.archState.armAsidTable = σ.archState.armAsidTable) (h4 : σ'.cdt = σ.cdt)
    (h5 : σ'.isOriginalCap = σ.isOriginalCap) (h6 : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (h7 : σ'.archState.armCurrentVcpu = σ.archState.armCurrentVcpu) : SchedFrameA σ σ' :=
  ⟨⟨fun p => Or.inl (by rw [hk]), h1, h2, h3, h7, h4, h5⟩, SSzA.of_kheap hk, h6⟩

/-- Replace a TCB by one with the same cap slots and VCPU links. -/
theorem SchedFrameA.upd_tcb {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {x x' : Fl4SpecA64.Tcb}
    (h : σ.kheap p = some (.tcb x)) (k : TcbSlotKeepA x x') :
    SchedFrameA σ { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } := by
  refine ⟨⟨fun q => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun q y n hq => ?_, rfl⟩
  · by_cases e : q = p
    · subst e
      exact Or.inr (Or.inl ⟨x, x', h, by simp, k⟩)
    · exact Or.inl (by simp [Function.update_of_ne e])
  · by_cases e : q = p
    · subst e
      simp at hq
    · exact ⟨y, by simpa [Function.update_of_ne e] using hq⟩

/-- Replace an SC by one of the same size. -/
theorem SchedFrameA.upd_sc {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {y y' : Fl4SpecA64.SchedContext}
    {n : Nat} (h : σ.kheap p = some (.schedContext y n)) :
    SchedFrameA σ { σ with kheap := Function.update σ.kheap p (some (.schedContext y' n)) } := by
  refine ⟨⟨fun q => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun q z m hq => ?_, rfl⟩
  · by_cases e : q = p
    · subst e
      exact Or.inr (Or.inr ⟨.schedContext y n, .schedContext y' n, h, by simp, Or.inl ⟨y, n, y', n, rfl, rfl⟩⟩)
    · exact Or.inl (by simp [Function.update_of_ne e])
  · by_cases e : q = p
    · subst e
      simp at hq
      obtain ⟨-, rfl⟩ := hq
      exact ⟨y, h⟩
    · exact ⟨z, by simpa [Function.update_of_ne e] using hq⟩

/-- Scheduler-frame preservation of a spec computation. -/
abbrev SPresA {α : Type} (m : SMonad Unit α) : Prop := PresR SchedFrameA m

/-- A TCB function keeping the cap slots and VCPU links. -/
class TcbSlotFn (f : Fl4SpecA64.Tcb → Fl4SpecA64.Tcb) : Prop where
  keep : ∀ x, TcbSlotKeepA x (f x)

/-- Instance form of `SPresA` (so named spec functions are found by type-class search). -/
class SPresInst {α : Type} (m : SMonad Unit α) : Prop where
  pres : SPresA m

instance {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : SPresInst m]
    [hf : ∀ a, SPresInst (f a)] : SPresInst (m >>= f) :=
  ⟨PresR.bind hm.pres fun a => (hf a).pres⟩

instance {α : Type} (a : α) : SPresInst (pure a : SMonad Unit α) := ⟨PresR.pure a⟩

instance {α : Type} (f : State Unit → α) : SPresInst (NonDet.gets f : SMonad Unit α) := ⟨PresR.gets f⟩

instance : SPresInst (NonDet.get : SMonad Unit (State Unit)) := ⟨PresR.get⟩

instance {α : Type} (f : State Unit → Option α) : SPresInst (NonDet.getsThe f : SMonad Unit α) :=
  ⟨PresR.getsThe f⟩

instance {α : Type} (o : Option α) : SPresInst (NonDet.assertOpt o : SMonad Unit α) := ⟨PresR.assertOpt o⟩

instance (P : Prop) : SPresInst (NonDet.assert P : SMonad Unit Unit) := ⟨PresR.assert P⟩

instance {α : Type} : SPresInst (NonDet.fail : SMonad Unit α) := ⟨PresR.fail⟩

instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : SPresInst m] :
    SPresInst (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩

instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : SPresInst m] :
    SPresInst (@NonDet.unless (State Unit) P d m) := ⟨PresR.unless' h.pres⟩

instance {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : SPresInst a] [hb : SPresInst b] :
    SPresInst (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩

instance {β γ : Type} {f : γ → SMonad Unit β} [hf : ∀ a, SPresInst (f a)] (l : List γ) :
    SPresInst (NonDet.mapM f l) := ⟨PresR.mapM (fun a => (hf a).pres) l⟩

instance {α : Type} {C : α → State Unit → Prop} {B : α → SMonad Unit α} [hB : ∀ a, SPresInst (B a)] (r : α) :
    SPresInst (NonDet.whileLoop C B r) := ⟨PresR.whileLoop (fun a => (hB a).pres) r⟩

instance {α : Type} (S : Set α × Prop) : SPresInst (NonDet.selectF S : SMonad Unit α) := ⟨PresR.selectF S⟩

instance {α : Type} {f : α → SMonad Unit Unit} [hf : ∀ a, SPresInst (f a)] (o : Option α) :
    SPresInst (NonDet.maybeM f o) := by
  cases o
  · exact ⟨PresR.pure _⟩
  · exact hf _

/-- A state modification that keeps the heap, IRQ / ASID / CDT / original-cap state and user memory. -/
theorem SPresA.modify_fix (f : State Unit → State Unit) (hk : ∀ σ, (f σ).kheap = σ.kheap)
    (h1 : ∀ σ, (f σ).interruptStates = σ.interruptStates) (h2 : ∀ σ, (f σ).interruptIrqNode = σ.interruptIrqNode)
    (h3 : ∀ σ, (f σ).archState.armAsidTable = σ.archState.armAsidTable) (h4 : ∀ σ, (f σ).cdt = σ.cdt)
    (h5 : ∀ σ, (f σ).isOriginalCap = σ.isOriginalCap)
    (h6 : ∀ σ, (f σ).machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (h7 : ∀ σ, (f σ).archState.armCurrentVcpu = σ.archState.armCurrentVcpu) :
    SPresA (NonDet.modify f : SMonad Unit Unit) :=
  PresR.modify f fun σ => SchedFrameA.of_eq (hk σ) (h1 σ) (h2 σ) (h3 σ) (h4 σ) (h5 σ) (h6 σ) (h7 σ)

/-- **The structural tactic**: unfold the binds / conditionals of a spec computation and close the leaves by
type-class search (`SPresInst`) or by `SPresA.modify_fix` (a record update off the frame fields). -/
macro "spres" : tactic => `(tactic|
  repeat' (first
    | exact SPresInst.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | (refine SPresA.modify_fix _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    | dsimp only
    | split))

/-! ## The writing primitives -/

section prims
variable {σ : Fl4SpecA64.State Unit}

theorem getTcb_kheapA {t : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb} (h : getTcb (Z := Unit) t σ = some x) :
    σ.kheap t = some (.tcb x) := by
  unfold getTcb readObject at h
  cases hk : σ.kheap t with
  | none => rw [hk] at h; cases h
  | some o =>
    rw [hk] at h
    cases o <;> simp at h
    rw [h]

theorem setObject_memA {p : Fl4SpecA64.ObjRef} {o : Fl4SpecA64.KernelObject} {r : Unit × State Unit}
    (h : r ∈ (setObject (Z := Unit) p o σ).1) :
    ∃ ko, σ.kheap p = some ko ∧ r.2 = { σ with kheap := Function.update σ.kheap p (some o) } := by
  obtain ⟨y1, hy1, h⟩ := h
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := hy1
  cases hk : σ.kheap p with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, h⟩ := h
    have e2 : y2 = ((), σ) := hy2.2
    subst e2
    obtain ⟨y3, hy3, h⟩ := h
    have e3 : y3 = (σ, σ) := hy3
    subst e3
    have e4 : r = ((), { σ with kheap := Function.update σ.kheap p (some o) }) := h
    exact ⟨ko, rfl, by rw [e4]⟩

theorem threadSet_presA (f : Fl4SpecA64.Tcb → Fl4SpecA64.Tcb) [TcbSlotFn f] (t : Fl4SpecA64.ObjRef) :
    SPresA (threadSet (Z := Unit) f t) := by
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
    exact SchedFrameA.upd_tcb hx (TcbSlotFn.keep x)

theorem updateSchedContext_presA (f : Fl4SpecA64.SchedContext → Fl4SpecA64.SchedContext) (p : Fl4SpecA64.ObjRef) :
    SPresA (updateSchedContext (Z := Unit) p f) := by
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
      exact SchedFrameA.upd_sc hk
    | _ => exact absurd h (Set.notMem_empty _)

theorem asUser_presA {α : Type} (t : Fl4SpecA64.ObjRef) (f : UserMonad α) : SPresA (asUser (Z := Unit) t f) := by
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
    exact SchedFrameA.upd_tcb hx ⟨rfl, rfl, rfl⟩

theorem machineRestLift_umA {α : Type} (f : MachineRestMonad α) (ms : MachineState) (x : α × MachineState)
    (hx : x ∈ (machineRestLift f ms).1) : x.2.underlyingMemory = ms.underlyingMemory := by
  obtain ⟨y1, hy1, hx⟩ := hx
  have e1 : y1 = (ms.machineStateRest, ms) := hy1
  subst e1
  obtain ⟨⟨⟨a, mr'⟩, s2⟩, hy2, hx⟩ := hx
  have e2 : s2 = ms := hy2.2
  subst e2
  obtain ⟨y3, hy3, hx⟩ := hx
  have e3 : y3 = ((), { s2 with machineStateRest := mr' }) := hy3
  subst e3
  have e4 : x = (a, { s2 with machineStateRest := mr' }) := hx
  rw [e4]

theorem doMachineOp_presA {α : Type} (mop : NonDet MachineState α)
    (h : ∀ ms, ∀ x ∈ (mop ms).1, x.2.underlyingMemory = ms.underlyingMemory) :
    SPresA (doMachineOp (Z := Unit) mop) := by
  intro σ r hr
  obtain ⟨y1, hy1, hr⟩ := hr
  have e1 : y1 = (σ.machineState, σ) := hy1
  subst e1
  obtain ⟨⟨⟨a, ms'⟩, s2⟩, hy2, hr⟩ := hr
  have hm : (a, ms') ∈ (mop σ.machineState).1 := hy2.1
  have e2 : s2 = σ := hy2.2
  subst e2
  obtain ⟨y3, hy3, hr⟩ := hr
  have e3 : y3 = ((), { s2 with machineState := ms' }) := hy3
  subst e3
  have e4 : r = (a, { s2 with machineState := ms' }) := hr
  rw [e4]
  exact SchedFrameA.of_eq rfl rfl rfl rfl rfl rfl (h _ _ hm) rfl

end prims

end

end Fl4ProofsA64.P3.Sched
