/-
P3x (aarch64, a64p8 line W4-p3x, V1): **kernel-level `NoExtObjects ∧ NoExtCaps` preservation, the framework**
(DESIGN §9 "P3x", PORTING "P3x", x86 VIRT-PLAN §11 R7).

* `ObjOk ko`: the object holds no extension cap and is no `ext` / VCPU arch object; a TCB has no VCPU link, no run
  link and is not `runningVM`. `NE σ` (all objects `ObjOk`, `armCurrentVcpu = none`) **is** `NoExtObjects σ ∧
  NoExtCaps σ` (`NE_iff`).
* `NeR σ σ' := NE σ → NE σ'`, a preorder; `PI R m` is `PresR R m` as a type class (the `PresR` calculus of
  `P3/SpecFrameCalcA`), `pi` the structural tactic (the twin of `spres`). Leaves: `setObject` of an `ObjOk`
  object, `threadSet` of a function keeping `ObjOk` (`TcbNeFn`), `set_cap` of a non-extension cap (`setCap_ne`), `asUser`,
  and the non-heap modifications (`NeR.of_eq`).

No named premise; pure `Fl4SpecA64` statements. New module.
-/
import Fl4ProofsA64.P3.SpecFrameIpcA
import Fl4ProofsA64.P3.SpecFrA
import Fl4SpecA64.Ext.P3xBase
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

/-- The object is extension-free. -/
def ObjOk (ko : KernelObject) : Prop :=
  (∀ c ∈ capsOf ko, ¬ IsExtCap c) ∧ (∀ o, ko ≠ .archObj (.ext o)) ∧ (∀ v, ko ≠ .archObj (.vcpu v)) ∧
    ∀ t, ko = .tcb t → t.tcbArch.tcbVcpu = none ∧ t.tcbExt.tcbRunVcpu = none ∧ t.tcbState ≠ .ext .runningVM

/-- `NoExtObjects ∧ NoExtCaps`, per object. -/
def NE (σ : State Unit) : Prop := (∀ p ko, σ.kheap p = some ko → ObjOk ko) ∧ σ.archState.armCurrentVcpu = none

theorem NE_iff (σ : State Unit) : (NoExtObjects σ ∧ NoExtCaps σ) ↔ NE σ := by
  constructor
  · rintro ⟨hn, hc⟩
    refine ⟨fun p ko h => ⟨hc p ko h, ?_, ?_, ?_⟩, hn.noCurVcpu⟩
    · intro o e; exact hn.noExtObj p o (by rw [h, e])
    · intro v e; exact hn.noVcpuObj p v (by rw [h, e])
    · intro t e; subst e; exact ⟨hn.tcbNoVcpu p t h, hn.tcbNoRun p t h, hn.noRunningVM p t h⟩
  · rintro ⟨h, hv⟩
    exact ⟨⟨fun p o e => (h p _ e).2.1 o rfl, fun p v e => (h p _ e).2.2.1 v rfl,
      fun t tcb e => ((h t _ e).2.2.2 tcb rfl).1, fun t tcb e => ((h t _ e).2.2.2 tcb rfl).2.1,
      fun t tcb e => ((h t _ e).2.2.2 tcb rfl).2.2, hv⟩, fun p ko e => (h p ko e).1⟩

/-- Preservation relation. -/
def NeR (σ σ' : State Unit) : Prop := NE σ → NE σ'

instance : PreO NeR := ⟨fun _ h => h, fun h1 h2 h => h2 (h1 h)⟩

theorem NeR.of_eq {σ σ' : State Unit} (hk : σ'.kheap = σ.kheap) (hv : σ'.archState.armCurrentVcpu = σ.archState.armCurrentVcpu) :
    NeR σ σ' := fun h => ⟨fun p ko e => h.1 p ko (by rw [← hk]; exact e), hv.trans h.2⟩

theorem NE.update {σ : State Unit} (h : NE σ) {p : ObjRef} {o' : KernelObject} (ho : ObjOk o') :
    NE { σ with kheap := Function.update σ.kheap p (some o') } := by
  refine ⟨fun q ko hq => ?_, h.2⟩
  by_cases e : q = p
  · subst e
    simp only [Function.update_self, Option.some.injEq] at hq
    subst hq; exact ho
  · simp only [Function.update_of_ne e] at hq
    exact h.1 q ko hq

/-! ## The type class and the structural tactic -/

class PI {α : Type} (R : State Unit → State Unit → Prop) (m : SMonad Unit α) : Prop where
  pres : PresR R m

section comb
variable {R : State Unit → State Unit → Prop} [PreO R]

instance {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : PI R m] [hf : ∀ a, PI R (f a)] :
    PI R (m >>= f) := ⟨PresR.bind hm.pres fun a => (hf a).pres⟩
instance {α : Type} (a : α) : PI R (pure a : SMonad Unit α) := ⟨PresR.pure a⟩
instance {α : Type} (a : α) : PI R (NonDet.pure a : SMonad Unit α) := ⟨PresR.pure a⟩
instance {α : Type} (f : State Unit → α) : PI R (NonDet.gets f : SMonad Unit α) := ⟨PresR.gets f⟩
instance : PI R (NonDet.get : SMonad Unit (State Unit)) := ⟨PresR.get⟩
instance {α : Type} (f : State Unit → Option α) : PI R (NonDet.getsThe f : SMonad Unit α) := ⟨PresR.getsThe f⟩
instance {α : Type} (o : Option α) : PI R (NonDet.assertOpt o : SMonad Unit α) := ⟨PresR.assertOpt o⟩
instance (P : Prop) : PI R (NonDet.assert P : SMonad Unit Unit) := ⟨PresR.assert P⟩
instance {α : Type} : PI R (NonDet.fail : SMonad Unit α) := ⟨PresR.fail⟩
instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : PI R m] :
    PI R (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩
instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : PI R m] :
    PI R (@NonDet.unless (State Unit) P d m) := ⟨PresR.unless' h.pres⟩
instance {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : PI R a] [hb : PI R b] :
    PI R (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩
instance {β γ : Type} {f : γ → SMonad Unit β} [hf : ∀ a, PI R (f a)] (l : List γ) :
    PI R (NonDet.mapM f l) := ⟨PresR.mapM (fun a => (hf a).pres) l⟩
instance {α : Type} {C : α → State Unit → Prop} {B : α → SMonad Unit α} [hB : ∀ a, PI R (B a)] (r : α) :
    PI R (NonDet.whileLoop C B r) := ⟨PresR.whileLoop (fun a => (hB a).pres) r⟩
instance {α : Type} (S : Set α × Prop) : PI R (NonDet.selectF S : SMonad Unit α) := ⟨PresR.selectF S⟩
instance {α : Type} {f : α → SMonad Unit Unit} [hf : ∀ a, PI R (f a)] (o : Option α) :
    PI R (NonDet.maybeM f o) := by
  cases o
  · exact ⟨PresR.pure _⟩
  · exact hf _

end comb

macro "pi" : tactic => `(tactic|
  repeat' (first
    | exact PI.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | exact PresR.modify _ (fun _ => NeR.of_eq rfl rfl)
    | dsimp only
    | split))

/-! ## Leaves -/

theorem getObjMem {p : ObjRef} {σ : State Unit} {x : KernelObject × State Unit}
    (hx : x ∈ (getObject (Z := Unit) p σ).1) : x.2 = σ ∧ σ.kheap p = some x.1 := by
  change x ∈ (NonDet.assertOpt (σ.kheap p) σ).1 at hx
  cases h : σ.kheap p with
  | none => rw [h] at hx; exact absurd hx (Set.notMem_empty _)
  | some o =>
    rw [h] at hx
    obtain rfl : x = (o, σ) := hx
    exact ⟨rfl, rfl⟩

/-- An object that is always extension-free. -/
class NeObj (o : KernelObject) : Prop where ok : ObjOk o

/-- A simple-object constructor whose objects are extension-free. -/
class NeCtor {α : Type} (C : α → KernelObject) : Prop where ok : ∀ a, ObjOk (C a)

instance {α : Type} (C : α → KernelObject) [h : NeCtor C] (a : α) : NeObj (C a) := ⟨h.ok a⟩

theorem simple_ok {ko : KernelObject} (h : FrameKindA ko) : ObjOk ko := by
  rcases h with ⟨y, n, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
  exact ⟨fun c hc => (by obtain ⟨i, hi⟩ := hc; simp [capOf] at hi), fun o e => (by cases e),
    fun v e => (by cases e), fun t e => by cases e⟩

instance : NeCtor KernelObject.endpoint := ⟨fun a => simple_ok (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))⟩
instance : NeCtor KernelObject.notification := ⟨fun a => simple_ok (Or.inr (Or.inl ⟨a, rfl⟩))⟩
instance : NeCtor KernelObject.reply := ⟨fun a => simple_ok (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))⟩
instance (sc : SchedContext) (n : Nat) : NeObj (.schedContext sc n) := ⟨simple_ok (Or.inl ⟨sc, n, rfl⟩)⟩

instance (p : ObjRef) (o : KernelObject) [h : NeObj o] : PI NeR (setObject (Z := Unit) p o) :=
  ⟨fun σ r hr hN => by
    obtain ⟨ko, -, hr2⟩ := setObject_memA hr
    rw [hr2]; exact hN.update h.ok⟩

/-- A TCB function that keeps extension-freeness. -/
class TcbNeFn (f : Tcb → Tcb) : Prop where
  keep : ∀ x, ObjOk (.tcb x) → ObjOk (.tcb (f x))

/-- A thread state that is not `runningVM`. -/
class NotRvm (ts : ThreadState) : Prop where ne : ts ≠ .ext .runningVM

instance : NotRvm .inactive := ⟨by intro h; cases h⟩
instance : NotRvm .running := ⟨by intro h; cases h⟩
instance : NotRvm .restart := ⟨by intro h; cases h⟩
instance : NotRvm .idleThreadState := ⟨by intro h; cases h⟩
instance (a b c : _) : NotRvm (.blockedOnReceive a b c) := ⟨by intro h; cases h⟩
instance (a b : _) : NotRvm (.blockedOnSend a b) := ⟨by intro h; cases h⟩
instance (a : _) : NotRvm (.blockedOnReply a) := ⟨by intro h; cases h⟩
instance (a : _) : NotRvm (.blockedOnNotification a) := ⟨by intro h; cases h⟩

theorem tcb_ok_state {x : Tcb} (h : ObjOk (.tcb x)) {ts : ThreadState} [NotRvm ts] :
    ObjOk (.tcb { x with tcbState := ts }) := by
  obtain ⟨hc, -, -, ht⟩ := h
  refine ⟨hc, fun o e => (by cases e), fun v e => (by cases e), fun t e => ?_⟩
  have e' := KernelObject.tcb.inj e
  subst e'
  obtain ⟨a, b, -⟩ := ht x rfl
  exact ⟨a, b, NotRvm.ne⟩

theorem tcb_ok_keep {x x' : Tcb} (h : ObjOk (.tcb x)) (hs : TcbSlotKeepA x x') (hst : x'.tcbState = x.tcbState) :
    ObjOk (.tcb x') := by
  obtain ⟨hc, -, -, ht⟩ := h
  refine ⟨fun c hc' => ?_, fun o e => (by cases e), fun v e => (by cases e), fun t e => ?_⟩
  · obtain ⟨i, hi⟩ := hc'
    refine hc c ⟨i, ?_⟩
    have h1 : tcbCnodeMap x' i = some c := hi
    rw [hs.1] at h1; exact h1
  · have e' := KernelObject.tcb.inj e
    subst e'
    obtain ⟨a, b, s⟩ := ht x rfl
    exact ⟨hs.2.1.trans a, hs.2.2.trans b, by rw [hst]; exact s⟩

instance (ts : ThreadState) [NotRvm ts] : TcbNeFn (fun tcb : Tcb => { tcb with tcbState := ts }) :=
  ⟨fun _ h => tcb_ok_state h⟩
instance (g : Option ObjRef → Option ObjRef) : TcbNeFn (tcbSchedContextUpdate g) :=
  ⟨fun _ h => tcb_ok_keep h ⟨rfl, rfl, rfl⟩ rfl⟩
instance (g : Option ObjRef → Option ObjRef) : TcbNeFn (tcbYieldToUpdate g) :=
  ⟨fun _ h => tcb_ok_keep h ⟨rfl, rfl, rfl⟩ rfl⟩
instance (f : Option Fault) : TcbNeFn (fun tcb : Tcb => { tcb with tcbFault := f }) :=
  ⟨fun _ h => tcb_ok_keep h ⟨rfl, rfl, rfl⟩ rfl⟩

theorem threadSet_ne (f : Tcb → Tcb) [hf : TcbNeFn f] (t : ObjRef) : PresR NeR (threadSet (Z := Unit) f t) := by
  intro σ r hr hN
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
    exact hN.update (hf.keep x (hN.1 t _ (getTcb_kheapA hg)))

instance (f : Tcb → Tcb) [TcbNeFn f] (t : ObjRef) : PI NeR (threadSet (Z := Unit) f t) := ⟨threadSet_ne f t⟩

theorem asUser_ne {α : Type} (t : ObjRef) (f : UserMonad α) : PresR NeR (asUser (Z := Unit) t f) := by
  intro σ r hr hN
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
    have e6 : r = (a, y5.2) := hr
    rw [e6, hr5]
    exact hN.update (tcb_ok_keep (hN.1 t _ (getTcb_kheapA hg)) ⟨rfl, rfl, rfl⟩ rfl)

instance {α : Type} (t : ObjRef) (f : UserMonad α) : PI NeR (asUser (Z := Unit) t f) := ⟨asUser_ne t f⟩

/-! ## `set_cap` of a non-extension cap -/

/-- A capability that is no extension cap. -/
class NotExtC (c : Cap) : Prop where ok : ¬ IsExtCap c

instance : NotExtC .nullCap := ⟨fun h => h⟩

/-- The shape of `set_cap`'s outcome: the new object is a CNode, or the same TCB with the cap fields changed. -/
theorem setCap_fields {cap : Cap} {p : ObjRef} {cref : CnodeIndex} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (setCap (Z := Unit) cap (p, cref) σ).1) :
    ∃ o o', σ.kheap p = some o ∧ r.2 = { σ with kheap := Function.update σ.kheap p (some o') } ∧
      ((∃ n cs, o' = .cnode n cs) ∨ ∃ x x', o = .tcb x ∧ o' = .tcb x' ∧ x'.tcbArch = x.tcbArch ∧
        x'.tcbState = x.tcbState ∧ x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu) := by
  obtain ⟨x, hx, hr⟩ := hr
  obtain ⟨e1, e2⟩ := getObjMem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 e2 hr
  subst e1
  have key : ∀ o, ((∃ n cs, o = .cnode n cs) ∨ ∃ x x', obj = .tcb x ∧ o = .tcb x' ∧ x'.tcbArch = x.tcbArch ∧
        x'.tcbState = x.tcbState ∧ x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu) →
      r ∈ ((Pure.pure o >>= fun o' => setObject (Z := Unit) p o') σ1).1 →
      ∃ o o', σ1.kheap p = some o ∧ r.2 = { σ1 with kheap := Function.update σ1.kheap p (some o') } ∧
        ((∃ n cs, o' = .cnode n cs) ∨ ∃ x x', o = .tcb x ∧ o' = .tcb x' ∧ x'.tcbArch = x.tcbArch ∧
          x'.tcbState = x.tcbState ∧ x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu) := by
    intro o hc h
    obtain ⟨y, hy, h⟩ := h
    obtain rfl : y = (o, σ1) := hy
    obtain ⟨o0, -, hr2⟩ := setObject_memA h
    exact ⟨obj, o, e2, hr2, hc⟩
  have kfail : ∀ f : KernelObject → NonDet (State Unit) Unit, r ∈ ((NonDet.fail >>= f) σ1).1 → False := by
    intro f h
    obtain ⟨y, hy, -⟩ := h
    exact absurd hy (Set.notMem_empty _)
  cases obj with
  | cnode sz cn =>
    simp only at hr
    split_ifs at hr with hd
    · refine key _ ?_ hr
      exact Or.inl ⟨_, _, rfl⟩
    · exact (kfail _ hr).elim
  | tcb t =>
    simp only at hr
    split_ifs at hr <;>
      first
      | exact (kfail _ hr).elim
      | (refine key _ ?_ hr
         exact Or.inr ⟨t, _, rfl, rfl, rfl, rfl, rfl⟩)
  | _ =>
    try simp only at hr
    exact (kfail _ hr).elim

theorem setCap_ne {cap : Cap} (hc : ¬ IsExtCap cap) (sl : CslotPtr) : PresR NeR (setCap (Z := Unit) cap sl) := by
  obtain ⟨p, cref⟩ := sl
  intro σ r hr hN
  obtain ⟨o, o', ho, hr2, hcap, -⟩ := setCap_memA hr
  obtain ⟨o1, o1', ho1, hr3, hf⟩ := setCap_fields hr
  have e1 : o1 = o := Option.some.inj (ho1.symm.trans ho)
  have e2 : o1' = o' := by
    have := congrArg (fun s : State Unit => s.kheap p) (hr3.symm.trans hr2)
    simpa using this
  subst e1; subst e2
  rw [hr2]
  refine hN.update ?_
  have hob := hN.1 p o1 ho
  have hcaps : ∀ c' ∈ capsOf o1', ¬ IsExtCap c' := by
    intro c' hc'
    obtain ⟨b, hb⟩ := hc'
    rcases hcap b c' hb with ⟨-, rfl⟩ | h
    · exact hc
    · exact hob.1 c' ⟨b, h⟩
  rcases hf with ⟨n, cs, rfl⟩ | ⟨x, x', rfl, rfl, h1, h2, h3⟩
  · exact ⟨hcaps, fun o e => (by cases e), fun v e => (by cases e), fun t e => by cases e⟩
  · refine ⟨hcaps, fun o e => (by cases e), fun v e => (by cases e), fun t e => ?_⟩
    have e' := KernelObject.tcb.inj e
    subst e'
    obtain ⟨a, b, s⟩ := hob.2.2.2 x rfl
    exact ⟨by rw [h1]; exact a, by rw [h3]; exact b, by rw [h2]; exact s⟩

instance (cap : Cap) [h : NotExtC cap] (sl : CslotPtr) : PI NeR (setCap (Z := Unit) cap sl) :=
  ⟨setCap_ne h.ok sl⟩

end

end Fl4ProofsA64.P3.Sched
