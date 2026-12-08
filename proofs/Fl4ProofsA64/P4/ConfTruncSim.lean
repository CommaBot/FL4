/-
P4 (DESIGN.md §9), confidentiality **C4, the truncation simulation of `rec_del`** (`State DetExt` → `State Unit`).

The unary invariants of the recursive delete (`AcFinRec`: `RdGood`, `recDel_fin`) are proved at `Z = Unit`; the deterministic extension `DetExt` carries the CDT child lists and the work-unit
counter that `ReadsEquiv` compares. `trunc` forgets the extension; `TS m m'` says every outcome of the `DetExt` computation `m` from `s` is, truncated, an outcome of the `Unit` computation `m'` from `trunc s`.
`TS` is closed under bind, `if`, `gets`, `modify`, `assert`, ..., (`TSR` with a result relation for `get`); the leaves are `getCap`, `setCap`, `setObject`, `isFinalCap`, `setCdt`, `setOriginal`,
`doExtendedOp` (the `Unit` side is `pure ()`, the `DetExt` side changes only `exst`), `doMachineOp`, `postCapDeletion`, `emptySlot`, `capSwap`, `capSwapForDelete`; the finaliser is a parameter
(`hFn`, [P]). `recDelBZ` is the preemption-free `rec_del` (the covered executions of `ConfInvRdLfp`), generic in `Z`; `recDelBZ_trunc` is the least-fixed-point argument:
`(r, t) ∈ recDelBZ FnD c s → (r, trunc t) ∈ recDelBZ FnU c (trunc s)`.

Named premises: `hFn` [P] (the `DetExt` finaliser truncates to the `Unit` one). No [J]/[W].
-/
import Fl4ProofsA64.P4.AcFinRec
import Fl4ProofsA64.P4.AcCsMon
import Fl4ProofsA64.P4.AcIrqSignal
import Fl4ProofsA64.P3.Stage3PreemptA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

/-- Forget the deterministic extension. -/
def trunc (s : State DetExt) : State Unit := State.mk s.toAbstractState ()

/-- Simulation with a result relation. -/
def TSR {α β : Type} (R : α → β → Prop) (m : NonDet (State DetExt) α) (m' : NonDet (State Unit) β) : Prop :=
  ∀ s a t, (a, t) ∈ (m s).1 → ∃ b, R a b ∧ (b, trunc t) ∈ (m' (trunc s)).1

/-- Simulation with equal results. -/
abbrev TS {α : Type} (m : NonDet (State DetExt) α) (m' : NonDet (State Unit) α) : Prop := TSR Eq m m'

theorem TSR.pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) : TSR R (NonDet.pure a) (NonDet.pure b) := by
  intro s x t hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hx)
  exact ⟨b, h, Set.mem_singleton _⟩

theorem TSR.bind {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {m : NonDet (State DetExt) α} {m' : NonDet (State Unit) β}
    {f : α → NonDet (State DetExt) γ} {f' : β → NonDet (State Unit) δ} (hm : TSR R m m') (hf : ∀ a b, R a b → TSR Q (f a) (f' b)) :
    TSR Q (m >>= f) (m' >>= f') := by
  intro s c t h
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := h
  obtain ⟨b, hR, hb⟩ := hm s a s1 h1
  obtain ⟨d, hQ, hd⟩ := hf a b hR s1 c t h2
  exact ⟨d, hQ, ⟨(b, trunc s1), hb, hd⟩⟩

theorem TS.pure {α : Type} (a : α) : TS (NonDet.pure a : NonDet (State DetExt) α) (NonDet.pure a) := TSR.pure rfl

theorem TS.bind {α β : Type} {m : NonDet (State DetExt) α} {m' : NonDet (State Unit) α} {f : α → NonDet (State DetExt) β}
    {f' : α → NonDet (State Unit) β} (hm : TS m m') (hf : ∀ a, TS (f a) (f' a)) : TS (m >>= f) (m' >>= f') :=
  TSR.bind hm fun a b h => by subst h; exact hf a

theorem TS.fail {α : Type} : TS (NonDet.fail : NonDet (State DetExt) α) NonDet.fail := by
  intro s a t h; exact h.elim

theorem TS.assert (P : Prop) : TS (NonDet.assert P : NonDet (State DetExt) Unit) (NonDet.assert P) := by
  intro s a t h
  obtain ⟨hp, he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨(), rfl, ⟨hp, rfl⟩⟩

theorem TS.assertOpt {α : Type} (o : Option α) : TS (NonDet.assertOpt o : NonDet (State DetExt) α) (NonDet.assertOpt o) := by
  cases o with
  | none => exact TS.fail
  | some a => exact TS.pure a

theorem TS.gets {α : Type} {f : State DetExt → α} {g : State Unit → α} (h : ∀ s, g (trunc s) = f s) : TS (NonDet.gets f) (NonDet.gets g) := by
  intro s a t hx
  obtain ⟨ha, ht⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hx)
  refine ⟨g (trunc s), ?_, ?_⟩
  · rw [ha]; exact (h s).symm
  · rw [ht]; exact Set.mem_singleton _

theorem TS.getsThe {α : Type} {f : State DetExt → Option α} {g : State Unit → Option α} (h : ∀ s, g (trunc s) = f s) :
    TS (NonDet.getsThe f) (NonDet.getsThe g) := by
  intro s a t hx
  unfold NonDet.getsThe at hx ⊢
  rw [h s]
  exact TS.assertOpt (f s) s a t hx |>.imp fun b hb => ⟨hb.1, by simpa [trunc] using hb.2⟩

theorem TS.modify {f : State DetExt → State DetExt} {g : State Unit → State Unit} (h : ∀ s, trunc (f s) = g (trunc s)) :
    TS (NonDet.modify f) (NonDet.modify g) := by
  intro s a t hx
  obtain ⟨ha, ht⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hx)
  exact ⟨(), ha, by rw [ht, h s]; exact Set.mem_singleton _⟩

theorem TS.bind_get_put {f : State DetExt → State DetExt} {g : State Unit → State Unit} (h : ∀ s, trunc (f s) = g (trunc s)) :
    TS (NonDet.get >>= fun s => NonDet.put (f s)) (NonDet.get >>= fun s => NonDet.put (g s)) := by
  intro s a t hx
  obtain ⟨⟨s0, s1⟩, h1, h2⟩ := hx
  obtain ⟨hs0, hs1⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h1)
  obtain ⟨ha, ht⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h2)
  exact ⟨(), ha, ⟨(trunc s, trunc s), Set.mem_singleton _, by rw [ht, hs0, h s]; exact Set.mem_singleton _⟩⟩

theorem TS.selectF {α : Type} (S : Set α × Prop) : TS (NonDet.selectF S : NonDet (State DetExt) α) (NonDet.selectF S) := by
  intro s a t hx
  obtain ⟨h1, rfl⟩ := hx
  exact ⟨a, rfl, ⟨h1, rfl⟩⟩

theorem TS.when (P : Prop) [Decidable P] {m : NonDet (State DetExt) Unit} {m' : NonDet (State Unit) Unit} (h : TS m m') :
    TS (NonDet.when P m) (NonDet.when P m') := by
  unfold NonDet.when
  split
  · exact h
  · exact TS.pure ()

/-! ### The exception monad -/

/-- Simulation of exception computations. -/
def TSE {α : Type} (m : PMonad DetExt α) (m' : PMonad Unit α) : Prop := TS (m.run : NonDet (State DetExt) (Except Unit α)) m'.run

theorem TSE.pure {α : Type} (a : α) : TSE (NonDetE.returnOk a : PMonad DetExt α) (NonDetE.returnOk a) := by
  intro s r t h
  rw [run_returnOkD] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
  exact ⟨_, rfl, by rw [run_returnOkD]; exact Set.mem_singleton _⟩

theorem TSE.bind {α β : Type} {m : PMonad DetExt α} {m' : PMonad Unit α} {f : α → PMonad DetExt β} {f' : α → PMonad Unit β}
    (hm : TSE m m') (hf : ∀ a, TSE (f a) (f' a)) : TSE (m >>= f) (m' >>= f') := by
  unfold TSE
  rw [ExceptT.run_bind, ExceptT.run_bind]
  refine TSR.bind hm fun a b h => ?_
  subst h
  cases a with
  | ok x => exact hf x
  | error e => exact TS.pure _

theorem TSE.liftE {α : Type} {m : NonDet (State DetExt) α} {m' : NonDet (State Unit) α} (h : TS m m') :
    TSE (NonDetE.liftE m : PMonad DetExt α) (NonDetE.liftE m') := by
  unfold TSE
  rw [liftE_runD, liftE_runD]
  exact TS.bind h fun a => TS.pure _

theorem TSE.assertE (P : Prop) : TSE (NonDetE.assertE P : PMonad DetExt Unit) (NonDetE.assertE P) := TSE.liftE (TS.assert P)

theorem TSE.fail {α : Type} : TSE (NonDetE.liftE NonDet.fail : PMonad DetExt α) (NonDetE.liftE NonDet.fail) := TSE.liftE TS.fail

/-! ### Leaves -/

/-- One step of the leaf tactic: each new leaf lemma adds a `macro_rules` alternative. -/
syntax "tsim1" : tactic
macro "tsim" : tactic => `(tactic| repeat' tsim1)

macro_rules
  | `(tactic| tsim1) => `(tactic| exact TS.pure _)
macro_rules
  | `(tactic| tsim1) => `(tactic| exact TS.fail)
macro_rules
  | `(tactic| tsim1) => `(tactic| exact TS.assert _)
macro_rules
  | `(tactic| tsim1) => `(tactic| exact TS.assertOpt _)
macro_rules
  | `(tactic| tsim1) => `(tactic| exact TS.gets (fun _ => rfl))
macro_rules
  | `(tactic| tsim1) => `(tactic| exact TS.modify (fun _ => rfl))
macro_rules
  | `(tactic| tsim1) => `(tactic| exact TS.selectF _)
macro_rules
  | `(tactic| tsim1) => `(tactic| refine TS.when _ ?_)
macro_rules
  | `(tactic| tsim1) => `(tactic| exact TS.bind_get_put (fun _ => rfl))
macro_rules
  | `(tactic| tsim1) => `(tactic| refine TS.bind ?_ fun _ => ?_)
macro_rules
  | `(tactic| tsim1) => `(tactic| split)

theorem tsl_getObject (p : ObjRef) : TS (getObject p : SMonad DetExt KernelObject) (getObject p) := by
  unfold getObject; exact TS.getsThe (fun _ => rfl)

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_getObject _)

theorem tsl_setObject (p : ObjRef) (o : KernelObject) : TS (setObject p o : SMonad DetExt Unit) (setObject p o) := by
  unfold setObject; tsim

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_setObject _ _)

theorem tsl_getCap (ptr : CslotPtr) : TS (getCap ptr : SMonad DetExt Cap) (getCap ptr) := by
  obtain ⟨o, c⟩ := ptr
  unfold getCap
  dsimp only
  tsim

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_getCap _)

theorem tsl_setCap (cap : Cap) (ptr : CslotPtr) : TS (setCap cap ptr : SMonad DetExt Unit) (setCap cap ptr) := by
  obtain ⟨o, c⟩ := ptr
  unfold setCap
  dsimp only
  tsim

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_setCap _ _)

theorem tsl_setCdt (t : Cdt) : TS (setCdt t : SMonad DetExt Unit) (setCdt t) := by
  unfold setCdt; tsim

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_setCdt _)

theorem tsl_setOriginal (slot : CslotPtr) (v : Bool) : TS (setOriginal slot v : SMonad DetExt Unit) (setOriginal slot v) := by
  unfold setOriginal; tsim

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_setOriginal _ _)

theorem tsl_doExtendedOp (eop : DetExtMonad Unit) :
    TS (doExtendedOp eop : NonDet (State DetExt) Unit) (doExtendedOp eop) := by
  intro s a t h
  obtain ⟨e, he⟩ := doExtendedOp_mem h
  obtain ⟨ha, ht⟩ := Prod.mk.inj he
  refine ⟨(), ha, ?_⟩
  have : trunc t = trunc s := by rw [ht]; rfl
  rw [this]
  exact Fl4ProofsA64.P3.Sched.doExt_unitA eop (trunc s)

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_doExtendedOp _)

theorem tsl_doMachineOp {α : Type} (mop : NonDet MachineState α) :
    TS (doMachineOp mop : NonDet (State DetExt) α) (doMachineOp mop) := by
  unfold doMachineOp; tsim

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_doMachineOp _)

theorem tsl_setIrqState (st : IrqState) (irq : Irq) : TS (setIrqState st irq : SMonad DetExt Unit) (setIrqState st irq) := by
  unfold setIrqState; tsim

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_setIrqState _ _)

theorem tsl_postCapDeletion (cap : Cap) : TS (postCapDeletion cap : SMonad DetExt Unit) (postCapDeletion cap) := by
  unfold postCapDeletion
  cases cap <;> first | exact TS.pure _ | (unfold deletedIrqHandler; tsim) | (unfold archPostCapDeletion; tsim)

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_postCapDeletion _)

theorem tsl_capSwap (c1 : Cap) (s1 : CslotPtr) (c2 : Cap) (s2 : CslotPtr) :
    TS (capSwap c1 s1 c2 s2 : SMonad DetExt Unit) (capSwap c1 s1 c2 s2) := by
  unfold capSwap; tsim

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_capSwap _ _ _ _)

theorem tsl_capSwapForDelete (s1 s2 : CslotPtr) : TS (capSwapForDelete s1 s2 : SMonad DetExt Unit) (capSwapForDelete s1 s2) := by
  unfold capSwapForDelete; tsim

theorem tsl_emptySlot (slot : CslotPtr) (cl : Cap) : TS (emptySlot slot cl : SMonad DetExt Unit) (emptySlot slot cl) := by
  unfold emptySlot; tsim

end

end Fl4ProofsA64.P4
