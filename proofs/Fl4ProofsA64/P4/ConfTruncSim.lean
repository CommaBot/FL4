/-
P4 (DESIGN.md §9), confidentiality **C4, the truncation simulation of `rec_del`** (`State DetExt` → `State Unit`).

The unary invariants of the recursive delete (`AcFinRec`: `RdGood`, `recDel_fin`) are proved at `Z = Unit`; the deterministic extension `DetExt` carries the CDT child lists and the work-unit
counter that `ReadsEquiv` compares. `trunc` forgets the extension; `TS m m'` says every outcome of the `DetExt` computation `m` from `s` is, truncated, an outcome of the `Unit` computation `m'` from `trunc s`.
`TS` is closed under bind, `if`, `gets`, `modify`, `assert`, ..., (`TSR` with a result relation for `get`); the leaves are `getCap`, `setCap`, `setObject`, `isFinalCap`, `setCdt`, `setOriginal`,
`doExtendedOp` (the `Unit` side is `pure ()`, the `DetExt` side changes only `exst`), `doMachineOp`, `postCapDeletion`, `emptySlot`, `capSwap`, `capSwapForDelete`; the finaliser is a parameter
(`hFn`, [P]). `recDelZ` is the real `rec_del` (with its preemption points), generic in `Z` and the finaliser; `recDelZ_trunc` is the least-fixed-point argument:
`(r, t) ∈ recDelZ FnD c s → (r, trunc t) ∈ recDelZ FnU c (trunc s)`.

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

open Lean Elab Tactic Meta in
/-- The fallback step of `tsim`: unfold the head definition (of `Fl4SpecA64`) of the `DetExt` side. Declared first, so every leaf lemma added later is tried before it. -/
elab "tsim_unfold" : tactic => do
  let g ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← g.getType))
  match ty.getAppFn.constName? with
  | some n =>
    if n == ``TSR then
      let args := ty.getAppArgs
      match args[3]!.getAppFn.constName? with
      | some c =>
        if (`Fl4SpecA64).isPrefixOf c then evalTactic (← `(tactic| unfold $(mkIdent c):ident)) else throwError "tsim_unfold: not a spec definition"
      | none => throwError "tsim_unfold: no head constant"
    else throwError "tsim_unfold: not a TSR goal"
  | none => throwError "tsim_unfold: no head"

macro_rules
  | `(tactic| tsim1) => `(tactic| tsim_unfold)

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

/-! ### `isFinalCap` -/

/-- The cap `getCap` returns: an object that is a well-formed CNode or a TCB. -/
def capWF {Z : Type} (s : State Z) (p : CslotPtr) : Option Cap :=
  match s.kheap p.1 with
  | some (.cnode sz cn) => if wellFormedCnodeN sz cn then cn p.2 else none
  | some (.tcb t) => tcbCnodeMap t p.2
  | _ => none

theorem getCap_mem_iff {Z : Type} [StateExt Z] (o : ObjRef) (c : CnodeIndex) (s : State Z) (a : Cap) (s' : State Z) :
    (a, s') ∈ ((getCap (o, c) : SMonad Z Cap) s).1 ↔ s' = s ∧ capWF s (o, c) = some a := by
  unfold getCap getObject NonDet.getsThe readObject capWF
  cases hk : s.kheap o with
  | none => simp [hk, NonDet.assertOpt, NonDet.fail, Bind.bind, NonDet.bind]
  | some ko =>
    cases ko with
    | cnode sz cs =>
      cases hc : cs c <;> simp [hk, hc, NonDet.assertOpt, NonDet.fail, NonDet.pure, NonDet.assert, Bind.bind, NonDet.bind, eq_comm] <;> try tauto
    | tcb tt =>
      cases hc : tcbCnodeMap tt c <;> simp [hk, hc, NonDet.assertOpt, NonDet.fail, NonDet.pure, NonDet.assert, Bind.bind, NonDet.bind, eq_comm] <;> try tauto
    | _ => simp [hk, NonDet.assertOpt, NonDet.fail, NonDet.pure, NonDet.assert, Bind.bind, NonDet.bind, eq_comm]

theorem getCap_eq_single {Z : Type} [StateExt Z] (p : CslotPtr) (s : State Z) (c : Cap) :
    ((getCap p : SMonad Z Cap) s).1 = {(c, s)} ↔ capWF s p = some c := by
  obtain ⟨o, r⟩ := p
  constructor
  · intro h
    have : (c, s) ∈ ((getCap (o, r) : SMonad Z Cap) s).1 := by rw [h]; exact Set.mem_singleton _
    exact ((getCap_mem_iff o r s c s).mp this).2
  · intro h
    ext ⟨a, s'⟩
    rw [getCap_mem_iff]
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h2⟩
      rw [h] at h2
      exact ⟨(Option.some.inj h2).symm, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, h⟩

theorem isFinalCap'_trunc (cap : Cap) (s : State DetExt) : isFinalCap' cap (trunc s) ↔ isFinalCap' cap s := by
  unfold isFinalCap'
  simp only [getCap_eq_single]
  rfl

theorem tsl_isFinalCap (cap : Cap) : TS (isFinalCap cap : SMonad DetExt Bool) (isFinalCap cap) := by
  unfold isFinalCap
  exact TS.gets (fun s => by simp only [isFinalCap'_trunc])

/-! ### `rec_del` without preemption, generic in `Z` -/

section
variable {Z : Type} [StateExt Z]

/-- The real `rec_del` functional (`recDelF`, `recDelFGA`) at any `Z`, with the finaliser `Fn` for `finalise_cap`. -/
def recDelFZ (Fn : Cap → Bool → SMonad Z (Cap × Cap)) (recDel : RecDelCall → PMonad Z (Bool × Cap)) :
    RecDelCall → PMonad Z (Bool × Cap)
  | .cTEDeleteCall slot exposed => do
      let (success, cleanupInfo) ← recDel (.finaliseSlotCall slot exposed)
      withoutPreemption <| NonDet.when (exposed ∨ success) <| emptySlot slot cleanupInfo
      NonDetE.returnOk undefined
  | .finaliseSlotCall slot exposed => do
      let cap ← withoutPreemption <| getCap slot
      if cap = .nullCap
      then NonDetE.returnOk (true, .nullCap)
      else do
        let isFinal ← withoutPreemption <| isFinalCap cap
        let (remainder, cleanupInfo) ← withoutPreemption <| Fn cap isFinal
        if capRemoveable remainder slot
        then NonDetE.returnOk (true, cleanupInfo)
        else if capCyclicZombie remainder slot ∧ ¬exposed
        then do
          withoutPreemption <| setCap remainder slot
          NonDetE.returnOk (false, .nullCap)
        else do
          withoutPreemption <| setCap remainder slot
          let _ ← recDel (.reduceZombieCall remainder slot exposed)
          preemptionPoint
          recDel (.finaliseSlotCall slot exposed)
  | .reduceZombieCall (.zombie ptr bits (n + 1)) slot false => do
      let cn ← NonDetE.returnOk (firstCslotOf (.zombie ptr bits (n + 1)))
      NonDetE.assertE (cn ≠ slot)
      withoutPreemption <| capSwapForDelete cn slot
      NonDetE.returnOk undefined
  | .reduceZombieCall (.zombie ptr bits (n + 1)) slot true => do
      let endSlot ← NonDetE.returnOk (ptr, natToCref (zombieCteBits bits) n)
      let _ ← recDel (.cTEDeleteCall endSlot false)
      let newCap ← withoutPreemption <| getCap slot
      if newCap = .zombie ptr bits (n + 1)
      then withoutPreemption <| setCap (.zombie ptr bits n) slot
      else NonDetE.assertE (newCap = .nullCap ∨
                            isZombie newCap ∧ firstCslotOf newCap = slot
                              ∧ firstCslotOf (.zombie ptr bits (n + 1)) ≠ slot)
      NonDetE.returnOk undefined
  | .reduceZombieCall _ _ _ => NonDetE.liftE NonDet.fail

/-- `rec_del` (least fixed point of `recDelFZ`). -/
def recDelZ (Fn : Cap → Bool → SMonad Z (Cap × Cap)) : RecDelCall → PMonad Z (Bool × Cap) :=
  NonDet.lfp (σ := State Z) (α := Except Unit (Bool × Cap)) fun r c => recDelFZ Fn r c

end

/-! ### The preemption point -/

theorem orChoiceE_elim {Z : Type} [StateExt Z] {α : Type} {c : DetExtMonad Bool} {f g : PMonad Z α} {s : State Z} {r : Except Unit α}
    {t : State Z} (h : (r, t) ∈ ((orChoiceE c f g).run s).1) : ∃ rv : Bool, (r, t) ∈ (((if rv then f else g) : PMonad Z α).run s).1 := by
  unfold orChoiceE at h
  rcases bindE_mem h with ⟨ex, s1, h1, h2⟩ | ⟨e, s1, h1, _⟩
  · obtain ⟨a, s', ha, hy⟩ := liftE_mem h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp ha)
    obtain ⟨hex, hs1⟩ := Prod.mk.inj hy
    subst hs1
    rcases bindE_mem h2 with ⟨p, s2, h3, h4⟩ | ⟨e, s2, h3, _⟩
    · obtain ⟨b, s3, hb, hy3⟩ := liftE_mem h3
      obtain ⟨hp, hs3⟩ := Prod.mk.inj hy3
      obtain ⟨hb1, rfl⟩ := hb
      subst hs3
      cases p with
      | mk rv _ => exact ⟨rv, h4⟩
    · obtain ⟨_, _, _, hy3⟩ := liftE_mem h3
      cases hy3
  · obtain ⟨_, _, _, hy⟩ := liftE_mem h1
    cases hy

theorem orChoiceE_intro_unit {α : Type} {c : DetExtMonad Bool} {f g : PMonad Unit α} {s : State Unit} {r : Except Unit α} {t : State Unit}
    (rv : Bool) (h : (r, t) ∈ (((if rv then f else g) : PMonad Unit α).run s).1) : (r, t) ∈ ((orChoiceE c f g).run s).1 := by
  unfold orChoiceE
  refine mem_bindE_okD (a := s) (s' := s) (mem_liftED (Set.mem_singleton _)) ?_
  refine mem_bindE_okD (a := (rv, s)) (s' := s) (mem_liftED ⟨⟨trivial, rfl⟩, rfl⟩) ?_
  exact h

theorem TSE.orChoiceE {α : Type} {c : DetExtMonad Bool} {f g : PMonad DetExt α} {f' g' : PMonad Unit α} (hf : TSE f f') (hg : TSE g g') :
    TSE (orChoiceE c f g) (orChoiceE c f' g') := by
  intro s r t h
  obtain ⟨rv, h1⟩ := orChoiceE_elim h
  refine ⟨r, rfl, orChoiceE_intro_unit rv ?_⟩
  cases rv
  · exact (hg s r t h1).elim fun b hb => by obtain ⟨rfl, hb2⟩ := hb; exact hb2
  · exact (hf s r t h1).elim fun b hb => by obtain ⟨rfl, hb2⟩ := hb; exact hb2

theorem TSE.throw {α : Type} : TSE (NonDetE.throwError () : PMonad DetExt α) (NonDetE.throwError ()) := by
  intro s r t h
  rw [run_throwErrorD] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
  exact ⟨_, rfl, by rw [run_throwErrorD]; exact Set.mem_singleton _⟩

theorem TSE.whenE (P : Prop) [Decidable P] {m : PMonad DetExt Unit} {m' : PMonad Unit Unit} (h : TSE m m') :
    TSE (NonDetE.whenE P m) (NonDetE.whenE P m') := by
  unfold NonDetE.whenE
  split
  · exact h
  · exact TSE.pure ()

/-! ### Reader equalities under `trunc` -/

theorem readSchedContext_trunc (p : ObjRef) (s : State DetExt) :
    readSchedContext (Z := Unit) p (trunc s) = readSchedContext (Z := DetExt) p s := by
  unfold readSchedContext readObject
  cases hk : s.kheap p with
  | none => simp [Bind.bind, ReaderT.bind, Option.bind, hk, trunc]
  | some ko => cases ko <;> simp [Bind.bind, ReaderT.bind, Option.bind, hk, trunc, Lookup.oreturn, Lookup.ofail]

theorem readScActive_trunc (p : ObjRef) (s : State DetExt) :
    readScActive (Z := Unit) p (trunc s) = readScActive (Z := DetExt) p s := by
  unfold readScActive
  simp [Bind.bind, ReaderT.bind, Option.bind, readSchedContext_trunc, Lookup.oreturn, Lookup.oassert, Lookup.ofail, apply_ite]

theorem readScRefillSufficient_trunc (p : ObjRef) (u : Ticks) (s : State DetExt) :
    readScRefillSufficient (Z := Unit) p u (trunc s) = readScRefillSufficient (Z := DetExt) p u s := by
  unfold readScRefillSufficient readRefillHead
  simp only [Bind.bind, ReaderT.bind, Option.bind, readSchedContext_trunc]
  cases hh : readSchedContext (Z := DetExt) p s with
  | none => simp
  | some sc =>
    by_cases hr : sc.scRefills = [] <;>
      simp [hr, Lookup.oreturn, Lookup.oassert, Lookup.ofail]

theorem tsl_updateTimeStamp : TS (updateTimeStamp : SMonad DetExt Unit) updateTimeStamp := by
  unfold updateTimeStamp; tsim

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_updateTimeStamp)
macro_rules
  | `(tactic| tsim1) => `(tactic| exact TS.getsThe (fun _ => rfl))

theorem tsl_getScActive (p : ObjRef) : TS (getScActive p : SMonad DetExt Bool) (getScActive p) := by
  unfold getScActive
  exact TS.getsThe (fun s => readScActive_trunc p s)

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_getScActive _)

theorem tse_preemptionPoint : TSE (preemptionPoint : PMonad DetExt Unit) preemptionPoint := by
  unfold preemptionPoint
  refine TSE.bind (TSE.liftE (tsl_doExtendedOp _)) fun _ => ?_
  refine TSE.orChoiceE ?_ (TSE.pure _)
  refine TSE.bind (TSE.liftE (tsl_doExtendedOp _)) fun _ => ?_
  refine TSE.bind (TSE.liftE tsl_updateTimeStamp) fun _ => ?_
  refine TSE.bind (TSE.liftE (tsl_doMachineOp _)) fun irqOpt => ?_
  refine TSE.bind (TSE.liftE (TS.gets (fun _ => rfl))) fun exp => ?_
  refine TSE.bind (TSE.liftE (TS.gets (fun _ => rfl))) fun curSc => ?_
  refine TSE.bind (TSE.liftE (TS.gets (fun _ => rfl))) fun consumed => ?_
  refine TSE.bind (TSE.liftE (tsl_getScActive _)) fun active => ?_
  refine TSE.bind (TSE.liftE (TS.gets (fun s => readScRefillSufficient_trunc _ _ s))) fun sufficient => ?_
  exact TSE.whenE _ TSE.throw

/-- One unfolding of `rec_del`, simulated (module docstring). -/
theorem recDelFZ_sim {FnD : Cap → Bool → SMonad DetExt (Cap × Cap)} {FnU : Cap → Bool → SMonad Unit (Cap × Cap)}
    (hFn : ∀ cap b, TS (FnD cap b) (FnU cap b)) {rD : RecDelCall → PMonad DetExt (Bool × Cap)} {rU : RecDelCall → PMonad Unit (Bool × Cap)}
    (hr : ∀ c, TSE (rD c) (rU c)) (c : RecDelCall) : TSE (recDelFZ FnD rD c) (recDelFZ FnU rU c) := by
  cases c with
  | cTEDeleteCall slot exposed =>
    unfold recDelFZ
    refine TSE.bind (hr _) fun p => ?_
    rcases p with ⟨success, cl⟩
    exact TSE.bind (TSE.liftE (TS.when _ (tsl_emptySlot _ _))) fun _ => TSE.pure _
  | finaliseSlotCall slot exposed =>
    unfold recDelFZ
    refine TSE.bind (TSE.liftE (tsl_getCap _)) fun cap => ?_
    split
    · exact TSE.pure _
    · refine TSE.bind (TSE.liftE (tsl_isFinalCap _)) fun fin => ?_
      refine TSE.bind (TSE.liftE (hFn _ _)) fun p => ?_
      rcases p with ⟨remainder, cl⟩
      dsimp only
      split
      · exact TSE.pure _
      · split
        · exact TSE.bind (TSE.liftE (tsl_setCap _ _)) fun _ => TSE.pure _
        · refine TSE.bind (TSE.liftE (tsl_setCap _ _)) fun _ => ?_
          refine TSE.bind (hr _) fun _ => ?_
          exact TSE.bind tse_preemptionPoint fun _ => hr _
  | reduceZombieCall cap slot exposed =>
    unfold recDelFZ
    cases cap with
    | zombie ptr bits n =>
      cases n with
      | zero => exact TSE.fail
      | succ n =>
        cases exposed with
        | false =>
          refine TSE.bind (TSE.pure _) fun cn => ?_
          refine TSE.bind (TSE.assertE _) fun _ => ?_
          exact TSE.bind (TSE.liftE (tsl_capSwapForDelete _ _)) fun _ => TSE.pure _
        | true =>
          refine TSE.bind (TSE.pure _) fun endSlot => ?_
          refine TSE.bind (hr _) fun _ => ?_
          refine TSE.bind (TSE.liftE (tsl_getCap _)) fun newCap => ?_
          dsimp only
          split
          · exact TSE.bind (TSE.liftE (tsl_setCap _ _)) fun _ => TSE.pure _
          · exact TSE.bind (TSE.assertE _) fun _ => TSE.pure _
    | _ => exact TSE.fail

/-- **The truncation simulation of `rec_del`**: an outcome of the `DetExt` run, truncated, is an outcome of the `Unit` run from the truncated start. -/
theorem recDelZ_trunc {FnD : Cap → Bool → SMonad DetExt (Cap × Cap)} {FnU : Cap → Bool → SMonad Unit (Cap × Cap)}
    (hFn : ∀ cap b, TS (FnD cap b) (FnU cap b)) (c : RecDelCall) (s : State DetExt) (r : Except Unit (Bool × Cap)) (t : State DetExt)
    (h : (r, t) ∈ ((recDelZ FnD c).run s).1) : (r, trunc t) ∈ ((recDelZ FnU c).run (trunc s)).1 := by
  let g : RecDelCall → NonDet (State DetExt) (Except Unit (Bool × Cap)) :=
    fun c' s' => ({z | (z.1, trunc z.2) ∈ (NonDet.lfp (σ := State Unit) (α := Except Unit (Bool × Cap))
      (fun r c => recDelFZ FnU r c) c' (trunc s')).1}, True)
  have hpre : ∀ k t, (fun r c => recDelFZ FnD r c) g k t ≤ g k t := by
    intro k t
    refine ⟨fun z hz => ?_, fun _ => trivial⟩
    refine lfp_memA _ fun f hf => ?_
    have hr : ∀ c', TSE (g c' : PMonad DetExt (Bool × Cap)) (f c' : PMonad Unit (Bool × Cap)) := by
      intro c' s' r' t' hz
      exact ⟨r', rfl, (lfp_le_prefixedA _ f hf c' (trunc s')).1 hz⟩
    obtain ⟨b, hb1, hb2⟩ := recDelFZ_sim hFn hr k t z.1 z.2 hz
    subst hb1
    exact hb2
  exact (lfp_le_prefixedA _ g hpre c s).1 h

end

end Fl4ProofsA64.P4
