/-
P3 (aarch64, A64-P3 S3 gen 3, S4 step 3): **`SInvXA` across the first CSpace leaves** of the AArch64 spec — the
spec-side half of x86's first CSpace-leaf refinement steps (`P3/InsertRefine` / `InsertSpec` for `cap_insert`,
`P3/MoveRefine` for `cap_move` / `cap_swap`, `P3/EmptyRefine` for `empty_slot`), each of which evaluates the l4v
operation on the spec and keeps the spec invariant beside the relation.

* **`SchedFrA σ σ'`**: the scheduler's view of the spec is kept: every TCB stays a TCB with the same thread state and
  SC (`TcbSchedEq`; its cap fields may change) and nothing becomes a TCB, every SC object is kept both ways, and the
  current / idle thread, current SC, ready and release queues are kept. It is a preorder (`refl`, `trans`), weaker than
  gen 2's `SchedSameA` (`SchedSameA.fr`), and **`SInvXA.of_fr`**: it keeps `SInvXA` (which reads only these).
* **`NdRel f`**: every outcome of the spec computation `f` (from any state) is `SchedFrA`-related to its start
  (l4v `valid` with a two-state postcondition). Closed under `bind`; the read-only primitives (`get`, `gets`,
  `assert`, `assertOpt`, `getsThe`, `selectF`, `pure`, `fail`), `modify`/`get`-`put` of non-scheduler fields.
* The CSpace primitives: **`setCap_ndr`** (`set_cap` replaces a CNode by a CNode or a TCB by the same TCB with one cap
  field changed: `setObject_mem`, `getObject_mem`), `getCap_ndr`, `setCdt_ndr`, `updateCdt_ndr`, `setOriginal_ndr`,
  `doExtendedOp_ndr`, `setIrqState_ndr`, `postCapDeletion_ndr`, `setUntypedCapAsFull_ndr`.
* **The leaves**: `capInsert_ndr` (`cap_insert`), `capMove_ndr` (`cap_move`, FL4's `cte_move`), `capSwap_ndr`
  (`cap_swap`), `capSwapForDelete_ndr`, `emptySlot_ndr` (`empty_slot`), and **`SInvXA.capInsert`**,
  `SInvXA.capMove`, `SInvXA.capSwap`, `SInvXA.emptySlot`: every outcome keeps `SInvXA` at the same `m`, `n`.

* (gen 4, ruling 10:33Z item 5) **The IRQ node across the leaves**: `NdK f` (every outcome keeps the heap and the IRQ
  node; the read-only and bookkeeping primitives), `NdIrqAt nd f σ` / `NdIrq nd f` (every outcome from a state at IRQ
  node `nd` with `SpecIrqA` is at `nd` with `SpecIrqA`; closed under `bind`, `NdIrq.keep`), `getCap_memA` /
  `setCap_memA` (the outcomes of `get_cap` / `set_cap`), **`setCap_irq`** for a cap that may go into the slot
  (`CapOkA nd sl c`: null or a notification in an IRQ-node CNode, never a CNode cap naming one), `capInsert_irq`
  (the source's own untyped cap: `setUntypedCapAsFull_irq`), `capMove_irq`, `capSwap_irq`, `capSwapForDelete_irq`
  (both slots off the IRQ node, `OffNodeA`; x86 `SpecGlob.swap`), `emptySlot_irq`.
  **Changed statements**: `SInvXA.of_fr` takes `SpecIrqA σ'`; `SInvXA.capInsert` / `.capMove` take `CapOkA` for
  the destination, `SInvXA.capSwap` for both slots; new `SInvXA.capSwapForDelete` (`OffNodeA` for both slots).

No named premise.
-/
import Fl4ProofsA64.P3.FrameA

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64

noncomputable section

/-! ## The scheduler frame -/

/-- The TCB fields `SInvXA` reads are equal. -/
def TcbSchedEq (x x' : Tcb) : Prop := x'.tcbState = x.tcbState ∧ x'.tcbSchedContext = x.tcbSchedContext ∧
  x'.tcbFault = x.tcbFault

/-- **The scheduler's view of the spec is kept** (module docstring). -/
structure SchedFrA (σ σ' : State Unit) : Prop where
  tcb : ∀ p x, σ.kheap p = some (.tcb x) → ∃ x', σ'.kheap p = some (.tcb x') ∧ TcbSchedEq x x'
  tcb' : ∀ p x', σ'.kheap p = some (.tcb x') → ∃ x, σ.kheap p = some (.tcb x) ∧ TcbSchedEq x x'
  sc : ∀ p y k, σ'.kheap p = some (.schedContext y k) ↔ σ.kheap p = some (.schedContext y k)
  cur : σ'.curThread = σ.curThread
  idle : σ'.idleThread = σ.idleThread
  csc : σ'.curSc = σ.curSc
  rq : σ'.readyQueues = σ.readyQueues
  rls : σ'.releaseQueue = σ.releaseQueue
  /-- (record edit #8) The scheduler action is kept (`SInvXA.ctQ` is guarded by it). -/
  act : σ'.schedulerAction = σ.schedulerAction
  /-- (record edit #8b-C2, item 11) The time and the consumed time are kept. -/
  time : σ'.curTime = σ.curTime
  cons : σ'.consumedTime = σ.consumedTime

theorem SchedFrA.refl (σ : State Unit) : SchedFrA σ σ :=
  ⟨fun _ x h => ⟨x, h, rfl, rfl, rfl⟩, fun _ x h => ⟨x, h, rfl, rfl, rfl⟩, fun _ _ _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SchedFrA.trans {σ1 σ2 σ3 : State Unit} (h1 : SchedFrA σ1 σ2) (h2 : SchedFrA σ2 σ3) : SchedFrA σ1 σ3 where
  tcb p x h := by
    obtain ⟨x2, e2, a2, b2, c2⟩ := h1.tcb p x h
    obtain ⟨x3, e3, a3, b3, c3⟩ := h2.tcb p x2 e2
    exact ⟨x3, e3, a3.trans a2, b3.trans b2, c3.trans c2⟩
  tcb' p x3 h := by
    obtain ⟨x2, e2, a3, b3, c3⟩ := h2.tcb' p x3 h
    obtain ⟨x, e, a2, b2, c2⟩ := h1.tcb' p x2 e2
    exact ⟨x, e, a3.trans a2, b3.trans b2, c3.trans c2⟩
  sc p y k := (h2.sc p y k).trans (h1.sc p y k)
  cur := h2.cur.trans h1.cur
  idle := h2.idle.trans h1.idle
  csc := h2.csc.trans h1.csc
  rq := h2.rq.trans h1.rq
  rls := h2.rls.trans h1.rls
  act := h2.act.trans h1.act
  time := h2.time.trans h1.time
  cons := h2.cons.trans h1.cons

/-- A state with the same heap and scheduler fields. -/
theorem SchedFrA.of_eq {σ σ' : State Unit} (hk : σ'.kheap = σ.kheap) (hc : σ'.curThread = σ.curThread)
    (hi : σ'.idleThread = σ.idleThread) (hs : σ'.curSc = σ.curSc) (hr : σ'.readyQueues = σ.readyQueues)
    (hl : σ'.releaseQueue = σ.releaseQueue) (ha : σ'.schedulerAction = σ.schedulerAction)
    (ht : σ'.curTime = σ.curTime) (hn : σ'.consumedTime = σ.consumedTime) : SchedFrA σ σ' where
  tcb p x h := ⟨x, by rw [hk]; exact h, rfl, rfl, rfl⟩
  tcb' p x h := ⟨x, by rw [← hk]; exact h, rfl, rfl, rfl⟩
  sc p y k := by rw [hk]
  cur := hc
  idle := hi
  csc := hs
  rq := hr
  rls := hl
  act := ha
  time := ht
  cons := hn

/-- Gen 2's `SchedSameA` is a `SchedFrA`. -/
theorem SchedSameA.fr {σ σ' : State Unit} (H : SchedSameA σ σ') (ha : σ'.schedulerAction = σ.schedulerAction) :
    SchedFrA σ σ' where
  time := H.time
  cons := H.cons
  tcb p x h := ⟨x, H.tcb.2 h, rfl, rfl, rfl⟩
  tcb' p x h := ⟨x, H.tcb.1 h, rfl, rfl, rfl⟩
  sc p y k := H.sc
  cur := H.cur
  idle := H.idle
  csc := H.csc
  rq := H.rq
  rls := H.rls
  act := ha

/-- **`SInvXA` kept by the scheduler frame** (module docstring; gen 4: given the IRQ node's `SpecIrqA` after). -/
theorem SInvXA.of_fr {σ σ' : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) (H : SchedFrA σ σ')
    (hI : SpecIrqA σ') : SInvXA σ' m n where
  mc := h.mc
  view := by unfold McView; rw [H.idle]; exact h.view
  curTcb := by
    obtain ⟨x, e⟩ := h.curTcb
    obtain ⟨x', e', -⟩ := H.tcb _ x e
    exact ⟨x', by rw [H.cur]; exact e'⟩
  idleTcb := by
    obtain ⟨x, e, e2⟩ := h.idleTcb
    obtain ⟨x', e', s', -⟩ := H.tcb _ x e
    exact ⟨x', by rw [H.idle]; exact e', s'.trans e2⟩
  onlyIdle t x' e e2 := by
    obtain ⟨x, e1, s1, -⟩ := H.tcb' t x' e
    exact h.onlyIdle t x e1 (s1.symm.trans e2)
  idleSc := by
    obtain ⟨x, y, k, e1, e2, e3, e4⟩ := h.idleSc
    obtain ⟨x', e1', -, c', -⟩ := H.tcb _ x e1
    exact ⟨x', y, k, by rw [H.idle]; exact e1', c'.trans e2, (H.sc _ y k).2 e3, by rw [H.idle]; exact e4⟩
  curSc := by obtain ⟨y, k, e⟩ := h.curSc; exact ⟨y, k, by rw [H.csc]; exact (H.sc _ y k).2 e⟩
  ctQ ha d p := by rw [H.cur, H.rq]; exact h.ctQ (H.act.symm.trans ha) d p
  idleQ d p := by rw [H.rq]; exact h.idleQ d p
  rq d p t ht := by
    rw [H.rq] at ht
    obtain ⟨x, e, e2⟩ := h.rq d p t ht
    obtain ⟨x', e', s', -⟩ := H.tcb _ x e
    exact ⟨x', e', by rw [s']; exact e2⟩
  rls t ht := by
    rw [H.rls] at ht
    obtain ⟨x, e⟩ := h.rls t ht
    obtain ⟨x', e', -⟩ := H.tcb _ x e
    exact ⟨x', e'⟩
  rpos p y k e a := h.rpos p y k ((H.sc p y k).1 e) a
  zc := (CurFactsA.back (σ := σ) (σ' := σ') ⟨h.zc, h.rlsRun, h.curScReady⟩ (fun t ht => by rw [H.rls] at ht; exact ht) H.cons H.csc H.time
    (fun t x' e => by obtain ⟨x, e0, -, s, -⟩ := H.tcb' t x' e; exact ⟨x, e0, s.symm⟩)
    (fun t x e _ => by obtain ⟨x', e', s, -⟩ := H.tcb t x e; exact ⟨x', e', fun r => by rw [s]; exact r⟩)
    (fun y k e => ⟨y, (H.sc _ y k).1 e, fun a => ⟨a, id⟩⟩)).1
  rlsRun := (CurFactsA.back (σ := σ) (σ' := σ') ⟨h.zc, h.rlsRun, h.curScReady⟩ (fun t ht => by rw [H.rls] at ht; exact ht) H.cons H.csc H.time
    (fun t x' e => by obtain ⟨x, e0, -, s, -⟩ := H.tcb' t x' e; exact ⟨x, e0, s.symm⟩)
    (fun t x e _ => by obtain ⟨x', e', s, -⟩ := H.tcb t x e; exact ⟨x', e', fun r => by rw [s]; exact r⟩)
    (fun y k e => ⟨y, (H.sc _ y k).1 e, fun a => ⟨a, id⟩⟩)).2.1
  curScReady := (CurFactsA.back (σ := σ) (σ' := σ') ⟨h.zc, h.rlsRun, h.curScReady⟩ (fun t ht => by rw [H.rls] at ht; exact ht) H.cons H.csc H.time
    (fun t x' e => by obtain ⟨x, e0, -, s, -⟩ := H.tcb' t x' e; exact ⟨x, e0, s.symm⟩)
    (fun t x e _ => by obtain ⟨x', e', s, -⟩ := H.tcb t x e; exact ⟨x', e', fun r => by rw [s]; exact r⟩)
    (fun y k e => ⟨y, (H.sc _ y k).1 e, fun a => ⟨a, id⟩⟩)).2.2
  faultSt t x' e f := by
    obtain ⟨x, e0, s, -, fa⟩ := H.tcb' t x' e
    rw [s]; exact h.faultSt t x e0 (by rw [← fa]; exact f)
  irqN := hI

/-- A heap update at `p` that replaces a TCB by one with the same state and SC, or a non-scheduler object by a
non-scheduler object. -/
def SchedLikeA (o o' : KernelObject) : Prop :=
  (∃ x x', o = .tcb x ∧ o' = .tcb x' ∧ TcbSchedEq x x') ∨ (¬ SchedObjA o ∧ ¬ SchedObjA o')

theorem SchedFrA.upd {σ : State Unit} {p : ObjRef} {o o' : KernelObject} (h : σ.kheap p = some o)
    (hl : SchedLikeA o o') : SchedFrA σ { σ with kheap := Function.update σ.kheap p (some o') } where
  tcb q x hq := by
    by_cases e : q = p
    · subst e
      rw [h] at hq
      cases hq
      rcases hl with ⟨x0, x', e0, rfl, hs⟩ | ⟨h1, -⟩
      · cases e0; exact ⟨x', by simp, hs⟩
      · exact absurd (Or.inl ⟨x, rfl⟩) h1
    · exact ⟨x, by simp [Function.update_of_ne e]; exact hq, rfl, rfl, rfl⟩
  tcb' q x' hq := by
    by_cases e : q = p
    · subst e
      simp only [Function.update_self, Option.some.injEq] at hq
      subst hq
      rcases hl with ⟨x0, x1, rfl, e1, hs⟩ | ⟨-, h2⟩
      · cases e1; exact ⟨x0, h, hs⟩
      · exact absurd (Or.inl ⟨x', rfl⟩) h2
    · exact ⟨x', by simpa [Function.update_of_ne e] using hq, rfl, rfl, rfl⟩
  sc q y k := by
    by_cases e : q = p
    · subst e
      simp only [Function.update_self, Option.some.injEq]
      rw [h, Option.some.injEq]
      rcases hl with ⟨x0, x1, rfl, rfl, -⟩ | ⟨h1, h2⟩
      · constructor <;> intro e' <;> cases e'
      · constructor
        · rintro rfl; exact absurd (Or.inr ⟨y, k, rfl⟩) h2
        · rintro rfl; exact absurd (Or.inr ⟨y, k, rfl⟩) h1
    · simp [Function.update_of_ne e]
  cur := rfl
  idle := rfl
  csc := rfl
  rq := rfl
  rls := rfl
  act := rfl
  time := rfl
  cons := rfl

/-! ## Spec computations that keep the frame -/

/-- **Every outcome of `f` is `SchedFrA`-related to its start** (module docstring). -/
def NdRel {α : Type} (f : NonDet (State Unit) α) : Prop := ∀ σ r, r ∈ (f σ).1 → SchedFrA σ r.2

theorem mem_bindA {α β : Type} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} {σ : State Unit}
    {r : β × State Unit} : r ∈ ((m >>= f) σ).1 ↔ ∃ x ∈ (m σ).1, r ∈ (f x.1 x.2).1 := Iff.rfl

theorem NdRel.bind {α β : Type} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : NdRel m)
    (hf : ∀ a, NdRel (f a)) : NdRel (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  exact (hm σ x hx).trans (hf x.1 x.2 r hr)

/-- A computation that does not change the state. -/
theorem NdRel.ro {α : Type} {f : NonDet (State Unit) α} (h : ∀ σ r, r ∈ (f σ).1 → r.2 = σ) : NdRel f :=
  fun σ r hr => by rw [h σ r hr]; exact SchedFrA.refl σ

theorem NdRel.pure {α : Type} (a : α) : NdRel (Pure.pure a : NonDet (State Unit) α) :=
  NdRel.ro fun σ r h => by obtain rfl : r = (a, σ) := h; rfl

theorem NdRel.pure' {α : Type} (a : α) : NdRel (NonDet.pure a : NonDet (State Unit) α) :=
  NdRel.ro fun σ r h => by obtain rfl : r = (a, σ) := h; rfl

theorem NdRel.get : NdRel (NonDet.get : NonDet (State Unit) (State Unit)) :=
  NdRel.ro fun σ r h => by obtain rfl : r = (σ, σ) := h; rfl

theorem NdRel.gets {α : Type} (g : State Unit → α) : NdRel (NonDet.gets g) :=
  NdRel.ro fun σ r h => by obtain rfl : r = (g σ, σ) := h; rfl

theorem NdRel.fail {α : Type} : NdRel (NonDet.fail : NonDet (State Unit) α) := fun _ _ h => absurd h (Set.notMem_empty _)

theorem NdRel.assert (P : Prop) : NdRel (NonDet.assert P : NonDet (State Unit) Unit) :=
  NdRel.ro fun _ _ h => by obtain ⟨-, rfl⟩ := h; rfl

theorem NdRel.assertOpt {α : Type} (o : Option α) : NdRel (NonDet.assertOpt o : NonDet (State Unit) α) := by
  cases o
  · exact NdRel.fail
  · exact NdRel.pure' _

theorem NdRel.getsThe {α : Type} (g : State Unit → Option α) : NdRel (NonDet.getsThe g) := fun σ r hr =>
  NdRel.assertOpt (g σ) σ r hr

theorem NdRel.selectF {α : Type} (S : Set α × Prop) : NdRel (NonDet.selectF S : NonDet (State Unit) α) :=
  NdRel.ro fun _ _ h => h.2

theorem NdRel.modify {g : State Unit → State Unit} (h : ∀ σ, SchedFrA σ (g σ)) : NdRel (NonDet.modify g) :=
  fun σ r hr => by obtain rfl : r = ((), g σ) := hr; exact h σ

theorem NdRel.getPut {g : State Unit → State Unit} (h : ∀ σ, SchedFrA σ (g σ)) :
    NdRel (NonDet.get >>= fun s => NonDet.put (g s)) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (σ, σ) := hx
  obtain rfl : r = ((), g σ) := hr
  exact h σ

theorem NdRel.ite {α : Type} {c : Prop} {_ : Decidable c} {f g : NonDet (State Unit) α} (hf : NdRel f) (hg : NdRel g) :
    NdRel (if c then f else g) := by
  split
  · exact hf
  · exact hg

/-! ## The CSpace primitives -/

/-- `get_object`'s outcome: the object at `p`, the state unchanged. -/
theorem getObject_mem {p : ObjRef} {σ : State Unit} {x : KernelObject × State Unit}
    (hx : x ∈ (getObject (Z := Unit) p σ).1) : x.2 = σ ∧ σ.kheap p = some x.1 := by
  change x ∈ (NonDet.assertOpt (σ.kheap p) σ).1 at hx
  cases h : σ.kheap p with
  | none => rw [h] at hx; exact absurd hx (Set.notMem_empty _)
  | some o =>
    rw [h] at hx
    obtain rfl : x = (o, σ) := hx
    exact ⟨rfl, rfl⟩

theorem getObject_ndr (p : ObjRef) : NdRel (getObject (Z := Unit) p) := NdRel.ro fun _ _ h => (getObject_mem h).1

/-- `set_object`'s outcome: the heap updated at `p`. -/
theorem setObject_mem {p : ObjRef} {o : KernelObject} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (setObject (Z := Unit) p o σ).1) :
    ∃ o0, σ.kheap p = some o0 ∧ r.2 = { σ with kheap := Function.update σ.kheap p (some o) } := by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, e2⟩ := getObject_mem hx
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain ⟨-, hy⟩ := hy
  rw [hy] at hr
  obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
  obtain rfl : z = (x.2, x.2) := hz
  obtain rfl : r = ((), { x.2 with kheap := Function.update x.2.kheap p (some o) }) := hr
  rw [e1]
  exact ⟨x.1, e2, rfl⟩

theorem getCap_ndr (sl : CslotPtr) : NdRel (getCap (Z := Unit) sl) := by
  obtain ⟨oref, cref⟩ := sl
  refine NdRel.bind (getObject_ndr oref) fun obj => ?_
  cases obj <;> dsimp only <;> first
    | exact NdRel.fail
    | exact NdRel.bind NdRel.fail fun _ => NdRel.assertOpt _
    | exact NdRel.bind (NdRel.pure _) fun _ => NdRel.assertOpt _
    | exact NdRel.bind (NdRel.assert _) fun _ => NdRel.bind (NdRel.pure _) fun _ => NdRel.assertOpt _

theorem cnode_notSched {sz : Nat} {cn : CnodeContents} : ¬ SchedObjA (.cnode sz cn) := by
  rintro (⟨_, h⟩ | ⟨_, _, h⟩) <;> cases h

/-- **`set_cap` keeps the scheduler frame** (module docstring). -/
theorem setCap_ndr (cap : Cap) (sl : CslotPtr) : NdRel (setCap (Z := Unit) cap sl) := by
  obtain ⟨oref, cref⟩ := sl
  intro σ r hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, e2⟩ := getObject_mem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 e2 hr
  subst e1
  have key : ∀ o, SchedLikeA obj o →
      r ∈ ((Pure.pure o >>= fun o' => setObject (Z := Unit) oref o') σ1).1 → SchedFrA σ1 r.2 := by
    intro o hl h
    obtain ⟨y, hy, h⟩ := mem_bindA.1 h
    obtain rfl : y = (o, σ1) := hy
    obtain ⟨o0, -, hr2⟩ := setObject_mem h
    rw [hr2]; exact SchedFrA.upd e2 hl
  have kfail : ∀ f : KernelObject → NonDet (State Unit) Unit, r ∈ ((NonDet.fail >>= f) σ1).1 → False := by
    intro f h
    obtain ⟨y, hy, -⟩ := mem_bindA.1 h
    exact absurd hy (Set.notMem_empty _)
  cases obj with
  | cnode sz cn =>
    simp only at hr
    split_ifs at hr
    · exact key _ (Or.inr ⟨cnode_notSched, cnode_notSched⟩) hr
    · exact (kfail _ hr).elim
  | tcb t =>
    simp only at hr
    split_ifs at hr <;>
      first
      | exact (kfail _ hr).elim
      | (refine key _ ?_ hr; exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩)
  | _ =>
    try simp only at hr
    exact (kfail _ hr).elim

theorem setCdt_ndr (t : Cdt) : NdRel (setCdt (Z := Unit) t) :=
  NdRel.getPut fun σ => SchedFrA.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem updateCdt_ndr (g : Cdt → Cdt) : NdRel (updateCdt (Z := Unit) g) :=
  NdRel.bind (NdRel.gets _) fun _ => setCdt_ndr _

theorem setOriginal_ndr (sl : CslotPtr) (v : Bool) : NdRel (setOriginal (Z := Unit) sl v) :=
  NdRel.bind (NdRel.gets _) fun _ => NdRel.modify fun σ => SchedFrA.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem doExtendedOp_ndr (eop : DetExtMonad Unit) : NdRel (doExtendedOp (Z := Unit) eop) :=
  NdRel.bind NdRel.get fun _ => NdRel.bind (NdRel.selectF _) fun x =>
    NdRel.modify fun σ => SchedFrA.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem setIrqState_ndr (sti : IrqState) (irq : Irq) : NdRel (setIrqState (Z := Unit) sti irq) :=
  NdRel.bind (NdRel.modify fun σ => SchedFrA.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl) fun _ =>
    NdRel.bind (NdRel.gets _) fun _ => NdRel.bind (NdRel.selectF _) fun x =>
      NdRel.bind (NdRel.modify fun σ => SchedFrA.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl) fun _ => NdRel.pure _

theorem postCapDeletion_ndr (cap : Cap) : NdRel (postCapDeletion (Z := Unit) cap) := by
  cases cap <;> first | exact NdRel.pure _ | exact setIrqState_ndr _ _

theorem setUntypedCapAsFull_ndr (srcCap newCap : Cap) (sl : CslotPtr) :
    NdRel (setUntypedCapAsFull (Z := Unit) srcCap newCap sl) :=
  NdRel.ite (setCap_ndr _ _) (NdRel.pure _)

/-! ## The CSpace leaves -/

/-- One step of a leaf: a primitive above, or a `bind` of two. -/
syntax "ndr_step" : tactic
macro_rules
  | `(tactic| ndr_step) => `(tactic| first
      | exact NdRel.pure _ | exact NdRel.pure' _ | exact NdRel.gets _ | exact NdRel.get | exact NdRel.assert _
      | exact setCap_ndr _ _ | exact getCap_ndr _ | exact setCdt_ndr _ | exact updateCdt_ndr _
      | exact setOriginal_ndr _ _ | exact doExtendedOp_ndr _ | exact setUntypedCapAsFull_ndr _ _ _
      | exact postCapDeletion_ndr _
      | (refine NdRel.bind ?_ (fun _ => ?_)))

/-- `cap_insert` (CSpace_A; x86 `P3/InsertSpec`). -/
theorem capInsert_ndr (c : Cap) (src dst : CslotPtr) : NdRel (capInsert (Z := Unit) c src dst) := by
  unfold capInsert; repeat ndr_step

/-- `cap_move` (CSpace_A; FL4's `cte_move`, x86 `P3/MoveRefine`). -/
theorem capMove_ndr (c : Cap) (src dst : CslotPtr) : NdRel (capMove (Z := Unit) c src dst) := by
  unfold capMove; repeat ndr_step

/-- `cap_swap` (CSpace_A). -/
theorem capSwap_ndr (c1 : Cap) (s1 : CslotPtr) (c2 : Cap) (s2 : CslotPtr) :
    NdRel (capSwap (Z := Unit) c1 s1 c2 s2) := by
  unfold capSwap; repeat ndr_step

/-- `cap_swap_for_delete` (CSpace_A). -/
theorem capSwapForDelete_ndr (s1 s2 : CslotPtr) : NdRel (capSwapForDelete (Z := Unit) s1 s2) := by
  unfold capSwapForDelete NonDet.when
  refine NdRel.ite ?_ (NdRel.pure' _)
  refine NdRel.bind (getCap_ndr _) fun _ => NdRel.bind (getCap_ndr _) fun _ => capSwap_ndr _ _ _ _

/-- `empty_slot` (IpcCancel_A; x86 `P3/EmptyRefine`). -/
theorem emptySlot_ndr (sl : CslotPtr) (info : Cap) : NdRel (emptySlot (Z := Unit) sl info) := by
  unfold emptySlot
  refine NdRel.bind (getCap_ndr _) fun cap => NdRel.ite (NdRel.pure _) ?_
  repeat ndr_step

/-! ## The IRQ node (gen 4) -/

/-- `SpecIrqA` reads only the heap and the IRQ node. -/
theorem SpecIrqA.of_eq {σ σ' : State Unit} (h : SpecIrqA σ) (hk : σ'.kheap = σ.kheap)
    (hn : σ'.interruptIrqNode = σ.interruptIrqNode) : SpecIrqA σ' where
  node := by
    have := h.node
    unfold Fl4SpecA64.IrqNodeFl4 Fl4SpecA64.validIrqNodeFl4 Fl4SpecA64.irqNodeDomFl4 Fl4SpecA64.capTableAt at this ⊢
    simp only [hk, hn]; exact this
  slot irq hi o b a e := h.slot irq hi o b a (by rw [← hk, ← hn]; exact e)
  ref p o b a e := by rw [hn]; exact h.ref p o b a (by rw [← hk]; exact e)

/-- Every outcome of `f` keeps the heap and the IRQ node. -/
def NdK {α : Type} (f : NonDet (State Unit) α) : Prop :=
  ∀ σ r, r ∈ (f σ).1 → r.2.kheap = σ.kheap ∧ r.2.interruptIrqNode = σ.interruptIrqNode

theorem NdK.bind {α β : Type} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : NdK m)
    (hf : ∀ a, NdK (f a)) : NdK (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨a1, a2⟩ := hm σ x hx
  obtain ⟨b1, b2⟩ := hf x.1 x.2 r hr
  exact ⟨b1.trans a1, b2.trans a2⟩

theorem NdK.ro {α : Type} {f : NonDet (State Unit) α} (h : ∀ σ r, r ∈ (f σ).1 → r.2 = σ) : NdK f :=
  fun σ r hr => by rw [h σ r hr]; exact ⟨rfl, rfl⟩

theorem NdK.modify {g : State Unit → State Unit}
    (h : ∀ σ, (g σ).kheap = σ.kheap ∧ (g σ).interruptIrqNode = σ.interruptIrqNode) : NdK (NonDet.modify g) :=
  fun σ r hr => by obtain rfl : r = ((), g σ) := hr; exact h σ

theorem ndk_pure {α : Type} (a : α) : NdK (Pure.pure a : NonDet (State Unit) α) :=
  NdK.ro fun σ r h => by obtain rfl : r = (a, σ) := h; rfl

theorem ndk_pure' {α : Type} (a : α) : NdK (NonDet.pure a : NonDet (State Unit) α) :=
  NdK.ro fun σ r h => by obtain rfl : r = (a, σ) := h; rfl

theorem ndk_gets {α : Type} (g : State Unit → α) : NdK (NonDet.gets g) :=
  NdK.ro fun σ r h => by obtain rfl : r = (g σ, σ) := h; rfl

theorem ndk_get : NdK (NonDet.get : NonDet (State Unit) (State Unit)) :=
  NdK.ro fun σ r h => by obtain rfl : r = (σ, σ) := h; rfl

theorem ndk_assert (P : Prop) : NdK (NonDet.assert P : NonDet (State Unit) Unit) :=
  NdK.ro fun _ _ h => by obtain ⟨-, rfl⟩ := h; rfl

theorem ndk_selectF {α : Type} (S : Set α × Prop) : NdK (NonDet.selectF S : NonDet (State Unit) α) :=
  NdK.ro fun _ _ h => h.2

theorem pure_memA {α : Type} {a : α} {σ : State Unit} {r : α × State Unit}
    (h : r ∈ ((Pure.pure a : NonDet (State Unit) α) σ).1) : r = (a, σ) := h

/-- **`get_cap`'s outcome**: the state unchanged, the cap of the object at the slot (`cap_of`). -/
theorem getCap_memA {sl : CslotPtr} {σ : State Unit} {r : Cap × State Unit}
    (hr : r ∈ (Fl4SpecA64.getCap (Z := Unit) sl σ).1) :
    r.2 = σ ∧ ∃ o, σ.kheap sl.1 = some o ∧ Fl4SpecA64.capOf o sl.2 = some r.1 := by
  obtain ⟨oref, cref⟩ := sl
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, e2⟩ := getObject_mem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 e2 hr
  subst e1
  have fin : ∀ cs : CnodeIndex → Option Cap, Fl4SpecA64.capOf obj = cs →
      r ∈ (NonDet.assertOpt (cs cref) σ1).1 →
      r.2 = σ1 ∧ ∃ o, σ1.kheap oref = some o ∧ Fl4SpecA64.capOf o cref = some r.1 := by
    intro cs hc hr
    cases h : cs cref with
    | none => rw [h] at hr; exact absurd hr (Set.notMem_empty _)
    | some c =>
      rw [h] at hr
      obtain rfl : r = (c, σ1) := hr
      exact ⟨rfl, obj, e2, by rw [hc]; exact h⟩
  cases obj with
  | cnode sz cn =>
    simp only at hr
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
    first
      | (obtain ⟨-, rfl⟩ := hy
         obtain ⟨y', hy', hr⟩ := mem_bindA.1 hr
         obtain rfl := pure_memA hy'
         exact fin cn rfl hr)
      | (obtain ⟨z, hz, hy⟩ := mem_bindA.1 hy
         obtain ⟨-, rfl⟩ := hz
         obtain rfl := pure_memA hy
         exact fin cn rfl hr)
  | tcb t =>
    simp only at hr
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
    obtain rfl := pure_memA hy
    exact fin _ rfl hr
  | _ =>
    try simp only at hr
    obtain ⟨y, hy, -⟩ := mem_bindA.1 hr
    exact absurd hy (Set.notMem_empty _)

theorem ndk_getCap (sl : CslotPtr) : NdK (Fl4SpecA64.getCap (Z := Unit) sl) :=
  NdK.ro fun _ _ h => (getCap_memA h).1

theorem NdK.getPut {g : State Unit → State Unit}
    (h : ∀ σ, (g σ).kheap = σ.kheap ∧ (g σ).interruptIrqNode = σ.interruptIrqNode) :
    NdK (NonDet.get >>= fun s => NonDet.put (g s)) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (σ, σ) := hx
  obtain rfl : r = ((), g σ) := hr
  exact h σ

theorem ndk_setCdt (t : Cdt) : NdK (setCdt (Z := Unit) t) := NdK.getPut fun _ => ⟨rfl, rfl⟩

theorem ndk_updateCdt (g : Cdt → Cdt) : NdK (updateCdt (Z := Unit) g) :=
  NdK.bind (ndk_gets _) fun _ => ndk_setCdt _

theorem ndk_setOriginal (sl : CslotPtr) (v : Bool) : NdK (setOriginal (Z := Unit) sl v) :=
  NdK.bind (ndk_gets _) fun _ => NdK.modify fun _ => ⟨rfl, rfl⟩

theorem ndk_doExtendedOp (eop : DetExtMonad Unit) : NdK (doExtendedOp (Z := Unit) eop) :=
  NdK.bind ndk_get fun _ => NdK.bind (ndk_selectF _) fun _ => NdK.modify fun _ => ⟨rfl, rfl⟩

theorem ndk_setIrqState (sti : IrqState) (irq : Irq) : NdK (setIrqState (Z := Unit) sti irq) :=
  NdK.bind (NdK.modify fun _ => ⟨rfl, rfl⟩) fun _ => NdK.bind (ndk_gets _) fun _ =>
    NdK.bind (ndk_selectF _) fun _ => NdK.bind (NdK.modify fun _ => ⟨rfl, rfl⟩) fun _ => ndk_pure _

theorem ndk_postCapDeletion (cap : Cap) : NdK (postCapDeletion (Z := Unit) cap) := by
  cases cap <;> first | exact ndk_pure _ | exact ndk_setIrqState _ _

/-- (gen 4) **Every outcome of `f` at `σ` keeps the IRQ node `nd` and `SpecIrqA`.** -/
def NdIrqAt {α : Type} (nd : Irq → ObjRef) (f : NonDet (State Unit) α) (σ : State Unit) : Prop :=
  σ.interruptIrqNode = nd → SpecIrqA σ → ∀ r, r ∈ (f σ).1 → r.2.interruptIrqNode = nd ∧ SpecIrqA r.2

/-- `NdIrqAt` from every state. -/
def NdIrq {α : Type} (nd : Irq → ObjRef) (f : NonDet (State Unit) α) : Prop := ∀ σ, NdIrqAt nd f σ

theorem NdIrqAt.bind {α β : Type} {nd : Irq → ObjRef} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β}
    {σ : State Unit} (hm : NdIrqAt nd m σ) (hf : ∀ x ∈ (m σ).1, NdIrqAt nd (f x.1) x.2) :
    NdIrqAt nd (m >>= f) σ := fun hn hI r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨hn', hI'⟩ := hm hn hI x hx
  exact hf x hx hn' hI' r hr

theorem NdIrq.bind {α β : Type} {nd : Irq → ObjRef} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β}
    (hm : NdIrq nd m) (hf : ∀ a, NdIrq nd (f a)) : NdIrq nd (m >>= f) :=
  fun σ => (hm σ).bind fun x _ => hf x.1 x.2

theorem NdIrq.keep {α : Type} {nd : Irq → ObjRef} {f : NonDet (State Unit) α} (h : NdK f) : NdIrq nd f :=
  fun σ hn hI r hr => by
    obtain ⟨e1, e2⟩ := h σ r hr
    exact ⟨e2.trans hn, hI.of_eq e1 e2⟩

/-- (gen 4) **A cap `c` that may be written into slot `sl`** at the IRQ node `nd`: null or a notification if `sl`
is an IRQ-node CNode of FL4's IRQs, and not a CNode cap naming one. -/
def CapOkA (nd : Irq → ObjRef) (sl : CslotPtr) (c : Cap) : Prop :=
  (∀ irq : Irq, irq.toNat < fl4IrqCount → sl.1 = nd irq → IrqCapA c) ∧ ¬ NodeCapA nd c

theorem CapOkA.null (nd : Irq → ObjRef) (sl : CslotPtr) : CapOkA nd sl .nullCap :=
  ⟨fun _ _ _ => Or.inl rfl, fun ⟨_, _, _, _, e⟩ => by cases e⟩

/-- (gen 4) A pointer off the IRQ-node CNodes of FL4's IRQs. -/
def OffNodeA (nd : Irq → ObjRef) (p : ObjRef) : Prop := ∀ irq : Irq, irq.toNat < fl4IrqCount → p ≠ nd irq

theorem dom_updA {cn : CnodeIndex → Option Cap} {cref : CnodeIndex} (h : cref ∈ Fl4SpecA64.dom cn) (c : Cap) :
    Fl4SpecA64.dom (Function.update cn cref (some c)) = Fl4SpecA64.dom cn := by
  ext x
  by_cases e : x = cref
  · subst e; simp only [Fl4SpecA64.dom, Set.mem_setOf_eq, Function.update_self] at h ⊢
    exact ⟨fun _ => h, fun _ => by simp⟩
  · simp [Fl4SpecA64.dom, Function.update_of_ne e]

theorem upd_or {f : CnodeIndex → Option Cap} {k b : CnodeIndex} {c a : Cap}
    (h : Function.update f k (some c) b = some a) : (b = k ∧ a = c) ∨ f b = some a := by
  by_cases e : b = k
  · subst e; simp only [Function.update_self, Option.some.injEq] at h; exact Or.inl ⟨rfl, h.symm⟩
  · rw [Function.update_of_ne e] at h; exact Or.inr h

/-- A TCB whose cap map differs from `x`'s only at slot `k`, which holds `c`. -/
theorem tcbMap_or {x x' : Tcb} {k : Nat} {c : Cap}
    (ho : ∀ b, b ≠ tcbCnodeIndex k → tcbCnodeMap x' b = tcbCnodeMap x b) (hk : tcbCnodeMap x' (tcbCnodeIndex k) = some c)
    {b : CnodeIndex} {a : Cap} (h : tcbCnodeMap x' b = some a) : (b = tcbCnodeIndex k ∧ a = c) ∨ tcbCnodeMap x b = some a := by
  by_cases e : b = tcbCnodeIndex k
  · subst e; rw [hk] at h; exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [ho b e] at h; exact Or.inr h

/-- **`set_cap`'s outcome** (gen 4): the object at the slot replaced by one whose caps are the old ones but the
slot's, which is `cap`, and which is a well-formed CNode of a radix iff the old one is. -/
theorem setCap_memA {cap : Cap} {p : ObjRef} {cref : CnodeIndex} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (Fl4SpecA64.setCap (Z := Unit) cap (p, cref) σ).1) :
    ∃ o o', σ.kheap p = some o ∧ r.2 = { σ with kheap := Function.update σ.kheap p (some o') } ∧
      (∀ b a, Fl4SpecA64.capOf o' b = some a → (b = cref ∧ a = cap) ∨ Fl4SpecA64.capOf o b = some a) ∧
      ∀ n, (∃ cs, o' = .cnode n cs ∧ wellFormedCnodeN n cs) ↔ (∃ cs, o = .cnode n cs ∧ wellFormedCnodeN n cs) := by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, e2⟩ := getObject_mem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 e2 hr
  subst e1
  have key : ∀ o, (∀ b a, Fl4SpecA64.capOf o b = some a → (b = cref ∧ a = cap) ∨ Fl4SpecA64.capOf obj b = some a) →
      (∀ n, (∃ cs, o = .cnode n cs ∧ wellFormedCnodeN n cs) ↔ (∃ cs, obj = .cnode n cs ∧ wellFormedCnodeN n cs)) →
      r ∈ ((Pure.pure o >>= fun o' => setObject (Z := Unit) p o') σ1).1 →
      ∃ o o', σ1.kheap p = some o ∧ r.2 = { σ1 with kheap := Function.update σ1.kheap p (some o') } ∧
        (∀ b a, Fl4SpecA64.capOf o' b = some a → (b = cref ∧ a = cap) ∨ Fl4SpecA64.capOf o b = some a) ∧
        ∀ n, (∃ cs, o' = .cnode n cs ∧ wellFormedCnodeN n cs) ↔ (∃ cs, o = .cnode n cs ∧ wellFormedCnodeN n cs) := by
    intro o hc hs h
    obtain ⟨y, hy, h⟩ := mem_bindA.1 h
    obtain rfl : y = (o, σ1) := hy
    obtain ⟨o0, -, hr2⟩ := setObject_mem h
    exact ⟨obj, o, e2, hr2, hc, hs⟩
  have kfail : ∀ f : KernelObject → NonDet (State Unit) Unit, r ∈ ((NonDet.fail >>= f) σ1).1 → False := by
    intro f h
    obtain ⟨y, hy, -⟩ := mem_bindA.1 h
    exact absurd hy (Set.notMem_empty _)
  have ntcb : ∀ t t' : Tcb, ∀ n, (∃ cs, KernelObject.tcb t' = .cnode n cs ∧ wellFormedCnodeN n cs) ↔
      (∃ cs, KernelObject.tcb t = .cnode n cs ∧ wellFormedCnodeN n cs) :=
    fun _ _ _ => ⟨fun ⟨_, e, _⟩ => (by cases e), fun ⟨_, e, _⟩ => (by cases e)⟩
  cases obj with
  | cnode sz cn =>
    simp only at hr
    split_ifs at hr with hd
    · refine key (.cnode sz (Function.update cn cref (some cap))) (fun b a h => upd_or h) (fun n => ?_) hr
      constructor
      · rintro ⟨cs, e, hw⟩
        cases e
        refine ⟨cn, rfl, ?_⟩
        unfold wellFormedCnodeN at hw ⊢
        rw [← hw, dom_updA hd.1]
      · rintro ⟨cs, e, hw⟩
        cases e
        refine ⟨_, rfl, ?_⟩
        unfold wellFormedCnodeN at hw ⊢
        rw [← hw, dom_updA hd.1]
    · exact (kfail _ hr).elim
  | tcb t =>
    simp only at hr
    split_ifs at hr <;>
      first
      | exact (kfail _ hr).elim
      | (refine key _ (fun b a h => ?_) (ntcb _ _) hr
         subst_vars
         exact tcbMap_or (fun b hb => by simp [Fl4SpecA64.tcbCnodeMap, Function.update_apply, hb])
           (by simp [Fl4SpecA64.tcbCnodeMap, tcbIdx_eq, Fl4SpecA64.tcbStage2Slot,
             Fl4SpecA64.tcbHighVSpaceSlot]) h)
  | _ =>
    try simp only at hr
    exact (kfail _ hr).elim

/-- **`set_cap` keeps `SpecIrqA`** (gen 4) for a cap that may be written into the slot (`CapOkA`). -/
theorem setCap_irq {nd : Irq → ObjRef} {cap : Cap} {sl : CslotPtr} (hc : CapOkA nd sl cap) :
    NdIrq nd (Fl4SpecA64.setCap (Z := Unit) cap sl) := by
  obtain ⟨p, cref⟩ := sl
  intro σ hn hI r hr
  obtain ⟨o, o', ho, hr2, hcap, hsh⟩ := setCap_memA hr
  have hN : r.2.interruptIrqNode = σ.interruptIrqNode := by rw [hr2]
  have hcaps : ∀ q o2 b a, r.2.kheap q = some o2 → Fl4SpecA64.capOf o2 b = some a →
      (q = p ∧ a = cap) ∨ ∃ o1, σ.kheap q = some o1 ∧ Fl4SpecA64.capOf o1 b = some a := by
    intro q o2 b a hq hb
    rw [hr2] at hq
    by_cases e : q = p
    · subst e
      simp only [Function.update_self, Option.some.injEq] at hq
      subst hq
      rcases hcap b a hb with ⟨-, rfl⟩ | hb'
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨o, ho, hb'⟩
    · simp only [Function.update_of_ne e] at hq
      exact Or.inr ⟨o2, hq, hb⟩
  have htab : ∀ n q, Fl4SpecA64.capTableAt n q r.2 ↔ Fl4SpecA64.capTableAt n q σ := by
    intro n q
    unfold Fl4SpecA64.capTableAt
    rw [hr2]
    by_cases e : q = p
    · subst e; simp only [Function.update_self, Option.some.injEq, ho]; exact hsh n
    · simp [Function.update_of_ne e]
  refine ⟨hN.trans hn, ⟨⟨⟨fun i j hi hj e => hI.node.1.1 i j hi hj (by rwa [hN] at e), fun irq hi => ?_⟩,
    fun irq hi n ht => ?_⟩, fun irq hi o2 b a hq hb => ?_, fun q o2 b a hq hb => ?_⟩⟩
  · rw [htab, hN]; exact hI.node.1.2 irq hi
  · rw [htab, hN] at ht; exact hI.node.2 irq hi n ht
  · rw [hN] at hq
    rcases hcaps _ o2 b a hq hb with ⟨e, rfl⟩ | ⟨o1, h1, h2⟩
    · exact hc.1 irq hi (by rw [← hn]; exact e.symm)
    · exact hI.slot irq hi o1 b a h1 h2
  · rw [hN]
    rcases hcaps q o2 b a hq hb with ⟨-, rfl⟩ | ⟨o1, h1, h2⟩
    · rw [hn]; exact hc.2
    · exact hI.ref q o1 b a h1 h2

/-- `set_untyped_cap_as_full` of the source's own cap keeps `SpecIrqA`: an IRQ-node slot holds no untyped cap. -/
theorem setUntypedCapAsFull_irq {nd : Irq → ObjRef} {srcCap newCap : Cap} {src : CslotPtr} {σ : State Unit}
    {o : KernelObject} (ho : σ.kheap src.1 = some o) (hco : Fl4SpecA64.capOf o src.2 = some srcCap) :
    NdIrqAt nd (setUntypedCapAsFull (Z := Unit) srcCap newCap src) σ := by
  intro hn hI
  unfold setUntypedCapAsFull
  split_ifs with h
  · refine setCap_irq ⟨fun irq hi e => ?_, ?_⟩ σ hn hI
    · exfalso
      rcases hI.slot irq hi o src.2 srcCap (by rw [hn, ← e]; exact ho) hco with rfl | ⟨_, _, _, rfl⟩ <;>
        simp [isUntypedCap] at h
    · obtain ⟨hu, -⟩ := h
      cases srcCap <;> simp [isUntypedCap] at hu
      rintro ⟨_, _, _, _, e⟩
      simp [freeIndexUpdate] at e
  · exact NdIrq.keep (ndk_pure _) σ hn hI

/-- One step of a leaf for `NdIrq`. -/
syntax "irq_step" : tactic
macro_rules
  | `(tactic| irq_step) => `(tactic| first
      | exact NdIrq.keep (ndk_pure _) | exact NdIrq.keep (ndk_pure' _) | exact NdIrq.keep (ndk_gets _)
      | exact NdIrq.keep ndk_get | exact NdIrq.keep (ndk_assert _) | exact NdIrq.keep (ndk_getCap _)
      | exact NdIrq.keep (ndk_setCdt _) | exact NdIrq.keep (ndk_updateCdt _) | exact NdIrq.keep (ndk_setOriginal _ _)
      | exact NdIrq.keep (ndk_doExtendedOp _) | exact NdIrq.keep (ndk_postCapDeletion _)
      | exact setCap_irq (CapOkA.null _ _) | exact setCap_irq (by assumption)
      | (refine NdIrq.bind ?_ (fun _ => ?_)))

/-- `cap_insert` keeps `SpecIrqA` for a new cap that may be written into the destination. -/
theorem capInsert_irq {nd : Irq → ObjRef} {c : Cap} {src dst : CslotPtr} (hc : CapOkA nd dst c) :
    NdIrq nd (capInsert (Z := Unit) c src dst) := by
  intro σ
  unfold capInsert
  refine NdIrqAt.bind (NdIrq.keep (ndk_getCap _) σ) fun x hx => ?_
  obtain ⟨e, o, ho, hco⟩ := getCap_memA hx
  rw [e]
  refine NdIrqAt.bind (NdIrq.keep (ndk_pure _) σ) fun y hy => ?_
  obtain rfl := pure_memA hy
  refine NdIrqAt.bind (NdIrq.keep (ndk_getCap _) σ) fun z hz => ?_
  rw [(getCap_memA hz).1]
  refine NdIrqAt.bind (NdIrq.keep (ndk_assert _) σ) fun w hw => ?_
  obtain ⟨-, rfl⟩ := hw
  refine NdIrqAt.bind (setUntypedCapAsFull_irq ho hco) fun x' _ => (?_ : NdIrq nd _) x'.2
  repeat irq_step

/-- `cap_move` keeps `SpecIrqA` for a new cap that may be written into the destination. -/
theorem capMove_irq {nd : Irq → ObjRef} {c : Cap} {src dst : CslotPtr} (hc : CapOkA nd dst c) :
    NdIrq nd (capMove (Z := Unit) c src dst) := by
  unfold capMove; repeat irq_step

/-- `cap_swap` keeps `SpecIrqA` for new caps that may be written into the slots they go to. -/
theorem capSwap_irq {nd : Irq → ObjRef} {c1 c2 : Cap} {s1 s2 : CslotPtr} (h1 : CapOkA nd s1 c2)
    (h2 : CapOkA nd s2 c1) : NdIrq nd (capSwap (Z := Unit) c1 s1 c2 s2) := by
  unfold capSwap; repeat irq_step

/-- `cap_swap_for_delete` of two slots off the IRQ node keeps `SpecIrqA` (x86 `SpecGlob.swap`). -/
theorem capSwapForDelete_irq {nd : Irq → ObjRef} {s1 s2 : CslotPtr} (h1 : OffNodeA nd s1.1)
    (h2 : OffNodeA nd s2.1) : NdIrq nd (capSwapForDelete (Z := Unit) s1 s2) := by
  intro σ hn hI
  unfold capSwapForDelete NonDet.when
  split_ifs
  · refine NdIrqAt.bind (NdIrq.keep (ndk_getCap _) σ) (fun x hx => ?_) hn hI
    obtain ⟨e, o, ho, hco⟩ := getCap_memA hx
    rw [e]
    refine NdIrqAt.bind (NdIrq.keep (ndk_getCap _) σ) fun y hy => ?_
    obtain ⟨e', o', ho', hco'⟩ := getCap_memA hy
    rw [e']
    refine capSwap_irq ⟨fun irq hi e => absurd e (h1 irq hi), ?_⟩ ⟨fun irq hi e => absurd e (h2 irq hi), ?_⟩ σ
    · rw [← hn]; exact hI.ref _ _ _ _ ho' hco'
    · rw [← hn]; exact hI.ref _ _ _ _ ho hco
  · exact NdIrq.keep (ndk_pure' _) σ hn hI

/-- `empty_slot` keeps `SpecIrqA` (only a null cap is written). -/
theorem emptySlot_irq {nd : Irq → ObjRef} (sl : CslotPtr) (info : Cap) :
    NdIrq nd (emptySlot (Z := Unit) sl info) := by
  unfold emptySlot
  refine NdIrq.bind (NdIrq.keep (ndk_getCap _)) fun cap => ?_
  split
  · exact NdIrq.keep (ndk_pure _)
  · repeat irq_step

/-- **`SInvXA` across `cap_insert`.** -/
theorem SInvXA.capInsert {σ : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) {c : Cap}
    {src dst : CslotPtr} (hc : CapOkA σ.interruptIrqNode dst c) {r : Unit × State Unit}
    (hr : r ∈ (Fl4SpecA64.capInsert (Z := Unit) c src dst σ).1) : SInvXA r.2 m n :=
  h.of_fr (capInsert_ndr c src dst σ r hr) (capInsert_irq hc σ rfl h.irqN r hr).2

/-- **`SInvXA` across `cap_move`.** -/
theorem SInvXA.capMove {σ : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) {c : Cap}
    {src dst : CslotPtr} (hc : CapOkA σ.interruptIrqNode dst c) {r : Unit × State Unit}
    (hr : r ∈ (Fl4SpecA64.capMove (Z := Unit) c src dst σ).1) : SInvXA r.2 m n :=
  h.of_fr (capMove_ndr c src dst σ r hr) (capMove_irq hc σ rfl h.irqN r hr).2

/-- **`SInvXA` across `cap_swap`.** -/
theorem SInvXA.capSwap {σ : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) {c1 c2 : Cap}
    {s1 s2 : CslotPtr} (h1 : CapOkA σ.interruptIrqNode s1 c2) (h2 : CapOkA σ.interruptIrqNode s2 c1)
    {r : Unit × State Unit} (hr : r ∈ (Fl4SpecA64.capSwap (Z := Unit) c1 s1 c2 s2 σ).1) : SInvXA r.2 m n :=
  h.of_fr (capSwap_ndr c1 s1 c2 s2 σ r hr) (capSwap_irq h1 h2 σ rfl h.irqN r hr).2

/-- (gen 4) **`SInvXA` across `cap_swap_for_delete`** of two slots off the IRQ node. -/
theorem SInvXA.capSwapForDelete {σ : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) {s1 s2 : CslotPtr}
    (h1 : OffNodeA σ.interruptIrqNode s1.1) (h2 : OffNodeA σ.interruptIrqNode s2.1) {r : Unit × State Unit}
    (hr : r ∈ (Fl4SpecA64.capSwapForDelete (Z := Unit) s1 s2 σ).1) : SInvXA r.2 m n :=
  h.of_fr (capSwapForDelete_ndr s1 s2 σ r hr) (capSwapForDelete_irq h1 h2 σ rfl h.irqN r hr).2

/-- **`SInvXA` across `empty_slot`.** -/
theorem SInvXA.emptySlot {σ : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) {sl : CslotPtr}
    {info : Cap} {r : Unit × State Unit} (hr : r ∈ (Fl4SpecA64.emptySlot (Z := Unit) sl info σ).1) :
    SInvXA r.2 m n := h.of_fr (emptySlot_ndr sl info σ r hr) (emptySlot_irq sl info σ rfl h.irqN r hr).2

end

end Fl4ProofsA64.P3
