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

No named premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.FrameA

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64

noncomputable section

/-! ## The scheduler frame -/

/-- The TCB fields `SInvXA` reads are equal. -/
def TcbSchedEq (x x' : Tcb) : Prop := x'.tcbState = x.tcbState ∧ x'.tcbSchedContext = x.tcbSchedContext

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

theorem SchedFrA.refl (σ : State Unit) : SchedFrA σ σ :=
  ⟨fun _ x h => ⟨x, h, rfl, rfl⟩, fun _ x h => ⟨x, h, rfl, rfl⟩, fun _ _ _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SchedFrA.trans {σ1 σ2 σ3 : State Unit} (h1 : SchedFrA σ1 σ2) (h2 : SchedFrA σ2 σ3) : SchedFrA σ1 σ3 where
  tcb p x h := by
    obtain ⟨x2, e2, a2, b2⟩ := h1.tcb p x h
    obtain ⟨x3, e3, a3, b3⟩ := h2.tcb p x2 e2
    exact ⟨x3, e3, a3.trans a2, b3.trans b2⟩
  tcb' p x3 h := by
    obtain ⟨x2, e2, a3, b3⟩ := h2.tcb' p x3 h
    obtain ⟨x, e, a2, b2⟩ := h1.tcb' p x2 e2
    exact ⟨x, e, a3.trans a2, b3.trans b2⟩
  sc p y k := (h2.sc p y k).trans (h1.sc p y k)
  cur := h2.cur.trans h1.cur
  idle := h2.idle.trans h1.idle
  csc := h2.csc.trans h1.csc
  rq := h2.rq.trans h1.rq
  rls := h2.rls.trans h1.rls

/-- A state with the same heap and scheduler fields. -/
theorem SchedFrA.of_eq {σ σ' : State Unit} (hk : σ'.kheap = σ.kheap) (hc : σ'.curThread = σ.curThread)
    (hi : σ'.idleThread = σ.idleThread) (hs : σ'.curSc = σ.curSc) (hr : σ'.readyQueues = σ.readyQueues)
    (hl : σ'.releaseQueue = σ.releaseQueue) : SchedFrA σ σ' where
  tcb p x h := ⟨x, by rw [hk]; exact h, rfl, rfl⟩
  tcb' p x h := ⟨x, by rw [← hk]; exact h, rfl, rfl⟩
  sc p y k := by rw [hk]
  cur := hc
  idle := hi
  csc := hs
  rq := hr
  rls := hl

/-- Gen 2's `SchedSameA` is a `SchedFrA`. -/
theorem SchedSameA.fr {σ σ' : State Unit} (H : SchedSameA σ σ') : SchedFrA σ σ' where
  tcb p x h := ⟨x, H.tcb.2 h, rfl, rfl⟩
  tcb' p x h := ⟨x, H.tcb.1 h, rfl, rfl⟩
  sc p y k := H.sc
  cur := H.cur
  idle := H.idle
  csc := H.csc
  rq := H.rq
  rls := H.rls

/-- **`SInvXA` kept by the scheduler frame** (module docstring). -/
theorem SInvXA.of_fr {σ σ' : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) (H : SchedFrA σ σ') :
    SInvXA σ' m n where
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
    obtain ⟨x', e1', -, c'⟩ := H.tcb _ x e1
    exact ⟨x', y, k, by rw [H.idle]; exact e1', c'.trans e2, (H.sc _ y k).2 e3, by rw [H.idle]; exact e4⟩
  curSc := by obtain ⟨y, k, e⟩ := h.curSc; exact ⟨y, k, by rw [H.csc]; exact (H.sc _ y k).2 e⟩
  ctQ d p := by rw [H.cur, H.rq]; exact h.ctQ d p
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
  rpos p y k e := h.rpos p y k ((H.sc p y k).1 e)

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
    · exact ⟨x, by simp [Function.update_of_ne e]; exact hq, rfl, rfl⟩
  tcb' q x' hq := by
    by_cases e : q = p
    · subst e
      simp only [Function.update_self, Option.some.injEq] at hq
      subst hq
      rcases hl with ⟨x0, x1, rfl, e1, hs⟩ | ⟨-, h2⟩
      · cases e1; exact ⟨x0, h, hs⟩
      · exact absurd (Or.inl ⟨x', rfl⟩) h2
    · exact ⟨x', by simpa [Function.update_of_ne e] using hq, rfl, rfl⟩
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
      | (refine key _ ?_ hr; exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl⟩)
  | _ =>
    try simp only at hr
    exact (kfail _ hr).elim

theorem setCdt_ndr (t : Cdt) : NdRel (setCdt (Z := Unit) t) :=
  NdRel.getPut fun σ => SchedFrA.of_eq rfl rfl rfl rfl rfl rfl

theorem updateCdt_ndr (g : Cdt → Cdt) : NdRel (updateCdt (Z := Unit) g) :=
  NdRel.bind (NdRel.gets _) fun _ => setCdt_ndr _

theorem setOriginal_ndr (sl : CslotPtr) (v : Bool) : NdRel (setOriginal (Z := Unit) sl v) :=
  NdRel.bind (NdRel.gets _) fun _ => NdRel.modify fun σ => SchedFrA.of_eq rfl rfl rfl rfl rfl rfl

theorem doExtendedOp_ndr (eop : DetExtMonad Unit) : NdRel (doExtendedOp (Z := Unit) eop) :=
  NdRel.bind NdRel.get fun _ => NdRel.bind (NdRel.selectF _) fun x =>
    NdRel.modify fun σ => SchedFrA.of_eq rfl rfl rfl rfl rfl rfl

theorem setIrqState_ndr (sti : IrqState) (irq : Irq) : NdRel (setIrqState (Z := Unit) sti irq) :=
  NdRel.bind (NdRel.modify fun σ => SchedFrA.of_eq rfl rfl rfl rfl rfl rfl) fun _ =>
    NdRel.bind (NdRel.gets _) fun _ => NdRel.bind (NdRel.selectF _) fun x =>
      NdRel.bind (NdRel.modify fun σ => SchedFrA.of_eq rfl rfl rfl rfl rfl rfl) fun _ => NdRel.pure _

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

/-- **`SInvXA` across `cap_insert`.** -/
theorem SInvXA.capInsert {σ : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) {c : Cap}
    {src dst : CslotPtr} {r : Unit × State Unit} (hr : r ∈ (Fl4SpecA64.capInsert (Z := Unit) c src dst σ).1) :
    SInvXA r.2 m n := h.of_fr (capInsert_ndr c src dst σ r hr)

/-- **`SInvXA` across `cap_move`.** -/
theorem SInvXA.capMove {σ : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) {c : Cap}
    {src dst : CslotPtr} {r : Unit × State Unit} (hr : r ∈ (Fl4SpecA64.capMove (Z := Unit) c src dst σ).1) :
    SInvXA r.2 m n := h.of_fr (capMove_ndr c src dst σ r hr)

/-- **`SInvXA` across `cap_swap`.** -/
theorem SInvXA.capSwap {σ : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) {c1 c2 : Cap}
    {s1 s2 : CslotPtr} {r : Unit × State Unit} (hr : r ∈ (Fl4SpecA64.capSwap (Z := Unit) c1 s1 c2 s2 σ).1) :
    SInvXA r.2 m n := h.of_fr (capSwap_ndr c1 s1 c2 s2 σ r hr)

/-- **`SInvXA` across `empty_slot`.** -/
theorem SInvXA.emptySlot {σ : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) {sl : CslotPtr}
    {info : Cap} {r : Unit × State Unit} (hr : r ∈ (Fl4SpecA64.emptySlot (Z := Unit) sl info σ).1) :
    SInvXA r.2 m n := h.of_fr (emptySlot_ndr sl info σ r hr)

end

end Fl4ProofsA64.P3
