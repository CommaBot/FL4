/-
P3 (aarch64, A64-P3 DelSpec gen 1): **the spec-side toolkit for CNode Delete, Revoke and CancelBadgedSends** — pure
reasoning about `Fl4SpecA64`, for the S3/S4 refinement of those invocations (the A64 twin of the spec parts of x86's
`P3/CnodeRevoke`, `P3/DelSpec`, `P3/CnodeOther`, `P3/Delete`, `P3/CnodeSpec` and `P3/IpcCancelBadged`).

This module imports only `Fl4SpecA64`; it has no `StateRelA` / `JAtZA` / `specPtr` / `Fl4CoreA64` coupling. The
spec monad lemmas are restated here (suffix `D`) so the module stays file-disjoint from S3's `LookupA` / `CnodeCapsA`.

* **Spec monad steps** (`nd_bind_oneD`, `run_bind_okD`, `run_liftE_stD`, `mem_bindE_okD`, …): outcomes of binds.
* **Least fixed points** (x86 `CnodeRevoke.lfp_le_prefixed` / `lfp_mem`, `CnodeOther.lfp_one`): `lfp_le_prefixedA`
  (every pre-fixed point bounds the `lfp`), `lfp_memA` (an outcome of `F f` for every pre-fixed point `f` is an
  outcome of the `lfp`), `lfp_oneA` (the `lfp` at a point where `F` ignores the recursion).
* **`rec_del` over a finaliser `Fn`** (x86 `DelSpec`, gen 42b49): `recDelFGA Fn` (l4v's `rec_del` equations with `Fn`
  for `finalise_cap`); `recDelFGA finaliseCap` is `recDelF` and `recDelFGA fl4FinaliseCap` is `Ext/Finalise`'s
  `fl4RecDelF`, by `rfl` (likewise `recDelGA` / `capDeleteGA`). One lemma per branch (`rd_cte_okGA`,
  `rd_fin_reduceGA`, `rd_reduce_falseGA`, …), each turning outcomes of the recursive calls into an outcome of the call.
* **`cap_revoke` over a deletion `Dl`** (x86 `CnodeRevoke`, gen 42b62): `capRevokeFGA Dl`; at `capDelete` it is
  `capRevokeF`, at `fl4CapDelete` `fl4CapRevokeF`, by `rfl`. Steps `capRevokeGA_step` / `_del_preempt` /
  `_pp_preempt` / `_stop`, and `capRevokeGA_none` (no children: the single outcome); `pp_okA` (the preemption
  point can return without preempting, the state unchanged).
* **`decode_cnode_invocation` at labels 21–23** (x86 `CnodeSpec.copyTail`'s three arms, in `CnodeSpecA`'s style):
  `decode_revokeA` / `decode_deleteA` / `decode_cancelA` (the decode after the prefix, as the target lookup bound to
  the arm), their runs (`decode_*_runA`), `cancelArm_runA` (the rights check), and `invokeCnode` / `fl4InvokeCnode`
  at the three invocations.
* **`cancel_badged_sends`** (x86 `IpcCancelBadged`'s spec steps): `cancelBadgedSends_sendA` / `_otherA` (the queue
  walk, or nothing), the `mapM_x` steps (`mapMx_nil_memA`, `mapMx_cons_memA`), `removeAndRestartBadgedThread_matchA` /
  `_skipA`, `restartThreadIfNoFault_okA` / `_faultA`.
* **`fl4FinaliseCap` dispatch** (`Ext/Finalise`): `extKindOfAsid_eqA` and its cases (`.high` / `.stage2` stay,
  `.stage1` / no root give `none`); a mapped plain frame → `extUnmapPage .high` (a high window), nothing (a
  Stage-2 root) or l4v's `unmap_page`, a mapped Stage-2 frame cap → `extUnmapPage .stage2` (ExtVsA gen 3); a mapped
  normal page table → `extUnmapTable` (final, FL4 root) or l4v's `unmap_page_table`; an assigned FL4 root →
  `delete_asid`; VCPU / thread caps → FL4's hook then l4v's; every other cap → l4v's `finalise_cap`
  (`fl4FinaliseCap_plainA`).

No named premise ([J] / [P] / [W]): every statement is about the spec alone. New module.
-/
import Fl4SpecA64
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

namespace Fl4ProofsA64.P3
open Classical Fl4Spec Fl4SpecA64

noncomputable section

/-! ## Spec monad steps -/

section
variable {σ ε α β : Type}

theorem nd_bind_applyD (m : NonDet σ α) (f : α → NonDet σ β) (s : σ) :
    (m >>= f) s = ({r | ∃ x ∈ (m s).1, r ∈ (f x.1 x.2).1}, (m s).2 ∨ ∃ x ∈ (m s).1, (f x.1 x.2).2) := rfl

/-- A bind whose first computation has the single outcome `(a, s')`. -/
theorem nd_bind_oneD {m : NonDet σ α} {s s' : σ} {a : α} (h : m s = ({(a, s')}, False)) (f : α → NonDet σ β) :
    (m >>= f) s = f a s' := by
  simp only [nd_bind_applyD, h, Set.mem_singleton_iff, exists_eq_left, false_or]
  ext <;> simp

theorem nd_pure_bindD (a : α) (f : α → NonDet σ β) : (pure a >>= f) = f a := by
  funext s; exact nd_bind_oneD (m := (pure a : NonDet σ α)) (s := s) (s' := s) rfl f

theorem ndE_pure_bindD (a : α) (f : α → NonDetE σ ε β) : (pure a >>= f) = f a := by
  show ExceptT.mk (pure (Except.ok a) >>= ExceptT.bindCont f) = f a
  rw [nd_pure_bindD]; rfl

theorem ndE_throw_bindD (e : ε) (f : α → NonDetE σ ε β) : (throw e >>= f) = throw e := by
  show ExceptT.mk (pure (Except.error e) >>= ExceptT.bindCont f) = ExceptT.mk (pure (Except.error e))
  rw [nd_pure_bindD]; rfl

theorem run_bind_okD {m : NonDetE σ ε α} {s s' : σ} {a : α} (h : m.run s = ({(.ok a, s')}, False))
    (f : α → NonDetE σ ε β) : (m >>= f).run s = (f a).run s' := by
  rw [ExceptT.run_bind, nd_bind_oneD h]

theorem run_bind_errorD {m : NonDetE σ ε α} {s s' : σ} {e : ε} (h : m.run s = ({(.error e, s')}, False))
    (f : α → NonDetE σ ε β) : (m >>= f).run s = ({(.error e, s')}, False) := by
  rw [ExceptT.run_bind, nd_bind_oneD h]; rfl

theorem liftE_runD (m : NonDet σ α) : (NonDetE.liftE (ε := ε) m).run = (m >>= fun a => NonDet.pure (.ok a)) := by
  unfold NonDetE.liftE; rw [ExceptT.run_lift]; rfl

theorem run_liftE_stD {m : NonDet σ α} {s s' : σ} {a : α} (h : m s = ({(a, s')}, False)) :
    (NonDetE.liftE (ε := ε) m).run s = ({(.ok a, s')}, False) := by
  rw [liftE_runD, nd_bind_oneD h]; rfl

theorem run_returnOkD (a : α) (s : σ) : (NonDetE.returnOk a : NonDetE σ ε α).run s = ({(.ok a, s)}, False) := rfl

theorem run_throwErrorD (e : ε) (s : σ) :
    (NonDetE.throwError e : NonDetE σ ε α).run s = ({(.error e, s)}, False) := rfl

theorem mem_bind_ndD {m : NonDet σ α} {f : α → NonDet σ β} {s : σ} {x : α × σ} {y : β × σ}
    (hx : x ∈ (m s).1) (hy : y ∈ (f x.1 x.2).1) : y ∈ ((m >>= f) s).1 := ⟨x, hx, hy⟩

theorem mem_bindE_okD {m : NonDetE σ ε α} {f : α → NonDetE σ ε β} {s s' : σ} {a : α}
    {y : Except ε β × σ} (hx : (.ok a, s') ∈ (m.run s).1) (hy : y ∈ ((f a).run s').1) :
    y ∈ ((m >>= f).run s).1 := by
  rw [ExceptT.run_bind]; exact ⟨(.ok a, s'), hx, hy⟩

theorem mem_bindE_errD {m : NonDetE σ ε α} {f : α → NonDetE σ ε β} {s s' : σ} {e : ε}
    (hx : (.error e, s') ∈ (m.run s).1) : (.error e, s') ∈ ((m >>= f).run s).1 := by
  rw [ExceptT.run_bind]; exact ⟨(.error e, s'), hx, rfl⟩

theorem mem_of_runD {m : NonDetE σ ε α} {s : σ} {y : Except ε α × σ} (h : m.run s = ({y}, False)) :
    y ∈ (m.run s).1 := by rw [h]; rfl

/-- A lifted computation's outcome. -/
theorem mem_liftED {m : NonDet σ α} {s s' : σ} {a : α} (h : (a, s') ∈ (m s).1) :
    (.ok a, s') ∈ ((NonDetE.liftE (ε := ε) m).run s).1 := by
  rw [liftE_runD]; exact mem_bind_ndD h rfl

end

/-! ## Least fixed points -/

section
variable {σ α ι : Type}

/-- Every pre-fixed point bounds the least fixed point. -/
theorem lfp_le_prefixedA (F : (ι → NonDet σ α) → ι → NonDet σ α) (f : ι → NonDet σ α)
    (hf : ∀ k t, F f k t ≤ f k t) (i : ι) (s : σ) : NonDet.lfp F i s ≤ f i s := by
  let S := {f : ι → σ → Set (α × σ) × Prop | ∀ k t, F f k t ≤ f k t}
  have hl : NonDet.lfp F = (sInf S : ι → σ → Set (α × σ) × Prop) := rfl
  let f' : ι → σ → Set (α × σ) × Prop := f
  have hfS : f' ∈ S := hf
  rw [hl]
  exact (sInf_le hfS) i s

/-- An outcome of `F f` at `(i, s)` for every pre-fixed point `f` is an
outcome of the least fixed point. -/
theorem lfp_memA (F : (ι → NonDet σ α) → ι → NonDet σ α) {i : ι} {s : σ} {x : α × σ}
    (h : ∀ f : ι → NonDet σ α, (∀ k t, F f k t ≤ f k t) → x ∈ (F f i s).1) :
    x ∈ (NonDet.lfp F i s).1 := by
  let S := {f : ι → σ → Set (α × σ) × Prop | ∀ k t, F f k t ≤ f k t}
  have hl : NonDet.lfp F = (sInf S : ι → σ → Set (α × σ) × Prop) := rfl
  let g : ι → σ → Set (α × σ) × Prop := fun k t => if k = i ∧ t = s then ({x}, False) else ⊥
  have hlow : g ≤ (sInf S : ι → σ → Set (α × σ) × Prop) := by
    apply le_sInf
    intro f hf k t
    by_cases h1 : k = i ∧ t = s
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [g, and_self, ↓reduceIte]
      refine ⟨?_, fun h => h.elim⟩
      intro y hy
      rw [Set.mem_singleton_iff.1 hy]
      exact (hf k t).1 (h f hf)
    · simp only [g, h1, ↓reduceIte]; exact bot_le
  rw [hl]
  have := (hlow i s).1
  simp only [g, and_self, ↓reduceIte] at this
  exact this rfl

/-- The least fixed point at a point where `F` does not look at the
recursion. -/
theorem lfp_oneA (F : (ι → NonDet σ α) → ι → NonDet σ α) (j : ι) (s : σ)
    (X : Set (α × σ) × Prop) (hj : ∀ f, F f j s = X) : NonDet.lfp F j s = X := by
  let S := {f : ι → σ → Set (α × σ) × Prop | ∀ k t, F f k t ≤ f k t}
  have hl : NonDet.lfp F = (sInf S : ι → σ → Set (α × σ) × Prop) := rfl
  let fs : ι → NonDet σ α := fun k t => if k = j ∧ t = s then X else ⊤
  have hfsj : fs j s = X := by simp [fs]
  have hfs : (fs : ι → σ → Set (α × σ) × Prop) ∈ S := by
    intro k t
    by_cases h1 : k = j ∧ t = s
    · obtain ⟨rfl, rfl⟩ := h1; exact (hj fs).le.trans hfsj.ge
    · show F fs k t ≤ (if k = j ∧ t = s then X else ⊤)
      simp only [h1, ↓reduceIte]; exact le_top
  have hup : (sInf S : ι → σ → Set (α × σ) × Prop) ≤ fs := sInf_le hfs
  let g : ι → σ → Set (α × σ) × Prop := fun k t => if k = j ∧ t = s then X else ⊥
  have hlow : g ≤ (sInf S : ι → σ → Set (α × σ) × Prop) := by
    apply le_sInf
    intro f hf k t
    by_cases h1 : k = j ∧ t = s
    · obtain ⟨rfl, rfl⟩ := h1; simp only [g, and_self, ↓reduceIte]; exact (hj f).ge.trans (hf _ _)
    · simp only [g, h1, ↓reduceIte]; exact bot_le
  rw [hl]
  apply le_antisymm
  · exact (hup j s).trans hfsj.le
  · have := hlow j s; simpa [g] using this

end

/-! ## `rec_del` over a spec finaliser -/

/-- A spec finaliser (`finalise_cap`'s type). -/
abbrev FinFnA := Cap → Bool → SMonad Unit (Cap × Cap)

/-- l4v `CSpace_A.rec_del`'s equations (`recDelF`) with the finaliser `Fn` for `finalise_cap` (x86 `recDelFG`). -/
def recDelFGA (Fn : FinFnA) (recDel : RecDelCall → PMonad Unit (Bool × Cap)) : RecDelCall → PMonad Unit (Bool × Cap)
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

/-- `recDel` with the finaliser `Fn` (the least fixed point of `recDelFGA Fn`). -/
def recDelGA (Fn : FinFnA) : RecDelCall → PMonad Unit (Bool × Cap) :=
  NonDet.lfp (σ := State Unit) (α := Except Unit (Bool × Cap)) fun r c => recDelFGA Fn r c

/-- `capDelete` with the finaliser `Fn`. -/
def capDeleteGA (Fn : FinFnA) (slot : CslotPtr) : PMonad Unit Unit := do
  let _ ← recDelGA Fn (.cTEDeleteCall slot true)
  NonDetE.returnOk ()

theorem recDelFGA_cap : recDelFGA finaliseCap = recDelF (Z := Unit) := rfl
theorem recDelGA_cap : recDelGA finaliseCap = recDel (Z := Unit) := rfl
theorem capDeleteGA_cap : capDeleteGA finaliseCap = capDelete (Z := Unit) := rfl

/-- At FL4's finaliser, `recDelFGA` is `Ext/Finalise`'s `fl4RecDelF`. -/
theorem recDelFGA_fl4 : recDelFGA fl4FinaliseCap = fl4RecDelF (Z := Unit) := rfl
theorem recDelGA_fl4 : recDelGA fl4FinaliseCap = fl4RecDel (Z := Unit) := rfl
theorem capDeleteGA_fl4 : capDeleteGA fl4FinaliseCap = fl4CapDelete (Z := Unit) := rfl

/-- l4v `finalise_slot` is the `FinaliseSlotCall` of `rec_del`. -/
theorem finaliseSlot_eqA (p : CslotPtr) (e : Bool) :
    finaliseSlot (Z := Unit) p e = recDelGA finaliseCap (.finaliseSlotCall p e) := rfl

/-- An outcome of a `recDelGA Fn` call. -/
abbrev RDGA (Fn : FinFnA) (c : RecDelCall) (σ : State Unit) (x : Except Unit (Bool × Cap) × State Unit) : Prop :=
  x ∈ ((recDelGA Fn c).run σ).1

abbrev RDFGA (Fn : FinFnA) :=
  fun (r : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))) (c : RecDelCall) => recDelFGA Fn r c

theorem recDelGA_run (Fn : FinFnA) (c : RecDelCall) (σ : State Unit) :
    (recDelGA Fn c).run σ = NonDet.lfp (RDFGA Fn) c σ := rfl

/-- Lift an outcome of `recDelFGA Fn f` for every pre-fixed point `f`, given
the recursive outcomes, to an outcome of `recDelGA Fn` (x86 `rd_of_FG`). -/
theorem rd_of_FGA {Fn : FinFnA} {c : RecDelCall} {σ : State Unit} {x : Except Unit (Bool × Cap) × State Unit}
    (h : ∀ f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)),
      (∀ k t, RDFGA Fn f k t ≤ f k t) → (∀ c' σ' y, RDGA Fn c' σ' y → y ∈ (f c' σ').1) →
      x ∈ ((recDelFGA Fn f c).run σ).1) : RDGA Fn c σ x := by
  show x ∈ (NonDet.lfp (RDFGA Fn) c σ).1
  exact lfp_memA _ fun f hf => h f hf fun c' σ' y hy => (lfp_le_prefixedA _ f hf c' σ').1 hy

/-- Every outcome of `recDelGA Fn` satisfies `P` when `P` is closed under one
step (an outcome of `recDelFGA Fn f` for `f` whose outcomes satisfy `P`). -/
theorem rd_inductGA {Fn : FinFnA} (P : RecDelCall → State Unit → Except Unit (Bool × Cap) × State Unit → Prop)
    (hstep : ∀ c σ y, y ∈ ((recDelFGA Fn (fun c' σ' => ({z | P c' σ' z}, True)) c).run σ).1 → P c σ y)
    {c : RecDelCall} {σ : State Unit} {y : Except Unit (Bool × Cap) × State Unit} (hy : RDGA Fn c σ y) : P c σ y := by
  let f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)) := fun c' σ' => ({z | P c' σ' z}, True)
  have hf : ∀ k t, RDFGA Fn f k t ≤ f k t := fun k t => ⟨fun z hz => hstep k t z hz, fun _ => trivial⟩
  exact (lfp_le_prefixedA _ f hf c σ).1 hy

/-! ### `CTEDeleteCall` -/

theorem rd_cte_okGA {Fn : FinFnA} {sl : CslotPtr} {e : Bool} {σ σ1 σ2 : State Unit} {succ : Bool} {cl : Cap}
    (hf : RDGA Fn (.finaliseSlotCall sl e) σ (.ok (succ, cl), σ1))
    (he : ((), σ2) ∈ ((NonDet.when (e = true ∨ succ = true) (emptySlot (Z := Unit) sl cl)) σ1).1) :
    ∃ v, RDGA Fn (.cTEDeleteCall sl e) σ (.ok v, σ2) := by
  refine ⟨undefined, rd_of_FGA fun f _ hl => ?_⟩
  unfold recDelFGA withoutPreemption
  refine mem_bindE_okD (hl _ _ _ hf) ?_
  show (Except.ok undefined, σ2) ∈ ((NonDetE.liftE _ >>= fun _ => NonDetE.returnOk undefined).run σ1).1
  exact mem_bindE_okD (s' := σ2) (a := ()) (mem_liftED he) (mem_of_runD (run_returnOkD _ σ2))

theorem rd_cte_errGA {Fn : FinFnA} {sl : CslotPtr} {e : Bool} {σ σ1 : State Unit}
    (hf : RDGA Fn (.finaliseSlotCall sl e) σ (.error (), σ1)) : RDGA Fn (.cTEDeleteCall sl e) σ (.error (), σ1) := by
  refine rd_of_FGA fun f _ hl => ?_
  unfold recDelFGA
  exact mem_bindE_errD (hl _ _ _ hf)

/-- `cap_delete` from `CTEDeleteCall slot True`. -/
theorem capDeleteGA_ok {Fn : FinFnA} {sl : CslotPtr} {σ σ' : State Unit} {v : Bool × Cap}
    (h : RDGA Fn (.cTEDeleteCall sl true) σ (.ok v, σ')) :
    (.ok (), σ') ∈ ((capDeleteGA Fn sl).run σ).1 := by
  unfold capDeleteGA
  exact mem_bindE_okD h (mem_of_runD (run_returnOkD _ σ'))

theorem capDeleteGA_err {Fn : FinFnA} {sl : CslotPtr} {σ σ' : State Unit}
    (h : RDGA Fn (.cTEDeleteCall sl true) σ (.error (), σ')) :
    (.error (), σ') ∈ ((capDeleteGA Fn sl).run σ).1 := by
  unfold capDeleteGA
  exact mem_bindE_errD h

/-! ### `FinaliseSlotCall` -/

theorem rd_fin_nullGA {Fn : FinFnA} {sl : CslotPtr} {e : Bool} {σ : State Unit}
    (hg : getCap (Z := Unit) sl σ = ({(.nullCap, σ)}, False)) :
    RDGA Fn (.finaliseSlotCall sl e) σ (.ok (true, .nullCap), σ) := by
  refine rd_of_FGA fun f _ _ => ?_
  unfold recDelFGA withoutPreemption
  refine mem_bindE_okD (mem_of_runD (run_liftE_stD hg)) ?_
  simp only [↓reduceIte]
  exact mem_of_runD (run_returnOkD _ σ)

/-- The common prefix of a round on a non-null cap: read it, its finality,
finalise it (x86 `fin_prefixG`). -/
theorem fin_prefixGA {Fn : FinFnA} {f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))} {sl : CslotPtr}
    {e : Bool} {σ σ1 : State Unit} {c rem cl : Cap} (hg : getCap (Z := Unit) sl σ = ({(c, σ)}, False))
    (hc : c ≠ .nullCap) (hfc : ((rem, cl), σ1) ∈ (Fn c (decide (isFinalCap' c σ)) σ).1)
    {y : Except Unit (Bool × Cap) × State Unit}
    (hy : y ∈ ((if capRemoveable rem sl then NonDetE.returnOk (true, cl)
        else if capCyclicZombie rem sl ∧ ¬ e = true then do
          withoutPreemption <| setCap rem sl
          NonDetE.returnOk (false, .nullCap)
        else do
          withoutPreemption <| setCap rem sl
          let _ ← f (.reduceZombieCall rem sl e)
          preemptionPoint
          f (.finaliseSlotCall sl e) : PMonad Unit (Bool × Cap)).run σ1).1) :
    y ∈ ((recDelFGA Fn f (.finaliseSlotCall sl e)).run σ).1 := by
  unfold recDelFGA withoutPreemption
  refine mem_bindE_okD (mem_of_runD (run_liftE_stD hg)) ?_
  simp only [hc, ↓reduceIte]
  refine mem_bindE_okD (mem_of_runD (run_liftE_stD (m := isFinalCap (Z := Unit) c) rfl)) ?_
  exact mem_bindE_okD (a := (rem, cl)) (s' := σ1) (mem_liftED hfc) hy

theorem rd_fin_removableGA {Fn : FinFnA} {sl : CslotPtr} {e : Bool} {σ σ1 : State Unit} {c rem cl : Cap}
    (hg : getCap (Z := Unit) sl σ = ({(c, σ)}, False)) (hc : c ≠ .nullCap)
    (hfc : ((rem, cl), σ1) ∈ (Fn c (decide (isFinalCap' c σ)) σ).1)
    (hr : capRemoveable rem sl) :
    RDGA Fn (.finaliseSlotCall sl e) σ (.ok (true, cl), σ1) := by
  refine rd_of_FGA fun f _ _ => fin_prefixGA hg hc hfc ?_
  rw [if_pos hr]
  exact mem_of_runD (run_returnOkD _ σ1)

theorem rd_fin_cyclicGA {Fn : FinFnA} {sl : CslotPtr} {σ σ1 σ2 : State Unit} {c rem cl : Cap}
    (hg : getCap (Z := Unit) sl σ = ({(c, σ)}, False)) (hc : c ≠ .nullCap)
    (hfc : ((rem, cl), σ1) ∈ (Fn c (decide (isFinalCap' c σ)) σ).1)
    (hr : ¬ capRemoveable rem sl) (hcy : capCyclicZombie rem sl)
    (hs : setCap (Z := Unit) rem sl σ1 = ({((), σ2)}, False)) :
    RDGA Fn (.finaliseSlotCall sl false) σ (.ok (false, .nullCap), σ2) := by
  refine rd_of_FGA fun f _ _ => fin_prefixGA hg hc hfc ?_
  rw [if_neg hr, if_pos ⟨hcy, by decide⟩]
  exact mem_bindE_okD (mem_of_runD (run_liftE_stD hs)) (mem_of_runD (run_returnOkD _ σ2))

/-- The reducing round: set the remainder, reduce the zombie, preemption
point, and then the outcome `y` of the next round. -/
theorem rd_fin_reduceGA {Fn : FinFnA} {sl : CslotPtr} {e : Bool} {σ σ1 σ2 σ3 σ4 : State Unit} {c rem cl : Cap}
    (hg : getCap (Z := Unit) sl σ = ({(c, σ)}, False)) (hc : c ≠ .nullCap)
    (hfc : ((rem, cl), σ1) ∈ (Fn c (decide (isFinalCap' c σ)) σ).1)
    (hr : ¬ capRemoveable rem sl) (hcy : ¬ (capCyclicZombie rem sl ∧ e = false))
    (hs : setCap (Z := Unit) rem sl σ1 = ({((), σ2)}, False)) {v : Bool × Cap}
    (hz : RDGA Fn (.reduceZombieCall rem sl e) σ2 (.ok v, σ3))
    (hp : (.ok (), σ4) ∈ ((preemptionPoint (Z := Unit)).run σ3).1) {y : Except Unit (Bool × Cap) × State Unit}
    (hy : RDGA Fn (.finaliseSlotCall sl e) σ4 y) :
    RDGA Fn (.finaliseSlotCall sl e) σ y := by
  refine rd_of_FGA fun f _ hl => fin_prefixGA hg hc hfc ?_
  rw [if_neg hr, if_neg (fun h => hcy ⟨h.1, by simpa using h.2⟩)]
  refine mem_bindE_okD (mem_of_runD (run_liftE_stD hs)) ?_
  exact mem_bindE_okD (hl _ _ _ hz) (mem_bindE_okD hp (hl _ _ _ hy))

theorem rd_fin_reduce_errGA {Fn : FinFnA} {sl : CslotPtr} {e : Bool} {σ σ1 σ2 σ3 : State Unit} {c rem cl : Cap}
    (hg : getCap (Z := Unit) sl σ = ({(c, σ)}, False)) (hc : c ≠ .nullCap)
    (hfc : ((rem, cl), σ1) ∈ (Fn c (decide (isFinalCap' c σ)) σ).1)
    (hr : ¬ capRemoveable rem sl) (hcy : ¬ (capCyclicZombie rem sl ∧ e = false))
    (hs : setCap (Z := Unit) rem sl σ1 = ({((), σ2)}, False))
    (hz : RDGA Fn (.reduceZombieCall rem sl e) σ2 (.error (), σ3)) :
    RDGA Fn (.finaliseSlotCall sl e) σ (.error (), σ3) := by
  refine rd_of_FGA fun f _ hl => fin_prefixGA hg hc hfc ?_
  rw [if_neg hr, if_neg (fun h => hcy ⟨h.1, by simpa using h.2⟩)]
  refine mem_bindE_okD (mem_of_runD (run_liftE_stD hs)) ?_
  exact mem_bindE_errD (hl _ _ _ hz)

theorem rd_fin_pp_errGA {Fn : FinFnA} {sl : CslotPtr} {e : Bool} {σ σ1 σ2 σ3 σ4 : State Unit} {c rem cl : Cap}
    (hg : getCap (Z := Unit) sl σ = ({(c, σ)}, False)) (hc : c ≠ .nullCap)
    (hfc : ((rem, cl), σ1) ∈ (Fn c (decide (isFinalCap' c σ)) σ).1)
    (hr : ¬ capRemoveable rem sl) (hcy : ¬ (capCyclicZombie rem sl ∧ e = false))
    (hs : setCap (Z := Unit) rem sl σ1 = ({((), σ2)}, False)) {v : Bool × Cap}
    (hz : RDGA Fn (.reduceZombieCall rem sl e) σ2 (.ok v, σ3))
    (hp : (.error (), σ4) ∈ ((preemptionPoint (Z := Unit)).run σ3).1) :
    RDGA Fn (.finaliseSlotCall sl e) σ (.error (), σ4) := by
  refine rd_of_FGA fun f _ hl => fin_prefixGA hg hc hfc ?_
  rw [if_neg hr, if_neg (fun h => hcy ⟨h.1, by simpa using h.2⟩)]
  refine mem_bindE_okD (mem_of_runD (run_liftE_stD hs)) ?_
  exact mem_bindE_okD (hl _ _ _ hz) (mem_bindE_errD hp)

/-! ### `ReduceZombieCall` -/

/-- Not exposed: swap the zombie into its first slot. -/
theorem rd_reduce_falseGA {Fn : FinFnA} {ptr : ObjRef} {bits : Option Nat} {n : Nat} {sl : CslotPtr}
    {σ σ' : State Unit} (hne : firstCslotOf (.zombie ptr bits (n + 1)) ≠ sl)
    (hsw : ((), σ') ∈ (capSwapForDelete (Z := Unit) (firstCslotOf (.zombie ptr bits (n + 1))) sl σ).1) :
    ∃ v, RDGA Fn (.reduceZombieCall (.zombie ptr bits (n + 1)) sl false) σ (.ok v, σ') := by
  refine ⟨undefined, rd_of_FGA fun f _ _ => ?_⟩
  unfold recDelFGA withoutPreemption
  refine mem_bindE_okD (mem_of_runD (run_returnOkD _ σ)) ?_
  refine mem_bindE_okD (a := ()) (s' := σ) ?_ ?_
  · rw [NonDetE.assertE]; exact mem_liftED (m := NonDet.assert _) ⟨hne, rfl⟩
  exact mem_bindE_okD (a := ()) (s' := σ') (mem_liftED hsw) (mem_of_runD (run_returnOkD _ σ'))

/-- Exposed, the zombie's end slot deleted, the cap in the slot unchanged:
decrement the zombie. -/
theorem rd_reduce_true_decGA {Fn : FinFnA} {ptr : ObjRef} {bits : Option Nat} {n : Nat} {sl : CslotPtr}
    {σ σ1 σ2 : State Unit} {v : Bool × Cap}
    (hd : RDGA Fn (.cTEDeleteCall (ptr, natToCref (zombieCteBits bits) n) false) σ (.ok v, σ1))
    (hg : getCap (Z := Unit) sl σ1 = ({(.zombie ptr bits (n + 1), σ1)}, False))
    (hs : setCap (Z := Unit) (.zombie ptr bits n) sl σ1 = ({((), σ2)}, False)) :
    ∃ v, RDGA Fn (.reduceZombieCall (.zombie ptr bits (n + 1)) sl true) σ (.ok v, σ2) := by
  refine ⟨undefined, rd_of_FGA fun f _ hl => ?_⟩
  unfold recDelFGA withoutPreemption
  refine mem_bindE_okD (mem_of_runD (run_returnOkD _ σ)) ?_
  refine mem_bindE_okD (hl _ _ _ hd) ?_
  refine mem_bindE_okD (mem_of_runD (run_liftE_stD hg)) ?_
  simp only [↓reduceIte]
  exact mem_bindE_okD (mem_of_runD (run_liftE_stD hs)) (mem_of_runD (run_returnOkD _ σ2))

/-- Exposed, the cap in the slot changed: the spec's assertion. -/
theorem rd_reduce_true_chgGA {Fn : FinFnA} {ptr : ObjRef} {bits : Option Nat} {n : Nat} {sl : CslotPtr}
    {σ σ1 : State Unit} {v : Bool × Cap} {nc : Cap}
    (hd : RDGA Fn (.cTEDeleteCall (ptr, natToCref (zombieCteBits bits) n) false) σ (.ok v, σ1))
    (hg : getCap (Z := Unit) sl σ1 = ({(nc, σ1)}, False)) (hnc : nc ≠ .zombie ptr bits (n + 1))
    (ha : nc = .nullCap ∨ isZombie nc ∧ firstCslotOf nc = sl ∧ firstCslotOf (.zombie ptr bits (n + 1)) ≠ sl) :
    ∃ v, RDGA Fn (.reduceZombieCall (.zombie ptr bits (n + 1)) sl true) σ (.ok v, σ1) := by
  refine ⟨undefined, rd_of_FGA fun f _ hl => ?_⟩
  unfold recDelFGA withoutPreemption
  refine mem_bindE_okD (mem_of_runD (run_returnOkD _ σ)) ?_
  refine mem_bindE_okD (hl _ _ _ hd) ?_
  refine mem_bindE_okD (mem_of_runD (run_liftE_stD hg)) ?_
  simp only [hnc, ↓reduceIte]
  refine mem_bindE_okD (a := ()) (s' := σ1) ?_ (mem_of_runD (run_returnOkD _ σ1))
  rw [NonDetE.assertE]; exact mem_liftED (m := NonDet.assert _) ⟨ha, rfl⟩

theorem rd_reduce_true_errGA {Fn : FinFnA} {ptr : ObjRef} {bits : Option Nat} {n : Nat} {sl : CslotPtr}
    {σ σ1 : State Unit}
    (hd : RDGA Fn (.cTEDeleteCall (ptr, natToCref (zombieCteBits bits) n) false) σ (.error (), σ1)) :
    RDGA Fn (.reduceZombieCall (.zombie ptr bits (n + 1)) sl true) σ (.error (), σ1) := by
  refine rd_of_FGA fun f _ hl => ?_
  unfold recDelFGA withoutPreemption
  refine mem_bindE_okD (mem_of_runD (run_returnOkD _ σ)) ?_
  exact mem_bindE_errD (hl _ _ _ hd)

/-! ## The preemption point -/

/-- **The spec's preemption point can return without preempting**, the state
unchanged (for `Z = Unit`, `work_units_limit_reached` is any boolean and the
extended operations do nothing; x86 `UntypedResetSpec.pp_ok`). -/
theorem pp_okA (σ : State Unit) : (.ok (), σ) ∈ ((preemptionPoint (Z := Unit)).run σ).1 := by
  unfold preemptionPoint
  refine mem_bindE_okD (a := ()) (s' := σ) (mem_liftED ?_) ?_
  · unfold doExtendedOp
    exact mem_bind_ndD (x := (σ, σ)) rfl (mem_bind_ndD (x := (((), σ), σ)) ⟨rfl, rfl⟩ rfl)
  unfold orChoiceE
  refine mem_bindE_okD (a := σ) (s' := σ) (mem_liftED rfl) ?_
  refine mem_bindE_okD (a := (false, σ)) (s' := σ) (mem_liftED ⟨⟨trivial, rfl⟩, rfl⟩) ?_
  exact mem_of_runD (run_returnOkD _ σ)

/-! ## `cap_revoke` over a spec deletion -/

theorem selectExt_memA {D : Type} (a : State DetExt → D) {A : Set D} {x : D} (hx : x ∈ A) (σ : State Unit) :
    (x, σ) ∈ (selectExt (Z := Unit) a A σ).1 := by
  unfold selectExt
  refine mem_bind_ndD (x := (σ, σ)) rfl ?_
  refine mem_bind_ndD (x := (x, σ)) ⟨hx, rfl⟩ ?_
  refine mem_bind_ndD (x := ((), σ)) ⟨hx, rfl⟩ ?_
  rfl

theorem descendantsOf_empty_iffA (p : CslotPtr) (t : Cdt) :
    descendantsOf p t = ∅ ↔ ¬ ∃ c, t c = some p := by
  constructor
  · rintro h ⟨c, hc⟩
    have : c ∈ descendantsOf p t := Relation.TransGen.single hc
    rw [h] at this; exact this
  · intro h
    apply Set.eq_empty_iff_forall_notMem.2
    intro q hq
    obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.1 hq
    exact h ⟨b, hb⟩

/-- l4v `cap_revoke`'s equation (`capRevokeF`) with the deletion `Dl` for
`cap_delete` (x86 `capRevokeFG`). -/
def capRevokeFGA (Dl : CslotPtr → PMonad Unit Unit) (capRevoke : CslotPtr → PMonad Unit Unit) (slot : CslotPtr) :
    PMonad Unit Unit := do
  let cap ← withoutPreemption <| getCap slot
  let cdt ← withoutPreemption <| NonDet.gets fun s : State Unit => s.cdt
  let descendants ← NonDetE.returnOk (descendantsOf slot cdt)
  NonDetE.whenE (cap ≠ .nullCap ∧ descendants ≠ ∅) (do
    let child ← withoutPreemption <| selectExt (nextRevokeCap slot) descendants
    let cap ← withoutPreemption <| getCap child
    NonDetE.assertE (cap ≠ .nullCap)
    Dl child
    preemptionPoint
    capRevoke slot)

/-- `capRevoke` over the deletion `Dl` (the least fixed point of `capRevokeFGA Dl`). -/
def capRevokeGA (Dl : CslotPtr → PMonad Unit Unit) : CslotPtr → PMonad Unit Unit :=
  NonDet.lfp (σ := State Unit) (α := Except Unit Unit) fun r c => capRevokeFGA Dl r c

theorem capRevokeFGA_cap : capRevokeFGA capDelete = capRevokeF (Z := Unit) := rfl
theorem capRevokeGA_cap : capRevokeGA capDelete = capRevoke (Z := Unit) := rfl
/-- At FL4's deletion, `capRevokeFGA` is `Ext/Finalise`'s `fl4CapRevokeF`. -/
theorem capRevokeFGA_fl4 : capRevokeFGA fl4CapDelete = fl4CapRevokeF (Z := Unit) := rfl
theorem capRevokeGA_fl4 : capRevokeGA fl4CapDelete = fl4CapRevoke (Z := Unit) := rfl

theorem capRevokeGA_run (Dl : CslotPtr → PMonad Unit Unit) (sl : CslotPtr) (σ : State Unit) :
    (capRevokeGA Dl sl).run σ = NonDet.lfp (fun r c => capRevokeFGA Dl r c) sl σ := rfl

/-- The prefix of a round: the cap and the CDT read, the descendants. -/
theorem capRevokeFGA_pre (Dl : CslotPtr → PMonad Unit Unit) (f : CslotPtr → NonDet (State Unit) (Except Unit Unit))
    (sl : CslotPtr) (σ : State Unit) {a : Cap} (hg : getCap (Z := Unit) sl σ = ({(a, σ)}, False)) :
    (capRevokeFGA Dl f sl).run σ = (NonDetE.whenE (a ≠ .nullCap ∧ descendantsOf sl σ.cdt ≠ ∅) (do
      let child ← withoutPreemption <| selectExt (nextRevokeCap sl) (descendantsOf sl σ.cdt)
      let cap ← withoutPreemption <| getCap child
      NonDetE.assertE (cap ≠ .nullCap)
      Dl child
      preemptionPoint
      f sl) : PMonad Unit Unit).run σ := by
  unfold capRevokeFGA withoutPreemption
  rw [run_bind_okD (run_liftE_stD hg)]
  rw [run_bind_okD (run_liftE_stD (m := NonDet.gets fun s : State Unit => s.cdt) rfl)]
  rw [run_bind_okD (run_returnOkD _ σ)]

/-- The stop case: a null cap, or no children (x86 `capRevokeFG_stop`). -/
theorem capRevokeFGA_stop (Dl : CslotPtr → PMonad Unit Unit) (f : CslotPtr → NonDet (State Unit) (Except Unit Unit))
    (sl : CslotPtr) (σ : State Unit) {a : Cap} (hg : getCap (Z := Unit) sl σ = ({(a, σ)}, False))
    (hn : a = .nullCap ∨ ¬ ∃ c, σ.cdt c = some sl) :
    (capRevokeFGA Dl f sl).run σ = ({(.ok (), σ)}, False) := by
  rw [capRevokeFGA_pre Dl f sl σ hg]
  have : ¬ (a ≠ .nullCap ∧ descendantsOf sl σ.cdt ≠ ∅) := by
    rintro ⟨h1, h2⟩
    rcases hn with h | h
    · exact h1 h
    · exact h2 ((descendantsOf_empty_iffA sl σ.cdt).2 h)
  simp only [NonDetE.whenE]
  rw [if_neg this]
  rfl

/-- The step: delete a child `child`, then the preemption point, then the
rest (x86 `capRevokeFG_step`). -/
theorem capRevokeFGA_step (Dl : CslotPtr → PMonad Unit Unit) (f : CslotPtr → NonDet (State Unit) (Except Unit Unit))
    (sl child : CslotPtr) (σ : State Unit) {a ac : Cap} (hg : getCap (Z := Unit) sl σ = ({(a, σ)}, False))
    (ha : a ≠ .nullCap) (hch : child ∈ descendantsOf sl σ.cdt)
    (hgc : getCap (Z := Unit) child σ = ({(ac, σ)}, False)) (hac : ac ≠ .nullCap) {y : Except Unit Unit × State Unit}
    (hy : y ∈ ((Dl child >>= fun _ => preemptionPoint >>= fun _ => f sl).run σ).1) :
    y ∈ ((capRevokeFGA Dl f sl).run σ).1 := by
  rw [capRevokeFGA_pre Dl f sl σ hg]
  have hne : descendantsOf sl σ.cdt ≠ ∅ := fun h => by rw [h] at hch; exact hch
  simp only [NonDetE.whenE]
  rw [if_pos ⟨ha, hne⟩]
  refine mem_bindE_okD (a := child) (s' := σ) (mem_liftED (selectExt_memA _ hch σ)) ?_
  refine mem_bindE_okD (mem_of_runD (run_liftE_stD hgc)) ?_
  refine mem_bindE_okD (a := ()) (s' := σ) ?_ hy
  rw [NonDetE.assertE]; exact mem_liftED (m := NonDet.assert _) ⟨hac, rfl⟩

/-- **One round of `cap_revoke`** over `Dl` (x86 `capRevokeG_step`): from the
deletion of a child and a preemption point that do not preempt, an outcome of
the rest is one of the whole's. -/
theorem capRevokeGA_step {Dl : CslotPtr → PMonad Unit Unit} {sl child : CslotPtr} {σ σd σp : State Unit} {a ac : Cap}
    (hg : getCap (Z := Unit) sl σ = ({(a, σ)}, False)) (ha : a ≠ .nullCap)
    (hch : child ∈ descendantsOf sl σ.cdt) (hgc : getCap (Z := Unit) child σ = ({(ac, σ)}, False))
    (hac : ac ≠ .nullCap) (hd : (.ok (), σd) ∈ ((Dl child).run σ).1)
    (hp : (.ok (), σp) ∈ ((preemptionPoint (Z := Unit)).run σd).1) {x : Except Unit Unit × State Unit}
    (hx : x ∈ ((capRevokeGA Dl sl).run σp).1) : x ∈ ((capRevokeGA Dl sl).run σ).1 := by
  rw [capRevokeGA_run]
  refine lfp_memA _ fun f hf => capRevokeFGA_step Dl f sl child σ hg ha hch hgc hac ?_
  refine mem_bindE_okD hd (mem_bindE_okD hp ?_)
  exact (lfp_le_prefixedA _ f hf sl σp).1 hx

/-- The deletion of a child preempts. -/
theorem capRevokeGA_del_preempt {Dl : CslotPtr → PMonad Unit Unit} {sl child : CslotPtr} {σ σd : State Unit}
    {a ac : Cap} (hg : getCap (Z := Unit) sl σ = ({(a, σ)}, False)) (ha : a ≠ .nullCap)
    (hch : child ∈ descendantsOf sl σ.cdt) (hgc : getCap (Z := Unit) child σ = ({(ac, σ)}, False))
    (hac : ac ≠ .nullCap) (hd : (.error (), σd) ∈ ((Dl child).run σ).1) :
    (.error (), σd) ∈ ((capRevokeGA Dl sl).run σ).1 := by
  rw [capRevokeGA_run]
  exact lfp_memA _ fun f _ => capRevokeFGA_step Dl f sl child σ hg ha hch hgc hac (mem_bindE_errD hd)

/-- The preemption point after the deletion of a child preempts. -/
theorem capRevokeGA_pp_preempt {Dl : CslotPtr → PMonad Unit Unit} {sl child : CslotPtr} {σ σd σp : State Unit}
    {a ac : Cap} (hg : getCap (Z := Unit) sl σ = ({(a, σ)}, False)) (ha : a ≠ .nullCap)
    (hch : child ∈ descendantsOf sl σ.cdt) (hgc : getCap (Z := Unit) child σ = ({(ac, σ)}, False))
    (hac : ac ≠ .nullCap) (hd : (.ok (), σd) ∈ ((Dl child).run σ).1)
    (hp : (.error (), σp) ∈ ((preemptionPoint (Z := Unit)).run σd).1) :
    (.error (), σp) ∈ ((capRevokeGA Dl sl).run σ).1 := by
  rw [capRevokeGA_run]
  exact lfp_memA _ fun f _ =>
    capRevokeFGA_step Dl f sl child σ hg ha hch hgc hac (mem_bindE_okD hd (mem_bindE_errD hp))

/-- `cap_revoke` stops at a null cap or a slot without children. -/
theorem capRevokeGA_stop {Dl : CslotPtr → PMonad Unit Unit} {sl : CslotPtr} {σ : State Unit} {a : Cap}
    (hg : getCap (Z := Unit) sl σ = ({(a, σ)}, False)) (hn : a = .nullCap ∨ ¬ ∃ c, σ.cdt c = some sl) :
    (capRevokeGA Dl sl).run σ = ({(.ok (), σ)}, False) := by
  rw [capRevokeGA_run]
  exact lfp_oneA (fun r c => capRevokeFGA Dl r c) sl σ _ fun f => capRevokeFGA_stop Dl f sl σ hg hn

/-- **`cap_revoke` of a slot without children** does nothing (x86
`CnodeOther.capRevoke_none`). -/
theorem capRevokeGA_none {Dl : CslotPtr → PMonad Unit Unit} {sl : CslotPtr} {σ : State Unit} {a : Cap}
    (hg : getCap (Z := Unit) sl σ = ({(a, σ)}, False)) (hn : ¬ ∃ c, σ.cdt c = some sl) :
    (capRevokeGA Dl sl).run σ = ({(.ok (), σ)}, False) :=
  capRevokeGA_stop hg (Or.inr hn)

/-! ## `decode_cnode_invocation` at labels 21–23 (Revoke, Delete, CancelBadgedSends)

After the common prefix (the label range, at least two words, the target lookup), the three arms of x86
`CnodeSpec.copyTail` (and S3's `CnodeSpecA.copyTailA`), stated against `decodeCnodeInvocation` itself. A short
message (fewer than two words) is S3's `decode_shortA` for every label in 21..28. -/

/-- The CancelBadgedSends arm after the target lookup: the target cap, which
needs full rights (`has_cancel_send_rights`). -/
def cancelArmA (d : CslotPtr) : SEMonad Unit CnodeInvocation := do
  let cap ← NonDetE.liftE <| getCap d
  NonDetE.unlessE (hasCancelSendRights cap) <| NonDetE.throwError .illegalOperation
  NonDetE.returnOk <| .cancelBadgedSendsCall cap

section
variable (label : Data) (cap : Cap) (excaps : List Cap) (x0 x1 : Data) (rest : List Data)

theorem decode_revokeA (hg : genInvocationType label = .cnodeRevoke) :
    decodeCnodeInvocation (Z := Unit) label (x0 :: x1 :: rest) cap excaps =
      (lookupTargetSlot cap (dataToCptr x0) (dataToNat x1) >>= fun d =>
        NonDetE.returnOk (CnodeInvocation.revokeCall d)) := by
  have h1 : GenInvocationLabels.cnodeRevoke ∈ GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate := by decide
  have h2 : GenInvocationLabels.cnodeRevoke ∉ GenInvocationLabels.uptoEnum .cnodeCopy .cnodeMutate := by decide
  have hl : ¬ (rest.length + 1 + 1 < 2) := by omega
  unfold decodeCnodeInvocation
  simp only [hg]
  simp [NonDetE.unlessE, hg, h1, h2, hl, NonDetE.whenE, NonDetE.returnOk, the, ndE_pure_bindD]

theorem decode_deleteA (hg : genInvocationType label = .cnodeDelete) :
    decodeCnodeInvocation (Z := Unit) label (x0 :: x1 :: rest) cap excaps =
      (lookupTargetSlot cap (dataToCptr x0) (dataToNat x1) >>= fun d =>
        NonDetE.returnOk (CnodeInvocation.deleteCall d)) := by
  have h1 : GenInvocationLabels.cnodeDelete ∈ GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate := by decide
  have h2 : GenInvocationLabels.cnodeDelete ∉ GenInvocationLabels.uptoEnum .cnodeCopy .cnodeMutate := by decide
  have hl : ¬ (rest.length + 1 + 1 < 2) := by omega
  unfold decodeCnodeInvocation
  simp only [hg]
  simp [NonDetE.unlessE, hg, h1, h2, hl, NonDetE.whenE, NonDetE.returnOk, the, ndE_pure_bindD]

theorem decode_cancelA (hg : genInvocationType label = .cnodeCancelBadgedSends) :
    decodeCnodeInvocation (Z := Unit) label (x0 :: x1 :: rest) cap excaps =
      (lookupTargetSlot cap (dataToCptr x0) (dataToNat x1) >>= cancelArmA) := by
  have h1 : GenInvocationLabels.cnodeCancelBadgedSends ∈ GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate := by decide
  have h2 : GenInvocationLabels.cnodeCancelBadgedSends ∉ GenInvocationLabels.uptoEnum .cnodeCopy .cnodeMutate := by decide
  have hl : ¬ (rest.length + 1 + 1 < 2) := by omega
  unfold decodeCnodeInvocation cancelArmA
  simp only [hg]
  simp [NonDetE.unlessE, hg, h1, h2, hl, NonDetE.whenE, NonDetE.returnOk, the, ndE_pure_bindD]

variable (σ : State Unit) {r : Except SyscallError CslotPtr}

/-- Revoke's decode run, from the target lookup's single outcome. -/
theorem decode_revoke_runA (hg : genInvocationType label = .cnodeRevoke)
    (hl : (lookupTargetSlot (Z := Unit) cap (dataToCptr x0) (dataToNat x1)).run σ = ({(r, σ)}, False)) :
    (decodeCnodeInvocation (Z := Unit) label (x0 :: x1 :: rest) cap excaps).run σ =
      ({(r.map CnodeInvocation.revokeCall, σ)}, False) := by
  rw [decode_revokeA label cap excaps x0 x1 rest hg]
  cases r with
  | error e => exact run_bind_errorD hl _
  | ok d => rw [run_bind_okD hl]; rfl

/-- Delete's decode run, from the target lookup's single outcome. -/
theorem decode_delete_runA (hg : genInvocationType label = .cnodeDelete)
    (hl : (lookupTargetSlot (Z := Unit) cap (dataToCptr x0) (dataToNat x1)).run σ = ({(r, σ)}, False)) :
    (decodeCnodeInvocation (Z := Unit) label (x0 :: x1 :: rest) cap excaps).run σ =
      ({(r.map CnodeInvocation.deleteCall, σ)}, False) := by
  rw [decode_deleteA label cap excaps x0 x1 rest hg]
  cases r with
  | error e => exact run_bind_errorD hl _
  | ok d => rw [run_bind_okD hl]; rfl

/-- The CancelBadgedSends arm's run: the target cap with full rights, or
`IllegalOperation`. -/
theorem cancelArm_runA (d : CslotPtr) {c : Cap} (hc : getCap (Z := Unit) d σ = ({(c, σ)}, False)) :
    (cancelArmA d).run σ = ({(if hasCancelSendRights c then .ok (.cancelBadgedSendsCall c)
      else .error .illegalOperation, σ)}, False) := by
  unfold cancelArmA
  rw [run_bind_okD (run_liftE_stD hc)]
  by_cases h : hasCancelSendRights c
  · simp only [NonDetE.unlessE, h, ↓reduceIte, ndE_pure_bindD]; rfl
  · simp only [NonDetE.unlessE, h, ↓reduceIte, NonDetE.throwError, ndE_throw_bindD]; rfl

/-- CancelBadgedSends's decode run: the lookup's error, or the arm at the
target slot. -/
theorem decode_cancel_runA (hg : genInvocationType label = .cnodeCancelBadgedSends) {d : CslotPtr}
    (hl : (lookupTargetSlot (Z := Unit) cap (dataToCptr x0) (dataToNat x1)).run σ = ({(.ok d, σ)}, False)) :
    (decodeCnodeInvocation (Z := Unit) label (x0 :: x1 :: rest) cap excaps).run σ = (cancelArmA d).run σ := by
  rw [decode_cancelA label cap excaps x0 x1 rest hg, run_bind_okD hl]

theorem decode_cancel_errA (hg : genInvocationType label = .cnodeCancelBadgedSends) {e : SyscallError}
    (hl : (lookupTargetSlot (Z := Unit) cap (dataToCptr x0) (dataToNat x1)).run σ = ({(.error e, σ)}, False)) :
    (decodeCnodeInvocation (Z := Unit) label (x0 :: x1 :: rest) cap excaps).run σ = ({(.error e, σ)}, False) := by
  rw [decode_cancelA label cap excaps x0 x1 rest hg, run_bind_errorD hl]

end

/-! ### `invoke_cnode` at the three invocations -/

theorem fl4InvokeCnode_revokeA (d : CslotPtr) :
    fl4InvokeCnode (Z := Unit) (.revokeCall d) = capRevokeGA fl4CapDelete d := rfl

theorem fl4InvokeCnode_deleteA (d : CslotPtr) :
    fl4InvokeCnode (Z := Unit) (.deleteCall d) = capDeleteGA fl4FinaliseCap d := rfl

theorem fl4InvokeCnode_cancelA (c : Cap) :
    fl4InvokeCnode (Z := Unit) (.cancelBadgedSendsCall c) = invokeCnode (.cancelBadgedSendsCall c) := rfl

theorem invokeCnode_revokeA (d : CslotPtr) : invokeCnode (Z := Unit) (.revokeCall d) = capRevokeGA capDelete d := rfl

theorem invokeCnode_deleteA (d : CslotPtr) :
    invokeCnode (Z := Unit) (.deleteCall d) = capDeleteGA finaliseCap d := rfl

/-- CancelBadgedSends with badge 0 does nothing. -/
theorem invokeCnode_cancel_zeroA (ep : ObjRef) (R : CapRights) (σ : State Unit) :
    (invokeCnode (Z := Unit) (.cancelBadgedSendsCall (.endpointCap ep 0 R))).run σ = ({(.ok (), σ)}, False) := by
  show (NonDetE.liftE (NonDet.when ((0 : Badge) ≠ 0) (cancelBadgedSends (Z := Unit) ep 0))).run σ = _
  unfold NonDet.when
  rw [if_neg (fun h => h rfl)]
  exact run_liftE_stD rfl

/-- CancelBadgedSends with a non-zero badge is the spec's
`cancel_badged_sends`, without preemption. -/
theorem invokeCnode_cancel_nzA (ep : ObjRef) {b : Badge} (R : CapRights) (hb : b ≠ 0) :
    invokeCnode (Z := Unit) (.cancelBadgedSendsCall (.endpointCap ep b R)) =
      NonDetE.liftE (cancelBadgedSends ep b) := by
  show NonDetE.liftE (NonDet.when (b ≠ 0) (cancelBadgedSends (Z := Unit) ep b)) = _
  unfold NonDet.when
  rw [if_pos hb]

/-! ## `cancel_badged_sends` -/

section
variable {σ σ1 : State Unit}

/-- A send queue: `remove_and_restart_badged_thread` over it, then
`reschedule_required`. -/
theorem cancelBadgedSends_sendA {ep : ObjRef} {b : Badge} {q : List ObjRef}
    (hg : getEndpoint (Z := Unit) ep σ = ({(.sendEP q, σ)}, False)) :
    cancelBadgedSends (Z := Unit) ep b σ = (do
      NonDet.mapMx (fun t => removeAndRestartBadgedThread t ep b) q
      rescheduleRequired : SMonad Unit Unit) σ := by
  unfold cancelBadgedSends
  rw [nd_bind_oneD hg]

/-- Any other endpoint state: nothing. -/
theorem cancelBadgedSends_otherA {ep : ObjRef} {b : Badge} {e : Endpoint} (hne : ∀ q, e ≠ .sendEP q)
    (hg : getEndpoint (Z := Unit) ep σ = ({(e, σ)}, False)) :
    cancelBadgedSends (Z := Unit) ep b σ = ({((), σ)}, False) := by
  unfold cancelBadgedSends
  rw [nd_bind_oneD hg]
  cases e with
  | sendEP q => exact absurd rfl (hne q)
  | idleEP => rfl
  | recvEP q => rfl

theorem mapMx_nil_memA (g : ObjRef → SMonad Unit Unit) : ((), σ) ∈ (NonDet.mapMx g [] σ).1 := rfl

/-- One step of the queue walk: an outcome of the head's step, then of the rest. -/
theorem mapMx_cons_memA {g : ObjRef → SMonad Unit Unit} {a : ObjRef} {l : List ObjRef} {z : Unit × State Unit}
    (h : ((), σ1) ∈ (g a σ).1) (hz : z ∈ (NonDet.mapMx g l σ1).1) : z ∈ (NonDet.mapMx g (a :: l) σ).1 :=
  ⟨((), σ1), h, hz⟩

theorem mapMx_cons_oneA {g : ObjRef → SMonad Unit Unit} {a : ObjRef} {l : List ObjRef}
    (h : g a σ = ({((), σ1)}, False)) : NonDet.mapMx g (a :: l) σ = NonDet.mapMx g l σ1 :=
  nd_bind_oneD h _

/-- A thread blocked with the badge: dequeued, then restarted. -/
theorem removeAndRestartBadgedThread_matchA {t ep : ObjRef} {b : Badge} {st : ThreadState}
    (hst : getThreadState (Z := Unit) t σ = ({(st, σ)}, False)) (hb : blockingIpcBadge st = b) :
    removeAndRestartBadgedThread (Z := Unit) t ep b σ = (do
      tcbEpDequeue t ep
      restartThreadIfNoFault t : SMonad Unit Unit) σ := by
  unfold removeAndRestartBadgedThread
  rw [nd_bind_oneD hst]
  unfold NonDet.when
  rw [if_pos hb]

/-- Another badge: skipped. -/
theorem removeAndRestartBadgedThread_skipA {t ep : ObjRef} {b : Badge} {st : ThreadState}
    (hst : getThreadState (Z := Unit) t σ = ({(st, σ)}, False)) (hb : blockingIpcBadge st ≠ b) :
    removeAndRestartBadgedThread (Z := Unit) t ep b σ = ({((), σ)}, False) := by
  unfold removeAndRestartBadgedThread
  rw [nd_bind_oneD hst]
  unfold NonDet.when
  rw [if_neg hb]; rfl

/-- No fault: restart, the sporadic check, the switch. -/
theorem restartThreadIfNoFault_okA {t : ObjRef}
    (hf : threadGet (Z := Unit) Tcb.tcbFault t σ = ({(none, σ)}, False)) :
    restartThreadIfNoFault (Z := Unit) t σ = (do
      setThreadState t .restart
      let scOpt ← getTcbObjRef Tcb.tcbSchedContext t
      ifSporadicCurScAssertRefillUnblockCheck scOpt
      possibleSwitchTo t : SMonad Unit Unit) σ := by
  unfold restartThreadIfNoFault
  rw [nd_bind_oneD hf, if_pos rfl]

/-- A fault: the thread becomes inactive. -/
theorem restartThreadIfNoFault_faultA {t : ObjRef} {f : Fault}
    (hf : threadGet (Z := Unit) Tcb.tcbFault t σ = ({(some f, σ)}, False)) :
    restartThreadIfNoFault (Z := Unit) t σ = setThreadState t .inactive σ := by
  unfold restartThreadIfNoFault
  rw [nd_bind_oneD hf, if_neg (fun h => by cases h)]

end

/-! ## `fl4FinaliseCap` dispatch (`Ext/Finalise`) -/

/-- `extKindOfAsid`'s result: the root kind, with Stage-1 (l4v's own) as `none`. -/
def extNormA : Option ExtRootKind → Option ExtRootKind
  | some .stage1 => none
  | k => k

theorem extKindOfAsid_eqA (asid : Asid) (σ : State Unit) :
    extKindOfAsid (Z := Unit) asid σ = ({(extNormA (asidRootKind σ asid), σ)}, False) := by
  unfold extKindOfAsid
  rw [nd_bind_oneD (m := NonDet.gets fun s : State Unit => asidRootKind s asid) (s' := σ) rfl]
  dsimp only
  cases asidRootKind σ asid with
  | none => rfl
  | some k => cases k <;> rfl

/-- A Stage-2 VSpace or `ArmHighVSpace` root: its kind. -/
theorem extKindOfAsid_someA {asid : Asid} {σ : State Unit} {k : ExtRootKind} (h : asidRootKind σ asid = some k)
    (hk : k ≠ .stage1) : extKindOfAsid (Z := Unit) asid σ = ({(some k, σ)}, False) := by
  rw [extKindOfAsid_eqA, h]
  cases k with
  | stage1 => exact absurd rfl hk
  | stage2 => rfl
  | high => rfl

/-- No root, or an l4v (Stage-1) root: `none`. -/
theorem extKindOfAsid_noneA {asid : Asid} {σ : State Unit}
    (h : asidRootKind σ asid = none ∨ asidRootKind σ asid = some .stage1) :
    extKindOfAsid (Z := Unit) asid σ = ({(none, σ)}, False) := by
  rw [extKindOfAsid_eqA]
  rcases h with h | h <;> rw [h] <;> rfl

section
variable {σ : State Unit} {asid : Asid} {va : VSpaceRef} {p : ObjRef}

/-- (ExtVsA gen 3) A mapped plain frame whose ASID names a high window: `extUnmapPage .high` (FL4 `unmap_page`'s
`ROOT_HIGH` walk), final or not. -/
theorem fl4FinaliseCap_frame_hiA {r : CapRights} {sz : VMPageSize} {dev final : Bool}
    (hk : extKindOfAsid (Z := Unit) asid σ = ({(some .high, σ)}, False)) :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap p r sz dev (some (asid, va)))) final σ = (do
      extUnmapPage .high sz asid va p
      return (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) σ := by
  simp only [fl4FinaliseCap]
  rw [nd_bind_oneD hk]
  all_goals rfl

/-- (ExtVsA gen 3) A mapped plain frame whose ASID names a Stage-2 root: nothing (FL4 `unmap_page` finds no root). -/
theorem fl4FinaliseCap_frame_s2A {r : CapRights} {sz : VMPageSize} {dev final : Bool}
    (hk : extKindOfAsid (Z := Unit) asid σ = ({(some .stage2, σ)}, False)) :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap p r sz dev (some (asid, va)))) final σ =
      ({((Cap.nullCap, Cap.nullCap), σ)}, False) := by
  simp only [fl4FinaliseCap]
  rw [nd_bind_oneD hk]
  all_goals rfl

/-- (ExtVsA gen 3) A mapped Stage-2 frame cap (`stage2FrameCap`): `extUnmapPage .stage2` (FL4 `ept::unmap`), final or
not. -/
theorem fl4FinaliseCap_s2frameA {r : CapRights} {sz : VMPageSize} {dev final : Bool} :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.ext (.stage2FrameCap p r sz dev (some (asid, va))))) final = (do
      extUnmapPage .stage2 sz asid va p
      return (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) := rfl

/-- A mapped frame in an l4v root: l4v's `unmap_page`. -/
theorem fl4FinaliseCap_frame_l4vA {r : CapRights} {sz : VMPageSize} {dev final : Bool}
    (hk : extKindOfAsid (Z := Unit) asid σ = ({(none, σ)}, False)) :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap p r sz dev (some (asid, va)))) final σ = (do
      unmapPage sz asid va p
      return (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) σ := by
  simp only [fl4FinaliseCap]
  rw [nd_bind_oneD hk]
  cases final <;> rfl

/-- The final cap of a mapped page table in an FL4 root: `extUnmapTable` (FL4
`vspace::unmap_page_table`). -/
theorem fl4FinaliseCap_pt_extA {k : ExtRootKind} (hk : extKindOfAsid (Z := Unit) asid σ = ({(some k, σ)}, False)) :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT (some (asid, va)))) true σ = (do
      extUnmapTable k asid va p
      return (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) σ := by
  simp only [fl4FinaliseCap]
  rw [nd_bind_oneD hk]
  rfl

/-- The final cap of a mapped page table in an l4v root: l4v's `unmap_page_table`. -/
theorem fl4FinaliseCap_pt_l4vA (hk : extKindOfAsid (Z := Unit) asid σ = ({(none, σ)}, False)) :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT (some (asid, va)))) true σ = (do
      unmapPageTable asid va p
      return (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) σ := by
  simp only [fl4FinaliseCap]
  rw [nd_bind_oneD hk]
  rfl

/-- A non-final mapped page table cap: nothing, in either kind of root. -/
theorem fl4FinaliseCap_pt_nfA {k : Option ExtRootKind}
    (hk : extKindOfAsid (Z := Unit) asid σ = ({(k, σ)}, False)) :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT (some (asid, va)))) false σ =
      ({((Cap.nullCap, Cap.nullCap), σ)}, False) := by
  simp only [fl4FinaliseCap]
  rw [nd_bind_oneD hk]
  cases k <;> rfl

/-- The final cap of an assigned Stage-2 VSpace / `ArmHighVSpace`: l4v's `delete_asid`. -/
theorem fl4FinaliseCap_root_finalA {c : ExtArchCap} (hm : c.mapData = some asid) :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.ext c)) true = (do
      deleteAsid asid c.objRef
      return (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) := by
  cases c with
  | stage2VSpaceCap q m => simp only [ExtArchCap.mapData] at hm; subst hm; rfl
  | highVSpaceCap q m => simp only [ExtArchCap.mapData] at hm; subst hm; rfl
  | stage2FrameCap => simp [ExtArchCap.mapData] at hm

/-- Any other Stage-2 VSpace / `ArmHighVSpace` cap: nothing (ExtVsA gen 3: a root cap, `isRoot`). -/
theorem fl4FinaliseCap_root_otherA {c : ExtArchCap} {final : Bool} (hr : c.isRoot = true)
    (h : c.mapData = none ∨ final = false) :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.ext c)) final = return (Cap.nullCap, Cap.nullCap) := by
  cases c with
  | stage2FrameCap => cases hr
  | stage2VSpaceCap q m =>
    simp only [ExtArchCap.mapData] at h
    rcases h with h | h
    · subst h; rfl
    · subst h; cases m <;> rfl
  | highVSpaceCap q m =>
    simp only [ExtArchCap.mapData] at h
    rcases h with h | h
    · subst h; rfl
    · subst h; cases m <;> rfl

end

/-- A VCPU cap: FL4's end of the run when final, then l4v's. -/
theorem fl4FinaliseCap_vcpuA (v : ObjRef) (final : Bool) :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.vcpuCap v)) final = (do
      NonDet.when final <| fl4VcpuEndRun v
      finaliseCap (.archObjectCap (.vcpuCap v)) final : SMonad Unit (Cap × Cap)) := rfl

/-- A thread cap: FL4's `cancel_run` and bound-VCPU `end_run` when final, then l4v's. -/
theorem fl4FinaliseCap_threadA (t : ObjRef) (final : Bool) :
    fl4FinaliseCap (Z := Unit) (.threadCap t) final = (do
      NonDet.when final <| do
        fl4CancelRun t
        let vOpt ← archThreadGet ArchTcb.tcbVcpu t
        match vOpt with
        | some v => fl4VcpuEndRun v
        | none => pure ()
      finaliseCap (.threadCap t) final : SMonad Unit (Cap × Cap)) := rfl

/-- The caps `fl4FinaliseCap` treats differently from l4v's `finalise_cap`. -/
def Fl4HookCapA : Cap → Prop
  | .archObjectCap (.frameCap _ _ _ _ (some _)) => True
  | .archObjectCap (.pageTableCap _ .normalPtT (some _)) => True
  | .archObjectCap (.ext _) => True
  | .archObjectCap (.vcpuCap _) => True
  | .threadCap _ => True
  | _ => False

/-- **Every other cap is finalised by l4v's `finalise_cap`.** -/
theorem fl4FinaliseCap_plainA {c : Cap} (h : ¬ Fl4HookCapA c) (final : Bool) :
    fl4FinaliseCap (Z := Unit) c final = finaliseCap c final := by
  cases c with
  | threadCap t => exact (h trivial).elim
  | archObjectCap a =>
    cases a with
    | frameCap p r sz d m =>
      cases m with
      | none => rfl
      | some m => exact (h trivial).elim
    | pageTableCap p t m =>
      cases t <;> cases m
      · rfl
      · rfl
      · rfl
      · exact (h trivial).elim
    | ext c => exact (h trivial).elim
    | vcpuCap v => exact (h trivial).elim
    | asidPoolCap _ _ => rfl
    | asidControlCap => rfl
    | sgiSignalCap _ _ => rfl
    | smcCap _ => rfl
  | _ => rfl

end

end Fl4ProofsA64.P3
