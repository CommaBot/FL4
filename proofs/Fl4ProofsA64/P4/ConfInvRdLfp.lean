/-
P4 (DESIGN.md §9), confidentiality **C4, relational induction on `rec_del` without preemption** (`recDelB`).

**Why the preemption-free copy.** At `Z = Unit` a preemption point first *chooses* a Bool (`StateExt Unit`'s `wrapExtBool := select univ`); the checking branch then runs `updateTimeStamp` (it sets
`curTime`/`consumedTime`/`domainTime` from the machine clock, which `ReadsEquiv` requires equal) and may throw. Two runs that choose differently end in states that differ in `curTime`
even when both succeed, so no `ReadsRespects` statement holds for the full `rec_del`; l4v mirrors the choice through the deterministic `work_units_completed`
(`ReadsEquiv.workUnits`), which `Z = Unit` does not have. `recDelFB` is `recDelFGA` with every `preemptionPoint` replaced by `returnOk ()` (the `returnOk ()` branch of the choice);
its outcomes are outcomes of the real `rec_del` (`rdB_sub`): **the covered executions are those whose preemption points all take the non-checking branch** (declared limit).

`rec_del` is a least fixed point (`recDelGA Fn`, the finaliser `Fn` a parameter). A two-run statement ("every outcome of the call from `s` and every outcome from `t` are related") is not a unary
property of one outcome, so the unary `rd_inductGA` does not give it directly. `recDelFGA_mono` (the functional is monotone), `rd_unfoldGA` (an outcome of the least fixed point is an outcome of
one unfolding over the least fixed point) and `rd_rel_induct` (**relational induction**: the step may assume the relation for the recursive calls' outcome pairs) supply it.
No premise; no `sorry`.
-/
import Fl4ProofsA64.P3.DelSpecA

namespace Fl4ProofsA64.P4

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3
open Classical

noncomputable section

section
variable {σ α β ε : Type}

theorem nd_le_bind' {m1 m2 : NonDet σ α} {k1 k2 : α → NonDet σ β} (hm : ∀ s, m1 s ≤ m2 s) (hk : ∀ a s, k1 a s ≤ k2 a s) (s : σ) :
    (m1 >>= k1) s ≤ (m2 >>= k2) s := by
  obtain ⟨h1, h2⟩ := hm s
  refine ⟨fun r hr => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, hr⟩ := hr
    exact ⟨x, h1 hx, (hk x.1 x.2).1 hr⟩
  · rcases h with h | ⟨x, hx, h⟩
    · exact Or.inl (h2 h)
    · exact Or.inr ⟨x, h1 hx, (hk x.1 x.2).2 h⟩

/-- `m` is below `m'` in the failure-aware order of outcome sets, in the exception monad. -/
def MonoE (m m' : NonDetE σ ε α) : Prop := ∀ s, m.run s ≤ m'.run s

theorem MonoE.refl (m : NonDetE σ ε α) : MonoE m m := fun _ => le_rfl

theorem MonoE.bind {m m' : NonDetE σ ε α} {f f' : α → NonDetE σ ε β} (hm : MonoE m m') (hf : ∀ a, MonoE (f a) (f' a)) :
    MonoE (m >>= f) (m' >>= f') := fun s =>
  nd_le_bind' hm (fun e s' => by
    cases e with
    | ok a => exact hf a s'
    | error e => exact le_rfl) s

end

/-- `recDelFGA` with every preemption point replaced by `returnOk ()` (module docstring). -/
def recDelFB (Fn : FinFnA) (recDel : RecDelCall → PMonad Unit (Bool × Cap)) : RecDelCall → PMonad Unit (Bool × Cap)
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
          NonDetE.returnOk ()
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

/-- `rec_del` without preemption (least fixed point of `recDelFB`). -/
def recDelB (Fn : FinFnA) : RecDelCall → PMonad Unit (Bool × Cap) :=
  NonDet.lfp (σ := State Unit) (α := Except Unit (Bool × Cap)) fun r c => recDelFB Fn r c

abbrev RDB (Fn : FinFnA) (c : RecDelCall) (σ : State Unit) (x : Except Unit (Bool × Cap) × State Unit) : Prop :=
  x ∈ ((recDelB Fn c).run σ).1

abbrev RDFB (Fn : FinFnA) :=
  fun (r : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))) (c : RecDelCall) => recDelFB Fn r c

/-- **The preemption-free functional is monotone in its recursion argument.** -/
theorem recDelFB_mono (Fn : FinFnA) {r r' : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))}
    (h : ∀ c s, r c s ≤ r' c s) (c : RecDelCall) : MonoE (recDelFB Fn r c) (recDelFB Fn r' c) := by
  have hr : ∀ c', MonoE (r c' : NonDetE (State Unit) Unit (Bool × Cap)) (r' c') := fun c' s => h c' s
  cases c with
  | cTEDeleteCall slot exposed =>
    unfold recDelFB
    refine MonoE.bind (hr _) fun p => ?_
    exact MonoE.refl _
  | finaliseSlotCall slot exposed =>
    unfold recDelFB
    refine MonoE.bind (MonoE.refl _) fun cap => ?_
    split
    · exact MonoE.refl _
    · refine MonoE.bind (MonoE.refl _) fun fin => ?_
      refine MonoE.bind (MonoE.refl _) fun p => ?_
      rcases p with ⟨remainder, cl⟩
      dsimp only
      split
      · exact MonoE.refl _
      · split
        · exact MonoE.refl _
        · refine MonoE.bind (MonoE.refl _) fun _ => ?_
          refine MonoE.bind (hr _) fun _ => ?_
          exact MonoE.bind (MonoE.refl _) fun _ => hr _
  | reduceZombieCall cap slot exposed =>
    unfold recDelFB
    cases cap with
    | zombie ptr bits n =>
      cases n with
      | zero => exact MonoE.refl _
      | succ n =>
        cases exposed with
        | false => exact MonoE.refl _
        | true =>
          refine MonoE.bind (MonoE.refl _) fun _ => ?_
          refine MonoE.bind (hr _) fun _ => ?_
          refine MonoE.bind (MonoE.refl _) fun nc => ?_
          split
          · exact MonoE.refl _
          · exact MonoE.refl _
    | _ => exact MonoE.refl _

section
variable {ι σ α : Type}

/-- A monotone functional's least fixed point is a prefixed point. -/
theorem lfp_prefixed_A (F : (ι → NonDet σ α) → ι → NonDet σ α) (hm : ∀ f g : ι → NonDet σ α, (∀ i s, f i s ≤ g i s) → ∀ i s, F f i s ≤ F g i s)
    (i : ι) (s : σ) : F (NonDet.lfp F) i s ≤ NonDet.lfp F i s := by
  let S := {f : ι → σ → Set (α × σ) × Prop | ∀ k t, F f k t ≤ f k t}
  have h := @le_sInf (ι → σ → Set (α × σ) × Prop) _ S (F (NonDet.lfp F))
    (fun f hf k t => (hm _ _ (fun i s => lfp_le_prefixedA F f hf i s) k t).trans (hf k t))
  exact h i s

/-- A monotone functional's least fixed point is a fixed point (the unfolding direction). -/
theorem lfp_unfold_A (F : (ι → NonDet σ α) → ι → NonDet σ α) (hm : ∀ f g : ι → NonDet σ α, (∀ i s, f i s ≤ g i s) → ∀ i s, F f i s ≤ F g i s)
    (i : ι) (s : σ) : NonDet.lfp F i s ≤ F (NonDet.lfp F) i s :=
  lfp_le_prefixedA F (F (NonDet.lfp F)) (fun k t => hm _ _ (fun i s => lfp_prefixed_A F hm i s) k t) i s

end

theorem recDelFB_monoF (Fn : FinFnA) : ∀ f g : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)), (∀ i s, f i s ≤ g i s) →
    ∀ i s, RDFB Fn f i s ≤ RDFB Fn g i s := fun f g hfg i s => recDelFB_mono Fn hfg i s

/-- **An outcome of `rec_del` (preemption-free) is an outcome of one unfolding over `rec_del`.** -/
theorem rdB_unfold {Fn : FinFnA} {c : RecDelCall} {σ : State Unit} {y : Except Unit (Bool × Cap) × State Unit} (hy : RDB Fn c σ y) :
    y ∈ ((recDelFB Fn (recDelB Fn) c).run σ).1 :=
  (lfp_unfold_A (RDFB Fn) (recDelFB_monoF Fn) c σ).1 hy

/-- Every outcome of `recDelB Fn` satisfies `P` when `P` is closed under one step. -/
theorem rdB_induct {Fn : FinFnA} (P : RecDelCall → State Unit → Except Unit (Bool × Cap) × State Unit → Prop)
    (hstep : ∀ c σ y, y ∈ ((recDelFB Fn (fun c' σ' => ({z | P c' σ' z}, True)) c).run σ).1 → P c σ y)
    {c : RecDelCall} {σ : State Unit} {y : Except Unit (Bool × Cap) × State Unit} (hy : RDB Fn c σ y) : P c σ y := by
  let f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)) := fun c' σ' => ({z | P c' σ' z}, True)
  have hf : ∀ k t, RDFB Fn f k t ≤ f k t := fun k t => ⟨fun z hz => hstep k t z hz, fun _ => trivial⟩
  exact (lfp_le_prefixedA _ f hf c σ).1 hy

/-- **Relational induction on `rec_del`.** `R c s t` relates the two runs' start (preconditions included), `Q c x y` their outcomes. The step may use `Q` for every pair of recursive-call outcomes whose
start states are `R`-related. -/
theorem rdB_rel_induct {Fn : FinFnA} (R : RecDelCall → State Unit → State Unit → Prop)
    (Q : RecDelCall → Except Unit (Bool × Cap) × State Unit → Except Unit (Bool × Cap) × State Unit → Prop)
    (step : ∀ c s t, R c s t → ∀ x y,
      x ∈ ((recDelFB Fn (fun c' s' => ({z | ∀ t', R c' s' t' → ∀ y', RDB Fn c' t' y' → Q c' z y'}, True)) c).run s).1 →
      y ∈ ((recDelFB Fn (recDelB Fn) c).run t).1 → Q c x y)
    {c : RecDelCall} {s t : State Unit} (hR : R c s t) {x y : Except Unit (Bool × Cap) × State Unit}
    (hx : RDB Fn c s x) (hy : RDB Fn c t y) : Q c x y := by
  have := rdB_induct (Fn := Fn) (fun c s x => ∀ t, R c s t → ∀ y, RDB Fn c t y → Q c x y)
    (fun c s x h t hR y hy => step c s t hR x y h (rdB_unfold hy)) hx t hR y hy
  exact this

/-- The real `rec_del` functional is monotone in its recursion argument. -/
theorem recDelFGA_mono (Fn : FinFnA) {r r' : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))}
    (h : ∀ c s, r c s ≤ r' c s) (c : RecDelCall) : MonoE (recDelFGA Fn r c) (recDelFGA Fn r' c) := by
  have hr : ∀ c', MonoE (r c' : NonDetE (State Unit) Unit (Bool × Cap)) (r' c') := fun c' s => h c' s
  cases c with
  | cTEDeleteCall slot exposed =>
    unfold recDelFGA
    refine MonoE.bind (hr _) fun p => ?_
    exact MonoE.refl _
  | finaliseSlotCall slot exposed =>
    unfold recDelFGA
    refine MonoE.bind (MonoE.refl _) fun cap => ?_
    split
    · exact MonoE.refl _
    · refine MonoE.bind (MonoE.refl _) fun fin => ?_
      refine MonoE.bind (MonoE.refl _) fun p => ?_
      rcases p with ⟨remainder, cl⟩
      dsimp only
      split
      · exact MonoE.refl _
      · split
        · exact MonoE.refl _
        · refine MonoE.bind (MonoE.refl _) fun _ => ?_
          refine MonoE.bind (hr _) fun _ => ?_
          exact MonoE.bind (MonoE.refl _) fun _ => hr _
  | reduceZombieCall cap slot exposed =>
    unfold recDelFGA
    cases cap with
    | zombie ptr bits n =>
      cases n with
      | zero => exact MonoE.refl _
      | succ n =>
        cases exposed with
        | false => exact MonoE.refl _
        | true =>
          refine MonoE.bind (MonoE.refl _) fun _ => ?_
          refine MonoE.bind (hr _) fun _ => ?_
          refine MonoE.bind (MonoE.refl _) fun nc => ?_
          split
          · exact MonoE.refl _
          · exact MonoE.refl _
    | _ => exact MonoE.refl _

/-- The preemption-free functional is below the real one (the non-checking branch of the preemption point). -/
theorem recDelFB_le (Fn : FinFnA) (r : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))) (c : RecDelCall) :
    MonoE (recDelFB Fn r c) (recDelFGA Fn r c) := by
  have hr : ∀ c', MonoE (r c' : NonDetE (State Unit) Unit (Bool × Cap)) (r c') := fun c' => MonoE.refl _
  cases c with
  | cTEDeleteCall slot exposed =>
    unfold recDelFB recDelFGA
    exact MonoE.refl _
  | finaliseSlotCall slot exposed =>
    unfold recDelFB recDelFGA
    refine MonoE.bind (MonoE.refl _) fun cap => ?_
    split
    · exact MonoE.refl _
    · refine MonoE.bind (MonoE.refl _) fun fin => ?_
      refine MonoE.bind (MonoE.refl _) fun p => ?_
      rcases p with ⟨remainder, cl⟩
      dsimp only
      split
      · exact MonoE.refl _
      · split
        · exact MonoE.refl _
        · refine MonoE.bind (MonoE.refl _) fun _ => ?_
          refine MonoE.bind (MonoE.refl _) fun _ => ?_
          refine MonoE.bind ?_ fun _ => MonoE.refl _
          intro s
          refine ⟨fun z hz => ?_, fun h => h.elim⟩
          have e : z = (.ok (), s) := hz
          subst e
          exact pp_okA s
  | reduceZombieCall cap slot exposed =>
    unfold recDelFB recDelFGA
    cases cap with
    | zombie ptr bits n =>
      cases n with
      | zero => exact MonoE.refl _
      | succ n =>
        cases exposed with
        | false => exact MonoE.refl _
        | true =>
          refine MonoE.bind (MonoE.refl _) fun _ => ?_
          refine MonoE.bind (MonoE.refl _) fun _ => ?_
          refine MonoE.bind (MonoE.refl _) fun nc => ?_
          split
          · exact MonoE.refl _
          · exact MonoE.refl _
    | _ => exact MonoE.refl _

/-- **The preemption-free `rec_del` is a sub-semantics of the real one.** -/
theorem rdB_sub {Fn : FinFnA} {c : RecDelCall} {σ : State Unit} {y : Except Unit (Bool × Cap) × State Unit} (hy : RDB Fn c σ y) :
    RDGA Fn c σ y := by
  have hmF : ∀ f g : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)), (∀ i s, f i s ≤ g i s) →
      ∀ i s, RDFGA Fn f i s ≤ RDFGA Fn g i s := fun f g hfg i s => recDelFGA_mono Fn hfg i s
  have hf : ∀ k t, RDFB Fn (NonDet.lfp (RDFGA Fn)) k t ≤ NonDet.lfp (RDFGA Fn) k t :=
    fun k t => (recDelFB_le Fn _ k t).trans (lfp_prefixed_A (RDFGA Fn) hmF k t)
  exact (lfp_le_prefixedA (RDFB Fn) (NonDet.lfp (RDFGA Fn)) hf c σ).1 hy

end

end Fl4ProofsA64.P4
