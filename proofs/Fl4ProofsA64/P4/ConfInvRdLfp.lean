/-
P4 (DESIGN.md §9), confidentiality **C4, relational induction on `rec_del`**.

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

/-- **The `rec_del` functional is monotone in its recursion argument.** -/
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

/-- **An outcome of `rec_del` is an outcome of one unfolding over `rec_del`.** -/
theorem rd_unfoldGA {Fn : FinFnA} {c : RecDelCall} {σ : State Unit} {y : Except Unit (Bool × Cap) × State Unit} (hy : RDGA Fn c σ y) :
    y ∈ ((recDelFGA Fn (recDelGA Fn) c).run σ).1 := by
  have hm : ∀ f g : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)), (∀ i s, f i s ≤ g i s) → ∀ i s, RDFGA Fn f i s ≤ RDFGA Fn g i s :=
    fun f g hfg i s => recDelFGA_mono Fn hfg i s
  exact (lfp_unfold_A (RDFGA Fn) hm c σ).1 hy

/-- **Relational induction on `rec_del`.** `R c s t` relates the two runs' start (preconditions included), `Q c x y` their outcomes. The step may use `Q` for every pair of recursive-call outcomes whose
start states are `R`-related. -/
theorem rd_rel_induct {Fn : FinFnA} (R : RecDelCall → State Unit → State Unit → Prop)
    (Q : RecDelCall → Except Unit (Bool × Cap) × State Unit → Except Unit (Bool × Cap) × State Unit → Prop)
    (step : ∀ c s t, R c s t → ∀ x y,
      x ∈ ((recDelFGA Fn (fun c' s' => ({z | ∀ t', R c' s' t' → ∀ y', RDGA Fn c' t' y' → Q c' z y'}, True)) c).run s).1 →
      y ∈ ((recDelFGA Fn (recDelGA Fn) c).run t).1 → Q c x y)
    {c : RecDelCall} {s t : State Unit} (hR : R c s t) {x y : Except Unit (Bool × Cap) × State Unit}
    (hx : RDGA Fn c s x) (hy : RDGA Fn c t y) : Q c x y := by
  have := rd_inductGA (Fn := Fn) (fun c s x => ∀ t, R c s t → ∀ y, RDGA Fn c t y → Q c x y)
    (fun c s x h t hR y hy => step c s t hR x y h (rd_unfoldGA hy)) hx t hR y hy
  exact this

end

end Fl4ProofsA64.P4
