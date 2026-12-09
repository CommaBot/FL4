/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, relational induction on the real `rec_del` and `cap_revoke`** (at `Z = DetExt`;
port of the A64 `ConfInvRdLfp`). Both are least fixed points of monotone functionals; a two-run statement is not a unary property of one
outcome, so `lfp_rel_inductX` lets the step assume the relation for the recursive calls' outcome pairs. `rd_rel_induct` /
`rv_rel_induct` are the two instances. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P3.CnodeRevoke
import Fl4Proofs.P4.ConfEquivX

namespace Fl4Proofs.P4

open Fl4Spec Fl4AcBase Fl4Proofs.P3
open Classical

noncomputable section

section
variable {σ α β ε : Type}

theorem xrl_nd_le_bind {m1 m2 : NonDet σ α} {k1 k2 : α → NonDet σ β} (hm : ∀ s, m1 s ≤ m2 s) (hk : ∀ a s, k1 a s ≤ k2 a s) (s : σ) :
    (m1 >>= k1) s ≤ (m2 >>= k2) s := by
  obtain ⟨h1, h2⟩ := hm s
  refine ⟨fun r hr => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, hr⟩ := hr
    exact ⟨x, h1 hx, (hk x.1 x.2).1 hr⟩
  · rcases h with h | ⟨x, hx, h⟩
    · exact Or.inl (h2 h)
    · exact Or.inr ⟨x, h1 hx, (hk x.1 x.2).2 h⟩

/-- `m` is below `m'` in the failure-aware order of outcome sets, in the exception monad. -/
def XMonoE (m m' : NonDetE σ ε α) : Prop := ∀ s, m.run s ≤ m'.run s

theorem XMonoE.refl (m : NonDetE σ ε α) : XMonoE m m := fun _ => le_rfl

theorem XMonoE.bind {m m' : NonDetE σ ε α} {f f' : α → NonDetE σ ε β} (hm : XMonoE m m') (hf : ∀ a, XMonoE (f a) (f' a)) :
    XMonoE (m >>= f) (m' >>= f') := fun s =>
  xrl_nd_le_bind hm (fun e s' => by
    cases e with
    | ok a => exact hf a s'
    | error e => exact le_rfl) s

end

section
variable {ι σ α : Type}

/-- A monotone functional's least fixed point is a prefixed point. -/
theorem lfp_prefixedX (F : (ι → NonDet σ α) → ι → NonDet σ α) (hm : ∀ f g : ι → NonDet σ α, (∀ i s, f i s ≤ g i s) → ∀ i s, F f i s ≤ F g i s)
    (i : ι) (s : σ) : F (NonDet.lfp F) i s ≤ NonDet.lfp F i s := by
  let S := {f : ι → σ → Set (α × σ) × Prop | ∀ k t, F f k t ≤ f k t}
  have h := @le_sInf (ι → σ → Set (α × σ) × Prop) _ S (F (NonDet.lfp F))
    (fun f hf k t => (hm _ _ (fun i s => lfp_le_prefixed F f hf i s) k t).trans (hf k t))
  exact h i s

/-- A monotone functional's least fixed point is a fixed point (the unfolding direction). -/
theorem lfp_unfoldX (F : (ι → NonDet σ α) → ι → NonDet σ α) (hm : ∀ f g : ι → NonDet σ α, (∀ i s, f i s ≤ g i s) → ∀ i s, F f i s ≤ F g i s)
    (i : ι) (s : σ) : NonDet.lfp F i s ≤ F (NonDet.lfp F) i s :=
  lfp_le_prefixed F (F (NonDet.lfp F)) (fun k t => hm _ _ (fun i s => lfp_prefixedX F hm i s) k t) i s

end

section generic
variable {ι σ α : Type}

/-- Unary induction on a least fixed point. -/
theorem lfp_inductX (F : (ι → NonDet σ α) → ι → NonDet σ α) (P : ι → σ → α × σ → Prop)
    (hstep : ∀ i s y, y ∈ (F (fun i' s' => ({z | P i' s' z}, True)) i s).1 → P i s y) {i : ι} {s : σ} {y : α × σ}
    (hy : y ∈ (NonDet.lfp F i s).1) : P i s y :=
  (lfp_le_prefixed F (fun i' s' => ({z | P i' s' z}, True)) (fun k t => ⟨fun z hz => hstep k t z hz, fun _ => trivial⟩) i s).1 hy

/-- Relational induction on a least fixed point of a monotone functional. -/
theorem lfp_rel_inductX (F : (ι → NonDet σ α) → ι → NonDet σ α)
    (hm : ∀ f g : ι → NonDet σ α, (∀ i s, f i s ≤ g i s) → ∀ i s, F f i s ≤ F g i s)
    (R : ι → σ → σ → Prop) (Q : ι → α × σ → α × σ → Prop)
    (step : ∀ i s t, R i s t → ∀ x y,
      x ∈ (F (fun i' s' => ({z | ∀ t', R i' s' t' → ∀ y', y' ∈ (NonDet.lfp F i' t').1 → Q i' z y'}, True)) i s).1 →
      y ∈ (F (NonDet.lfp F) i t).1 → Q i x y)
    {i : ι} {s t : σ} (hR : R i s t) {x y : α × σ} (hx : x ∈ (NonDet.lfp F i s).1) (hy : y ∈ (NonDet.lfp F i t).1) : Q i x y := by
  have := lfp_inductX F (fun i s x => ∀ t, R i s t → ∀ y, y ∈ (NonDet.lfp F i t).1 → Q i x y)
    (fun i s y h t hR y' hy' => step i s t hR y y' h ((lfp_unfoldX F hm i t).1 hy')) hx t hR y hy
  exact this

end generic

/-- The real `rec_del` functional is monotone in its recursion argument. -/
theorem recDelF_mono {r r' : RecDelCall → NonDet (State DetExt) (Except Unit (Bool × Cap))}
    (h : ∀ c s, r c s ≤ r' c s) (c : RecDelCall) : XMonoE (recDelF r c) (recDelF r' c) := by
  have hr : ∀ c', XMonoE (r c' : NonDetE (State DetExt) Unit (Bool × Cap)) (r' c') := fun c' s => h c' s
  cases c with
  | cTEDeleteCall slot exposed =>
    unfold recDelF
    refine XMonoE.bind (hr _) fun p => ?_
    exact XMonoE.refl _
  | finaliseSlotCall slot exposed =>
    unfold recDelF
    refine XMonoE.bind (XMonoE.refl _) fun cap => ?_
    split
    · exact XMonoE.refl _
    · refine XMonoE.bind (XMonoE.refl _) fun fin => ?_
      refine XMonoE.bind (XMonoE.refl _) fun p => ?_
      rcases p with ⟨remainder, cl⟩
      dsimp only
      split
      · exact XMonoE.refl _
      · split
        · exact XMonoE.refl _
        · refine XMonoE.bind (XMonoE.refl _) fun _ => ?_
          refine XMonoE.bind (hr _) fun _ => ?_
          refine XMonoE.bind (XMonoE.refl _) fun _ => ?_
          exact hr _
  | reduceZombieCall cap slot exposed =>
    unfold recDelF
    cases cap with
    | zombie ptr bits n =>
      cases n with
      | zero => exact XMonoE.refl _
      | succ n =>
        cases exposed with
        | false => exact XMonoE.refl _
        | true =>
          refine XMonoE.bind (XMonoE.refl _) fun _ => ?_
          refine XMonoE.bind (hr _) fun _ => ?_
          refine XMonoE.bind (XMonoE.refl _) fun nc => ?_
          split
          · exact XMonoE.refl _
          · exact XMonoE.refl _
    | _ => exact XMonoE.refl _

/-- The real `cap_revoke` functional is monotone in its recursion argument. -/
theorem capRevokeF_mono {r r' : CslotPtr → NonDet (State DetExt) (Except Unit Unit)} (h : ∀ c s, r c s ≤ r' c s) (slot : CslotPtr) :
    XMonoE (capRevokeF r slot) (capRevokeF r' slot) := by
  have hr : ∀ c', XMonoE (r c' : NonDetE (State DetExt) Unit Unit) (r' c') := fun c' s => h c' s
  unfold capRevokeF
  refine XMonoE.bind (XMonoE.refl _) fun cap => ?_
  refine XMonoE.bind (XMonoE.refl _) fun cdt => ?_
  refine XMonoE.bind (XMonoE.refl _) fun D => ?_
  unfold NonDetE.whenE
  split
  · refine XMonoE.bind (XMonoE.refl _) fun child => ?_
    refine XMonoE.bind (XMonoE.refl _) fun c2 => ?_
    refine XMonoE.bind (XMonoE.refl _) fun _ => ?_
    refine XMonoE.bind (XMonoE.refl _) fun _ => ?_
    refine XMonoE.bind (XMonoE.refl _) fun _ => ?_
    exact hr _
  · exact XMonoE.refl _

/-- **Relational induction on `rec_del`.** `R c s t` relates the two runs' start (preconditions included), `Q c x y` their outcomes. The step may use `Q` for every pair of recursive-call outcomes whose
start states are `R`-related. -/
theorem rd_rel_induct (R : RecDelCall → State DetExt → State DetExt → Prop)
    (Q : RecDelCall → Except Unit (Bool × Cap) × State DetExt → Except Unit (Bool × Cap) × State DetExt → Prop)
    (step : ∀ c s t, R c s t → ∀ x y,
      x ∈ ((recDelF (fun c' s' => ({z | ∀ t', R c' s' t' → ∀ y', y' ∈ ((recDel c').run t').1 → Q c' z y'}, True)) c).run s).1 →
      y ∈ ((recDelF recDel c).run t).1 → Q c x y)
    {c : RecDelCall} {s t : State DetExt} (hR : R c s t) {x y : Except Unit (Bool × Cap) × State DetExt}
    (hx : x ∈ ((recDel c).run s).1) (hy : y ∈ ((recDel c).run t).1) : Q c x y :=
  lfp_rel_inductX (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) R Q step hR hx hy

/-- **Relational induction on `cap_revoke`.** -/
theorem rv_rel_induct (R : CslotPtr → State DetExt → State DetExt → Prop)
    (Q : CslotPtr → Except Unit Unit × State DetExt → Except Unit Unit × State DetExt → Prop)
    (step : ∀ c s t, R c s t → ∀ x y,
      x ∈ ((capRevokeF (fun c' s' => ({z | ∀ t', R c' s' t' → ∀ y', y' ∈ ((capRevoke c').run t').1 → Q c' z y'}, True)) c).run s).1 →
      y ∈ ((capRevokeF capRevoke c).run t).1 → Q c x y)
    {c : CslotPtr} {s t : State DetExt} (hR : R c s t) {x y : Except Unit Unit × State DetExt}
    (hx : x ∈ ((capRevoke c).run s).1) (hy : y ∈ ((capRevoke c).run t).1) : Q c x y :=
  lfp_rel_inductX (fun r c => capRevokeF r c) (fun f g h i s => capRevokeF_mono h i s) R Q step hR hx hy

end

end Fl4Proofs.P4
