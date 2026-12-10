/-
P4 (DESIGN.md §9), confidentiality **C1: the two-run relational Hoare logic** (l4v `lib/Monads/nondet/Nondet_EquivValid`,
`proof/infoflow` uses it as `equiv_valid`, `equiv_valid_2`, `equiv_valid_rv_inv`), over the nondeterministic state monad of
the port, `Fl4Spec.NonDet σ α = σ → Set (α × σ) × Prop`. Generic in the state `σ`, so both architectures use it.

* `EquivValid2 I A B R P P' f g` (l4v `equiv_valid_2`): from two `I`-related states that are also `A`-related and satisfy `P`,
  `P'`, every outcome of `f` and every outcome of `g` have `R`-related results and leave `I`- and `B`-related states.
  As in l4v the outcome sets are taken pairwise (`mres`); **failure is not part of the relation**. A step's `NonDet.NoFail`
  is a separate obligation of the layer above, as in l4v.
* `EquivValid I A B P f`, `EquivValidInv I A P f` (l4v `equiv_valid`, `equiv_valid_inv`): both runs are `f`, results equal.
* Combinators: `pure`, `gets`, `modify`, `assert`, `assertOpt`/`getsThe`, `fail`, `bind` (l4v `equiv_valid_2_bind`), `ite`/`when`/
  `unless`, `maybeM`, `mapMx`, `liftM`, weakening, and the exception monad `NonDetE` (`ExceptT ε (NonDet σ)`): `bindE`.

No premises. No [J]/[P]/[W].
-/
import Fl4Spec.Monad

namespace Fl4AcBase

open Fl4Spec

variable {σ : Type}

/-- l4v `equiv_valid_2`. -/
def EquivValid2 {α β : Type} (I A B : σ → σ → Prop) (R : α → β → Prop) (P P' : σ → Prop)
    (f : NonDet σ α) (g : NonDet σ β) : Prop :=
  ∀ s t, I s t → A s t → P s → P' t → ∀ x ∈ (f s).1, ∀ y ∈ (g t).1, R x.1 y.1 ∧ I x.2 y.2 ∧ B x.2 y.2

/-- l4v `equiv_valid`: both runs are the same computation, results are equal. -/
def EquivValid {α : Type} (I A B : σ → σ → Prop) (P : σ → Prop) (f : NonDet σ α) : Prop :=
  EquivValid2 I A B Eq P P f f

/-- l4v `equiv_valid_inv`: the `A` relation is preserved. -/
abbrev EquivValidInv {α : Type} (I A : σ → σ → Prop) (P : σ → Prop) (f : NonDet σ α) : Prop :=
  EquivValid I A A P f

namespace EquivValid2

variable {α β γ δ α' β' : Type} {I A B C : σ → σ → Prop} {R : α → β → Prop} {P P' : σ → Prop}

/-- Weaken the preconditions. -/
theorem mono {f : NonDet σ α} {g : NonDet σ β} {Q Q' : σ → Prop} (h : EquivValid2 I A B R P P' f g)
    (hQ : ∀ s, Q s → P s) (hQ' : ∀ s, Q' s → P' s) : EquivValid2 I A B R Q Q' f g :=
  fun s t hI hA hs ht => h s t hI hA (hQ s hs) (hQ' t ht)

/-- Strengthen the postconditions: the results' and states' relations. -/
theorem post {R' : α → β → Prop} {B' : σ → σ → Prop} {f : NonDet σ α} {g : NonDet σ β}
    (h : EquivValid2 I A B R P P' f g) (hR : ∀ a b, R a b → R' a b) (hB : ∀ s t, B s t → B' s t) :
    EquivValid2 I A B' R' P P' f g :=
  fun s t hI hA hs ht x hx y hy => by
    obtain ⟨h1, h2, h3⟩ := h s t hI hA hs ht x hx y hy
    exact ⟨hR _ _ h1, h2, hB _ _ h3⟩

/-- l4v `return_ev2`. -/
theorem pure {a : α} {b : β} (h : R a b) : EquivValid2 I A A R P P' (NonDet.pure a) (NonDet.pure b) := by
  intro s t hI hA _ _ x hx y hy
  obtain rfl : x = (a, s) := hx
  obtain rfl : y = (b, t) := hy
  exact ⟨h, hI, hA⟩

/-- l4v `gets_ev2`: the observations are related. -/
theorem gets {f : σ → α} {g : σ → β} (h : ∀ s t, I s t → A s t → P s → P' t → R (f s) (g t)) :
    EquivValid2 I A A R P P' (NonDet.gets f) (NonDet.gets g) := by
  intro s t hI hA hs ht x hx y hy
  obtain rfl : x = (f s, s) := hx
  obtain rfl : y = (g t, t) := hy
  exact ⟨h s t hI hA hs ht, hI, hA⟩

/-- l4v `modify_ev2`: the updates keep the relations. -/
theorem modify {R : Unit → Unit → Prop} {f g : σ → σ} (hR : R () ())
    (h : ∀ s t, I s t → A s t → P s → P' t → I (f s) (g t) ∧ B (f s) (g t)) :
    EquivValid2 I A B R P P' (NonDet.modify f) (NonDet.modify g) := by
  intro s t hI hA hs ht x hx y hy
  obtain rfl : x = ((), f s) := hx
  obtain rfl : y = ((), g t) := hy
  exact ⟨hR, (h s t hI hA hs ht).1, (h s t hI hA hs ht).2⟩

/-- l4v `assert_ev2`. -/
theorem assert {R : Unit → Unit → Prop} {Q Q' : Prop} (hR : R () ()) : EquivValid2 I A A R P P' (NonDet.assert Q : NonDet σ Unit) (NonDet.assert Q') := by
  intro s t hI hA _ _ x hx y hy
  obtain ⟨_, rfl⟩ : Q ∧ x = ((), s) := hx
  obtain ⟨_, rfl⟩ : Q' ∧ y = ((), t) := hy
  exact ⟨hR, hI, hA⟩

/-- l4v `fail_ev2`: no outcome. -/
theorem fail {f : NonDet σ α} {g : NonDet σ β} (hf : f = NonDet.fail) : EquivValid2 I A B R P P' f g := by
  subst hf
  intro s t _ _ _ _ x hx; exact hx.elim

/-- l4v `gets_the_ev`: the observed option is the same in both runs. -/
theorem getsThe {f : σ → Option α} {g : σ → Option β}
    (h : ∀ s t, I s t → A s t → P s → P' t → ∀ a b, f s = some a → g t = some b → R a b) :
    EquivValid2 I A A R P P' (NonDet.getsThe f) (NonDet.getsThe g) := by
  intro s t hI hA hs ht x hx y hy
  have hx' : ∃ a, f s = some a ∧ x = (a, s) := by
    unfold NonDet.getsThe NonDet.assertOpt at hx
    cases hf : f s with
    | none => simp [hf, NonDet.fail] at hx
    | some a => simp [hf, NonDet.pure] at hx; exact ⟨a, rfl, hx⟩
  have hy' : ∃ b, g t = some b ∧ y = (b, t) := by
    unfold NonDet.getsThe NonDet.assertOpt at hy
    cases hg : g t with
    | none => simp [hg, NonDet.fail] at hy
    | some b => simp [hg, NonDet.pure] at hy; exact ⟨b, rfl, hy⟩
  obtain ⟨a, ha, rfl⟩ := hx'
  obtain ⟨b, hb, rfl⟩ := hy'
  exact ⟨h s t hI hA hs ht a b ha hb, hI, hA⟩

/-- l4v `equiv_valid_2_bind`: the intermediate results are related by `R'`, the second halves are related for related results, and
`Q`, `Q'` carry the facts the second halves need from the first. -/
theorem bind {R' : α' → β' → Prop} {Q Q' : σ → Prop} {f : NonDet σ α'} {f' : NonDet σ β'}
    {g : α' → NonDet σ γ} {g' : β' → NonDet σ δ} {R : γ → δ → Prop} {Pg : α' → σ → Prop} {Pg' : β' → σ → Prop}
    (hg : ∀ r r', R' r r' → EquivValid2 I B C R (Pg r) (Pg' r') (g r) (g' r'))
    (hf : EquivValid2 I A B R' P P' f f')
    (hv : NonDet.Valid Q f Pg) (hv' : NonDet.Valid Q' f' Pg') :
    EquivValid2 I A C R (fun s => P s ∧ Q s) (fun s => P' s ∧ Q' s) (NonDet.bind f g) (NonDet.bind f' g') := by
  intro s t hI hA ⟨hP, hQ⟩ ⟨hP', hQ'⟩ x hx y hy
  obtain ⟨z, hz, hxz⟩ := hx
  obtain ⟨w, hw, hyw⟩ := hy
  obtain ⟨h1, h2, h3⟩ := hf s t hI hA hP hP' z hz w hw
  exact hg z.1 w.1 h1 z.2 w.2 h2 h3 (hv s hQ z hz) (hv' t hQ' w hw) x hxz y hyw

end EquivValid2

namespace EquivValid

variable {α β γ : Type} {I A B C : σ → σ → Prop} {P : σ → Prop}

/-- l4v `return_ev`. -/
theorem pure (a : α) : EquivValidInv I A P (NonDet.pure a : NonDet σ α) := EquivValid2.pure rfl

/-- l4v `gets_ev`: the observation agrees in related states. -/
theorem gets {f : σ → α} (h : ∀ s t, I s t → A s t → P s → P t → f s = f t) :
    EquivValidInv I A P (NonDet.gets f) := EquivValid2.gets h

/-- l4v `modify_ev`/`modify_ev2` at equal functions: the update keeps the relations. -/
theorem modify {f : σ → σ} (h : ∀ s t, I s t → A s t → P s → P t → I (f s) (f t) ∧ B (f s) (f t)) :
    EquivValid I A B P (NonDet.modify f) := EquivValid2.modify rfl h

/-- l4v `assert_ev`. -/
theorem assert {Q : Prop} : EquivValidInv I A P (NonDet.assert Q : NonDet σ Unit) := EquivValid2.assert rfl

/-- l4v `gets_the_ev`. -/
theorem getsThe {f : σ → Option α} (h : ∀ s t, I s t → A s t → P s → P t → f s = f t) :
    EquivValidInv I A P (NonDet.getsThe f) :=
  EquivValid2.getsThe fun s t hI hA hs ht a b ha hb => by
    have := h s t hI hA hs ht
    rw [this, hb] at ha; exact (Option.some.inj ha).symm

/-- l4v `bind_ev`: sequencing. `hv` carries the first half's postcondition into the second half's precondition. -/
theorem bind {Q : σ → Prop} {f : NonDet σ α} {g : α → NonDet σ γ} {Pg : α → σ → Prop}
    (hg : ∀ r, EquivValid I B C (Pg r) (g r)) (hf : EquivValid I A B P f) (hv : NonDet.Valid Q f Pg) :
    EquivValid I A C (fun s => P s ∧ Q s) (NonDet.bind f g) :=
  EquivValid2.bind (fun r r' h => by subst h; exact hg r) hf hv hv

/-- Weaken the precondition. -/
theorem mono {f : NonDet σ α} {Q : σ → Prop} (h : EquivValid I A B P f) (hQ : ∀ s, Q s → P s) :
    EquivValid I A B Q f := EquivValid2.mono h hQ hQ

/-- l4v `if_ev`: a branch on a fixed proposition. -/
theorem ite {c : Prop} [Decidable c] {f g : NonDet σ α} (hf : EquivValid I A B P f) (hg : EquivValid I A B P g) :
    EquivValid I A B P (if c then f else g) := by
  by_cases h : c <;> simp [h, hf, hg]

/-- l4v `when_ev`. -/
theorem when {c : Prop} [Decidable c] {f : NonDet σ Unit} (hf : EquivValidInv I A P f) :
    EquivValidInv I A P (NonDet.when c f) := by
  unfold NonDet.when; exact ite hf (pure ())

/-- l4v `unless_ev`. -/
theorem «unless» {c : Prop} [Decidable c] {f : NonDet σ Unit} (hf : EquivValidInv I A P f) :
    EquivValidInv I A P (NonDet.unless c f) := by
  unfold NonDet.unless; exact ite (pure ()) hf

/-- l4v `maybeM_ev`-style: the optional continuation. -/
theorem maybeM {f : α → NonDet σ Unit} (hf : ∀ a, EquivValidInv I A P (f a)) (o : Option α) :
    EquivValidInv I A P (NonDet.maybeM f o) := by
  cases o with
  | none => exact pure ()
  | some a => exact hf a

/-- l4v `mapM_x_ev`: a loop whose body preserves `P` and the relations. -/
theorem mapMx {f : α → NonDet σ β} (xs : List α) (hf : ∀ a ∈ xs, EquivValidInv I A P (f a))
    (hP : ∀ a ∈ xs, NonDet.Valid P (f a) fun _ => P) : EquivValidInv I A P (NonDet.mapMx f xs) := by
  induction xs with
  | nil => exact pure ()
  | cons a as ih =>
    have h := bind (Q := P) (Pg := fun _ => P) (g := fun _ => NonDet.mapMx f as)
      (fun _ => (ih (fun b hb => hf b (List.mem_cons_of_mem a hb)) (fun b hb => hP b (List.mem_cons_of_mem a hb))))
      (hf a (List.mem_cons_self ..)) (hP a (List.mem_cons_self ..))
    exact mono h fun s hs => ⟨hs, hs⟩

/-- l4v `liftM_ev`. -/
theorem liftM {h : α → β} {f : NonDet σ α} (hf : EquivValidInv I A P f) :
    EquivValidInv I A P (NonDet.liftM h f) := by
  unfold NonDet.liftM
  exact mono (bind (Q := fun _ => True) (Pg := fun _ _ => True) (g := fun x => NonDet.pure (h x))
    (fun r => pure _) hf (fun _ _ _ _ => trivial)) fun s hs => ⟨hs, trivial⟩

end EquivValid

/-! ### The exception monad (`bindE`) -/

/-- Results of the exception monad are related when both succeed with related values or both throw equal errors. -/
def ExRel {ε α β : Type} (R : α → β → Prop) : Except ε α → Except ε β → Prop
  | .ok a, .ok b => R a b
  | .error e, .error e' => e = e'
  | _, _ => False

namespace EquivValid2

variable {ε α β α' β' γ δ : Type} {I A B C : σ → σ → Prop} {P P' Q Q' : σ → Prop}

/-- l4v `bindE_ev`: sequencing in `NonDetE`. A throw ends both runs with equal errors; `Pg` is the second half's
precondition after an `ok`. -/
theorem bindE {ε : Type} {R' : α' → β' → Prop} {R : γ → δ → Prop} {f : NonDetE σ ε α'} {f' : NonDetE σ ε β'}
    {g : α' → NonDetE σ ε γ} {g' : β' → NonDetE σ ε δ} {Pg : α' → σ → Prop} {Pg' : β' → σ → Prop}
    (hBC : ∀ s t, B s t → C s t)
    (hg : ∀ r r', R' r r' → EquivValid2 I B C (ExRel R) (Pg r) (Pg' r') (g r) (g' r'))
    (hf : EquivValid2 I A B (ExRel R') P P' f f')
    (hv : NonDet.Valid Q f fun r s => ∀ a, r = .ok a → Pg a s)
    (hv' : NonDet.Valid Q' f' fun r s => ∀ a, r = .ok a → Pg' a s) :
    EquivValid2 I A C (ExRel R) (fun s => P s ∧ Q s) (fun s => P' s ∧ Q' s)
      ((f.bind g : NonDetE σ ε γ)) ((f'.bind g' : NonDetE σ ε δ)) := by
  show EquivValid2 I A C (ExRel R) _ _ (NonDet.bind f fun e => ExceptT.bindCont g e) (NonDet.bind f' fun e => ExceptT.bindCont g' e)
  refine EquivValid2.bind (Pg := fun r s => ∀ a, r = .ok a → Pg a s) (Pg' := fun r s => ∀ a, r = .ok a → Pg' a s) ?_ hf hv hv'
  intro r r' h
  cases r with
  | error e =>
    cases r' with
    | error e' =>
      have : e = e' := h
      subst this
      exact EquivValid2.mono ((EquivValid2.pure (a := (Except.error e : Except ε γ)) (b := (Except.error e : Except ε δ))
        (by simp [ExRel])).post (fun _ _ h => h) hBC) (fun _ _ => trivial) (fun _ _ => trivial)
    | ok b => exact h.elim
  | ok a =>
    cases r' with
    | error e' => exact h.elim
    | ok b =>
      exact EquivValid2.mono (hg a b h) (fun s hs => hs a rfl) (fun s hs => hs b rfl)

end EquivValid2

end Fl4AcBase
