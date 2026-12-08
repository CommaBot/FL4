/-
P4 (DESIGN.md §9), confidentiality **C5 Slice D, stage D1a: the entry invariant `TopInv` and the two-run bind with a deterministic prefix**.

* `TopInv aag σ` (the unary state the kernel entry gives): `PasRefined`, `AcInvQcapA` (the cap invariant of `EpCapPre`), the current thread is a TCB of the subject, and **[S] `SwOk`** (a pending
  switch targets a readable thread; `ConfInvSwOk`). Staged Option B: the entry state also has `schedulerAction = resumeCurThread` (`TopEntry`), from which `SwOk` is immediate; carrying `SwOk` mid-event
  is the later `ConfTopSw` decision.
* `ReadsRespects.bind_nd`: `m >>= f` respects reads when `m` is `NdSim` at every related pair (the same result, the state kept, deterministic) and `f a` respects reads under the precondition
  `Pa a` that the result `a` gives the state.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfTopInv
import Fl4ProofsA64.P4.ConfRRDet
import Fl4ProofsA64.P4.ConfInvSwOk
import Fl4ProofsA64.P4.ConfLookup

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- **The kernel-entry invariant** (module docstring). -/
structure TopInv (aag : PASA L) (σ : State Z) : Prop where
  refined : PasRefined aag σ
  inv : AcInvQcapA σ
  own : aag.objAbs σ.curThread = aag.subject
  curTcb : ∃ x, σ.kheap σ.curThread = some (.tcb x)
  swOk : SwOk aag σ

/-- At the entry `schedulerAction = resumeCurThread`: no switch is pending, so `SwOk` is immediate. -/
theorem swOk_of_rct {aag : PASA L} {σ : State Z} (h : σ.schedulerAction = .resumeCurThread) : SwOk aag σ := fun p hp => by
  rw [h] at hp; cases hp

/-- A deterministic state-keeping `NdSim` computation: any two results of the related states agree. -/
theorem NdSim.pair {α : Type} {m : NonDet (State Z) α} {s t : State Z} (h : NdSim m s t) {x y : α × State Z}
    (hx : x ∈ (m s).1) (hy : y ∈ (m t).1) : x.2 = s ∧ y.2 = t ∧ x.1 = y.1 := by
  obtain ⟨-, hM, hM', -, hD'⟩ := h
  obtain ⟨e1, hb⟩ := hM _ hx
  obtain ⟨e2, -⟩ := hM' _ hy
  exact ⟨e1, e2, (Prod.mk.inj (hD'.1 hy hb)).1.symm⟩

/-- **Sequencing with a deterministic, state-keeping prefix** (`NdSim` on every related pair). -/
theorem ReadsRespects.bind_nd {α β : Type} (aag : PASA L) (l : L) {P : State Z → Prop} {Pa : α → State Z → Prop}
    {m : NonDet (State Z) α} {f : α → NonDet (State Z) β}
    (hm : ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → P s → P t → NdSim m s t)
    (hp : ∀ s, P s → ∀ a, (a, s) ∈ (m s).1 → Pa a s)
    (hf : ∀ a, ReadsRespects aag l (Pa a) (f a)) : ReadsRespects aag l P (m >>= f) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨⟨a, s1⟩, h1, hx1⟩ := bind_mem hx
  obtain ⟨⟨b, t1⟩, g1, hy1⟩ := bind_mem hy
  obtain ⟨e1, e2, hab⟩ := (hm s t hI hA hs ht).pair h1 g1
  simp only at e1 e2 hab
  rw [e1] at hx1 h1
  rw [e2] at hy1 g1
  subst hab
  exact hf a s t hI hA (hp s hs a h1) (hp t ht a g1) x hx1 y hy1

/-! ### Two runs of an exception-monad body: equal errors at the unchanged states, or two related `ok` states -/

/-- The two runs of `m` either both fail with the same error (states unchanged) or both succeed in related states. -/
def RunRel {ε : Type} (aag : PASA L) (l : L) (m : NonDetE (State Z) ε Unit) (s t : State Z) : Prop :=
  ∀ r ∈ (ExceptT.run m s).1, ∀ r' ∈ (ExceptT.run m t).1,
    (∃ e, r = (.error e, s) ∧ r' = (.error e, t)) ∨ (r.1 = .ok () ∧ r'.1 = .ok () ∧ ReadsEquiv aag r.2 r'.2 ∧ AffectsEquiv aag l r.2 r'.2)

theorem RunRel.throw {ε : Type} {aag : PASA L} {l : L} {s t : State Z} (e : ε) : RunRel aag l (NonDetE.throwError e : NonDetE (State Z) ε Unit) s t :=
  fun r hr r' hr' => Or.inl ⟨e, throwE_mem hr, throwE_mem hr'⟩

theorem RunRel.liftE {ε : Type} {aag : PASA L} {l : L} {s t : State Z} {n : SMonad Z Unit}
    (hn : ∀ x ∈ (n s).1, ∀ y ∈ (n t).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    RunRel aag l (NonDetE.liftE n : NonDetE (State Z) ε Unit) s t := fun r hr r' hr' => by
  obtain ⟨a, s1, h1, rfl⟩ := liftE_mem hr
  obtain ⟨b, t1, g1, rfl⟩ := liftE_mem hr'
  exact Or.inr ⟨rfl, rfl, hn _ h1 _ g1⟩

theorem RunRel.ite {ε : Type} {aag : PASA L} {l : L} {s t : State Z} {c : Prop} [Decidable c] {m m' : NonDetE (State Z) ε Unit}
    (h : c → RunRel aag l m s t) (h' : ¬ c → RunRel aag l m' s t) : RunRel aag l (if c then m else m') s t := by
  by_cases hc : c
  · rw [if_pos hc]; exact h hc
  · rw [if_neg hc]; exact h' hc

/-- A deterministic state-keeping prefix. -/
theorem RunRel.bind_nd {ε α : Type} {aag : PASA L} {l : L} {s t : State Z} {A : NonDetE (State Z) ε α} {B : α → NonDetE (State Z) ε Unit}
    (hA : NdSimE A s t) (hB : ∀ a, (Except.ok a, s) ∈ (ExceptT.run A s).1 → (Except.ok a, t) ∈ (ExceptT.run A t).1 → RunRel aag l (B a) s t) : RunRel aag l (A >>= B) s t := by
  intro r hr r' hr'
  rcases bindE_mem hr with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, rfl⟩ <;> rcases bindE_mem hr' with ⟨b, t1, g1, h2'⟩ | ⟨e', t1, g1, rfl⟩
  · obtain ⟨e1, e2, hab⟩ := NdSim.pair hA h1 g1
    simp only at e1 e2 hab
    obtain rfl := Except.ok.inj hab
    rw [e1] at h2 h1
    rw [e2] at h2' g1
    exact hB a h1 g1 r h2 r' h2'
  · obtain ⟨-, -, hab⟩ := NdSim.pair hA h1 g1
    cases hab
  · obtain ⟨-, -, hab⟩ := NdSim.pair hA h1 g1
    cases hab
  · obtain ⟨e1, e2, hab⟩ := NdSim.pair hA h1 g1
    simp only at e1 e2 hab
    obtain rfl := Except.error.inj hab
    exact Or.inl ⟨e, by rw [e1], by rw [e2]⟩

/-- **`catch` of a body whose two runs are `RunRel`**, the handler respecting reads under `P` (it runs at the unchanged states). -/
theorem catch_rr {ε : Type} (aag : PASA L) (l : L) {P : State Z → Prop} {m : NonDetE (State Z) ε Unit} {h : ε → NonDet (State Z) Unit}
    {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : P s) (ht : P t) (hm : RunRel aag l m s t)
    (hh : ∀ e, ReadsRespects aag l P (h e)) :
    ∀ x ∈ (NonDetE.catch m h s).1, ∀ y ∈ (NonDetE.catch m h t).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  obtain ⟨⟨r, s1⟩, h1, hx1⟩ := bind_mem hx
  obtain ⟨⟨r', t1⟩, g1, hy1⟩ := bind_mem hy
  rcases hm _ h1 _ g1 with ⟨e, he, he'⟩ | ⟨hr, hr', hI1, hA1⟩
  · obtain ⟨e0, e1⟩ := Prod.mk.inj he
    obtain ⟨e0', e2⟩ := Prod.mk.inj he'
    try simp only at e0 e1 e0' e2
    subst e0 e0'
    rw [e1] at hx1
    rw [e2] at hy1
    exact hh e s t hI hA hs ht x hx1 y hy1
  · try simp only at hr hr' hI1 hA1
    subst hr hr'
    have ex := pure_mem hx1
    have ey := pure_mem hy1
    subst ex ey
    exact ⟨rfl, hI1, hA1⟩

end

end Fl4ProofsA64.P4
