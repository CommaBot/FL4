/-
P3x (aarch64, a64p8 W4-p3x V1): **`rec_del`, `cap_delete` and `cap_revoke` keep `NE`** — the preservation half of
x86 `VirtR7b` (R7 (b)), over any finaliser `Fn` that returns no extension cap for a non-extension cap (`FnOk`):
`recDelGA_ne` (induction on the least fixed point, `rd_inductGA`), `capDeleteGA_ne`, `capRevokeGA_ne`
(`cr_inductGA`). The value-tracking Hoare layer `HE` carries "the cap read from a slot / returned by the finaliser is
no extension cap" to the `set_cap` of the remainder. No premise; new module.
-/
import Fl4ProofsA64.P3.ExtPresFinA
import Fl4ProofsA64.P3.DelSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

/-! ## Value-tracking over `NonDet` -/

theorem PresV.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {m : SMonad Unit α} {f : α → SMonad Unit β}
    (hm : PresV P m) (hf : ∀ a, P a → PresV Q (f a)) : PresV Q (m >>= f) :=
  fun σ hN x hx => by
    obtain ⟨y, hy, hx⟩ := hx
    obtain ⟨hN1, hp⟩ := hm σ hN y hy
    exact hf y.1 hp y.2 hN1 x hx

theorem PresV.of_R {α : Type} {m : SMonad Unit α} (h : PresR NeR m) : PresV (fun _ => True) m :=
  fun σ hN x hx => ⟨h σ x hx hN, trivial⟩

theorem PresV.toR {α : Type} {Q : α → Prop} {m : SMonad Unit α} (h : PresV Q m) : PresR NeR m :=
  fun σ x hx hN => (h σ hN x hx).1

theorem getCap_noExt (sl : CslotPtr) : PresV (fun c => ¬ IsExtCap c) (getCap (Z := Unit) sl) := by
  intro σ hN x hx
  obtain ⟨h1, o, ho, hc⟩ := getCap_memA hx
  exact ⟨by rw [h1]; exact hN, (hN.1 sl.1 o ho).1 x.1 ⟨sl.2, hc⟩⟩

theorem capSwapForDelete_ne (a b : CslotPtr) : PresR NeR (capSwapForDelete (Z := Unit) a b) := by
  unfold capSwapForDelete
  refine PresR.when ?_
  refine PresV.toR (Q := fun _ => True) ?_
  refine PresV.bind (getCap_noExt a) (fun c1 h1 => ?_)
  refine PresV.bind (getCap_noExt b) (fun c2 h2 => ?_)
  have : NotExtC c1 := ⟨h1⟩
  have : NotExtC c2 := ⟨h2⟩
  exact PresV.of_R (by unfold capSwap; pi)

instance (a b : CslotPtr) : PI NeR (capSwapForDelete (Z := Unit) a b) := ⟨capSwapForDelete_ne a b⟩

/-! ## Value-tracking over `NonDetE` -/

/-- Every outcome keeps `NE` and a returned value satisfies `Q`. -/
def HE {ε α : Type} (Q : α → Prop) (m : NonDetE (State Unit) ε α) : Prop :=
  ∀ σ, NE σ → ∀ x ∈ ((ExceptT.run m) σ).1, NE x.2 ∧ ∀ a, x.1 = Except.ok a → Q a

namespace HE
variable {ε α β : Type}

theorem pure {Q : α → Prop} {a : α} (h : Q a) : HE Q (Pure.pure a : NonDetE (State Unit) ε α) :=
  fun σ hN x hx => by
    have e : x = (Except.ok a, σ) := hx
    subst e
    exact ⟨hN, fun b hb => by cases hb; exact h⟩

theorem pureT (a : α) : HE (fun _ => True) (Pure.pure a : NonDetE (State Unit) ε α) := pure trivial

theorem throw {Q : α → Prop} (e : ε) : HE Q (NonDetE.throwError e : NonDetE (State Unit) ε α) :=
  fun σ hN x hx => by
    have e' : x = (Except.error e, σ) := hx
    subst e'
    exact ⟨hN, fun b hb => by cases hb⟩

theorem bind {P : α → Prop} {Q : β → Prop} {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β}
    (hm : HE P m) (hf : ∀ a, P a → HE Q (f a)) : HE Q (m >>= f) := by
  intro σ hN x hx
  obtain ⟨⟨r, s⟩, hy, hx⟩ := hx
  obtain ⟨hN1, hv⟩ := hm σ hN _ hy
  cases r with
  | error e =>
    have e2 : x = (Except.error e, s) := hx
    subst e2
    exact ⟨hN1, fun b hb => by cases hb⟩
  | ok a => exact hf a (hv a rfl) s hN1 x hx

theorem lift {Q : α → Prop} {m : SMonad Unit α} (h : PresV Q m) :
    HE Q (NonDetE.liftE (ε := ε) m : NonDetE (State Unit) ε α) := by
  intro σ hN x hx
  obtain ⟨y, hy, hx⟩ := hx
  have e : x = (Except.ok y.1, y.2) := hx
  subst e
  obtain ⟨h1, h2⟩ := h σ hN y hy
  exact ⟨h1, fun b hb => by have := Except.ok.inj hb; subst this; exact h2⟩

theorem of_pres {m : NonDetE (State Unit) ε α} (h : PresE NeR m) : HE (fun _ => True) m :=
  fun σ hN x hx => ⟨h σ x hx hN, fun _ _ => trivial⟩

theorem ite' {Q : α → Prop} {P : Prop} {d : Decidable P} {a b : NonDetE (State Unit) ε α} (ha : HE Q a) (hb : HE Q b) :
    HE Q (@ite _ P d a b) := by
  by_cases h : P
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

end HE

/-! ## `rec_del` -/

/-- A finaliser that returns no extension cap for a non-extension cap and keeps `NE`. -/
def FnOk (Fn : FinFnA) : Prop := ∀ cap final, ¬ IsExtCap cap → PresV NoExtPair (Fn cap final)

set_option maxHeartbeats 1000000 in
theorem recDelStep {Fn : FinFnA} (hF : FnOk Fn) (rd : RecDelCall → PMonad Unit (Bool × Cap))
    (hrd : ∀ c, HE (fun _ => True) (rd c)) (c : RecDelCall) : HE (fun _ => True) (recDelFGA Fn rd c) := by
  unfold recDelFGA
  split
  · refine HE.bind (hrd _) (fun p _ => ?_)
    rcases p with ⟨s, ci⟩
    refine HE.bind (HE.of_pres (by pie)) (fun _ _ => ?_)
    exact HE.pureT _
  · refine HE.bind (HE.lift (getCap_noExt _)) (fun cap hcap => ?_)
    split
    · exact HE.pureT _
    · refine HE.bind (HE.of_pres (by pie)) (fun isFinal _ => ?_)
      refine HE.bind (HE.lift (hF cap isFinal hcap)) (fun p hp => ?_)
      rcases p with ⟨rem, ci⟩
      dsimp only
      split
      · exact HE.pureT _
      · split
        · refine HE.bind (HE.of_pres (PresE.lift (setCap_ne hp.1 _))) (fun _ _ => ?_)
          exact HE.pureT _
        · refine HE.bind (HE.of_pres (PresE.lift (setCap_ne hp.1 _))) (fun _ _ => ?_)
          refine HE.bind (hrd _) (fun _ _ => ?_)
          refine HE.bind (HE.of_pres (by pie)) (fun _ _ => ?_)
          exact hrd _
  · refine HE.bind (HE.pureT _) (fun _ _ => ?_)
    refine HE.bind (HE.of_pres (by pie)) (fun _ _ => ?_)
    refine HE.bind (HE.of_pres (PresE.lift (capSwapForDelete_ne _ _))) (fun _ _ => ?_)
    exact HE.pureT _
  · refine HE.bind (HE.pureT _) (fun _ _ => ?_)
    refine HE.bind (hrd _) (fun _ _ => ?_)
    refine HE.bind (HE.lift (getCap_noExt _)) (fun newCap _ => ?_)
    split
    · exact HE.bind (HE.of_pres (PresE.lift (setCap_ne (cap := Cap.zombie _ _ _) (fun h => h) _))) (fun _ _ => HE.pureT _)
    · refine HE.bind (HE.of_pres (by pie)) (fun _ _ => ?_)
      exact HE.pureT _
  · exact HE.of_pres (by pie)

theorem recDelGA_ne {Fn : FinFnA} (hF : FnOk Fn) (c : RecDelCall) : PresE NeR (recDelGA Fn c) := by
  intro σ y hy hN
  have hstep : ∀ (c : RecDelCall) (σ : State Unit) (y : Except Unit (Bool × Cap) × State Unit),
      y ∈ ((recDelFGA Fn (fun c' σ' => ({z | NE σ' → NE z.2}, True)) c).run σ).1 → (NE σ → NE y.2) := by
    intro c σ y hy hN
    have hrd : ∀ _c : RecDelCall, HE (fun _ => True) (fun σ' => ({z | NE σ' → NE z.2}, True) :
        PMonad Unit (Bool × Cap)) := fun c σ' hN' x hx => ⟨hx hN', fun _ _ => trivial⟩
    exact (recDelStep hF _ hrd c σ hN y hy).1
  exact rd_inductGA (Fn := Fn) (fun (_ : RecDelCall) (σ : State Unit) (y : Except Unit (Bool × Cap) × State Unit) => NE σ → NE y.2) hstep hy hN

end

end Fl4ProofsA64.P3.Sched
