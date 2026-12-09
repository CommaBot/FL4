/-
P4 (DESIGN.md §9), x86_64 confidentiality **W10 S2 spike: discharging `DetEmb` — the reverse-simulation calculus** (`ConfEntryDetX`).

`ConfEntryBaseX.DetEmb` [J-det] says the Rust-chosen `Unit` outcome `τ` of a spec step is the truncation of an outcome of the `DetExt`
step from the lift `liftX σ x`. The spike asked whether `SpecDet` (`DetAt`) + `ConfTruncX`'s `xtr_TS` + non-emptiness discharge it for
the entries without `preemptionPoint` / `selectExt`. **They do not, for two reasons the spike measured:**

1. **`DetAt` is false for every kernel step.** Every `fl4CallKernel` run starts the exit with `fl4Awaken`, which is the *relation*
   `fl4TimerFires` (`Ext/Timer`: any finite sequence of fired timers, any badge; "the timer tree is not modelled"), so the `Unit`
   step has many outcomes at every state; the interrupt entry also reads `getActiveIRQ` from the machine. The uniqueness argument
   (`DetAt` + `TS` + non-empty ⇒ `DetEmb`) is therefore unusable; the right notion is a **reverse simulation up to the extension**.
2. **`xtr_TS` (forward) is not the missing half and the library has only leaves** (`ConfTruncX`: 26 lemmas: `gets`, `modify`,
   `getObject`, `setObject`, `getCap`, `setCap`, `setThreadState`, `doMachineOp`, `doExtendedOp`, the monad operations). A syntactic
   closure count of the spec definitions reachable from `fl4CallKernel` over `Fl4Spec` (without `Ext/Virt*`) is about 1000 definitions,
   about 7000 spec lines (an over-approximation by name); `schedule` alone about 270 definitions, `fl4Awaken` (through
   `sendSignal`) about 160, `activateThread` about 200, `handleFault` about 310.

What this module proves is the **reverse-simulation calculus** that a per-function discharge would use, so that the remaining work is
a list of leaf and function lemmas, none of it a hook:

* `RsAt m m' σ x` (reverse simulation at the entry pair `(σ, x)`): every outcome of the `Unit` step `m` at `σ` is the truncation of
  an outcome of the `DetExt` step `m'` at `liftX σ x`; it is `DetEmb` for every outcome (`RsAt.detEmb`, `RsAt.of_detEmb`).
* `rs_pure`, `rs_bind` (the continuation is asked **at the intermediate pair** `(τ.2, δ.2.exst)`, which `liftX_truncX` identifies
  with `δ.2`, so the extension is carried), `rs_gets`, `rs_modify`, `rs_when`, `rs_assert`, `rs_fail`, `rs_selectF`.
* `conf_out_ev_rs`: `conf_out_ev` with its two `DetEmb` hypotheses replaced by `RsAt` (the same statement), so a discharge lemma
  for `fl4CallKernel true ev` plugs in as soon as it exists.

Named premises: none new. [J-det] is unchanged (it is `RsAt`); the module only restates it compositionally. No [P]/[W], no
`∀ σ` hook. New file only.
-/
import Fl4Proofs.P4.ConfEntryTopX

namespace Fl4Proofs.P4

open Classical Fl4AcBase Fl4Spec

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- **Reverse simulation at the entry pair** (module docstring): every `Unit` outcome of `m` at `σ` is the truncation of a
`DetExt` outcome of `m'` at `liftX σ x`. -/
def RsAt {α : Type} (m : NonDet (State Unit) α) (m' : NonDet (State DetExt) α) (σ : State Unit) (x : DetExt) : Prop :=
  ∀ τ ∈ (m σ).1, ∃ δ ∈ (m' (liftX σ x)).1, δ.1 = τ.1 ∧ truncX δ.2 = τ.2

theorem RsAt.detEmb {α : Type} {m : NonDet (State Unit) α} {m' : NonDet (State DetExt) α} {σ : State Unit} {x : DetExt}
    (h : RsAt m m' σ x) (τ : α × State Unit) : DetEmb m m' σ x τ := h τ

theorem RsAt.of_detEmb {α : Type} {m : NonDet (State Unit) α} {m' : NonDet (State DetExt) α} {σ : State Unit} {x : DetExt}
    (h : ∀ τ, DetEmb m m' σ x τ) : RsAt m m' σ x := fun τ hτ => h τ hτ

theorem rs_pure {α : Type} (a : α) (σ : State Unit) (x : DetExt) :
    RsAt (NonDet.pure a : NonDet (State Unit) α) (NonDet.pure a) σ x := by
  intro τ hτ
  obtain rfl := Set.mem_singleton_iff.1 hτ
  exact ⟨(a, liftX σ x), Set.mem_singleton _, rfl, truncX_liftX σ x⟩

theorem rs_fail {α : Type} (σ : State Unit) (x : DetExt) :
    RsAt (NonDet.fail : NonDet (State Unit) α) NonDet.fail σ x := fun _ h => h.elim

theorem rs_bind {α β : Type} {m : NonDet (State Unit) α} {m' : NonDet (State DetExt) α} {f : α → NonDet (State Unit) β}
    {f' : α → NonDet (State DetExt) β} {σ : State Unit} {x : DetExt} (hm : RsAt m m' σ x)
    (hf : ∀ τ ∈ (m σ).1, ∀ δ ∈ (m' (liftX σ x)).1, δ.1 = τ.1 → truncX δ.2 = τ.2 → RsAt (f τ.1) (f' δ.1) τ.2 δ.2.exst) :
    RsAt (m >>= f) (m' >>= f') σ x := by
  intro c hc
  obtain ⟨τ, h1, h2⟩ := hc
  obtain ⟨δ, hδ, e1, e2⟩ := hm τ h1
  obtain ⟨ε, hε, g1, g2⟩ := hf τ h1 δ hδ e1 e2 c h2
  have a : liftX τ.2 δ.2.exst = δ.2 := by rw [← e2]; exact liftX_truncX _
  rw [a] at hε
  exact ⟨ε, ⟨δ, hδ, hε⟩, g1, g2⟩

theorem rs_gets {α : Type} {f : State Unit → α} {g : State DetExt → α} (h : ∀ s, g s = f (truncX s)) (σ : State Unit)
    (x : DetExt) : RsAt (NonDet.gets f) (NonDet.gets g) σ x := by
  intro τ hτ
  obtain rfl := Set.mem_singleton_iff.1 hτ
  refine ⟨(g (liftX σ x), liftX σ x), Set.mem_singleton _, ?_, truncX_liftX σ x⟩
  show g (liftX σ x) = f σ
  rw [h, truncX_liftX]

theorem rs_modify {f : State Unit → State Unit} {g : State DetExt → State DetExt} (h : ∀ s, truncX (g s) = f (truncX s))
    (σ : State Unit) (x : DetExt) : RsAt (NonDet.modify f) (NonDet.modify g) σ x := by
  intro τ hτ
  obtain rfl := Set.mem_singleton_iff.1 hτ
  refine ⟨((), g (liftX σ x)), Set.mem_singleton _, rfl, ?_⟩
  show truncX (g (liftX σ x)) = f σ
  rw [h, truncX_liftX]

theorem rs_assert (P : Prop) (σ : State Unit) (x : DetExt) :
    RsAt (NonDet.assert P : NonDet (State Unit) Unit) (NonDet.assert P) σ x := by
  intro τ hτ
  obtain ⟨hp, he⟩ := hτ
  obtain rfl := Set.mem_singleton_iff.1 he
  exact ⟨((), liftX σ x), ⟨hp, Set.mem_singleton _⟩, rfl, truncX_liftX σ x⟩

theorem rs_when (P : Prop) [Decidable P] {m : NonDet (State Unit) Unit} {m' : NonDet (State DetExt) Unit} {σ : State Unit}
    {x : DetExt} (h : P → RsAt m m' σ x) : RsAt (NonDet.when P m) (NonDet.when P m') σ x := by
  unfold NonDet.when
  by_cases hP : P
  · rw [if_pos hP, if_pos hP]; exact h hP
  · rw [if_neg hP, if_neg hP]; exact rs_pure () σ x

theorem rs_selectF {α : Type} (S : Set α × Prop) (σ : State Unit) (x : DetExt) :
    RsAt (NonDet.selectF S : NonDet (State Unit) α) (NonDet.selectF S) σ x := by
  intro τ hτ
  obtain ⟨h1, h2⟩ := hτ
  exact ⟨(τ.1, liftX σ x), ⟨h1, rfl⟩, rfl, by rw [h2]; exact truncX_liftX σ x⟩

/-- **`conf_out_ev` with `RsAt` in place of `DetEmb`** (the same statement): a discharge of `RsAt` for `fl4CallKernel true ev`
from the calculus above plugs in here. -/
theorem conf_out_ev_rs [X86HwP] (hvk : Fl4Spec.virtKind = .none) (aag : PASX L) (l : L) (ev : Event)
    (hne : ∀ c, ev ≠ .syscallEvent c) (on₁ rc₁ on₂ rc₂ : ObjRef → Bool) {σ₁ σ₂ σ₁' σ₂' : State Unit} {x₁ x₂ : DetExt}
    (hs₁ : Fl4Proofs.P3.VirtR7e.NR σ₁) (hs₂ : Fl4Proofs.P3.VirtR7e.NR σ₂)
    (o₁ : ((), σ₁') ∈ (fl4CallKernelVF (Z := Unit) on₁ rc₁ true ev σ₁).1)
    (o₂ : ((), σ₂') ∈ (fl4CallKernelVF (Z := Unit) on₂ rc₂ true ev σ₂).1)
    (r₁ : RsAt (fl4CallKernel true ev : SMonad Unit Unit) (fl4CallKernel true ev : SMonad DetExt Unit) σ₁ x₁)
    (r₂ : RsAt (fl4CallKernel true ev : SMonad Unit Unit) (fl4CallKernel true ev : SMonad DetExt Unit) σ₂ x₂)
    (hSame : CommonTrig true ev (liftX σ₁ x₁) (liftX σ₂ x₂))
    (P : ∀ tr, ConfKernPre aag l true ev tr (liftX σ₁ x₁) (liftX σ₂ x₂)) :
    ∃ y₁ y₂ : DetExt, truncX (liftX σ₁' y₁) = σ₁' ∧ truncX (liftX σ₂' y₂) = σ₂' ∧
      KernOutX aag l (liftX σ₁' y₁) (liftX σ₂' y₂) :=
  conf_out_ev hvk aag l ev hne on₁ rc₁ on₂ rc₂ hs₁ hs₂ o₁ o₂ (r₁.detEmb _) (r₂.detEmb _) hSame P

end

end Fl4Proofs.P4
