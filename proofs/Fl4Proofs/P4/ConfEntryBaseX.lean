/-
P4 (DESIGN.md §9), x86_64 confidentiality **W10 S1: the Rust-level bridge, base** (`ConfEntryBaseX`; twin of `P4/AcBridge`).

P3's `VEAnyX.outerS3` relates a Rust entry run to an outcome `σ'` of the **`State Unit`** spec (`S3Ev.Out`); the frozen Conf theorems
(`xc4w_callKernel_rr2`, `xflev_*`) speak of outcomes of the **`State DetExt`** spec. `Unit` is the more nondeterministic of the two
(`StateExt Unit`: `wrapExtBool := select univ`, `selectSwitch := false`), so `σ'` need not be the truncation of a `DetExt` outcome.
This module defines the lift `liftX σ x` (`σ` with the ghost extension `x`), the pointwise embedding premise `DetEmb` [J-det]
(the Rust-chosen `Unit` outcome `τ` is the truncation of a `DetExt` outcome from `liftX σ x`), and proves
* `fl4Conf_pair`: from `DetEmb` for both runs, the frozen kernel-exit relation `KernOutX` between **`DetExt` lifts of the two Rust outcomes**;
* `fl4Conf_all`: the hypothesis of the above from the frozen `xfl_callKernel_split` and a **common firing sequence** [S] (`FlConfTr`);
* `outOf_spec`: unpack `outerS3`'s `⦃ ⦄` into a concrete run result and a spec outcome;
* `out_plain_*`: for the user-exception, VM-fault and interrupt entries, `S3Ev.Out` (the `VF` step) is the plain `fl4CallKernel true ev`
  under `virtKind = .none` and `NR σ` (`fl4CallKernelVF_eqNR8`).
Named premises: [J-det] `DetEmb` (pointwise, on the Rust-chosen outcome only; no `∀ σ` hook); [S] `hSame` (both runs fire the same
timer sequence: the frozen `XflFires` covers nothing else), `virtKind = .none`, `NR σ`. [P] none beyond `outerS3`'s. No [W].
-/
import Fl4Proofs.P4.ConfFl4TopKernelSevX
import Fl4Proofs.P4.ConfTruncX
import Fl4Proofs.P4.AcBridge
import Fl4Proofs.P3.VirtF13

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Classical Fl4AcBase Fl4Spec

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The `DetExt` state over `σ` with the ghost extension `x` (`workUnits := ks[WORK_UNITS]`, `cdtList := Lst` on the Rust side). -/
def liftX (σ : State Unit) (x : DetExt) : State DetExt := State.mk σ.toAbstractState x

theorem truncX_liftX (σ : State Unit) (x : DetExt) : truncX (liftX σ x) = σ := by
  cases σ; rfl

theorem liftX_truncX (δ : State DetExt) : liftX (truncX δ) δ.exst = δ := by
  cases δ; rfl

/-- **[J-det] The embedding premise**, pointwise on the Rust-chosen outcome `τ`: if `τ` is an outcome of the `Unit` computation `mU`
at `σ`, it is the truncation of an outcome of the `DetExt` computation `mD` at `liftX σ x`. -/
def DetEmb {α : Type} (mU : NonDet (State Unit) α) (mD : NonDet (State DetExt) α) (σ : State Unit) (x : DetExt)
    (τ : α × State Unit) : Prop :=
  τ ∈ (mU σ).1 → ∃ δ ∈ (mD (liftX σ x)).1, δ.1 = τ.1 ∧ truncX δ.2 = τ.2

/-- **The pair**: `DetEmb` for both runs and the `DetExt` kernel-exit relation on all outcome pairs give the relation on lifts
of the two `Unit` outcomes (the lifts' extensions are the `DetExt` outcomes' own). -/
theorem fl4Conf_pair {α : Type} (R : State DetExt → State DetExt → Prop) {mU : NonDet (State Unit) α}
    {mD : NonDet (State DetExt) α} {σ₁ σ₂ : State Unit} {x₁ x₂ : DetExt} {τ₁ τ₂ : α × State Unit}
    (hτ₁ : τ₁ ∈ (mU σ₁).1) (hτ₂ : τ₂ ∈ (mU σ₂).1) (e₁ : DetEmb mU mD σ₁ x₁ τ₁) (e₂ : DetEmb mU mD σ₂ x₂ τ₂)
    (hR : ∀ δ₁ ∈ (mD (liftX σ₁ x₁)).1, ∀ δ₂ ∈ (mD (liftX σ₂ x₂)).1, R δ₁.2 δ₂.2) :
    ∃ y₁ y₂ : DetExt, truncX (liftX τ₁.2 y₁) = τ₁.2 ∧ truncX (liftX τ₂.2 y₂) = τ₂.2 ∧ R (liftX τ₁.2 y₁) (liftX τ₂.2 y₂) := by
  obtain ⟨δ₁, h₁, -, t₁⟩ := e₁ hτ₁
  obtain ⟨δ₂, h₂, -, t₂⟩ := e₂ hτ₂
  refine ⟨δ₁.2.exst, δ₂.2.exst, truncX_liftX _ _, truncX_liftX _ _, ?_⟩
  have a₁ : liftX τ₁.2 δ₁.2.exst = δ₁.2 := by rw [← t₁]; exact liftX_truncX _
  have a₂ : liftX τ₂.2 δ₂.2.exst = δ₂.2 := by rw [← t₂]; exact liftX_truncX _
  rw [a₁, a₂]
  exact hR δ₁ h₁ δ₂ h₂

/-- The frozen kernel step along one firing sequence (`xc4w_callKernel_rr2`'s conclusion). -/
def FlConfTr (aag : PASX L) (l : L) (rep : Bool) (ev : Event) (tr : List (Option (ObjRef × Badge))) (s t : State DetExt) : Prop :=
  ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
    ∀ a ∈ ((xflExit) u).1, ∀ b ∈ ((xflExit) v).1, KernOutX aag l a.2 b.2

/-- **Every pair of runs of `fl4CallKernel`** is `KernOutX`-related, given the frozen theorem along each firing sequence and
[S] `hSame`: the two event-stage exits fire the same sequence. -/
theorem fl4Conf_all (aag : PASX L) (l : L) (rep : Bool) (ev : Event) {s t : State DetExt}
    (hSame : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ tr₁ u, XflFires tr₁ x.2 u → ∀ tr₂ v, XflFires tr₂ y.2 v →
      tr₁ = tr₂)
    (hC : ∀ tr, FlConfTr aag l rep ev tr s t) :
    ∀ a ∈ ((fl4CallKernel rep ev : SMonad DetExt Unit) s).1, ∀ b ∈ ((fl4CallKernel rep ev : SMonad DetExt Unit) t).1,
      KernOutX aag l a.2 b.2 := by
  intro a ha b hb
  obtain ⟨x, hx, tr₁, u, hu, ha'⟩ := xfl_callKernel_split rep ev ha
  obtain ⟨y, hy, tr₂, v, hv, hb'⟩ := xfl_callKernel_split rep ev hb
  obtain rfl := hSame x hx y hy tr₁ u hu tr₂ v hv
  exact hC tr₁ x hx y hy u v hu hv a ha' b hb'

/-- Unpack `outerS3`-style `⦃ ⦄` into a concrete result. -/
theorem outOf_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) : ∃ r, m = ok r ∧ P r :=
  by revert h; cases m <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

/-- **The `VF` step is the plain step** on `NR` states under `virtKind = .none`, for the events that are not system calls. -/
theorem out_plain_ev (hvk : Fl4Spec.virtKind = .none) (ev : Event) (hne : ∀ c, ev ≠ .syscallEvent c)
    (on rc : ObjRef → Bool) {σ σ' : State Unit} (hs : Fl4Proofs.P3.VirtR7e.NR σ) :
    ((), σ') ∈ (fl4CallKernelVF (Z := Unit) on rc true ev σ).1 ↔ ((), σ') ∈ (fl4CallKernel (Z := Unit) true ev σ).1 := by
  rw [Fl4Proofs.P3.VirtF13.fl4CallKernelVF_eqNR8 hvk on rc true ev hs (fun c h => absurd h (hne c))]

end

end Fl4Proofs.P4
