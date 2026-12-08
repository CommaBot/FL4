/-
P4 (DESIGN.md §9), confidentiality **C6-4c `performInvocation`: the `invokeUntyped` retype arm** (non-architecture type, no reset), layered on `ConfInvTopFull` (the C4 frozen files are not edited).

`retypeBody_rr` (`ConfInvUntyped`) is wired into `performInvocation`: `invokeUntyped (.retype .. false ..)` is `whenE false (reset)` (a no-op) then the `retypeBody` block, then `returnOk []`. The covered invocations are
`UtCov` (no reset, a non-architecture type); the others stay `[W] hW` (the reset needs `deleteObjects` / preemption, architecture objects are C6). Static premises `UtOk`: the source slot and every destination slot are
observed, the destinations carry the source's label; the CDT labels come from `PasRefined` and `PolicyWfNI` (`CdtLab.ofPas`). `TopCov3` / `TopPre3` / `performInvocation_rr3` override only `invokeUntyped`; every other
arm is `performInvocation_rr2`. No new premise beyond the above, no `sorry`.
-/
import Fl4ProofsA64.P4.ConfInvTopFull
import Fl4ProofsA64.P4.ConfInvUntyped

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- The untyped invocations with a proved arm: no reset, a non-architecture type. -/
def UtCov : UntypedInvocation → Prop
  | .retype _ reset _ _ nt _ _ _ => reset = false ∧ ∀ a, nt ≠ .archObject a

/-- The static premises of a covered retype. -/
def UtOk (aag : PASA L) : UntypedInvocation → Prop
  | .retype src _ _ _ _ _ slots _ => aag.canRead src.1 ∧ ∀ d ∈ slots, aag.canRead d.1 ∧ aag.objAbs src.1 = aag.objAbs d.1

/-- `TopCov2` with the untyped arm. -/
def TopCov3 (aag : PASA L) : Invocation → Prop
  | .invokeUntyped i => UtCov i
  | inv => TopCov2 aag inv

/-- `TopPre2` with the untyped arm (`W` for the uncovered retypes). -/
def TopPre3 (aag : PASA L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) (block call canDonate : Bool) : Invocation → State DetExt → Prop
  | .invokeUntyped i => fun s => (UtCov i → UtOk aag i ∧ PasRefined aag s ∧ K s) ∧ (¬ UtCov i → W (.invokeUntyped i) s)
  | inv => TopPre2 aag K W block call canDonate inv

theorem whenE_false {ε : Type} {P : Prop} [Decidable P] (hp : ¬ P) {m : NonDetE (State DetExt) ε Unit} {s : State DetExt} {y : Except ε Unit × State DetExt}
    (h : y ∈ ((NonDetE.whenE P m : NonDetE (State DetExt) ε Unit) s).1) : y = (Except.ok (), s) := by
  unfold NonDetE.whenE at h
  rw [if_neg hp] at h
  exact returnOkE_mem h

/-- **A retype without reset respects the equivalence** (`invokeUntyped` is `whenE false` then the `retypeBody` block). -/
theorem invokeUntyped_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {srcSlot : CslotPtr}
    {base retypeBase : ObjRef} {nt : ApiObjectType} {objSz : Nat} {slots : List CslotPtr} {isDevice : Bool} (hok : UtOk aag (.retype srcSlot false base retypeBase nt objSz slots isDevice))
    (cs : CdtLab aag s) (ct : CdtLab aag t) (hna : ∀ a, nt ≠ .archObject a) :
    ∀ x ∈ ((invokeUntyped (.retype srcSlot false base retypeBase nt objSz slots isDevice) : PMonad DetExt Unit) s).1,
      ∀ y ∈ ((invokeUntyped (.retype srcSlot false base retypeBase nt objSz slots isDevice) : PMonad DetExt Unit) t).1,
        x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  unfold invokeUntyped at hx hy
  have hf : ¬ ((false : Bool) = true) := by simp
  rcases bindE_mem hx with ⟨a, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
  · rcases bindE_mem hy with ⟨b, t1, g1, hy1⟩ | ⟨e', t1, g1, -⟩
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (whenE_false hf h1)
      obtain ⟨-, rfl⟩ := Prod.mk.inj (whenE_false hf g1)
      obtain ⟨a1, s', ha, ex⟩ := liftE_mem hx1
      obtain ⟨b1, t', hb, ey⟩ := liftE_mem hy1
      obtain ⟨hI', hA'⟩ := retypeBody_rr aag l hI hA hok.1 hok.2 cs ct hna (x := (a1, s')) (y := (b1, t')) ha hb
      rw [ex, ey]
      exact ⟨rfl, hI', hA'⟩
    · exact absurd (Prod.mk.inj (whenE_false hf g1)).1 (fun h => nomatch h)
  · exact absurd (Prod.mk.inj (whenE_false hf h1)).1 (fun h => nomatch h)

/-- **The `invokeUntyped` arm of `performInvocation`**: the covered retypes under `UtOk`, `PasRefined` and `K`; the rest under `W`. -/
theorem perf_untyped (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (block call canDonate : Bool) (i : UntypedInvocation)
    (W : State DetExt → Prop) (hW : ¬ UtCov i → PerfArm aag l W (performInvocation block call canDonate (.invokeUntyped i))) :
    PerfArm aag l (fun s => (UtCov i → UtOk aag i ∧ PasRefined aag s ∧ K s) ∧ (¬ UtCov i → W s)) (performInvocation block call canDonate (.invokeUntyped i)) := by
  by_cases hc : UtCov i
  · intro s t hI hA hs ht
    obtain ⟨src, reset, base, rb, nt, sz, slots, dev⟩ := i
    obtain ⟨hr, hna⟩ := hc
    subst hr
    obtain ⟨hok, ps, -⟩ := hs.1 ⟨rfl, hna⟩
    obtain ⟨-, pt, -⟩ := ht.1 ⟨rfl, hna⟩
    exact perfSeq_rr aag l (m := invokeUntyped (.retype src false base rb nt sz slots dev))
      (fun x hx y hy => invokeUntyped_rr aag l hI hA hok (CdtLab.ofPas ps ctx.wf) (CdtLab.ofPas pt ctx.wf) hna x hx y hy)
  · exact fun s t hI hA hs ht => hW hc s t hI hA (hs.2 hc) (ht.2 hc)

/-- **`performInvocation` respects the equivalence**, `performInvocation_rr2` with the untyped retype arm wired. -/
theorem performInvocation_rr3 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K)
    (W : Invocation → State DetExt → Prop) (block call canDonate : Bool)
    (hW : ∀ inv, ¬ TopCov3 aag inv → PerfArm aag l (W inv) (performInvocation block call canDonate inv)) :
    ∀ inv, PerfArm aag l (TopPre3 aag K W block call canDonate inv) (performInvocation block call canDonate inv) := by
  let W' : Invocation → State DetExt → Prop := fun inv => match inv with | .invokeUntyped _ => fun _ => False | inv => W inv
  have hW' : ∀ inv, ¬ TopCov2 aag inv → PerfArm aag l (W' inv) (performInvocation block call canDonate inv) := by
    intro inv hn
    cases inv with
    | invokeUntyped i => exact fun s t _ _ hs => hs.elim
    | _ => exact hW _ hn
  intro inv
  cases inv with
  | invokeUntyped i => exact perf_untyped aag l ctx block call canDonate i _ (fun h => hW _ h)
  | _ => exact perfArm_mono (by intro s h; first | exact h | (rename_i j; cases j <;> exact h)) (performInvocation_rr2 aag l ctx c W' block call canDonate hW' _)

end

end Fl4ProofsA64.P4
