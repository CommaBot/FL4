/-
P4 (DESIGN.md §9), confidentiality **C6-4c3: `handleInvocation` with the untyped retype arm** (`ConfHandleInv` is not edited).

`handleInvocation_rr` takes the premise `W` of the arms it does not cover. `Wut aag K W` is `W` with the covered untyped retypes' own precondition at `invokeUntyped` (`TopPre3`'s untyped half); `wut_hW` discharges its
`PerfArm` obligation by `perf_untyped`, so `handleInvocation_rr3` is `handleInvocation_rr` at `W := Wut aag K W`, with no copied proof. For an untyped `oper`, `FinPre.pre2` (`TopPre2 .. (Wut ..)`) is `TopPre3`
(`topPre2_wut`), and `wut_of_decode` builds it from the decode (`topPre3_untyped`: `PasRefined`, `K`, the held untyped cap's slot). No new premise beyond those of `ConfInvTopFull3` and `handleInvocation_rr`.
-/
import Fl4ProofsA64.P4.ConfHandleInv
import Fl4ProofsA64.P4.ConfInvTopFull3

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- `W` with the untyped retype's precondition at `invokeUntyped`. -/
def Wut (aag : PASA L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) : Invocation → State DetExt → Prop
  | .invokeUntyped i => fun s => (UtCov i → UtOk aag i ∧ PasRefined aag s ∧ K s) ∧ (¬ UtCov i → W (.invokeUntyped i) s)
  | inv => W inv

/-- The arm precondition of `performInvocation_rr2` at `Wut` is `TopPre3`. -/
theorem topPre2_wut (aag : PASA L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) (block call canDonate : Bool) (inv : Invocation) :
    TopPre2 aag K (Wut aag K W) block call canDonate inv = TopPre3 aag K W block call canDonate inv := by
  cases inv <;> first | rfl | (rename_i j; cases j <;> rfl)

theorem wut_hW (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (W : Invocation → State DetExt → Prop) (block call canDonate : Bool)
    (hW : ∀ inv, ¬ TopCov3 aag inv → PerfArm aag l (W inv) (performInvocation block call canDonate inv)) :
    ∀ inv, ¬ TopCov2 aag inv → PerfArm aag l (Wut aag K W inv) (performInvocation block call canDonate inv) := by
  intro inv hn
  cases inv with
  | invokeUntyped i => exact perf_untyped aag l ctx block call canDonate i (W (.invokeUntyped i)) (fun h => hW _ h)
  | _ => exact hW _ hn

/-- **`handleInvocation` respects the equivalence, with the untyped retype arm** (`handleInvocation_rr` at `W := Wut aag K W`). -/
theorem handleInvocation_rr3 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (W : Invocation → State DetExt → Prop)
    (blocking calling canDonate firstPhase : Bool) (cptr : CapRef)
    (hW : ∀ inv, ¬ TopCov3 aag inv → PerfArm aag l (W inv) (performInvocation blocking calling canDonate inv)) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hR : DecRel aag s.curThread cptr s t)
    (hs : HiTop aag K (Wut aag K W) blocking calling canDonate firstPhase cptr s) (ht : HiTop aag K (Wut aag K W) blocking calling canDonate firstPhase cptr t) :
    ∀ x ∈ ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s).1,
      ∀ y ∈ ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) t).1,
        x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  handleInvocation_rr aag l ctx c (Wut aag K W) blocking calling canDonate firstPhase cptr (wut_hW aag l ctx W blocking calling canDonate hW) hI hA hR hs ht

/-- **The untyped arm's `Wut` precondition from the decode** (so `FinPre.pre2` of a decoded retype). -/
theorem wut_of_decode (aag : PASA L) {K : State DetExt → Prop} {W : Invocation → State DetExt → Prop} {σ : State DetExt} (hp : PasRefined aag σ) (hK : K σ)
    {label : Data} {args : List Data} {slot : CslotPtr} {cap : Cap} {excaps : List Cap} (hslot : aag.objAbs slot.1 = aag.subject)
    (hex : ∀ c ∈ excaps, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState σ ptr = some c) {i : UntypedInvocation} {s' : State DetExt}
    (h : (Except.ok i, s') ∈ ((decodeUntypedInvocation label args slot cap excaps : SEMonad DetExt UntypedInvocation) σ).1)
    (hW : ¬ UtCov i → W (.invokeUntyped i) σ) : Wut aag K W (.invokeUntyped i) σ :=
  topPre3_untyped (block := false) (call := false) (canDonate := false) aag hp hK hslot hex h hW

end

end Fl4ProofsA64.P4
