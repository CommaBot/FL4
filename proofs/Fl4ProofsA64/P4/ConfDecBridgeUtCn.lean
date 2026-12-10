/-
P4 (DESIGN.md §9), confidentiality **C8-A2b B1: decode → precondition bridge for the architecture retype** (`archRtPre_of_decode`, `topPre4_archRetype`, with and without the reset).
The other untyped / CNode bridges of C7-A2 are `rstPre_of_decode` + `topPre4_reset` (reset retype) and `topPre4_cancelBadged` (badged-send cancel).

Premises of the decode: the invoked slot and the extra caps are the subject's, `PasRefined`. Further: `hv` [S] (no current VCPU); only with a reset, `K` and `UtGeom` [P] of the held untyped cap.
-/
import Fl4ProofsA64.P4.ConfWitUntypedResetTop
import Fl4ProofsA64.P4.ConfInvUntypedArch

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- **`ArchRtPre` from the decode.** -/
theorem archRtPre_of_decode (aag : PASA L) {K : State DetExt → Prop} {σ s' : State DetExt} (hp : PasRefined aag σ) (hv : σ.archState.armCurrentVcpu = none)
    {label : Data} {args : List Data} {slot src : CslotPtr} {cap : Cap} {excaps : List Cap} (hslot : aag.objAbs slot.1 = aag.subject)
    (hex : ∀ c ∈ excaps, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState σ ptr = some c) {r dev : Bool} {b rb : ObjRef} {sz : Nat} {nt : ApiObjectType} {slots : List CslotPtr}
    (hr : r = true → K σ ∧ ∃ d base z f, capsOfState σ slot = some (.untypedCap d base z f) ∧ UtGeom base z)
    (h : (Except.ok (.retype src r b rb nt sz slots dev), s') ∈ ((decodeUntypedInvocation label args slot cap excaps : SEMonad DetExt UntypedInvocation) σ).1) :
    ArchRtPre aag K (.invokeUntyped (.retype src r b rb nt sz slots dev)) σ := by
  refine ⟨utOk_of_decode aag hp hslot hex h, hp, hv, fun e => ?_⟩
  obtain ⟨hK, d, base, z, f, hc, hg⟩ := hr e
  exact rstPre_of_decode aag hp hK hslot hex hc hg h

/-- **The architecture retype's `TopPre4`** from its precondition, at the `W` of `handleInvocation_rr6` (`rr7` takes `W := Wc7 aag l W`). -/
theorem topPre4_archRetype (aag : PASA L) {K : State DetExt → Prop} {W : Invocation → State DetExt → Prop} {block call canDonate : Bool} {σ : State DetExt}
    {src : CslotPtr} {r dev : Bool} {base rb : ObjRef} {nt : ApiObjectType} {sz : Nat} {slots : List CslotPtr} (ha : ∃ a, nt = .archObject a)
    (h : ArchRtPre aag K (.invokeUntyped (.retype src r base rb nt sz slots dev)) σ) :
    TopPre4 aag K (Wrst aag K (Warch aag K W)) block call canDonate (.invokeUntyped (.retype src r base rb nt sz slots dev)) σ := by
  obtain ⟨a, rfl⟩ := ha
  have nr : ¬ IsRst (.invokeUntyped (.retype src r base rb (.archObject a) sz slots dev)) := fun c => c.2 a rfl
  exact ⟨fun c => absurd rfl (c.2 a), fun _ => ⟨fun c => absurd c nr, fun _ => ⟨fun _ => h, fun hn => absurd ⟨a, rfl⟩ hn⟩⟩⟩

end

end Fl4ProofsA64.P4
