/-
P3 (line mmuAD, Stage 3): **coverage of the selected-cap dispatcher**. `SelectedVmDecoder` holds at every native cap
(only `Vcpu` and `Ept` caps are outside it, and neither is native), so with `dispatchReached`'s VM-side split every
reached cap has its decoder post (`VDispReachAt`).

No premise beyond those of `dispatchKnownSelected` and `dispatchReached`. New file; no existing statement changed.
-/
import Fl4Proofs.P3.VmEntryS3Selected
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core Vs Notif Endp Ipc Sched P1

noncomputable section

/-- Every native cap, at every label and phase, is one of `dispatchKnownSelected`'s routes. -/
theorem selectedVmDecoder_of_native (fp : Bool) (lbl : U64) {c : capability.Cap} (h : NativeCap c) :
    SelectedVmDecoder fp lbl c := by
  cases c <;> first | trivial | exact h | exact h.elim

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {A : Type} {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {MR : A → Fl4Spec.MachineState → Prop}

/-- The selected-cap dispatcher's reach covers the native decoder branches left by `dispatchReached`. -/
theorem VDispReachAtFor.native_of_selected {on rc : Fl4Spec.ObjRef → Bool} {Z : XSets} {s : S} {a : A}
    {σ : Fl4Spec.State Unit} {ct : U64} {call blk don fp : Bool} {cptr : U64}
    (h : VDispReachAtFor (L := L) arI AR MR (SelectedVmDecoder fp) on rc Z s a σ ct call blk don fp cptr) :
    VDispReachNativeAt (L := L) arI AR MR on rc Z s a σ ct call blk don fp cptr := by
  intro info mi buf buffer r2 er args hinfo hmi hbuf hbufS hr2 her hmrs sl c ex exs hsl hc hcs hlook hr he hN
  exact h info mi buf buffer r2 er args hinfo hmi hbuf hbufS hr2 her hmrs sl c ex exs hsl hc hcs hlook hr he
    (selectedVmDecoder_of_native fp info.label hN.1)

end
end Fl4Proofs.P3
