/-
P4 (DESIGN.md §9), X2 W4, x86: **the shape of an arch decode** (`archDecode_kind`): the l4v arch decoder (`archDecodeInvocation`) of a capability returns the
invocation family of its kind (page-table cap → `invokePageTable`, …, and no normal outcome for the PML4, TDX, VCPU and EPT caps). The arch assembly needs it
to pick S2f's `*_decode_perform` arm for the decoded invocation. By the `OkP` combinators (`AcShellArmsS3b`) over the decoders' `bind`/`ite`/`match` structure.
No premises.
-/
import Fl4Proofs.P4.AcArmRestTcb

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- The invocation family of an arch cap's decoder. -/
def ArchKind : ArchCap → ArchInvocation → Prop
  | .pageTableCap .., i => ∃ j, i = .invokePageTable j
  | .pageDirectoryCap .., i => ∃ j, i = .invokePageDirectory j
  | .pdPointerTableCap .., i => ∃ j, i = .invokePDPT j
  | .pageCap .., i => ∃ j, i = .invokePage j
  | .asidControlCap, i => ∃ j, i = .invokeASIDControl j
  | .asidPoolCap .., i => ∃ j, i = .invokeASIDPool j
  | .ioPortCap .., i => ∃ j, i = .invokeIOPort j
  | .ioPortControlCap, i => ∃ j, i = .invokeIOPortControl j
  | _, _ => False

theorem OkP.throw {α : Type} {P : α → Prop} (e : SyscallError) : OkP P (NonDetE.throwError e : SEMonad Unit α) :=
  fun σ x hx a ha => by
    have : x = (Except.error e, σ) := hx
    rw [this] at ha; cases ha

theorem OkP.fail {α : Type} {P : α → Prop} : OkP P (NonDetE.liftE NonDet.fail : SEMonad Unit α) :=
  fun σ x hx a ha => by
    obtain ⟨b, s', hb, -⟩ := liftE_mem hx
    exact absurd hb (by simp [NonDet.fail])

macro "okp" : tactic => `(tactic| repeat' (first
  | exact OkP.returnOk _ ⟨_, rfl⟩
  | exact OkP.throw _
  | exact OkP.fail
  | simp only [letFun]
  | refine OkP.ite' ?_ ?_
  | refine OkP.bind (fun _ => ?_)
  | split
  | rintro ⟨_, _⟩))

theorem archDecode_kind (cap : ArchCap) (label : Data) (args : List Data) (xs : CapRef) (cte : CslotPtr)
    (ex : List (Cap × CslotPtr)) : OkP (ArchKind cap) (archDecodeInvocation label args xs cte cap ex : SEMonad Unit _) := by
  cases cap
  all_goals first
    | (unfold archDecodeInvocation; (try unfold decodePortInvocation); (try unfold decodeIoportControlInvocation); okp)
    | skip

end

end Fl4Proofs.P4
