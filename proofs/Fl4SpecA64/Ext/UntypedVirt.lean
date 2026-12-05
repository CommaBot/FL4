/-
FL4 difference (Fl4SpecA64/PORTING.md, "Untyped retype without virtualization"): **the untyped decode's
virtualization check**.

FL4's `untyped::decode` (`crates/fl4-core/src/untyped.rs`, AArch64) answers `InvalidArgument 0` to a retype into
`ArmVcpu` (12) or `ArmStage2VSpace` (13) when `Arch::virtualization()` is 0 (AArch64 without EL2). The check follows
the label, length and extra-cap checks and precedes every other argument check. seL4 and l4v decide this at build time
(`CONFIG_ARM_HYPERVISOR_SUPPORT`), so `decode_untyped_invocation` has no such arm.

* `fl4A64Virt`: whether virtualization is available (an opaque platform value, as `fl4A64Platform`).
* `fl4DecodeUntypedInvocationVirt`: the check, then `fl4DecodeUntypedInvocation` (`Ext/TcbSize`).
* Conservativity: `fl4DecodeUntypedInvocationVirt_virt` (with virtualization it is `fl4DecodeUntypedInvocation`) and
  `fl4DecodeUntypedInvocationVirt_other` (so it is for every other request).
-/
import Fl4SpecA64.Ext.TcbSize

namespace Fl4SpecA64

open Fl4Spec

noncomputable section
open Classical

/-- FL4: whether virtualization is available (`Arch::virtualization() != 0`). -/
opaque fl4A64Virt : Bool

/-- FL4: the requests `untyped::decode` refuses for lack of virtualization: a well-formed `Retype` message (label,
six arguments, an extra cap) asking for `ArmVcpu` (12) or `ArmStage2VSpace` (13). -/
def fl4UntypedVirtRefused (label : Data) (args : List Data) (excaps : List Cap) : Prop :=
  fl4A64Virt = false ∧ genInvocationType label = .untypedRetype ∧ 6 ≤ args.length ∧ excaps.length ≠ 0 ∧
    (dataToNat (the args[0]?) = 12 ∨ dataToNat (the args[0]?) = 13)

section
variable {Z : Type} [StateExt Z]

/-- **FL4's untyped decode** with its virtualization check. -/
def fl4DecodeUntypedInvocationVirt (label : Data) (args : List Data) (slot : CslotPtr) (cap : Cap)
    (excaps : List Cap) : SEMonad Z UntypedInvocation :=
  if fl4UntypedVirtRefused label args excaps then NonDetE.throwError (.invalidArgument 0)
  else fl4DecodeUntypedInvocation label args slot cap excaps

set_option linter.unusedSectionVars false in
/-- A refused request. -/
theorem fl4DecodeUntypedInvocationVirt_refused {label : Data} {args : List Data} {excaps : List Cap}
    (h : fl4UntypedVirtRefused label args excaps) (slot : CslotPtr) (cap : Cap) :
    fl4DecodeUntypedInvocationVirt (Z := Z) label args slot cap excaps =
      NonDetE.throwError (.invalidArgument 0) :=
  ite_eq_left h

set_option linter.unusedSectionVars false in
/-- Every request not refused decodes as without the check. -/
theorem fl4DecodeUntypedInvocationVirt_other {label : Data} {args : List Data} {excaps : List Cap}
    (h : ¬ fl4UntypedVirtRefused label args excaps) (slot : CslotPtr) (cap : Cap) :
    fl4DecodeUntypedInvocationVirt (Z := Z) label args slot cap excaps =
      fl4DecodeUntypedInvocation label args slot cap excaps :=
  ite_eq_right h

/-- **Conservativity**: with virtualization the check does nothing. -/
theorem fl4DecodeUntypedInvocationVirt_virt (h : fl4A64Virt = true) :
    fl4DecodeUntypedInvocationVirt (Z := Z) = fl4DecodeUntypedInvocation := by
  funext label args slot cap excaps
  exact fl4DecodeUntypedInvocationVirt_other
    (fun hr : fl4UntypedVirtRefused label args excaps => Bool.noConfusion (h.symm.trans hr.1)) slot cap

end

end

end Fl4SpecA64
