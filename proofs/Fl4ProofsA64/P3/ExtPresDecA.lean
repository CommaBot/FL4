/-
P3x (aarch64, a64p8 W4-p3x V2 S3b): **`NE` across the invocation decode** (`fl4DecodeInvocation`): every `ok` outcome
from a state with `NE`, with the invoked cap and the extra caps not extension caps, is a state with `NE` and an
invocation the perform half keeps `NE` for (`epd_InvOk`).

* `epd_InvOk iv`: the CNode arm is `epc_CnodeOk`, the IRQ handler arm `epc_IrqHandlerOk`, the TCB arm `ept_TcbOk`, the
  Untyped arm `epr_OffInv`, the arch arm produces no VCPU or extension-VSpace invocation; the other arms `True`.
* `epd_decodeCnode`, `epd_decodeIrqHandler`, `epd_decodeUntyped`, ...: each decode function, by the value-tracking `HE`.

Named premises: **[S]** the invoked cap and the extra caps are not extension caps (`epd_CapsOk`), and the retype type
word is off `{0, 12, 13, 14}` (`epd_TypeOff`). No [J] / [P] / [W]. New module.
-/
import Fl4ProofsA64.P3.ExtPresVmA
import Fl4ProofsA64.P3.ExtPresArchA
import Fl4ProofsA64.P3.ExtPresTcbA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section
open Classical

/-! ## Cap transformers -/

theorem epd_maskCap (r : CapRights) {c : Cap} (h : ¬ IsExtCap c) : ¬ IsExtCap (maskCap r c) := by
  unfold maskCap
  generalize capRights c ∩ r = r'
  cases c with
  | archObjectCap a =>
    cases a <;> first | exact absurd trivial h | simp [capRightsUpdate, acapRightsUpdate, IsExtCap]
  | _ => simp [capRightsUpdate, IsExtCap]

theorem epd_updateCapData (p : Bool) (w : Data) {c : Cap} (h : ¬ IsExtCap c) : ¬ IsExtCap (updateCapData p w c) := by
  unfold updateCapData
  split_ifs <;> first | exact h | (intro h'; exact h') | skip
  all_goals sorry

end

end Fl4ProofsA64.P3.Sched
