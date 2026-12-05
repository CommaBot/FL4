/-
FL4's reply to a fault (`faults.rs:handle_fault_reply`, AArch64). It differs from the ported
`Ipc_A.handle_fault_reply` in two points (PORTING.md, "Fault reply"):

* the register order of a `Timeout` reply is seL4 C's (`TIMEOUT_REPLY_MESSAGE`), not `X0 .. X30` in order;
* a VCPU-bound caller's `SPSR_EL1` is sanitised with `sanitise_vcpu_spsr` (`regs.rs:sanitise_for_tcb`).

The long-form `UnknownSyscall` reply of FL4's trapped syscalls (`TRAP_FULL_LENGTH`) is not modelled
(DESIGN.md §9, [S]).
-/
import Fl4SpecA64.Ipc

namespace Fl4SpecA64

open Fl4Spec

noncomputable section
open Classical

/-- FL4's guest mask and illegal-mode fallback from AArch64 `regs.rs`. -/
def fl4SanitiseRegister (guest : Bool) (r : Register) (v : Word) : Word :=
  match r with
  | .spsrEl1 =>
    if guest then
      let mode := v &&& 0x1f
      (v &&& 0x00000000f3f01fc0) |||
        (if mode = 0 ∨ mode = 4 ∨ mode = 5 then mode else 5)
    else sanitiseRegister false r v
  | _ => v

theorem fl4SanitiseRegister_native (r : Register) (v : Word) :
    fl4SanitiseRegister false r v = sanitiseRegister false r v := by
  cases r <;> rfl

theorem fl4SanitiseRegister_guest_agrees (v : Word)
    (hmode : v &&& 0x1f = 0 ∨ v &&& 0x1f = 4 ∨ v &&& 0x1f = 5)
    (hbits : (v &&& 0x00000000f3f01fc0) ||| (v &&& 0x1f) = v) :
    fl4SanitiseRegister true .spsrEl1 v = sanitiseRegister true .spsrEl1 v := by
  simp only [fl4SanitiseRegister, sanitiseRegister, if_true, true_and, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rw [if_pos hmode, if_pos hmode]
  exact hbits

/-- FL4's `TIMEOUT_REPLY_MESSAGE` (seL4 C's order). -/
def fl4TimeoutMessage : List Register :=
  [.faultIP, .spEl0, .spsrEl1, .x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x16, .x17, .x18, .x29, .x30,
    .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28]

variable {Z : Type} [StateExt Z]

/-- `faults.rs:handle_fault_reply`: whether the thread should be restarted. -/
def fl4HandleFaultReply : Fault → ObjRef → Data → List Data → SMonad Z Bool
  | .capFault _cptr _rp _lf, _thread, _x, _y => return true
  | .unknownSyscallException _n, thread, label, msg => do
    let t ← archGetSanitiseRegisterInfo thread
    asUser thread <| NonDet.zipWithMx
      (fun r v => setRegister r <| fl4SanitiseRegister t r v)
      syscallMessage msg
    return decide (label = 0)
  | .userException _exception _code, thread, label, msg => do
    let t ← archGetSanitiseRegisterInfo thread
    asUser thread <| NonDet.zipWithMx
      (fun r v => setRegister r <| fl4SanitiseRegister t r v)
      exceptionMessage msg
    return decide (label = 0)
  | .timeout _badge, thread, label, msg => do
    let t ← archGetSanitiseRegisterInfo thread
    asUser thread <| NonDet.zipWithMx
      (fun r v => setRegister r <| fl4SanitiseRegister t r v)
      fl4TimeoutMessage msg
    return decide (label = 0)
  | .archFault af, thread, label, msg => handleArchFaultReply af thread label msg

end

end Fl4SpecA64
