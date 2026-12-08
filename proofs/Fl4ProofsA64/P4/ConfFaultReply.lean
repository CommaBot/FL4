/-
P4 (DESIGN.md §9), confidentiality **C3d pass 2, the Reply invocation, fault arm** (`doReplyTransfer sender reply grant` where the caller `d` is
blocked on the Reply object with a fault `f`; l4v `do_reply_transfer_reads_respects`, the `handle_fault_reply` branch).

After `replyRemove` (the caller has no scheduling context and the Reply object is on no stack: `replyUnlinkTcb` alone, as in `ConfReplyXfer`), the
spec reads the **sender's** message (`getMessageInfo`, `lookupIpcBuffer false`, `getMrs`: registers and, with an IPC buffer, its words), hands it to
`handleFaultReply f d label mrs`, which for the unknown-syscall / user-exception / timeout faults writes the sanitised words into the caller's
registers (`sanitiseRegister`, the caller's VCPU link selects the guest rule), clears the caller's fault and sets it to `restart` or `inactive`.
Everything written is a function of the caller's old TCB (its VCPU link), the sender's TCB and the sender's buffer words, so in two related runs the
same TCB is written when the caller is observed (`frObj`). The sender is readable, its buffer is readable (`FaultReplyHead.sender`: the buffer half of
`BufRead`), the caller's TCB is equal when observed.

**Scope preconditions ([S], fields of `FaultReplyHead`)**: `unbound` (no stack holds `r`: `valid_replies`), `dcur` (the caller is not current), the
sender is not the caller, the sender's buffer words are aligned. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfReplyTop
import Fl4ProofsA64.P4.ConfExtraTransfer
import Fl4ProofsA64.P3.EpFaultReplyA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-! ### `handleFaultReply` as a function of the caller's TCB -/

/-- The writes of a fault reply: each register of `rl` with the sanitised message word. -/
def frPairs (g : Bool) (rl : List Register) (V : List Word) : List (Register × Word) :=
  (rl.zip V).map fun p => (p.1, Fl4SpecA64.sanitiseRegister g p.1 p.2)

/-- Whether to restart, and the caller's TCB after the register writes. -/
def faultTcb : Fault → Bool → Tcb → Data → List Word → Bool × Tcb
  | .capFault _ _ _, _, x, _, _ => (true, x)
  | .unknownSyscallException _, g, x, lab, V => (decide (lab = 0), faultRegsA x (frPairs g syscallMessage V))
  | .userException _ _, g, x, lab, V => (decide (lab = 0), faultRegsA x (frPairs g exceptionMessage V))
  | .timeout _, g, x, lab, V => (decide (lab = 0), faultRegsA x (frPairs g timeoutMessage V))
  | .archFault _, _, x, _, _ => (true, x)

theorem zipWithMx_setReg_san (b : Bool) : ∀ (rl : List Register) (V : List Word) (u : UserContext),
    Fl4Spec.NonDet.zipWithMx (fun r v => setRegister r <| Fl4SpecA64.sanitiseRegister b r v) rl V u =
      ({((), faultUcA u (frPairs b rl V))}, False)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | r :: rl, v :: V, u => by
    unfold Fl4Spec.NonDet.zipWithMx
    rw [nd_bind_one' (show setRegister r (Fl4SpecA64.sanitiseRegister b r v) u =
      ({((), setRegUc u r (Fl4SpecA64.sanitiseRegister b r v))}, False) from rfl), zipWithMx_setReg_san b rl V]
    rfl

theorem hfr_reg_san {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (rl : List Register) (V : List Word)
    (label : Data) :
    (do
      let g ← archGetSanitiseRegisterInfo t
      asUser (Z := Unit) t <| Fl4Spec.NonDet.zipWithMx
        (fun r v => setRegister r <| Fl4SpecA64.sanitiseRegister g r v) rl V
      return decide (label = 0) : SMonad Unit Bool) σ =
      ({(decide (label = 0), updK σ t (.tcb (faultRegsA x (frPairs (decide (x.tcbArch.tcbVcpu ≠ none)) rl V))))}, False) := by
  have hg : archGetSanitiseRegisterInfo (Z := Unit) t σ = ({(decide (x.tcbArch.tcbVcpu ≠ none), σ)}, False) := by
    unfold archGetSanitiseRegisterInfo
    rw [nd_bind_singleA (show archThreadGet (Z := Unit) ArchTcb.tcbVcpu t σ = ({(x.tcbArch.tcbVcpu, σ)}, False) by
      unfold archThreadGet
      rw [nd_bind_singleA (getTcb_oneA hk)]
      rfl)]
    rfl
  rw [nd_bind_singleA hg, nd_bind_one (asUser_writeA hk (zipWithMx_setReg_san _ rl V _)), faultRegsA_eq]
  rfl

theorem handleFaultReply_out {σ : State Unit} {d : ObjRef} {x : Tcb} (hk : σ.kheap d = some (.tcb x)) (f : Fault) (lab : Data)
    (V : List Word) :
    handleFaultReply (Z := Unit) f d lab V σ =
      ({((faultTcb f (decide (x.tcbArch.tcbVcpu ≠ none)) x lab V).1,
        updK σ d (.tcb (faultTcb f (decide (x.tcbArch.tcbVcpu ≠ none)) x lab V).2))}, False) := by
  cases f with
  | capFault c rp lf => simp only [handleFaultReply, faultTcb]; rw [updK_selfA hk]; rfl
  | unknownSyscallException n => exact hfr_reg_san hk syscallMessage V lab
  | userException e c => exact hfr_reg_san hk exceptionMessage V lab
  | timeout b => exact hfr_reg_san hk timeoutMessage V lab
  | archFault af => simp only [handleFaultReply, faultTcb, handleArchFaultReply]; rw [updK_selfA hk]; rfl

end

end Fl4ProofsA64.P4
