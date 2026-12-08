/-
P4 (DESIGN.md §9), confidentiality **C3a, the message transfer: the register slice** (l4v `do_ipc_transfer_reads_respects`,
`copy_mrs_reads_respects`).

Covered: `doIpcTransfer snd ep badge grant rcv` for a sender without a fault, a receiver **without an IPC buffer**, and no extra
capabilities to look up (`grant = false`, or the sender has none): a short message. The transfer copies the sender's message
registers into the receiver, writes the message info and the badge: **one TCB write, the receiver's**. The sender is read (its
registers, message info): it is the subject's own thread (`hsnd : aag.canRead snd`), so in two related states it is the same.
The receiver is observed (then its TCB is equal and the same TCB is written) or not (then the TCBs may differ, nobody reads them).

Not covered (next slices of C3a): IPC buffers (memory writes at the receiver's buffer: they need the policy edge from a thread to
its buffer's label, `auth_ipc_buffers`), extra capabilities (`transfer_caps`: CDT and CNode writes, within one label by
`PolicyWfNI.grant_same`), the fault transfer (`set_mrs`, `make_fault_msg`).

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvGenLemmas
import Fl4ProofsA64.P4.ConfWait
import Fl4ProofsA64.P3.EpXferA
import Fl4ProofsA64.P3.EpCopyMrsA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- The receiver's TCB after a register transfer from the sender's TCB `xs`: the sender's message registers, the message info
(length, label) and the badge. -/
def xferTcb (xs xr : Tcb) (badge : Badge) : Tcb :=
  let mi := dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)
  let xc := copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take (unat mi.miLength))
  setReg (setReg xc msg_info_register (messageInfoToData
    ⟨min mi.miLength (natToLen ((msg_registers.take (unat mi.miLength)).length + ([] : List Word).length)), 0, 0, mi.miLabel⟩))
    badge_register badge

/-- The register slice: sender and receiver are different TCBs, the sender has no fault, the receiver no IPC buffer, and no extra
capabilities are looked up. -/
def TransferRegsPre (snd rcv : ObjRef) (grant : Bool) (σ : State Z) : Prop :=
  snd ≠ rcv ∧ ∃ xs xr, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ xs.tcbFault = none ∧
    ipcBufOfA true xr = none ∧
    (grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)

/-- The one outcome of the register transfer. -/
theorem doIpcTransfer_regs_eq {σ : State Z} {snd rcv : ObjRef} (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (h : TransferRegsPre snd rcv grant σ) :
    ∃ xs xr, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧
      doIpcTransfer (Z := Z) snd ep badge grant rcv σ = ({((), updK σ rcv (.tcb (xferTcb xs xr badge)))}, False) := by
  obtain ⟨hne, xs, xr, hks, hkr, hf, hnb, hcaps⟩ := h
  refine ⟨xs, xr, hks, hkr, ?_⟩
  have hcopy := copyMrs_noRecvBufAD (σ := σ) hne hks hkr (ipcBufOfA false xs)
    (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength
  have hkc : (updK σ rcv (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs
      (msg_registers.take (unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength))))).kheap rcv =
      some (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs
        (msg_registers.take (unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength)))) := by
    rw [updK_kheap, Function.update_self]
  have := doIpcTransfer_xferAD (σ := σ) (snd := snd) (rcv := rcv) hks hkr hf ep badge grant hcaps
    (by rw [hnb]; exact hcopy) hkc (fun rb h => by rw [hnb] at h; cases h)
  rw [this]
  simp only [updK, Function.update_idem]
  rfl

/-- The receiver's new TCB as a function of the state. -/
def xferObj (snd rcv : ObjRef) (badge : Badge) (s : State Z) : KernelObject :=
  .tcb (xferTcb (Option.getD (tcbOf s snd) default) (Option.getD (tcbOf s rcv) default) badge)

/-- **`reads_respects` of the register transfer** (l4v `do_ipc_transfer_reads_respects`, short message). `hsnd`: the sender is the
subject's own thread. -/
theorem doIpcTransfer_regs_reads_respects (aag : PASA L) (l : L) (snd rcv : ObjRef) (ep : Option ObjRef) (badge : Badge)
    (grant : Bool) (hsnd : aag.canRead snd) :
    ReadsRespects aag l (TransferRegsPre snd rcv grant) (doIpcTransfer snd ep badge grant rcv : SMonad Z Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun s => updK s rcv (xferObj snd rcv badge s)) (fun s hs => ?_)
    (fun s t hI hA _ _ => writeStep_equiv aag l rcv (xferObj snd rcv badge) (fun s => NonArch.tcb _)
      (fun s t hI hA hobs => ?_) s t hI hA)
  · obtain ⟨xs, xr, hks, hkr, he⟩ := doIpcTransfer_regs_eq ep badge grant hs
    rw [he]
    have : xferObj snd rcv badge s = .tcb (xferTcb xs xr badge) := by
      unfold xferObj tcbOf; rw [hks, hkr]; rfl
    rw [this]
  · have e1 := kheap_eq_of_obs hI hA (Or.inl hsnd : aag.canRead snd ∨ aag.canAffect l snd)
    have e2 := kheap_eq_of_obs hI hA hobs
    unfold xferObj tcbOf
    rw [e1, e2]

end

end Fl4ProofsA64.P4
