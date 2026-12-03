/-
P1 (aarch64, gen 146): **one dispatcher top over the deletion-family decode arms, to `ArmQI ∧ TabKeepOrZero`**
(Architect ruling for gen 146, item 1), so A64-S1A consumes one top. No body is copied: every arm is the existing
per-arm `…_armQI` top.

* **`DecArmDelQ cap lbl`**: the `decode_invocation` arms that reach a deletion (`cdt.delete` / `cdt.revoke` /
  `cdt.delete_one`) and already have an `ArmQI ∧ TabKeepOrZero` top: TCB SetHighVSpace (MdbHiVsArm), SetSpace,
  SetIPCBuffer, Configure, SetEPTRoot, IRQ handler ClearIRQHandler, SetIRQHandler (MdbTcbArmQ), CNode Revoke / Delete
  (MdbCnDelArm), and (found by the item-2 check) TCB SetTimeoutEndpoint (MdbTmoArmQ).
* Top **`syscall.decode_invocation.del_armQI`**: post `ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s'` on
  every `DecArmDelQ` arm. The arm-specific inputs are taken in the `armLD7` form: `hSC` (every nonzero extra slot is
  covered by a held CNode cap, the ruled `SetIRQHandler` fact) gives SetEPTRoot's ruled `hXE` by MdbIrqH's
  `SlotCov.offs`; `hIq` the handler's IRQ below 5376 at Clear / Set.

Item 2 (gen-146 check, by the call graph of `proofs/Fl4CoreA64/Funs.lean`): the Signal (`notification.send_signal`),
Endpoint (`endpoint.send_ipc`) and Reply (`ipc.do_reply_transfer`) arms reach no deletion, nor do the untyped,
domain, SchedContext, SchedControl, VSpace / ASID, VCPU, EPT, IO-port, TDX and IRQ-control decoders. The only
deleting decoders are `tcb.decode`, `cnode.decode` and `interrupt.decode_irq_handler`. Inside `tcb.decode`, besides
the arms above, `tcb.decode_set_timeout_endpoint` (via `thread_control_caps`' `install_tcb_cap` into the timeout
slot) deletes: it had no `SysL` top (not in `DecArmLD10`); MdbTmoArmQ gives it `setTmo_armQI` and it is in
`DecArmDelQ`. `tcb.decode_set_sched_params` / `decode_set_priority` share `thread_control_sched`, whose fault-handler
`install_tcb_cap` is taken only when `SCHED_UPDATE_FAULT` is set (SetSchedParams; SetPriority / SetMCPriority pass
`SCHED_UPDATE_PRIO` / `SCHED_UPDATE_MCP` only); these arms have no `SysL` top and need the scheduler steps
(`set_priority`, `set_mcp`, `bind_tcb` / `unbind_tcb`), so they are not in `DecArmDelQ` (still owed).

(gen 147, Architect 09:13Z, ruling (a)) **Same-heap export**: **`syscall.decode_invocation.del_armQIAt`** post
MdbPoolA's `ArmQIAt` (the same facts at the decode's own `(H, OS)`); each is the body of the name without `At`, moved,
and that name is now its `ArmQIAt.toQI` projection (statement unchanged).

Named premises: none. Case facts: MdbDelIn's `DelIn`; MdbPoolN's ruled `PoolIdx` at the decode's state (`hPI`); the
class fact `FinKZ` (`hKZ`, MdbPoolDelR); `hSC` and `hIq` as in MdbIrqH's `armLD7`.
-/
import Fl4ProofsA64.P1.MdbCnDelArm
import Fl4ProofsA64.P1.MdbTmoArmQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The deletion-family arms of `decode_invocation`** (module docstring): TCB SetHighVSpace, SetSpace,
SetIPCBuffer, Configure, SetEPTRoot, SetTimeoutEndpoint; IRQ handler ClearIRQHandler, SetIRQHandler; CNode Revoke,
Delete. -/
def DecArmDelQ (cap : capability.Cap) (lbl : U64) : Prop :=
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetHighVSpace) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetSpace) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetIPCBuffer) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBConfigure) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetEPTRoot) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetTimeoutEndpoint) ∨
  (∃ irq, cap = .IrqHandler irq ∧ lbl = fl4_abi.label.IRQClearIRQHandler) ∨
  (∃ irq, cap = .IrqHandler irq ∧ lbl = fl4_abi.label.IRQSetIRQHandler) ∨
  (capFam cap = .cnode ∧ (lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete))

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.del_armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the body
moved here, `syscall.decode_invocation.del_armQI` its projection). -/
theorem syscall.decode_invocation.del_armQIAt (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (a : A) {lbl : U64} (hc : DecArmDelQ cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  rcases hc with ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ |
    ⟨t, rfl, hl⟩ | ⟨irq, rfl, hl⟩ | ⟨irq, rfl, hl⟩ | ⟨hf, hl⟩
  · exact syscall.decode_invocation.highVS_armQIAt hA I hKZ hPI D P B Y a hl len blk call don fp buf
  · exact syscall.decode_invocation.setSpace_armQIAt hA I hKZ hPI D P B Y a hl len blk call don fp buf
  · exact syscall.decode_invocation.setIpcBuf_armQIAt hA I hKZ hPI D P B Y a hl len blk call don fp buf
  · exact syscall.decode_invocation.configure_armQIAt hA I hKZ hPI D P B Y a hl len blk call don fp buf
  · exact syscall.decode_invocation.setEpt_armQIAt hA I hKZ hPI D P B Y hcap
      (fun x hx h0 => (SlotCov.offs P.heap B (hSC x hx h0)).2.1) a hl len blk call don fp buf
  · exact syscall.decode_invocation.setTmo_armQIAt hA I hKZ hPI D P B Y a hl len blk call don fp buf
  · exact syscall.decode_invocation.irqClear_armQIAt I hKZ hPI D P B Y a hl (hIq irq rfl (Or.inl hl)) len blk call
      don fp buf
  · exact syscall.decode_invocation.irqSet_armQIAt I hKZ hPI D P B Y a hl (hIq irq rfl (Or.inr hl)) hSC len blk call
      don fp buf
  · exact syscall.decode_invocation.cnodeRvDel_armQIAt I hKZ hPI D P B Y hcap hf a hl len blk call don fp buf

/-- **`decode_invocation` to `ArmQI ∧ TabKeepOrZero` on every deletion-family arm** (module docstring): one case per
arm, each the existing per-arm top (`highVS_armQI`, `setSpace_armQI`, `setIpcBuf_armQI`, `configure_armQI`,
`setEpt_armQI` with `hXE` from `hSC` by `SlotCov.offs`, `setTmo_armQI`, `irqClear_armQI`, `irqSet_armQI`,
`cnodeRvDel_armQI`). -/
theorem syscall.decode_invocation.del_armQI (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (a : A) {lbl : U64} (hc : DecArmDelQ cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.del_armQIAt hA I hKZ hPI D P B Y hcap a hc hIq hSC len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
