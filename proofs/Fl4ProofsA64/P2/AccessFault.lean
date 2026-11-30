/-
# P2 (AArch64): guarded-store lemmas for the fault-delivery callees of the fast paths

AArch64's own text (the AArch64 bodies of `set_fault`, `lookup_ipc_buffer` and `set_mrs_fault` differ from
x86_64's), generic over any `GRd gS st R` / `GWr gS st W` (as `P2/AccessSched.lean`), for `faultTailG`
(`P1/FastFault.lean`) on the VM-fault path and the other A64 fault paths:

* `FaultWr W t`: the seven fault words of `t` (`FAULT_TYPE` 3376, `FAULT_W0..2` 3384–3400, `LF_TYPE` 3408,
  `LF_W0..1` 3416–3424); `faults.set_fault.guard`: any fault, written there only;
* `obj.Ep.set_queue.guard` (the endpoint's `HEAD` and `TAIL_STATE` written), `obj.Ep.tail.guard`;
* `msg.lookup_ipc_buffer.guard`: the thread's `IPC_BUFFER` word and its buffer slot (two words) read;
* `msg.set_msg_info.guard`, `sporadic.sc_sporadic.guard`;
* `msg.set_mr.guard_reg`: a message register `i < N_MSG_REGISTERS` (AArch64: 4, `X2..X5`) is a register write;
* `faults.set_mrs_fault.guard_vm`: a sender whose fault type is `VMFault` (`hty`, a case fact): the sender's
  fault words and `FAULT_IP` read, the receiver's `X2..X5` written. It writes **no IPC-buffer word**: the VM
  fault's four message words are all registers on AArch64 (`set_mr` indices 0..3 < `N_MSG_REGISTERS` = 4),
  so the receiver's buffer (user memory, owned by the gate in `OwnMap.own` and so outside `VmWS`) is never
  written by the VM-fault path.

No premises.
-/
import Fl4ProofsA64.P2.AccessVcpu
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]

variable (W) in
/-- The seven fault words of `t` are in `W`. -/
def FaultWr (t : U64) : Prop :=
  W (core.num.U64.wrapping_add t 3376#u64) ∧ W (core.num.U64.wrapping_add t 3384#u64) ∧
    W (core.num.U64.wrapping_add t 3392#u64) ∧ W (core.num.U64.wrapping_add t 3400#u64) ∧
    W (core.num.U64.wrapping_add t 3408#u64) ∧ W (core.num.U64.wrapping_add t 3416#u64) ∧
    W (core.num.U64.wrapping_add t 3424#u64)

/-- **`set_fault t f`** (any fault) writes `t`'s fault words only. -/
theorem faults.set_fault.guard (s : S) (t : obj.Tcb) (f : error.Fault) (h : FaultWr W t) :
    faults.set_fault gS s t f = faults.set_fault st s t f := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have e0 : ∀ s v, obj.Tcb.set_fault_type gS t s v = obj.Tcb.set_fault_type st t s v :=
    fun s v => obj.Tcb.set_fault_type.guard t s v h0
  have e1 : ∀ s v, obj.Tcb.set_fault_w0 gS t s v = obj.Tcb.set_fault_w0 st t s v :=
    fun s v => obj.Tcb.set_fault_w0.guard t s v h1
  have e2 : ∀ s v, obj.Tcb.set_fault_w1 gS t s v = obj.Tcb.set_fault_w1 st t s v :=
    fun s v => obj.Tcb.set_fault_w1.guard t s v h2
  have e3 : ∀ s v, obj.Tcb.set_fault_w2 gS t s v = obj.Tcb.set_fault_w2 st t s v :=
    fun s v => obj.Tcb.set_fault_w2.guard t s v h3
  have e4 : ∀ s v, obj.Tcb.set_lf_type gS t s v = obj.Tcb.set_lf_type st t s v :=
    fun s v => obj.Tcb.set_lf_type.guard t s v h4
  have e5 : ∀ s v, obj.Tcb.set_lf_w0 gS t s v = obj.Tcb.set_lf_w0 st t s v :=
    fun s v => obj.Tcb.set_lf_w0.guard t s v h5
  have e6 : ∀ s v, obj.Tcb.set_lf_w1 gS t s v = obj.Tcb.set_lf_w1 st t s v :=
    fun s v => obj.Tcb.set_lf_w1.guard t s v h6
  unfold faults.set_fault
  simp only [e0, e1, e2, e3, e4, e5, e6]

/-- `set_queue ep h tl state` writes the endpoint's `HEAD` and `TAIL_STATE`. -/
theorem obj.Ep.set_queue.guard (ep : obj.Ep) (s : S) (hd tl stt : U64)
    (h1 : W (core.num.U64.wrapping_add ep layout.ep.HEAD))
    (h2 : W (core.num.U64.wrapping_add ep layout.ep.TAIL_STATE)) :
    obj.Ep.set_queue gS ep s hd tl stt = obj.Ep.set_queue st ep s hd tl stt := by
  unfold obj.Ep.set_queue
  rw [obj.Ep.set_head.guard (gS := gS) ep s hd h1]
  refine bind_guard_congr rfl fun s1 _ => ?_
  simp only [lift, bind_ok]
  rw [obj.Ep.set_tail_state.guard (gS := gS) ep s1 _ h2]

theorem obj.Ep.tail.guard (ep : obj.Ep) (s : S) (h : R (core.num.U64.wrapping_add ep layout.ep.TAIL_STATE)) :
    obj.Ep.tail gS ep s = obj.Ep.tail st ep s := by
  unfold obj.Ep.tail
  rw [obj.Ep.tail_state.guard (gS := gS) ep s h]

/-- `lookup_ipc_buffer t` reads `t`'s `IPC_BUFFER` word and its buffer slot. -/
theorem msg.lookup_ipc_buffer.guard (s : S) (rcv : Bool) (t : obj.Tcb)
    (hb : R (core.num.U64.wrapping_add t 3512#u64))
    (hsl : ∀ sl, obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok sl → R sl ∧ R (core.num.U64.wrapping_add sl 8#u64)) :
    msg.lookup_ipc_buffer gS s rcv t = msg.lookup_ipc_buffer st s rcv t := by
  unfold msg.lookup_ipc_buffer
  rw [obj.Tcb.ipc_buffer.guard (gS := gS) t s hb]
  refine bind_guard_congr rfl fun w _ => ?_
  refine bind_guard_congr rfl fun sl hs => ?_
  rw [obj.Slot.cap.guard (gS := gS) sl s (hsl sl hs).1 (hsl sl hs).2]

/-- A message register `i < N_MSG_REGISTERS` is written as a register of `t`. -/
theorem msg.set_mr.guard_reg (s : S) (t : obj.Tcb) (buf i v : U64) (hi : i < msg.N_MSG_REGISTERS)
    (hw : ∀ r, msg.msg_register i = ok r → W (regA t r)) :
    msg.set_mr gS s t buf i v = msg.set_mr st s t buf i v := by
  unfold msg.set_mr
  rw [if_pos hi, if_pos hi]
  refine bind_guard_congr rfl fun r hr => ?_
  rw [obj.Tcb.set_reg.guard (gS := gS) t s r v (hw r hr)]

theorem lt_n_msg_regs (i : U64) (h : i.val < 4) : i < msg.N_MSG_REGISTERS := by
  unfold msg.N_MSG_REGISTERS; scalar_tac

/-- `set_msg_info t m` writes `t`'s `MSG_INFO` register. -/
theorem msg.set_msg_info.guard (s : S) (t : obj.Tcb) (m : msginfo.MessageInfo)
    (h : W (regA t layout.reg.MSG_INFO)) :
    msg.set_msg_info gS s t m = msg.set_msg_info st s t m := by
  unfold msg.set_msg_info
  refine bind_guard_congr rfl fun i _ => ?_
  rw [obj.Tcb.set_reg.guard (gS := gS) t s _ i h]

/-- `sc_sporadic sc` reads the SC's `SPORADIC` word (when not null). -/
theorem sporadic.sc_sporadic.guard (s : S) (sc : obj.Sc)
    (h : R (core.num.U64.wrapping_add sc layout.sc.SPORADIC)) :
    sporadic.sc_sporadic gS s sc = sporadic.sc_sporadic st s sc := by
  unfold sporadic.sc_sporadic
  rw [obj.Sc.sporadic.guard (gS := gS) sc s h]

section
variable {A : Type} (ar : machine.Arch A)

/-- **`set_mrs_fault snd rcv buf` for a VM fault**: reads `snd`'s fault words and `FAULT_IP`, writes `rcv`'s
`X2..X5` (no IPC-buffer word). -/
theorem faults.set_mrs_fault.guard_vm (s : S) (a : A) (snd rcv buf : U64)
    (hty : obj.Tcb.fault_type st snd s = ok fl4_abi.consts.fault.VMFault)
    (r0 : R (core.num.U64.wrapping_add snd 3376#u64)) (r1 : R (core.num.U64.wrapping_add snd 3384#u64))
    (r2 : R (core.num.U64.wrapping_add snd 3392#u64)) (r3 : R (core.num.U64.wrapping_add snd 3400#u64))
    (rip : R (regA snd layout.reg.FAULT_IP))
    (hw : ∀ i r : U64, i.val < 4 → msg.msg_register i = ok r → W (regA rcv r)) :
    faults.set_mrs_fault gS ar s a snd rcv buf = faults.set_mrs_fault st ar s a snd rcv buf := by
  have em : ∀ i : U64, i.val < 4 → ∀ s v, msg.set_mr gS s rcv buf i v = msg.set_mr st s rcv buf i v :=
    fun i hi s v => msg.set_mr.guard_reg s rcv buf i v (lt_n_msg_regs i hi) (hw i · hi)
  have m0 := em 0#u64 (by simp)
  have m1 := em 1#u64 (by simp)
  have m2 := em 2#u64 (by simp)
  have m3 := em 3#u64 (by simp)
  have n1 : fl4_abi.consts.fault.VMFault ≠ fl4_abi.consts.fault.CapFault := by
    unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.CapFault; decide
  have n2 : fl4_abi.consts.fault.VMFault ≠ fl4_abi.consts.fault.UnknownSyscall := by
    unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.UnknownSyscall; decide
  have n3 : fl4_abi.consts.fault.VMFault ≠ fl4_abi.consts.fault.UserException := by
    unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.UserException; decide
  have n4 : fl4_abi.consts.fault.VMFault ≠ fl4_abi.consts.fault.Timeout := by
    unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.Timeout; decide
  have n5 : fl4_abi.consts.fault.VMFault ≠ fl4_abi.consts.fault.DebugException := by
    unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.DebugException; decide
  unfold faults.set_mrs_fault
  rw [obj.Tcb.fault_type.guard (gS := gS) snd s r0, obj.Tcb.fault_w0.guard (gS := gS) snd s r1,
    obj.Tcb.fault_w1.guard (gS := gS) snd s r2, obj.Tcb.fault_w2.guard (gS := gS) snd s r3,
    obj.Tcb.reg.guard (gS := gS) snd s _ rip, hty]
  simp only [bind_ok, n1, n2, n3, n4, n5, ↓reduceIte, if_true, eq_self_iff_true, m0, m1, m2, m3]

end

end

end Fl4ProofsA64.P2.PathObl
