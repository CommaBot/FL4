/-
P3 (AArch64): the concrete register array order and the WriteRegisters
continuation after the frame and GP transfers.
[J] The named loop results are at the actual bounded counts.
-/
import Fl4ProofsA64.P3.TcbInvokeRegisterSelectA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

/-- The frame transfer starts with FaultIP, SP and SPSR. The rest follows
the abstract A64 frame-register order. -/
theorem tcbFrameRegisters_eqA :
    regs.FRAME_REGISTERS.val = frameRegisters.map Endp.regIdxA := by
  simp only [regs.FRAME_REGISTERS, frameRegisters, Register.x0ToX8, Endp.regIdxA,
    layout.reg.FAULT_IP, layout.reg.SP_EL0, layout.reg.SPSR_EL1, layout.reg.X0,
    layout.reg.X1, layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5,
    layout.reg.X6, layout.reg.X7, layout.reg.X8, layout.reg.X16,
    layout.reg.X17, layout.reg.X18, layout.reg.X29, layout.reg.X30] <;> rfl

/-- The remaining general registers and both TLS registers come from the
same ordered list used by the abstract operation. -/
theorem tcbGpRegisters_eqA :
    regs.GP_REGISTERS.val = gpRegisters.map Endp.regIdxA := by
  simp only [regs.GP_REGISTERS, gpRegisters, Register.x9ToX15, Register.x19ToX28,
    Endp.regIdxA, layout.reg.X9, layout.reg.X10, layout.reg.X11, layout.reg.X12,
    layout.reg.X13, layout.reg.X14, layout.reg.X15, layout.reg.X19, layout.reg.X20,
    layout.reg.X21, layout.reg.X22, layout.reg.X23, layout.reg.X24, layout.reg.X25,
    layout.reg.X26, layout.reg.X27, layout.reg.X28, layout.reg.TPIDR_EL0,
    layout.reg.TPIDRRO_EL0] <;> rfl

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

set_option trace.profiler true in
/-- The real WriteRegisters body transfers at most 36 registers, then
copies FaultIP to NextIP before any restart. Rescheduling compares the
current thread only after the optional restart. -/
theorem tcbWriteRegisters_afterLoopsA {s sFrame sGp : S} {a : A} {dest count buf : U64}
    (resume : Bool)
    (hFrame : tcb.write_registers_loop0 st s dest buf (L.curW s)
      (if 36#u64 < count then 36#u64 else count) 0#u64 = ok sFrame)
    (hGp : tcb.write_registers_loop1 st sFrame dest buf (L.curW s)
      (if 36#u64 < count then 36#u64 else count) 0#u64 = ok sGp) :
    tcb.write_registers st ar s a dest resume count buf = (do
      let pc := L.mem sGp (Endp.regA dest layout.reg.FAULT_IP)
      let sIp := L.wr sGp (Endp.regA dest layout.reg.NEXT_IP) pc
      let (sRestart, aRestart) ← if resume then sched.restart st ar sIp a dest else ok (sIp, a)
      if dest = L.curW sRestart then
        let sFinal ← sched.reschedule_required st sRestart
        ok (sFinal, aRestart)
      else ok (sRestart, aRestart)) := by
  have hN : (tcb.N_FRAME + tcb.N_GP : Result U64) = ok 36#u64 := by
    rw [tcb.N_FRAME, tcb.N_GP]
    rfl
  have hCount : (if 36#u64 < count then ok 36#u64 else ok count) =
      ok (if 36#u64 < count then 36#u64 else count) := by
    by_cases h : 36#u64 < count
    · simp only [if_pos h]
    · simp only [if_neg h]
  rw [tcb.write_registers, cur_thread_ok, bind_ok, hN, bind_ok, hCount, bind_ok,
    hFrame, bind_ok, hGp, bind_ok]
  have hReg : regWA dest layout.reg.FAULT_IP = Endp.regA dest layout.reg.FAULT_IP := rfl
  simp only [tcb_reg_eqA, hReg, Endp.set_reg_eqA, bind_ok, tcb.post_modify_registers, cur_thread_ok,
    obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, decide_eq_true_eq]

end
end Fl4ProofsA64.P3
