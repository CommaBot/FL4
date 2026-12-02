/-
P3 (AArch64): CopyRegisters' concrete transfer order. The selected
source suspension precedes the target restart. Frame transfer sets NextIP
before GP transfer, and the final hook tests the current destination.
-/
import Fl4ProofsA64.P3.TcbInvokeRegOrderA
import Fl4ProofsA64.P3.SchedOpsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

/-- The duplicated extraction of the GP loop is the same operation. -/
theorem tcbCopyRegisters_gpLoop_eqA (s : S) (dest src i : U64) :
    tcb.copy_registers_loop2 st s dest src i = tcb.copy_registers_loop1 st s dest src i := rfl

/-- The exact four flag selections and the Store and scheduler calls they
    sequence in the extracted CopyRegisters body. -/
theorem tcbCopyRegisters_effectsA (s : S) (a : A) (dest src flags : U64) :
    tcb.copy_registers st ar s a dest src flags = (do
      let (sSuspend, aSuspend) ← if (flags &&& 1#u64) != 0#u64 then
        sched.suspend st ar s a src else ok (s, a)
      let (sRestart, aRestart) ← if (flags &&& 2#u64) != 0#u64 then
        sched.restart st ar sSuspend aSuspend dest else ok (sSuspend, aSuspend)
      let sFrame ← if (flags &&& 4#u64) != 0#u64 then do
        let s' ← tcb.copy_registers_loop0 st sRestart dest src 0#u64
        let pc := L.mem s' (Endp.regA dest layout.reg.FAULT_IP)
        ok (L.wr s' (Endp.regA dest layout.reg.NEXT_IP) pc)
        else ok sRestart
      let sGp ← if (flags &&& 8#u64) != 0#u64 then
        tcb.copy_registers_loop1 st sFrame dest src 0#u64 else ok sFrame
      if dest = L.curW sGp then
        let sFinal ← sched.reschedule_required st sGp
        ok (.Ok (), sFinal, aRestart)
      else ok (.Ok (), sGp, aRestart)) := by
  have hReg : regWA dest layout.reg.FAULT_IP = Endp.regA dest layout.reg.FAULT_IP := rfl
  simp only [tcb.copy_registers, lift, bind_ok, tcbCopyRegisters_gpLoop_eqA, tcb_reg_eqA, hReg,
    Endp.set_reg_eqA, tcb.post_modify_registers, cur_thread_ok, obj.Tcb.Insts.CoreCmpPartialEqTcb.eq,
    decide_eq_true_eq]
  by_cases hFrame : (flags &&& 4#u64 != 0#u64) = true <;>
    by_cases hGp : (flags &&& 8#u64 != 0#u64) = true <;>
    simp only [hFrame, hGp, Bool.false_eq_true, ite_true, ite_false, bind_ok, Std.bind_assoc]

end
section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- One actual register-copy iteration. The read is from the current
    typed source, including when source and destination denote one TCB. -/
theorem tcbCopyRegister_stepA {T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop}
    (O : Endp.SchedOpsEA st T E R Bf SR) (P : Endp.EPlaced T E R Bf)
    {s : S} {σ : State Unit} {dest src : U64} {xd xs : Tcb} {r : Register} {guest : Bool}
    (hE : Endp.EpStateRel T E R Bf (L.mem s) σ) (hS : SR s σ) (hd : dest ∈ T) (hs : src ∈ T)
    (hDest : σ.kheap (specPtr dest) = some (.tcb xd)) (hSrc : σ.kheap (specPtr src) = some (.tcb xs))
    (hGuest : r = .spsrEl1 → ∃ p, vcpu.bound st s dest = ok p ∧ guest = (p != 0#u64)) :
    let word := fl4SanitiseRegister guest r (xs.tcbArch.tcbContext.userRegs r)
    let s' := L.wr s (Endp.regA dest (Endp.regIdxA r)) ⟨word⟩
    let σ' := Notif.updK σ (specPtr dest) (.tcb (Notif.setReg xd r word))
    (do
      let raw ← obj.Tcb.reg st src s (Endp.regIdxA r)
      let sanitised ← regs.sanitise_for_tcb st s dest (Endp.regIdxA r) raw
      obj.Tcb.set_reg st dest s (Endp.regIdxA r) sanitised) = ok s' ∧
    (do
      let raw ← asUser (specPtr src) (getRegister r)
      asUser (specPtr dest) (setRegister r (fl4SanitiseRegister guest r raw))) σ = ({((), σ')}, False) ∧
    Endp.EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' := by
  let read := L.mem s (Endp.regA src (Endp.regIdxA r))
  let v : U64 := ⟨fl4SanitiseRegister guest r (xs.tcbArch.tcbContext.userRegs r)⟩
  let s' := L.wr s (Endp.regA dest (Endp.regIdxA r)) v
  let σ' := Notif.updK σ (specPtr dest) (.tcb (Notif.setReg xd r v.bv))
  have hWord : read.bv = xs.tcbArch.tcbContext.userRegs r := (hE.at_tcb hs hSrc).regs r
  have hRead : obj.Tcb.reg st src s (Endp.regIdxA r) = ok read := tcb_reg_eqA s src _
  have hRun : (do
      let raw ← obj.Tcb.reg st src s (Endp.regIdxA r)
      let sanitised ← regs.sanitise_for_tcb st s dest (Endp.regIdxA r) raw
      obj.Tcb.set_reg st dest s (Endp.regIdxA r) sanitised) = ok s' := by
    rw [hRead, bind_ok, tcbWriteSanitisedReg_eqA s dest r read guest hGuest, hWord]
  obtain ⟨hStep, hWrites, hEp⟩ := Endp.write_reg_rel P s σ hE hd hDest r v
  have hSched : SR s' σ' := O.stable _ _ _ _ hS hWrites hEp (Endp.NoBlockE.tcbK hDest _ rfl rfl)
  refine ⟨hRun, ?_, hStep, hSched⟩
  rw [Notif.nd_bind_one (asUser_getRegister_eqA hSrc r)]
  exact Notif.asUser_setRegister_eq r _ hDest

end

end Fl4ProofsA64.P3
