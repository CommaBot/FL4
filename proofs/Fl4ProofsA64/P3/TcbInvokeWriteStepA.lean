/-
P3 (AArch64): one paired WriteRegisters loop iteration.
[J] The caller's register and buffer views hold at the actual argument
read. The VCPU observation is needed only at the SPSR write.
-/
import Fl4ProofsA64.P3.TcbInvokeWriteLoopsA
import Fl4ProofsA64.P3.SchedOpsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Endp

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option trace.profiler true in
/-- Evaluate the syscall argument, perform the sanitised Store write and
advance the paired endpoint and scheduler relations in the same step. -/
theorem tcbWriteRegister_argumentA {T E R : Set U64} {Bf : Set (U64 × Word)}
    {SR : S → State Unit → Prop} (O : SchedOpsEA st T E R Bf SR)
    {s : S} {σ : State Unit} {t caller buf arg : U64} {sbo : Option ObjRef}
    {x src : Tcb} {r : Register} {guest : Bool}
    (P : EPlaced T E R Bf) (hE : EpStateRel T E R Bf (L.mem s) σ) (hS : SR s σ)
    (ht : t ∈ T) (hc : caller ∈ T)
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hSrc : σ.kheap (specPtr caller) = some (.tcb src))
    (hBuf : BufViewA (L.mem s) σ.machineState.underlyingMemory buf sbo) (hArg : arg.val < 127)
    (hGuest : r = .spsrEl1 → ∃ p, vcpu.bound st s t = ok p ∧ guest = (p != 0#u64)) :
    let v : U64 := ⟨fl4SanitiseRegister guest r
      (specArgA src.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory arg.val)⟩
    let sFinal := L.wr s (Endp.regA t (regIdxA r)) v
    let xFinal := Notif.setReg x r v.bv
    let σFinal := Notif.updK σ (specPtr t) (.tcb xFinal)
    (do let raw ← msg.syscall_arg st s caller buf arg
        let clean ← regs.sanitise_for_tcb st s t (regIdxA r) raw
        obj.Tcb.set_reg st t s (regIdxA r) clean) = ok sFinal ∧
    asUser (specPtr t) (setRegister r v.bv) σ = ({((), σFinal)}, False) ∧
    EpStateRel T E R Bf (L.mem sFinal) σFinal ∧ SR sFinal σFinal := by
  let v : U64 := ⟨fl4SanitiseRegister guest r
    (specArgA src.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory arg.val)⟩
  let sFinal := L.wr s (Endp.regA t (regIdxA r)) v
  let xFinal := Notif.setReg x r v.bv
  let σFinal := Notif.updK σ (specPtr t) (.tcb xFinal)
  obtain ⟨raw, hRaw, hV⟩ := syscall_arg_relA (hE.regView hc src hSrc).2 hBuf arg hArg
  have hConcrete : (do
      let w ← msg.syscall_arg st s caller buf arg
      let clean ← regs.sanitise_for_tcb st s t (regIdxA r) w
      obj.Tcb.set_reg st t s (regIdxA r) clean) = ok sFinal := by
    rw [hRaw, bind_ok, tcbWriteSanitisedReg_eqA s t r raw guest hGuest, hV]
  obtain ⟨hEFinal, hWrite, hStep⟩ := write_reg_rel P s σ hE ht hk r v
  have hSFinal : SR sFinal σFinal := O.stable _ _ _ _ hS hWrite hStep (NoBlockE.tcbK hk xFinal rfl rfl)
  have hSpec := Notif.asUser_setRegister_eq r v.bv hk
  exact ⟨hConcrete, hSpec, hEFinal, hSFinal⟩

end
end Fl4ProofsA64.P3
