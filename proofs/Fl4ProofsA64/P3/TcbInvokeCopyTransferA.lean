/-
P3 (AArch64): the CopyRegisters register transfer after the scheduler prefix.
[J] The typed destination and source, endpoint relation, scheduler relation,
and destination VCPU link hold after any selected suspension or restart.
-/
import Fl4ProofsA64.P3.TcbInvokeCopyPostA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Endp
open Fl4Spec (NonDet)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop}
variable {dest src p : U64}

/-- The frame copy reads FaultIP from the resulting destination and writes
NextIP there before any GP copy. -/
theorem tcbCopyRegisters_nextIpA (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    {s : S} {σ : State Unit} (hd : dest ∈ T)
    (hE : EpStateRel T E R Bf (L.mem s) σ) (hS : SR s σ)
    (hVcpu : vcpu.bound st s dest = ok p) :
    let pc := L.mem s (Endp.regA dest layout.reg.FAULT_IP)
    let s' := L.wr s (Endp.regA dest layout.reg.NEXT_IP) pc
    ∃ σ', (do
        let word ← asUser (specPtr dest) getRestartPC
        asUser (specPtr dest) (setNextPC word)) σ = ({((), σ')}, False) ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ vcpu.bound st s' dest = ok p := by
  obtain ⟨x, hk, hx⟩ := hE.tcb dest hd
  let pc := L.mem s (Endp.regA dest layout.reg.FAULT_IP)
  let s' := L.wr s (Endp.regA dest layout.reg.NEXT_IP) pc
  let y := Notif.setReg x .nextIP pc.bv
  let σ' := Notif.updK σ (specPtr dest) (.tcb y)
  have hPc : pc.bv = x.tcbArch.tcbContext.userRegs .faultIP := by
    change (L.mem s (Endp.regA dest layout.reg.FAULT_IP)).bv = _
    rw [← regIdxA_faultIP]
    exact hx.regs .faultIP
  obtain ⟨hEp, hWrites, hStep⟩ := write_reg_rel P s σ hE hd hk .nextIP pc
  have hSched := O.stable _ _ _ _ hS hWrites hStep (NoBlockE.tcbK hk y rfl rfl)
  have hLink := (tcbVcpuLinkRegFrameA s (P.tcb dest hd) .nextIP pc).trans hVcpu
  rw [regIdxA_nextIP] at hEp hSched hLink
  refine ⟨σ', ?_, hEp, hSched, hLink⟩
  change ((asUser (specPtr dest) (getRegister .faultIP)) >>= fun word =>
    asUser (specPtr dest) (setRegister .nextIP word)) σ = _
  rw [Notif.nd_bind_one (asUser_getRegister_eqA hk .faultIP), ← hPc]
  exact Notif.asUser_setRegister_eq .nextIP pc.bv hk

/-- Match the optional frame transfer, including its derived program counter. -/
theorem tcbCopyRegisters_framePcA (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    {s : S} {σ : State Unit} (hd : dest ∈ T) (hs : src ∈ T)
    (hE : EpStateRel T E R Bf (L.mem s) σ) (hS : SR s σ) (hVcpu : vcpu.bound st s dest = ok p)
    (frame : Bool) :
    (if frame then do
      let sFrame ← tcb.copy_registers_loop0 st s dest src 0#u64
      let pc := L.mem sFrame (Endp.regA dest layout.reg.FAULT_IP)
      ok (L.wr sFrame (Endp.regA dest layout.reg.NEXT_IP) pc)
    else ok s) ⦃ s' => ∃ σ',
      ((), σ') ∈ (NonDet.when frame (do
        NonDet.mapMx (tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64)) frameRegisters
        let pc ← asUser (specPtr dest) getRestartPC
        asUser (specPtr dest) (setNextPC pc)) σ).1 ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ vcpu.bound st s' dest = ok p ⦄ := by
  by_cases hFrame : frame = true
  · rw [if_pos hFrame]
    refine WP.spec_bind (tcbCopyRegisters_framePostA O P hd hs hE hS hVcpu) ?_
    rintro sFrame ⟨σFrame, hRun, hEp, hSched, hLink⟩
    obtain ⟨σ', hPc, hEp', hSched', hLink'⟩ :=
      tcbCopyRegisters_nextIpA O P (s := sFrame) (σ := σFrame) hd hEp hSched hLink
    refine (WP.spec_ok _).2 ⟨σ', ?_, hEp', hSched', hLink'⟩
    rw [NonDet.when, if_pos hFrame]
    exact mem_bind_ndD hRun (by rw [hPc]; rfl)
  · rw [if_neg hFrame, WP.spec_ok]
    refine ⟨σ, ?_, hE, hS, hVcpu⟩
    rw [NonDet.when, if_neg hFrame]
    rfl

/-- The independently selected GP copy consumes the live state after the frame
phase. Both flags may be clear. -/
theorem tcbCopyRegisters_transferA (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    {s : S} {σ : State Unit} (hd : dest ∈ T) (hs : src ∈ T)
    (hE : EpStateRel T E R Bf (L.mem s) σ) (hS : SR s σ) (hVcpu : vcpu.bound st s dest = ok p)
    (frame gp : Bool) :
    (do
      let sFrame ← if frame then do
        let s' ← tcb.copy_registers_loop0 st s dest src 0#u64
        let pc := L.mem s' (Endp.regA dest layout.reg.FAULT_IP)
        ok (L.wr s' (Endp.regA dest layout.reg.NEXT_IP) pc)
        else ok s
      if gp then tcb.copy_registers_loop1 st sFrame dest src 0#u64 else ok sFrame) ⦃ s' => ∃ σ',
      ((), σ') ∈ ((do
        NonDet.when frame (do
          NonDet.mapMx (tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64)) frameRegisters
          let pc ← asUser (specPtr dest) getRestartPC
          asUser (specPtr dest) (setNextPC pc))
        NonDet.when gp
          (NonDet.mapMx (tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64)) gpRegisters)) σ).1 ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ vcpu.bound st s' dest = ok p ⦄ := by
  refine WP.spec_bind (tcbCopyRegisters_framePcA O P hd hs hE hS hVcpu frame) ?_
  rintro sFrame ⟨σFrame, hFrame, hEp, hSched, hLink⟩
  by_cases hGp : gp = true
  · rw [ite_eq_left hGp]
    refine WP.spec_mono (tcbCopyRegisters_gpPostA O P hd hs hEp hSched hLink) ?_
    rintro s' ⟨σ', hRun, hEp', hSched', hLink'⟩
    exact ⟨σ', mem_bind_ndD hFrame (by rw [NonDet.when, ite_eq_left hGp]; exact hRun),
      hEp', hSched', hLink'⟩
  · rw [ite_eq_right hGp, WP.spec_ok]
    exact ⟨σFrame, mem_bind_ndD hFrame (by rw [NonDet.when, ite_eq_right hGp]; rfl),
      hEp, hSched, hLink⟩

end
end Fl4ProofsA64.P3
