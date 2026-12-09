/-
P4 (DESIGN.md §9), x86_64 confidentiality **W10 W1: two distinct Rust stores at `JReachU36I`** (`ConfEntryWitPX`).

The root-thread witness `JBootQ.w1` / `σ1` (`P3/JBootQ1U40`: `virtKind = .none` platform `wst` / `warI1` / `wAR` / `ipiMR`, running root TCB `rT`, idle TCB
`idT`) has a second, **different** reachable state `w1h` / `σ1h`: the store with the idle TCB's `FAULT_IP` word written (`σ1h = faultIPSt σ1 idT.bv idleTcbV`,
the spec's `fl4SyscallFaultIP` outcome at the idle thread). The idle thread is the hidden object of the W2 policy (`lo = rT`, `hi = idle`).
* spec side: every field of `JReachU3`'s start rule at `σ1h` from `σ1`'s by the FaultIP-write frame lemmas (`sinvWR_fip` with `t := idle`,
  `capAt_updTcb`, `fip_gpmOut`, `faultIP_devRange`, `fip_view`); `σ1h ≠ σ1` (the idle TCB's `FAULT_IP` register differs);
* Rust side: `JAtZ.regWrJ` at `idT ∈ Z.T` (`fip_pre`'s proof at the idle thread).
Named premises: none beyond `JBootQ1U40`'s ([P] `OpaqueWK`). No [J]/[W].
-/
import Fl4Proofs.P3.JBootQ1U40
import Fl4Proofs.P3.SpecInvG4f
import Fl4Proofs.P3.SpecInvDvP
import Fl4Proofs.P3.SpecInvIrqStS
import Fl4Proofs.P3.XTopJointKEntryEv4
import Fl4Proofs.P4.ConfEntryBaseX

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P3.JBoot Fl4Proofs.P2.Wit

noncomputable section

/-- **The hidden world's spec state**: `σ1` after the FaultIP write of the idle thread. -/
def σ1h : State Unit := faultIPSt σ1 idT.bv idleTcbV

theorem σ1h_mem : ((), σ1h) ∈ (fl4SyscallFaultIP (Z := Unit) idT.bv σ1).1 := by
  rw [fl4SyscallFaultIP_eq σ1_idleTcb]; exact Set.mem_singleton _

theorem σ1h_kheap : σ1h.kheap = Function.update σ1.kheap idT.bv (some (.tcb (setReg idleTcbV .faultIP
    (idleTcbV.tcbArch.tcbContext.userRegs .nextIP - 2)))) := rfl

theorem σ1h_capAt : ∀ sl, SInvU.capAt σ1h sl = SInvU.capAt σ1 sl :=
  SInvR.G5.capAt_updTcb σ1_idleTcb rfl σ1h_kheap

theorem σ1h_sinvX : SInvR.G4.SInvX σ1h := SInvR.G4f.sinvWR_fip (t := idT.bv) σ1_sinvX ((), σ1h) σ1h_mem

theorem σ1h_sinvIP : SInvR.G5.SInvIP σ1h where
  ioP := fun sl f l o h => σ1_sinvIP.ioP sl f l o (by rw [← σ1h_capAt]; exact h)
  ioN := fun sl sl' f l o f' l' o' h h' hv =>
    σ1_sinvIP.ioN sl sl' f l o f' l' o' (by rw [← σ1h_capAt]; exact h) (by rw [← σ1h_capAt]; exact h') hv
  utZ := fun sl p sz fi h => σ1_sinvIP.utZ sl p sz fi (by rw [← σ1h_capAt]; exact h)

theorem σ1h_gpmOut : SInvGp.GpmOutV σ1h := SInvGp.fip_gpmOut (σ := σ1) σ1h_mem σ1_gpmOut

theorem σ1h_idleVtS : SInvIV.IdleVtS σ1h := by
  unfold SInvIV.IdleVtS
  have e : SInvU.uV σ1h = SInvU.uV σ1 := SInvGp.fip_view σ1h_mem
  rw [e]; exact σ1_idleVtS

theorem σ1h_devRangeS : SInvDV.DevRangeS σ1h := SInvDV.faultIP_devRange idT.bv σ1_devRangeS ((), σ1h) σ1h_mem

theorem σ1h_irqCarry : SInvIB.IrqCarry σ1h :=
  SInvIB.irqCarry_of_noHandler (fun p cref irq h => σ1_noHandler p cref irq (by
    have e : SInvU.capAt σ1h (p, cref) = SInvU.capAt σ1 (p, cref) := σ1h_capAt _
    rw [SInvUZ.capAt_capOpt, SInvUZ.capAt_capOpt] at e; rw [← e]; exact h)) (fun irq hi => σ1_irqStS irq hi)

end

end Fl4Proofs.P4
