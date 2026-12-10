/-
P4 (DESIGN.md §9), x86_64 confidentiality **single-register-write kit, the two worlds and their input facts** (`ConfEntryRegWrWorldX`, over `ConfEntryRegWrStartX`).

**This is a witness-world and input-conjunction module, not a closed non-interference theorem.** `cwr_s0 c m` is `JBootQ.σ1` with the root thread's `cap_register` written `c` and its `msg_info_register`
written `m` (two uses of the register-write kit, `rwSt`); `cwr_sh c m` is the hidden world: the same with the idle TCB's `FAULT_IP` written as the FaultIP step does (also one `rwSt`).
* `cwr_start`, `cwr_startH`: the seven `.start` spec facts (`SInvX`, `SInvIP`, `UtPgR`, `GpmOutV`, `IdleVtS`, `DevRangeS`, `IrqCarry`) at both worlds, for **every** `c`, `m`.
* `cwr_In`: `PasRefined aagWX` of both, `ReadsEquivX`, `AffectsEquivX lo` and `σh ≠ σ` (the input conjunction of the strong closed theorems), via the lockstep relation `cewx2_R`.
* `cwr_look`: the root CNode still holds `schedContextCap rS` at `[true]` and `threadCap rT` at `[false]`, and the root's `cap_register` / `msg_info_register` read `c` / `m`.
The Rust stores (`JReachU40` at two `wL.wr`-ed `w1`s) and the runs are the next block.
Named premises: none. No [J]/[P]/[W]/[S].
-/
import Fl4Proofs.P4.ConfEntryRegWrStartX
import Fl4Proofs.P4.ConfEntryWitClosedX
import Fl4Proofs.P4.ConfEntrySendTX

open Classical

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P3.SInvR.B8w

noncomputable section

/-! ## `Cw` across an arch-only TCB update -/

theorem cw_arch {σ σ' : State DetExt} (h : Cw σ) {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) {a : ArchTcb}
    (hkh : σ'.kheap = Function.update σ.kheap t (some (.tcb { x with tcbArch := a }))) (hcdt : σ'.cdt = σ.cdt)
    (hasid : σ'.archState = σ.archState) (hirq : σ'.interruptIrqNode = σ.interruptIrqNode) : Cw σ' := by
  have kh : ∀ p ko, σ'.kheap p = some ko → σ.kheap p = some ko ∨ (p = t ∧ ko = .tcb { x with tcbArch := a }) := by
    intro p ko hp
    rw [hkh] at hp
    by_cases e : p = t
    · rw [e, Function.update_self] at hp; exact Or.inr ⟨e, (Option.some.inj hp).symm⟩
    · rw [Function.update_of_ne e] at hp; exact Or.inl hp
  have hc : ∀ sl, capsOfState σ' sl = capsOfState σ sl := by
    intro sl
    by_cases hp : sl.1 = t
    · simp [capsOfState, hkh, hp, hk, Function.update_self, Fl4Spec.capOf, tcbCnodeMap]
    · simp [capsOfState, hkh, Function.update_of_ne hp]
  refine
    { cap := fun sl c hh => by rw [hc] at hh; exact h.cap sl c hh
      st := fun p tc hh y => ?_
      bd := fun p tc hh => ?_
      tsc := fun p tc sc hh hs => ?_
      sc := fun p s n hh => ?_
      obj := fun p o hh => ?_
      cdt := fun sl => by rw [hcdt]; exact h.cdt sl
      asid := fun hh => by rw [hasid]; exact h.asid hh
      irq := fun i => by rw [hirq]; exact h.irq i }
  · rcases kh p _ hh with hh | ⟨e, hh⟩
    · exact h.st p tc hh y
    · cases hh; exact h.st t x hk y
  · rcases kh p _ hh with hh | ⟨e, hh⟩
    · exact h.bd p tc hh
    · cases hh; exact h.bd t x hk
  · rcases kh p _ hh with hh | ⟨e, hh⟩
    · exact h.tsc p tc sc hh hs
    · cases hh; rw [e]; exact h.tsc t x sc hk hs
  · rcases kh p _ hh with hh | ⟨e, hh⟩
    · exact h.sc p s n hh
    · cases hh
  · rcases kh p _ hh with hh | ⟨e, hh⟩
    · exact h.obj p o hh
    · subst hh; exact ⟨by simp, by simp, by simp⟩

/-! ## The two worlds -/

/-- The root thread's `cap_register` written. -/
def cwr_x1 (c : Word) : Tcb := Notif.setReg rootTcbV cap_register c
/-- The root TCB with both registers written. -/
def cwr_xr (c m : Word) : Tcb := Notif.setReg (cwr_x1 c) msg_info_register m
/-- The idle TCB after the FaultIP write. -/
def cwr_xi : Tcb := Notif.setReg idleTcbV .faultIP (idleTcbV.tcbArch.tcbContext.userRegs .nextIP - 2)

def cwr_s1 (c : Word) : State Unit := rwSt JBootQ.σ1 rT.bv rootTcbV cap_register c
/-- **The root-thread world** with `cap_register = c`, `msg_info_register = m`. -/
def cwr_s0 (c m : Word) : State Unit := rwSt (cwr_s1 c) rT.bv (cwr_x1 c) msg_info_register m
/-- **The hidden world**: `cwr_s0` with the idle TCB's `FAULT_IP` written. -/
def cwr_sh (c m : Word) : State Unit := rwSt (cwr_s0 c m) idT.bv idleTcbV .faultIP (idleTcbV.tcbArch.tcbContext.userRegs .nextIP - 2)

theorem cwr_hk1 : JBootQ.σ1.kheap rT.bv = some (.tcb rootTcbV) := by rw [σ1_kheap]; exact kh1_rT

theorem cwr_hk2 (c : Word) : (cwr_s1 c).kheap rT.bv = some (.tcb (cwr_x1 c)) := by
  rw [cwr_s1, rwSt_kheap, Function.update_self]; rfl

theorem cwr_hkr (c m : Word) : (cwr_s0 c m).kheap rT.bv = some (.tcb (cwr_xr c m)) := by
  rw [cwr_s0, rwSt_kheap, Function.update_self]; rfl

theorem cwr_hki (c m : Word) : (cwr_s0 c m).kheap idT.bv = some (.tcb idleTcbV) := by
  rw [cwr_s0, rwSt_kheap, Function.update_of_ne (by decide), cwr_s1, rwSt_kheap, Function.update_of_ne (by decide)]
  exact σ1_idleTcb

theorem cwr_start (c m : Word) :
    SInvR.G4.SInvX (cwr_s0 c m) ∧ SInvR.G5.SInvIP (cwr_s0 c m) ∧ SInvUZ.UtPgR (cwr_s0 c m) ∧ SInvGp.GpmOutV (cwr_s0 c m) ∧
      SInvIV.IdleVtS (cwr_s0 c m) ∧ SInvDV.DevRangeS (cwr_s0 c m) ∧ SInvIB.IrqCarry (cwr_s0 c m) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := rw_start cwr_hk1 cap_register c σ1_sinvX σ1_sinvIP σ1_utPgR σ1_gpmOut σ1_idleVtS
    σ1_devRangeS σ1_irqCarry
  exact rw_start (cwr_hk2 c) msg_info_register m a1 a2 a3 a4 a5 a6 a7

theorem cwr_startH (c m : Word) :
    SInvR.G4.SInvX (cwr_sh c m) ∧ SInvR.G5.SInvIP (cwr_sh c m) ∧ SInvUZ.UtPgR (cwr_sh c m) ∧ SInvGp.GpmOutV (cwr_sh c m) ∧
      SInvIV.IdleVtS (cwr_sh c m) ∧ SInvDV.DevRangeS (cwr_sh c m) ∧ SInvIB.IrqCarry (cwr_sh c m) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := cwr_start c m
  exact rw_start (cwr_hki c m) .faultIP _ a1 a2 a3 a4 a5 a6 a7

/-! ## The input conjunction -/

theorem cwr_cw (c m : Word) : Cw (liftX (cwr_s0 c m) xExt) := by
  have h1 : Cw (liftX (cwr_s1 c) xExt) :=
    cw_arch (σ := σ1D) cewx1_cw (t := rT.bv) (x := rootTcbV) cwr_hk1 (a := (cwr_x1 c).tcbArch) rfl rfl rfl rfl
  exact cw_arch h1 (t := rT.bv) (x := cwr_x1 c) (cwr_hk2 c) (a := (cwr_xr c m).tcbArch) rfl rfl rfl rfl

theorem cwr_cwH (c m : Word) : Cw (liftX (cwr_sh c m) xExt) :=
  cw_arch (cwr_cw c m) (t := idT.bv) (x := idleTcbV) (cwr_hki c m) (a := cwr_xi.tcbArch) rfl rfl rfl rfl

theorem cwr_R (c m : Word) : cewx2_R (cwr_s0 c m) (cwr_sh c m) := by
  refine ⟨cwr_xi.tcbArch, (cwr_s0 c m).machineState.machineStateRest, ?_⟩
  unfold cewx2_Ψ
  rw [cewx2_arch_tcb (cwr_hki c m)]
  rfl

theorem cwr_ne (c m : Word) : cwr_sh c m ≠ cwr_s0 c m := fun h => by
  have e := congrArg (fun σ : State Unit => σ.kheap idT.bv) h
  simp only [cwr_sh, rwSt_kheap, Function.update_self] at e
  rw [cwr_hki] at e
  exact idle_fip_ne (congrArg (fun o => match o with | some (.tcb x) => x.tcbArch.tcbContext.userRegs .faultIP | _ => 0) e)

/-- **The input conjunction** of the two worlds (module docstring). -/
def cwr_In (c m : Word) : Prop :=
  PasRefined aagWX (liftX (cwr_s0 c m) xExt) ∧ PasRefined aagWX (liftX (cwr_sh c m) xExt) ∧
    ReadsEquivX aagWX (liftX (cwr_s0 c m) xExt) (liftX (cwr_sh c m) xExt) ∧
    AffectsEquivX aagWX ExL.lo (liftX (cwr_s0 c m) xExt) (liftX (cwr_sh c m) xExt) ∧ cwr_sh c m ≠ cwr_s0 c m

theorem cwr_in (c m : Word) : cwr_In c m :=
  ⟨cewx1_pasRefined (cwr_cw c m), cewx1_pasRefined (cwr_cwH c m), cewxc_reads (cwr_R c m) xExt rfl,
    cewxc_affects (cwr_R c m) xExt rfl, cwr_ne c m⟩

/-! ## What the root thread's registers and CNode say -/

theorem cwr_sc (c m : Word) : capOpt ((cwr_s0 c m).kheap rC.bv) [true] = some (.schedContextCap rS.bv 0) := by
  rw [cwr_s0, rwSt_kheap, Function.update_of_ne (by decide), cwr_s1, rwSt_kheap, Function.update_of_ne (by decide), σ1_kheap, kh1_rC]
  simp [capOpt, rootCs_wf, rootCs]

theorem cwr_thr (c m : Word) : capOpt ((cwr_s0 c m).kheap rC.bv) [false] = some (.threadCap rT.bv) := by
  rw [cwr_s0, rwSt_kheap, Function.update_of_ne (by decide), cwr_s1, rwSt_kheap, Function.update_of_ne (by decide), σ1_kheap, kh1_rC]
  simp [capOpt, rootCs_wf, rootCs]

theorem cwr_cap_reg (c m : Word) : (cwr_xr c m).tcbArch.tcbContext.userRegs cap_register = c := by
  simp [cwr_xr, cwr_x1, Notif.setReg, Notif.setRegUc, archTcbContextGet, archTcbContextSet, cap_register, capRegister,
    msg_info_register, msgInfoRegister]

theorem cwr_msg_reg (c m : Word) : (cwr_xr c m).tcbArch.tcbContext.userRegs msg_info_register = m := by
  simp [cwr_xr, cwr_x1, Notif.setReg, Notif.setRegUc, archTcbContextGet, archTcbContextSet, msg_info_register, msgInfoRegister]

end

end Fl4Proofs.P4
