/-
P4 (DESIGN.md §9), S2c, x86: **FL4 TCB invocations `invokeFl4Tcb` keep `Integrity` and `PasRefined`**
(`Fl4Spec/Ext/Tcb`; l4v has no analogue, FL4 Ext).

The x86 arms (`Fl4TcbInvocation`): `setBreakpoint` / `unsetBreakpoint` change nothing, `getBreakpoint` only selects a reply,
`configureSingleStepping` clears the trap flag in the target's context (an owned `asUser`), `setTimer` only sets
`reprogramTimer`, `setFlags` is a policy-neutral TCB flags write plus `fpuRelease` (`AcTcbFpu`, premise `FpuBankP`), and
`fpuTransfer` writes the FPU image (`fl4FpuStateSize` = 2696 bytes) into the user frame (`toFrame`) or does nothing.
The write needs **write authority over the frame bytes**: premise
`hfr : ∀ n < fl4FpuStateSize, aag.hasAuthTo {aag.subject} .write (frame + n)` (l4v `integrity_mem` `write`; discharged at
S3b from the frame cap's write right, as on ARM).  Unlike ARM, x86's spec has no `fl4FpuFlush` / `fl4FpuFromFrame`.
Premise otherwise: `aag.objAbs t = aag.subject` (from `ThreadCap`, `PolicyWf.1`).
-/
import Fl4Spec.Ext.Tcb
import Fl4Proofs.P4.AcTcbFpu
import Fl4Proofs.P4.AcScBase
import Fl4Proofs.P4.AcUtReset1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- The bytes `frame .. frame + fl4FpuStateSize - 1` are the only ones `fl4FpuToFrame` writes. -/
theorem fl4FpuToFrame_spec {frame : Word} {ms ms' : MachineState} {a : Unit}
    (h : (a, ms') ∈ (fl4FpuToFrame frame ms).1) :
    MemOnly ms ms' ∧ ∀ x, ms'.underlyingMemory x ≠ ms.underlyingMemory x →
      ∃ n : Nat, n < fl4FpuStateSize ∧ x = frame + BitVec.ofNat 64 n := by
  unfold fl4FpuToFrame at h
  obtain ⟨⟨um, ms1⟩, hy1, h1⟩ := nbind_mem h
  obtain ⟨⟨um', ms2⟩, hy2, h2⟩ := nbind_mem h1
  have e1 : ms1 = ms := (Prod.mk.inj hy1).2
  have e1' : um = ms.underlyingMemory := (Prod.mk.inj hy1).1
  have e2 : ms2 = ms1 := hy2.2
  have hs := hy2.1
  have e3 : ms' = { ms2 with underlyingMemory := um' } := (Prod.mk.inj h2).2
  subst e1'
  subst e3
  rw [e2, e1]
  refine ⟨⟨rfl, rfl⟩, fun x hx => ?_⟩
  refine ⟨(x - frame).toNat, ?_, ?_⟩
  · by_contra hc
    exact hx (hs x (by omega))
  · have e : BitVec.ofNat 64 (x - frame).toNat = x - frame := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (x - frame).isLt]
    rw [e]
    bv_omega

/-- A machine-memory write with `write` authority over every changed byte (l4v `integrity_mem` `write`). -/
theorem Integrity.of_memWriteT (σ : State Z) (ms' : MachineState) (hm : MemOnly σ.machineState ms')
    (hw : ∀ x, ms'.underlyingMemory x ≠ σ.machineState.underlyingMemory x → aag.hasAuthTo {aag.subject} .write x) :
    Integrity aag σ { σ with machineState := ms' } :=
  let h := Integrity.of_frame (aag := aag) (Frame.refl σ)
  { obj := h.obj, cdt := h.cdt, irq := h.irq, rq := h.rq, relq := h.relq,
    asids := fun x a => h.asids x a, hyp := fun x => h.hyp x,
    mem := fun x => by
      by_cases he : ms'.underlyingMemory x = σ.machineState.underlyingMemory x
      · exact .orefl he.symm
      · exact .write (hw x he),
    dev := fun x => .orefl (by rw [hm.dev]),
    fpu := fun x _ => fpuOfState_congr rfl rfl hm.fpu,
    io := fun p => Or.inl rfl }

theorem fl4FpuToFrame_piv {frame : Word}
    (hfr : ∀ n, n < fl4FpuStateSize → aag.hasAuthTo {aag.subject} .write (frame + BitVec.ofNat 64 n)) :
    PIV aag (doMachineOp (fl4FpuToFrame frame) : SMonad Z Unit) := by
  intro s hs x hx
  obtain ⟨ms', e, hm⟩ := doMachineOp_mem hx
  obtain ⟨hmo, hw⟩ := fl4FpuToFrame_spec hm
  rw [e]
  exact ⟨Integrity.of_memWriteT s ms' hmo fun z hz => by
    obtain ⟨n, hn, rfl⟩ := hw z hz
    exact hfr n hn, hs.of_same rfl rfl rfl rfl⟩

theorem MKp.assert (P : Prop) : MKp (NonDet.assert P : NonDet MachineState Unit) := by
  intro ms y hy
  obtain ⟨-, e⟩ := hy
  subst e
  exact MachineKeep.refl _

theorem loadWord_mkp (p : Word) : MKp (loadWord p) := by
  unfold loadWord
  exact MKp.bind (MKp.gets _) fun _ => MKp.bind (MKp.assert _) fun _ => MKp.pure _

theorem PIV.select {α : Type} (A : Set α) : PIV aag (NonDet.select A : SMonad Z α) :=
  PIV.ro fun s y hy => hy.2

/-- `TCBSetBreakpoint` / `TCBUnsetBreakpoint`. -/
theorem invokeFl4Tcb_setBreakpoint_pive (t : ObjRef) (bp vaddr ty size rw : Data) :
    PIVE aag (invokeFl4Tcb (.setBreakpoint t bp vaddr ty size rw) : PMonad Z (List Data)) := by
  simp only [invokeFl4Tcb]
  exact PIVE.returnOk _

theorem invokeFl4Tcb_unsetBreakpoint_pive (t : ObjRef) (bp : Data) :
    PIVE aag (invokeFl4Tcb (.unsetBreakpoint t bp) : PMonad Z (List Data)) := by
  simp only [invokeFl4Tcb]
  exact PIVE.returnOk _

/-- `TCBGetBreakpoint`. -/
theorem invokeFl4Tcb_getBreakpoint_pive (t : ObjRef) (bp : Data) :
    PIVE aag (invokeFl4Tcb (.getBreakpoint t bp) : PMonad Z (List Data)) := by
  simp only [invokeFl4Tcb]
  exact PIVE.liftE (PIV.select _)

/-- `TCBConfigureSingleStepping`. -/
theorem invokeFl4Tcb_singleStep_pive {t : ObjRef} (ho : aag.objAbs t = aag.subject) (bp n : Data) :
    PIVE aag (invokeFl4Tcb (.configureSingleStepping t bp n) : PMonad Z (List Data)) := by
  simp only [invokeFl4Tcb]
  refine PIVE.liftE ?_
  exact PIV.bind (PIV.when _ fun _ => PIV.asUser ho) fun _ => PIV.select _

/-- `TCBFpuTransfer` (`hfr` only for `toFrame`). -/
theorem invokeFl4Tcb_fpuTransfer_pive (t : ObjRef) (toFrame : Bool) (frame : ObjRef)
    (hfr : toFrame = true → ∀ n, n < fl4FpuStateSize → aag.hasAuthTo {aag.subject} .write (frame + BitVec.ofNat 64 n)) :
    PIVE aag (invokeFl4Tcb (.fpuTransfer t toFrame frame) : PMonad Z (List Data)) := by
  simp only [invokeFl4Tcb]
  refine PIVE.ite (toFrame = true) (fun hT => ?_) (fun _ => PIVE.returnOk _)
  exact PIVE.liftE (PIV.bind (fl4FpuToFrame_piv (Z := Z) (aag := aag) (hfr hT)) fun _ => PIV.pure _)

/-- `TCBSetFlags`. -/
theorem invokeFl4Tcb_setFlags_pive [FpuBankP] {t : ObjRef} (ho : aag.objAbs t = aag.subject) (c s : Data) :
    PIVE aag (invokeFl4Tcb (.setFlags t c s) : PMonad Z (List Data)) := by
  simp only [invokeFl4Tcb]
  refine PIVE.liftE ?_
  refine PIV.bind (PIV.threadGet _ _) fun _ => PIV.bind (PIV.pure _) fun _ => PIV.bind ?_ fun _ => ?_
  · exact PIV.threadSet ho fun x => TcbPolEq.flags x _
  · exact PIV.bind (PIV.when _ fun _ => fpuRelease_piv ho) fun _ => PIV.bind (PIV.select _) fun _ => PIV.pure _

/-- `TCBSetTimer`. -/
theorem invokeFl4Tcb_setTimer_pive (t : ObjRef) (d b : Data) :
    PIVE aag (invokeFl4Tcb (.setTimer t d b) : PMonad Z (List Data)) := by
  simp only [invokeFl4Tcb]
  refine PIVE.liftE ?_
  exact PIV.bind (PIV.select _) fun _ =>
    PIV.bind (PIV.modify (Z := Z) _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩) fun _ => PIV.pure _

end

end Fl4Proofs.P4
