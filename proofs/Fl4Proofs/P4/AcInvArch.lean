/-
P4 (DESIGN.md §9), S2f, x86 X2 Batch 2: **the arch arms of `archPerformInvocation` that do not map** (l4v `arch_invoke_*_pas_refined`): the I/O port
invocation (`in` / `out` through the machine) and `pageGetAddr` (a pure read). `[P] X86HwP` (`AcX86Hw`) supplies the machine laws.
-/
import Fl4Proofs.P4.AcVsFin
import Fl4Proofs.P4.AcX86Hw
import Fl4Proofs.P4.AcCsIns
import Fl4Proofs.P4.AcFinEmpty

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem in8_mkp [X86HwP] (p : Word16) : MKp (in8 p) := by
  unfold in8; exact MKp.bind (MKp.machineOpLift _ (X86HwP.laws.in8 p)) fun _ => MKp.gets _

theorem in16_mkp [X86HwP] (p : Word16) : MKp (in16 p) := by
  unfold in16; exact MKp.bind (MKp.machineOpLift _ (X86HwP.laws.in16 p)) fun _ => MKp.gets _

theorem in32_mkp [X86HwP] (p : Word16) : MKp (in32 p) := by
  unfold in32; exact MKp.bind (MKp.machineOpLift _ (X86HwP.laws.in32 p)) fun _ => MKp.gets _

theorem portIn_piv {f : MachineMonad Data} (hf : MKp f) : PIV aag (portIn f : SMonad Z (List Data)) := by
  unfold portIn; exact PIV.bind (PIV.doMachineOp hf) fun _ => PIV.pure _

theorem portOut_piv {n : Nat} {f : BitVec n → MachineMonad Unit} {w : BitVec n} (hf : MKp (f w)) :
    PIV aag (portOut f w : SMonad Z (List Data)) := by
  unfold portOut; exact PIV.bind (PIV.doMachineOp hf) fun _ => PIV.pure _

/-- **`performIoPortInvocation`** keeps `Integrity` and `PasRefined`: it only talks to the machine. -/
theorem performIoPortInvocation_piv [X86HwP] (i : IoPortInvocation) :
    PIV aag (performIoPortInvocation i : SMonad Z (List Data)) := by
  cases i with
  | ioPortInvocation port pd =>
    unfold performIoPortInvocation
    cases pd with
    | ioPortIn8 => exact portIn_piv (in8_mkp port)
    | ioPortIn16 => exact portIn_piv (in16_mkp port)
    | ioPortIn32 => exact portIn_piv (in32_mkp port)
    | ioPortOut8 w => exact portOut_piv (MKp.machineOpLift _ (X86HwP.laws.out8 _ _))
    | ioPortOut16 w => exact portOut_piv (MKp.machineOpLift _ (X86HwP.laws.out16 _ _))
    | ioPortOut32 w => exact portOut_piv (MKp.machineOpLift _ (X86HwP.laws.out32 _ _))

/-- **`setIoportMask`** keeps `Integrity` and `PasRefined` when the subject controls the labels of the ports it changes (the `io` field). -/
theorem setIoportMask_step {σ : State Z} (hp : PasRefined aag σ) {f l : IoPort} {v : Bool}
    (hio : ∀ q, f ≤ q → q ≤ l → aag.hasAuthToLabel {aag.subject} .control (HasIoAbs.ioAbs q))
    {x : Unit × State Z} (h : x ∈ ((setIoportMask f l v : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold setIoportMask at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e : x = ((), { σ with archState := { σ.archState with
      x64AllocatedIoPorts := fun p => if p ≥ f ∧ p ≤ l then v else σ.archState.x64AllocatedIoPorts p } }) := by
    have a1 : y1 = (σ.archState.x64AllocatedIoPorts, σ) := hy1
    subst a1
    have a2 := pure_mem hy2
    subst a2
    exact h2
  subst e
  refine ⟨{ Integrity.refl aag σ with io := fun q => ?_ }, hp.of_same rfl rfl rfl rfl⟩
  by_cases hq : q ≥ f ∧ q ≤ l
  · exact Or.inr (hio q hq.1 hq.2)
  · exact Or.inl (by simp [hq])

/-- **`performIoportControlInvocation`**: the mask is set for ports the subject controls (premise `hio`, from the decode / the control cap) and the new
I/O port cap is inserted into a slot of the subject; its policy edges are `hio`'s. -/
theorem performIoportControl_step {σ : State Z} (hp : PasRefined aag σ) {f l : IoPort} {dest ctl : CslotPtr}
    (hs : aag.objAbs ctl.1 = aag.subject) (hd : aag.objAbs dest.1 = aag.subject)
    (hio : ∀ q, f ≤ q → q ≤ l → aag.hasAuthToLabel {aag.subject} .control (HasIoAbs.ioAbs q))
    {x : Unit × State Z}
    (h : x ∈ ((performIoportControlInvocation (.ioPortControlInvocation f l dest ctl) : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold performIoportControlInvocation at h
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨I1, P1⟩ := setIoportMask_step hp hio h1
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
  have e2 := pure_mem h3
  have hs2 : s2 = s1 := (Prod.mk.inj e2).2
  rw [hs2] at h4
  obtain ⟨I2, P2⟩ := capInsert_step_gen P1 hs hd (fun _ s5 _ _ =>
    { objs := fun a o ho _ => by simp [objRefsAc, archObjRefsAc, aobjRef] at ho
      untyped := fun o ho => by simp [untypedRange] at ho
      reply := fun r r' rep t a hc => by cases hc
      replyLbl := fun r r' hc => by cases hc
      replyGrantOk := fun r r' hc => by cases hc
      asid := fun a asid hc ha => by
        cases hc
        simp [acapAsid] at ha
      irq := fun i hi => by simp [capIrqsControlled] at hi
      io := fun f' l' o q hc hf hl => by
        cases hc
        obtain ⟨s, hs', hpol⟩ := hio q hf hl
        rw [hd]
        have : s = aag.subject := hs'
        subst this
        exact hpol }) h4
  exact ⟨Integrity.trans I1 I2, P2⟩

end

end Fl4Proofs.P4
