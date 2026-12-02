/-
FL4's saved host interrupt at VCPU exit (PORTING.md, “FL4 differences”).
The vector can already be in service when another core deactivates its
line before the exit handler takes the gate.
-/
import Fl4Spec.Ext.VirtKernelF

namespace Fl4Spec

noncomputable section
open Classical

variable {Z : Type} [StateExt Z]

/-- A vector saved at VCPU exit still needs its acknowledgement after
the line has become inactive. -/
def handleSavedIrqVF (onCore remoteCur : ObjRef → Bool) (irq : Irq) : SMonad Z Unit := fun s =>
  if irq ≤ maxIRQ ∧ s.interruptStates irq = .irqInactive then
    doMachineOp (do maskInterrupt true irq; ackInterrupt irq) s
  else handleInterruptVF onCore remoteCur irq s

/-- A saved device vector is masked and acknowledged even after deletion
deactivates its line. -/
theorem handleSavedIrqVF_inactive (onCore remoteCur : ObjRef → Bool) (irq : Irq) (s : State Z)
    (hi : irq ≤ maxIRQ) (hs : s.interruptStates irq = .irqInactive) :
    handleSavedIrqVF onCore remoteCur irq s =
      doMachineOp (do maskInterrupt true irq; ackInterrupt irq) s := by
  exact if_pos ⟨hi, hs⟩

theorem handleSavedIrqVF_eq (onCore remoteCur : ObjRef → Bool) (irq : Irq) (s : State Z)
    (h : irq > maxIRQ ∨ s.interruptStates irq ≠ .irqInactive) :
    handleSavedIrqVF onCore remoteCur irq s = handleInterruptVF onCore remoteCur irq s := by
  unfold handleSavedIrqVF
  apply if_neg
  rintro ⟨hi, hs⟩
  exact h.elim (fun hgt => (BitVec.not_lt.2 hi) hgt) (fun ha => ha hs)

/-- Timestamp, VCPU check and budget charge on an unstalled exit. -/
def vcpuExitPrefixVF (stalled : Bool) : SMonad Z Unit :=
  NonDet.unless stalled <| do
    updateTimeStamp
    let ct ← NonDet.gets fun s : State Z => s.curThread
    vmCheckF ct
    let _ ← checkBudget
    pure ()

/-- FL4 `handle_vcpu_exit` with the saved interrupt delivered under the gate. -/
def fl4VcpuExitSavedVF (onCore remoteCur : ObjRef → Bool) (irq : Option Irq) (stalled : Bool) : SMonad Z Unit := do
  vcpuExitPrefixVF stalled
  NonDet.maybeM (handleSavedIrqVF onCore remoteCur) irq
  fl4KernelExitVF onCore remoteCur

private theorem bind_congr_at {S α β : Type} (m : NonDet S α) (k k' : α → NonDet S β) (s : S)
    (h : ∀ x ∈ (m s).1, k x.1 x.2 = k' x.1 x.2) :
    NonDet.bind m k s = NonDet.bind m k' s := by
  have congrOutcome (P : (Set (β × S) × Prop) → Prop) :
      (∃ x ∈ (m s).1, P (k x.1 x.2)) ↔ ∃ x ∈ (m s).1, P (k' x.1 x.2) :=
    exists_congr fun x => and_congr_right fun hx => by rw [h x hx]
  exact Prod.ext (Set.ext fun r => congrOutcome fun p => r ∈ p.1)
    (propext (or_congr Iff.rfl (congrOutcome Prod.snd)))

theorem fl4VcpuExitSavedVF_none (onCore remoteCur : ObjRef → Bool) (stalled : Bool) :
    fl4VcpuExitSavedVF (Z := Z) onCore remoteCur none stalled =
      fl4VcpuExitVF onCore remoteCur none stalled := by
  funext s
  unfold fl4VcpuExitSavedVF fl4VcpuExitVF
  refine bind_congr_at _ _ _ s fun x _ => ?_
  simp [Bind.bind, Pure.pure, NonDet.maybeM, NonDet.bind, NonDet.pure]

/-- The two VCPU-exit entries agree whenever the saved vector is still
active at delivery, or lies above the IRQ table. -/
theorem fl4VcpuExitSavedVF_eq (onCore remoteCur : ObjRef → Bool) (irq : Irq) (stalled : Bool) (s : State Z)
    (h : ∀ x ∈ (vcpuExitPrefixVF stalled s).1, irq > maxIRQ ∨ x.2.interruptStates irq ≠ .irqInactive) :
    fl4VcpuExitSavedVF onCore remoteCur (some irq) stalled s =
      fl4VcpuExitVF onCore remoteCur (some irq) stalled s := by
  unfold fl4VcpuExitSavedVF fl4VcpuExitVF
  refine bind_congr_at _ _ _ s fun x hx => ?_
  change NonDet.bind (handleSavedIrqVF onCore remoteCur irq)
      (fun _ => fl4KernelExitVF onCore remoteCur) x.2 =
    NonDet.bind (handleInterruptVF onCore remoteCur irq)
      (fun _ => fl4KernelExitVF onCore remoteCur) x.2
  unfold NonDet.bind
  rw [handleSavedIrqVF_eq onCore remoteCur irq x.2 (h x hx)]

end

end Fl4Spec
