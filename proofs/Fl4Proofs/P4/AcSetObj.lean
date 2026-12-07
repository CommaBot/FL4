/-
P4 (DESIGN.md §9), S1, AArch64: **integrity of a single object update.** `Integrity.of_setObject`: a state that differs
from `σ` in the object at `p` (a non-arch object before and after, FPU view unchanged), the machine-visible state
unchanged and the queues free (`mayEditReadyQueues`) is integrity-related to `σ` when the object change is an
`IntegrityObj` chain at `p`'s label. `IV.setObject` is the Hoare rule for `setObject`; `threadSet` and
`setSimpleKo` instances follow. No premises.
-/
import Fl4Proofs.P4.AcIrqBranches

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- Objects that are neither ASID pools nor VCPUs (the objects `IntegrityAsids` / `IntegrityHyp` look at). -/
def NonArchObj : KernelObject → Prop
  | .archObj _ => False
  | _ => True

/-- The FPU view of one object (`fpu_of_state`'s per-object part). -/
def objFpu (_ : Unit) : KernelObject → Option FpuState
  | .tcb t => some t.tcbArch.tcbContext.userFpuState
  | _ => none

theorem fpuOfState_eq {Z : Type} (σ : State Z) (t : ObjRef) :
    (tcbOf σ t).map (fun t => t.tcbArch.tcbContext.userFpuState) = (σ.kheap t).bind (objFpu ()) := by
  unfold tcbOf
  cases h : σ.kheap t with
  | none => simp
  | some ko => cases ko <;> simp [objFpu]

theorem vcpuAt_update_nonarch {σ σ' : State Z} {p : ObjRef} {old new : KernelObject}
    (hold : σ.kheap p = some old) (hk : σ'.kheap = Function.update σ.kheap p (some new))
    (ho : NonArchObj old) (hn : NonArchObj new) (x : ObjRef) : vcpuAt σ' x = vcpuAt σ x := by
  unfold vcpuAt
  by_cases hx : x = p
  · subst hx
    rw [hk, Function.update_self, hold]
    cases old <;> cases new <;> simp_all [NonArchObj]
  · rw [hk, Function.update_of_ne hx]

theorem Integrity.of_setObject {σ σ' : State Z} (hm : aag.mayEditReadyQueues) {p : ObjRef} {old new : KernelObject}
    (hold : σ.kheap p = some old) (hk : σ'.kheap = Function.update σ.kheap p (some new))
    (hcdt : σ'.cdt = σ.cdt) (horig : σ'.isOriginalCap = σ.isOriginalCap)
    (hin : σ'.interruptIrqNode = σ.interruptIrqNode) (his : σ'.interruptStates = σ.interruptStates)
    (hmach : MachineKeep σ.machineState σ'.machineState) (harch : σ'.archState = σ.archState)
    (ho : NonArchObj old) (hn : NonArchObj new) (hfpu : ∀ hw, objFpu hw old = objFpu hw new)
    (hobj : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs p)) (some old) (some new)) :
    Integrity aag σ σ' where
  obj x := by
    by_cases hx : x = p
    · subst hx; rw [hk, Function.update_self, hold] <;> exact hobj
    · rw [hk, Function.update_of_ne hx] <;> exact IntegrityObj.refl _ _
  cdt q := Or.inl (by simp [cdtView, hcdt, horig])
  irq i := by rw [hin, his] <;> exact IntegrityIrq.refl _ _ _ _
  rq d p := Or.inl hm
  relq := Or.inl hm
  mem x := .orefl (by rw [hmach.mem])
  dev x := .orefl (by rw [hmach.dev])
  asids x a := by
    unfold IntegrityAsids
    rw [harch]
    refine ⟨fun h => absurd rfl h, fun _ pool hy => ?_⟩
    have hxp : x ≠ p := by
      rintro rfl
      rw [hold] at hy
      cases old <;> simp_all [NonArchObj]
    rw [hk, Function.update_of_ne hxp]
    refine ⟨⟨pool, hy⟩, fun pool' h hne => ?_⟩
    rw [hy] at h
    simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h
    exact absurd h hne
  hyp x := fun _ v hv => by rw [vcpuAt_update_nonarch hold hk ho hn x]; exact Or.inl hv
  fpu x := fun _ => by
    refine fpuOfState_congr ?_ (by rw [harch]) hmach.fpu
    have e : ∀ σ : State Z, (tcbOf σ x).map (fun t => t.tcbArch.tcbContext.userFpuState) = (σ.kheap x).bind (objFpu ()) := by
      intro σ
      unfold tcbOf
      cases h : σ.kheap x with
      | none => simp
      | some ko => cases ko <;> simp [objFpu]
    rw [e, e, hk]
    by_cases hx : x = p
    · subst hx; simp [hold, hfpu ()]
    · simp [Function.update_of_ne hx]
  io q := Or.inl (by rw [harch])

end

end Fl4Proofs.P4
