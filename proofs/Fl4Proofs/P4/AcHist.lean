/-
P4 (DESIGN.md §9), S1, AArch64: **history-relative integrity triples.** A step-by-step proof (`IV`) needs each
heap update to be one `IntegrityAtomic` step from its own pre-state. A wake-up writes the same TCB three times (state,
registers, scheduling context) and the second and third writes start from a running thread, which no single atomic rule
covers. `IVH aag σ0 P m Q` instead states every outcome relative to a fixed *initial* state `σ0` (`Hold`): the object
clause of the update is discharged by an atomic step **from `σ0`'s object** (`Integrity.update_obj`).
`Hold σ0 σ` = `Integrity aag σ0 σ` and the machine memory view unchanged (so the memory clause stays `orefl`).
No premises.
-/
import Fl4Proofs.P4.AcSetObj

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type}  {aag : PASX L}
variable {ioAbs : Fl4Spec.IoPort → L}

/-- Integrity from the initial state with the memory-visible machine state unchanged. -/
structure Hold (aag : PASX L) (σ0 σ : State Z) : Prop where
  int : Integrity aag ioAbs σ0 σ
  mach : MachineKeep σ0.machineState σ.machineState

theorem Hold.refl (aag : PASX L) (σ : State Z) : Hold aag σ σ := ⟨Integrity.refl _ _, MachineKeep.refl _⟩

/-- A frame step keeps `Hold` (queues are free under `mayEditReadyQueues`). -/
theorem Hold.frameQ {σ0 σ σ' : State Z} (h : Hold aag σ0 σ) (hf : FrameQ σ σ') (hm : aag.mayEditReadyQueues) :
    Hold aag σ0 σ' :=
  ⟨Integrity.trans h.int (Integrity.of_frameQ hf hm), h.mach.trans hf.machine⟩

/-- **One object update from the initial state's object.** The object clause at `p` is an `IntegrityObj` chain from
`σ0`'s object (not from `σ`'s); everything else is `σ`'s, with the object kinds (non-arch) and the FPU view unchanged. -/
theorem Integrity.update_obj {σ0 σ σ' : State Z} (hm : aag.mayEditReadyQueues) (h : Hold aag σ0 σ)
    {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (hk : σ'.kheap = Function.update σ.kheap p (some new))
    (hcdt : σ'.cdt = σ.cdt) (horig : σ'.isOriginalCap = σ.isOriginalCap)
    (hin : σ'.interruptIrqNode = σ.interruptIrqNode) (his : σ'.interruptStates = σ.interruptStates)
    (hmach : MachineKeep σ.machineState σ'.machineState) (harch : σ'.archState = σ.archState)
    (ho : NonArchObj old) (hn : NonArchObj new) (hfpu : ∀ hw, objFpu hw old = objFpu hw new)
    (hobj : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs p)) (σ0.kheap p) (some new)) :
    Hold aag σ0 σ' := by
  refine ⟨?_, h.mach.trans hmach⟩
  have hi := h.int
  exact
  { obj := fun x => by
      by_cases hx : x = p
      · subst hx; rw [hk, Function.update_self] <;> exact hobj
      · rw [hk, Function.update_of_ne hx] <;> exact hi.obj x
    cdt := fun q => by
      have := hi.cdt q
      simpa [cdtView, hcdt, horig] using this
    irq := fun i => by
      have := hi.irq i
      simpa [hin, his] using this
    rq := fun d q => Or.inl hm
    relq := Or.inl hm
    mem := fun x => .orefl (by rw [(h.mach.trans hmach).mem])
    dev := fun x => .orefl (by rw [(h.mach.trans hmach).dev])
    asids := fun x a => by
      have h1 := hi.asids x a
      unfold IntegrityAsids at h1 ⊢
      rw [harch]
      refine ⟨h1.1, fun hx pool hp => ?_⟩
      obtain ⟨⟨pool1, hp1⟩, k1⟩ := h1.2 hx pool hp
      have hxp : x ≠ p := by
        rintro rfl
        rw [hold] at hp1
        cases old <;> simp_all [NonArchObj]
      rw [hk, Function.update_of_ne hxp]
      exact ⟨⟨pool1, hp1⟩, fun pool' h' hne => k1 pool' h' hne⟩
    hyp := fun x => by
      have h1 := hi.hyp x
      have hv : vcpuAt σ' x = vcpuAt σ x := vcpuAt_update_nonarch hold hk ho hn x
      unfold IntegrityHyp at h1 ⊢
      rw [hv, harch, hmach.vcpu]
      exact h1
    fpu := fun x hl => by
      have h1 := hi.fpu x hl
      rw [fpuOfState_eq, fpuOfState_eq, hmach.fpu, hk]
      rw [fpuOfState_eq, fpuOfState_eq] at h1
      by_cases hx : x = p
      · subst hx
        simp only [Function.update_self, hold] at h1 ⊢
        simpa [hfpu] using h1
      · simpa [Function.update_of_ne hx] using h1 }

/-! ### History triples -/

/-- `m` keeps `Hold` relative to the fixed initial state `σ0` and establishes `Q`. -/
def IVH (aag : PASX L) (σ0 : State Z) {α : Type} (P : State Z → Prop) (m : SMonad Z α) (Q : α → State Z → Prop) :
    Prop :=
  ∀ σ, P σ → ∀ x ∈ (m σ).1, Hold aag σ0 x.2 ∧ Q x.1 x.2

variable {σ0 : State Z} {α β : Type} {P : State Z → Prop}

theorem IVH.bind {m : SMonad Z α} {f : α → SMonad Z β} {Q' : α → State Z → Prop} {Q : β → State Z → Prop}
    (h1 : IVH aag σ0 P m Q') (h2 : ∀ a, IVH aag σ0 (fun σ => Hold aag σ0 σ ∧ Q' a σ) (f a) Q) :
    IVH aag σ0 P (m >>= f) Q := by
  intro s hs x hx
  obtain ⟨y, hy, hx'⟩ := hx
  exact h2 y.1 y.2 (h1 s hs y hy) x hx'

theorem IVH.pure (a : α) {Q : α → State Z → Prop} (hQ : ∀ s, P s → Hold aag σ0 s ∧ Q a s) :
    IVH aag σ0 P (Pure.pure a : SMonad Z α) Q := by
  intro s hs x hx
  have : x = (a, s) := hx
  subst this
  exact hQ s hs

theorem IVH.gets (f : State Z → α) {Q : α → State Z → Prop} (hQ : ∀ s, P s → Hold aag σ0 s ∧ Q (f s) s) :
    IVH aag σ0 P (NonDet.gets f : SMonad Z α) Q := by
  intro s hs x hx
  have : x = (f s, s) := hx
  subst this
  exact hQ s hs

theorem IVH.modify (f : State Z → State Z) {Q : Unit → State Z → Prop}
    (hQ : ∀ s, P s → Hold aag σ0 (f s) ∧ Q () (f s)) : IVH aag σ0 P (NonDet.modify f : SMonad Z Unit) Q := by
  intro s hs x hx
  have : x = ((), f s) := hx
  subst this
  exact hQ s hs

theorem IVH.ite (c : Prop) [Decidable c] {m1 m2 : SMonad Z α} {Q : α → State Z → Prop}
    (h1 : c → IVH aag σ0 P m1 Q) (h2 : ¬ c → IVH aag σ0 P m2 Q) : IVH aag σ0 P (if c then m1 else m2) Q := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

theorem IVH.conseq {m : SMonad Z α} {P' : State Z → Prop} {Q Q' : α → State Z → Prop}
    (h : IVH aag σ0 P m Q) (hP : ∀ s, P' s → P s) (hQ : ∀ a s, Q a s → Q' a s) : IVH aag σ0 P' m Q' :=
  fun s hs x hx => ⟨(h s (hP s hs) x hx).1, hQ _ _ (h s (hP s hs) x hx).2⟩

end

end Fl4Proofs.P4
