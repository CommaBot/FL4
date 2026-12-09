/-
P4 (DESIGN.md §9), S2b, AArch64: **machine-only steps** (`initArchObjects`, `archPostResetUntyped`, cache ops) keep
`Integrity` and `PasRefined`: they change only `machineState`, and only its non-memory part
(`MachineKeep`: memory, device state, vcpu and fpu state are kept).
No premises.
-/
import Fl4ProofsA64.P4.AcCsPrim
import Fl4ProofsA64.P4.AcUtRetype

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem nbind_mem {σ α β : Type} {m : NonDet σ α} {f : α → NonDet σ β} {s : σ} {x : β × σ}
    (h : x ∈ ((m >>= f) s).1) : ∃ y ∈ (m s).1, x ∈ (f y.1 y.2).1 := h

/-- Lifted rest-of-machine operations keep the integrity-visible machine state. -/
theorem machineRestLift_keep {α : Type} (f : MachineRestMonad α) :
    ∀ ms a ms', (a, ms') ∈ (machineRestLift f ms).1 → MachineKeep ms ms' := by
  intro ms a ms' h
  unfold machineRestLift at h
  obtain ⟨y1, hy1, h1⟩ := nbind_mem h
  have e1 : y1 = (ms.machineStateRest, ms) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := nbind_mem h1
  have e2 : y2.2 = ms := hy2.2
  obtain ⟨y3, hy3, h3⟩ := nbind_mem h2
  have e3 : y3 = ((), { y2.2 with machineStateRest := y2.1.2 }) := hy3
  subst e3
  have e4 : (a, ms') = (y2.1.1, { y2.2 with machineStateRest := y2.1.2 }) := h3
  have e5 : ms' = { y2.2 with machineStateRest := y2.1.2 } := (Prod.mk.inj e4).2
  subst e5
  rw [e2]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem machineOpLift_keep (f : MachineRestMonad Unit) :
    ∀ ms a ms', (a, ms') ∈ (machineOpLift f ms).1 → MachineKeep ms ms' :=
  machineRestLift_keep _

/-- A state change that only touches `machineState`, keeping its integrity-visible part. -/
def MOnly (σ σ' : State Z) : Prop :=
  ∃ ms', σ' = { σ with machineState := ms' } ∧ MachineKeep σ.machineState ms'

theorem MOnly.refl (σ : State Z) : MOnly σ σ := ⟨σ.machineState, rfl, MachineKeep.refl _⟩

theorem MOnly.trans {σ σ' σ'' : State Z} (h1 : MOnly σ σ') (h2 : MOnly σ' σ'') : MOnly σ σ'' := by
  obtain ⟨m1, rfl, k1⟩ := h1
  obtain ⟨m2, rfl, k2⟩ := h2
  exact ⟨m2, rfl, ⟨k2.mem.trans k1.mem, k2.dev.trans k1.dev, k2.vcpu.trans k1.vcpu, k2.fpu.trans k1.fpu⟩⟩

theorem MOnly.step {σ σ' : State Z} (hp : PasRefined aag σ) (h : MOnly σ σ') :
    Integrity aag σ σ' ∧ PasRefined aag σ' ∧ ReplyKeep σ σ' := by
  obtain ⟨ms, rfl, hk⟩ := h
  exact ⟨Integrity.of_frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hk, rfl⟩,
    PasRefined.of_sameHeap hp rfl rfl rfl (fun s s' h => ⟨hp.objs _ _ _ (.cdt s s' h), hp.objs _ _ _ (.cdtDel s s' h)⟩),
    ReplyKeep.refl _⟩

theorem doMachineOp_MOnly {α : Type} {mop : NonDet MachineState α}
    (hk : ∀ ms a ms', (a, ms') ∈ (mop ms).1 → MachineKeep ms ms') {σ : State Z} {x : α × State Z}
    (h : x ∈ ((doMachineOp mop : SMonad Z α) σ).1) : MOnly σ x.2 := by
  obtain ⟨y, hy, hx1⟩ := h
  have hy' : y = (σ.machineState, σ) := hy
  subst hy'
  obtain ⟨z, hz, hx2⟩ := hx1
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨w, hw, hx3⟩ := hx2
  have hw' : w = ((), { σ with machineState := z.1.2 }) := by
    have : z.2 = σ := hz2
    simpa [NonDet.modify, this] using hw
  subst hw'
  have hx3' : x = (z.1.1, { σ with machineState := z.1.2 }) := hx3
  subst hx3'
  exact ⟨z.1.2, rfl, hk _ _ _ hz1⟩

theorem mapMx_MOnly {α : Type} {f : α → SMonad Z Unit}
    (hf : ∀ a σ y, y ∈ (f a σ).1 → MOnly σ y.2) :
    ∀ (l : List α) {σ : State Z} {x : Unit × State Z}, x ∈ ((NonDet.mapMx f l : SMonad Z Unit) σ).1 → MOnly σ x.2
  | [], σ, x, h => by
    have : x = ((), σ) := h
    subst this
    exact MOnly.refl _
  | a :: tl, σ, x, h => by
    obtain ⟨y, hy, h1⟩ := bind_mem (m := f a) (f := fun _ => NonDet.mapMx f tl) h
    exact (hf a σ y hy).trans (mapMx_MOnly hf tl h1)

theorem initArchObjects_MOnly {ty : ApiObjectType} {dev : Bool} {p : ObjRef} {n sz : Nat} {refs : List ObjRef}
    {σ : State Z} {x : Unit × State Z} (h : x ∈ ((initArchObjects ty dev p n sz refs : SMonad Z Unit) σ).1) :
    MOnly σ x.2 := by
  unfold initArchObjects at h
  split_ifs at h
  · exact mapMx_MOnly (fun a σ y hy => doMachineOp_MOnly (machineOpLift_keep _) hy) refs h
  · exact mapMx_MOnly (fun a σ y hy => doMachineOp_MOnly (machineOpLift_keep _) hy) refs h
  · have : x = ((), σ) := h
    subst this
    exact MOnly.refl _

end

end Fl4ProofsA64.P4
