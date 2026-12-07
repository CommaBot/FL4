/-
P4 (DESIGN.md §9), S3b-A2, AArch64: **the VCPU flush keeps the current thread and the TCB objects** (the mechanical hook `hFl`
of `decPost_injArch`). A class `IsTK` (current thread and every TCB object kept) with the combinators and leaves
`fl4VcpuFlush` is built from (machine-state operations, VCPU object writes, the arch-state `modify`). New module.
-/
import Fl4ProofsA64.P4.AcArmRestOwn

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

/-- Every outcome of `m` has the start state's current thread, and keeps every TCB object. -/
class IsTK {α : Type} (m : SMonad Unit α) : Prop where
  tk : ∀ τ : State Unit, ∀ x ∈ (m τ).1, x.2.curThread = τ.curThread ∧
    ∀ q tc, τ.kheap q = some (.tcb tc) → x.2.kheap q = some (.tcb tc)

section
variable {α β : Type}

instance tkPure (a : α) : IsTK (Pure.pure a : SMonad Unit α) :=
  ⟨fun s x hx => by have : x = (a, s) := hx; subst this; exact ⟨rfl, fun _ _ h => h⟩⟩
instance tkPure' (a : α) : IsTK (NonDet.pure a : SMonad Unit α) :=
  ⟨fun s x hx => by have : x = (a, s) := hx; subst this; exact ⟨rfl, fun _ _ h => h⟩⟩
instance tkGets (f : State Unit → α) : IsTK (NonDet.gets f : SMonad Unit α) :=
  ⟨fun s x hx => by have : x = (f s, s) := hx; subst this; exact ⟨rfl, fun _ _ h => h⟩⟩
instance tkFail : IsTK (NonDet.fail : SMonad Unit α) := ⟨fun _ x hx => absurd hx (by simp [NonDet.fail])⟩
instance tkBind (m : SMonad Unit α) (f : α → SMonad Unit β) [h1 : IsTK m] [h2 : ∀ a, IsTK (f a)] :
    IsTK (m >>= f) :=
  ⟨fun s x hx => by
    obtain ⟨y, hy, hx'⟩ := hx
    obtain ⟨c1, k1⟩ := h1.tk s y hy
    obtain ⟨c2, k2⟩ := (h2 y.1).tk y.2 x hx'
    exact ⟨c2.trans c1, fun q tc h => k2 q tc (k1 q tc h)⟩⟩
instance tkIte (c : Prop) (d : Decidable c) (m1 m2 : SMonad Unit α) [h1 : IsTK m1] [h2 : IsTK m2] :
    IsTK (@ite _ c d m1 m2) := ⟨by
  intro s x hx
  by_cases hc : c
  · rw [if_pos hc] at hx; exact h1.tk s x hx
  · rw [if_neg hc] at hx; exact h2.tk s x hx⟩
instance tkWhen (c : Prop) (d : Decidable c) (m : SMonad Unit Unit) [h : IsTK m] : IsTK (@NonDet.when _ c d m) := by
  unfold NonDet.when; infer_instance
instance tkMapM {γ : Type} (f : γ → SMonad Unit β) (l : List γ) [h : ∀ c, IsTK (f c)] : IsTK (NonDet.mapM f l) := by
  induction l with
  | nil => unfold NonDet.mapM; infer_instance
  | cons a tl ih =>
    unfold NonDet.mapM
    haveI := ih
    show IsTK ((f a) >>= fun b => (NonDet.mapM f tl) >>= fun bs => (NonDet.pure (b :: bs) : SMonad Unit (List β)))
    infer_instance
end

instance tkDoMachineOp {α : Type} (mop : NonDet MachineState α) : IsTK (doMachineOp mop : SMonad Unit α) :=
  ⟨fun s x hx => by
    obtain ⟨ms', e, -⟩ := doMachineOp_mem hx
    rw [e]
    exact ⟨rfl, fun _ _ h => h⟩⟩

/-- A `modify` of the arch state. -/
instance tkModifyArch (g : State Unit → ArchState) :
    IsTK (NonDet.modify (fun s : State Unit => { s with archState := g s }) : SMonad Unit Unit) :=
  ⟨fun s x hx => by have : x = ((), _) := hx; subst this; exact ⟨rfl, fun _ _ h => h⟩⟩

instance tkGetVcpu (p : ObjRef) : IsTK (getVcpu p : SMonad Unit Vcpu) :=
  ⟨fun s x hx => by
    obtain ⟨hk, e⟩ := getVcpu_mem hx
    rw [e]
    exact ⟨rfl, fun _ _ h => h⟩⟩

instance tkSetVcpu (p : ObjRef) (v : Vcpu) : IsTK (setVcpu p v : SMonad Unit Unit) :=
  ⟨fun s x hx => by
    unfold setVcpu setObject at hx
    obtain ⟨y, hy, h1⟩ := bind_mem hx
    obtain ⟨old, hk, rfl⟩ := getObject_memC hy
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have hP := hy2.1
    have hy2' : y2 = ((), s) := hy2.2
    subst hy2'
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    have hy3' : y3 = (s, s) := hy3
    subst hy3'
    have e : x = ((), updHeap s p (.archObj (.vcpu v))) := h3
    subst e
    refine ⟨rfl, fun q tc hq => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      rw [hk] at hq
      cases hq
      simp [aType] at hP
    · simpa [updHeap, Function.update_of_ne hqp] using hq⟩

instance tkVcpuUpdate (p : ObjRef) (f : Vcpu → Vcpu) : IsTK (vcpuUpdate p f : SMonad Unit Unit) := by
  unfold vcpuUpdate; infer_instance

instance tkMapMx {γ : Type} (f : γ → SMonad Unit Unit) (l : List γ) [h : ∀ c, IsTK (f c)] :
    IsTK (NonDet.mapMx f l) := by
  induction l with
  | nil => unfold NonDet.mapMx; infer_instance
  | cons a tl ih =>
    unfold NonDet.mapMx
    haveI := ih
    show IsTK ((f a) >>= fun _ => (NonDet.mapMx f tl : SMonad Unit Unit))
    infer_instance

instance tkVcpuInvalidateActive : IsTK (vcpuInvalidateActive : SMonad Unit Unit) := by
  unfold vcpuInvalidateActive
  refine tkBind _ _ (h2 := fun curV => ?_)
  dsimp only
  split <;> first | infer_instance | (unfold vcpuDisable disableVirtTimer; dsimp only; infer_instance)

instance tkVcpuSave (vb : Option (ObjRef × Bool)) : IsTK (vcpuSave vb : SMonad Unit Unit) := by
  unfold vcpuSave
  split
  · unfold vcpuSaveRegRange disableVirtTimer vcpuSaveReg vgicUpdateLr vgicUpdate
    infer_instance
  · infer_instance

instance tkFlush (vc : ObjRef) : IsTK (fl4VcpuFlush vc : SMonad Unit Unit) := by
  unfold fl4VcpuFlush vcpuFlush
  infer_instance

/-- **`hFl`**: the VCPU flush keeps the current thread and the TCB objects. -/
theorem fl4VcpuFlush_tk (vc : ObjRef) (τ : State Unit) (x : Unit × State Unit)
    (h : x ∈ ((fl4VcpuFlush vc : SMonad Unit Unit) τ).1) :
    x.2.curThread = τ.curThread ∧ ∀ q tc, τ.kheap q = some (.tcb tc) → x.2.kheap q = some (.tcb tc) :=
  (tkFlush vc).tk τ x h

end

end Fl4ProofsA64.P4
