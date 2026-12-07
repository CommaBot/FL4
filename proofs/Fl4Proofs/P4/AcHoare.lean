/-
P4 (DESIGN.md §9), S1, AArch64: **the Hoare base for integrity proofs** (l4v: the `integrity` triples of
`Access_AC.thy` and the `wp` rules they use). `IV aag P m Q` says: from any state satisfying `P`, every outcome of `m`
is `Integrity`-related to the start state and satisfies `Q` (a postcondition that carries `PasRefined` and the other
state facts the next step needs). `IV.bind` chains two steps by `Integrity.trans`; this is why S0 proved transitivity.

* `Frame σ σ'`: a state change that leaves the objects, CDT, IRQ table, queues, arch state and the memory-visible
  machine state alone (timestamps, flags, scheduler action, current thread, machine counters) is integrity-neutral
  (`Integrity.of_frame`).
* rules for `pure`, `gets`, `modify`, `fail`, `bind`, `if`, `when`, `selectF` and `doMachineOp`.
No premises.
-/
import Fl4Proofs.P4.AcTrans

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] 

/-! ### The frame lemma -/

/-- The machine components `Integrity` reads. -/
structure MachineKeep (ms ms' : MachineState) : Prop where
  mem : ms'.underlyingMemory = ms.underlyingMemory
  dev : ms'.deviceState = ms.deviceState
  fpu : readFpuStateVal ms'.machineStateRest = readFpuStateVal ms.machineStateRest

theorem MachineKeep.refl (ms : MachineState) : MachineKeep ms ms := ⟨rfl, rfl, rfl⟩

/-- An opaque machine operation that keeps the hardware FPU image. -/
def FpuKeeps (f : MachineRestMonad Unit) : Prop :=
  ∀ mr a mr', (a, mr') ∈ (f mr).1 → readFpuStateVal mr' = readFpuStateVal mr

/-- **[P]** FPU register-bank semantics of the `opaque` machine operations (l4v `consts'`). -/
class FpuBankP : Prop where
  write : ∀ v mr, (writeFpuStateImpl v mr).1.Nonempty ∧ ∀ y ∈ (writeFpuStateImpl v mr).1, readFpuStateVal y.2 = v
  enable : FpuKeeps enableFpuImpl
  disable : FpuKeeps disableFpuImpl
  deadline : ∀ d, FpuKeeps (setDeadlineImpl d)

/-- A state change `Integrity` cannot see. -/
structure Frame (σ σ' : State Z) : Prop where
  kheap : σ'.kheap = σ.kheap
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap
  irqNode : σ'.interruptIrqNode = σ.interruptIrqNode
  irqState : σ'.interruptStates = σ.interruptStates
  rq : σ'.readyQueues = σ.readyQueues
  relq : σ'.releaseQueue = σ.releaseQueue
  machine : MachineKeep σ.machineState σ'.machineState
  arch : σ'.archState = σ.archState

theorem Frame.refl (σ : State Z) : Frame σ σ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩

theorem IntegrityAsids.of_eq {aag : PASX L} {subjects : Set L} {σ σ' : State Z} (hk : σ'.kheap = σ.kheap)
    (ha : σ'.archState = σ.archState) (x : ObjRef) (a : Asid) : IntegrityAsids aag subjects x a σ σ' := by
  unfold IntegrityAsids
  rw [hk, ha]
  refine ⟨fun h => absurd rfl h, fun _ pool hy => ⟨⟨pool, hy⟩, fun pool' h hne => ?_⟩⟩
  rw [hy] at h
  simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h
  exact absurd h hne

theorem Integrity.of_frame {aag : PASX L} {σ σ' : State Z} (h : Frame σ σ') : Integrity aag σ σ' where
  obj x := by rw [h.kheap] <;> exact IntegrityObj.refl _ _
  cdt q := Or.inl (by simp [cdtView, h.cdt, h.orig])
  irq i := by rw [h.irqNode, h.irqState] <;> exact IntegrityIrq.refl _ _ _ _
  rq d p := by rw [h.rq] <;> exact IntegrityRq.refl _ _ _ _
  relq := by rw [h.relq] <;> exact IntegrityRelQ.refl _ _ _ _
  mem x := .orefl (by rw [h.machine.mem])
  dev x := .orefl (by rw [h.machine.dev])
  asids x a := IntegrityAsids.of_eq h.kheap h.arch x a
  hyp x := fun _ v hv => by
    have e : vcpuAt σ' x = vcpuAt σ x := by simp [vcpuAt, h.kheap]
    rw [e]; exact Or.inl hv
  fpu x := fun _ => by
    refine fpuOfState_congr ?_ (by rw [h.arch]) h.machine.fpu
    have : tcbOf σ' x = tcbOf σ x := by simp [tcbOf, h.kheap]
    rw [this]
  io p := Or.inl (by rw [h.arch])

/-! ### The triple -/

/-- `m` preserves integrity from states satisfying `P` and establishes `Q`. -/
def IV (aag : PASX L) {α : Type} (P : State Z → Prop) (m : SMonad Z α) (Q : α → State Z → Prop) : Prop :=
  ∀ σ, P σ → ∀ x ∈ (m σ).1, Integrity aag σ x.2 ∧ Q x.1 x.2

variable {aag : PASX L} {α β : Type} {P : State Z → Prop} {Q : α → State Z → Prop}
  {Qu : Unit → State Z → Prop}

theorem IV.conseq {m : SMonad Z α} {P' : State Z → Prop} {Q' : α → State Z → Prop}
    (h : IV aag P m Q) (hP : ∀ s, P' s → P s) (hQ : ∀ a s, Q a s → Q' a s) : IV aag P' m Q' :=
  fun s hs x hx => ⟨(h s (hP s hs) x hx).1, hQ _ _ (h s (hP s hs) x hx).2⟩

theorem IV.pure (a : α) (hQ : ∀ s, P s → Q a s) : IV aag P (Pure.pure a : SMonad Z α) Q := by
  intro s hs x hx
  have : x = (a, s) := hx
  subst this
  exact ⟨Integrity.refl _ _, hQ s hs⟩

theorem IV.gets (f : State Z → α) (hQ : ∀ s, P s → Q (f s) s) : IV aag P (NonDet.gets f : SMonad Z α) Q := by
  intro s hs x hx
  have : x = (f s, s) := hx
  subst this
  exact ⟨Integrity.refl _ _, hQ s hs⟩

theorem IV.modify (f : State Z → State Z) (hI : ∀ s, P s → Integrity aag s (f s))
    (hQ : ∀ s, P s → Qu () (f s)) : IV aag P (NonDet.modify f : SMonad Z Unit) Qu := by
  intro s hs x hx
  have : x = ((), f s) := hx
  subst this
  exact ⟨hI s hs, hQ s hs⟩

theorem IV.modify_frame (f : State Z → State Z) (hF : ∀ s, P s → Frame s (f s))
    (hQ : ∀ s, P s → Qu () (f s)) : IV aag P (NonDet.modify f : SMonad Z Unit) Qu :=
  IV.modify f (fun s hs => Integrity.of_frame (hF s hs)) hQ

theorem IV.fail : IV aag P (NonDet.fail : SMonad Z α) Q := fun _ _ x hx => absurd hx (by simp [NonDet.fail])

theorem IV.bind {m : SMonad Z α} {f : α → SMonad Z β} {Q' : α → State Z → Prop} {R : β → State Z → Prop}
    (h1 : IV aag P m Q') (h2 : ∀ a, IV aag (Q' a) (f a) R) : IV aag P (m >>= f) R := by
  intro s hs x hx
  obtain ⟨y, hy, hx'⟩ := hx
  obtain ⟨i1, q1⟩ := h1 s hs y hy
  obtain ⟨i2, q2⟩ := h2 y.1 y.2 q1 x hx'
  exact ⟨Integrity.trans i1 i2, q2⟩

theorem IV.ite (c : Prop) [Decidable c] {m1 m2 : SMonad Z α} (h1 : c → IV aag P m1 Q)
    (h2 : ¬ c → IV aag P m2 Q) : IV aag P (if c then m1 else m2) Q := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

theorem IV.when (c : Prop) [Decidable c] {m : SMonad Z Unit} (h : c → IV aag P m Qu)
    (hn : ∀ s, P s → ¬ c → Qu () s) : IV aag P (NonDet.when c m) Qu := by
  unfold NonDet.when
  refine IV.ite c h fun hc => IV.pure () fun s hs => hn s hs hc

/-- `selectF` leaves the state alone. -/
theorem IV.selectF (S : Set α × Prop) (hQ : ∀ a, a ∈ S.1 → ∀ s, P s → Q a s) :
    IV aag P (NonDet.selectF S : SMonad Z α) Q := by
  intro s hs x hx
  obtain ⟨hx1, hx2⟩ := hx
  have : x = (x.1, s) := by rw [← hx2]
  rw [this]
  exact ⟨Integrity.refl _ _, hQ x.1 hx1 s hs⟩

/-- A machine operation that keeps the integrity-visible machine state. -/
theorem IV.doMachineOp (mop : NonDet MachineState α)
    (hk : ∀ ms a ms', (a, ms') ∈ (mop ms).1 → MachineKeep ms ms')
    (hQ : ∀ a s ms', P s → (a, ms') ∈ (mop s.machineState).1 → Q a { s with machineState := ms' }) :
    IV aag P (doMachineOp mop : SMonad Z α) Q := by
  intro s hs x hx
  obtain ⟨y, hy, hx1⟩ := hx
  have hy' : y = (s.machineState, s) := hy
  subst hy'
  obtain ⟨z, hz, hx2⟩ := hx1
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨w, hw, hx3⟩ := hx2
  have hw' : w = ((), { s with machineState := z.1.2 }) := by
    have : z.2 = s := hz2
    simpa [NonDet.modify, this] using hw
  subst hw'
  have hx3' : x = (z.1.1, { s with machineState := z.1.2 }) := hx3
  subst hx3'
  have hmem : (z.1.1, z.1.2) ∈ (mop s.machineState).1 := hz1
  exact ⟨Integrity.of_frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hk _ _ _ hmem, rfl⟩, hQ _ _ _ hs hmem⟩

end

end Fl4Proofs.P4
