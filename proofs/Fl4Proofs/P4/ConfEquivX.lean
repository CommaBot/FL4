/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C0: `states_equiv_for`** on the deterministic state `State DetExt`
(l4v `InfoFlow.states_equiv_for`, with the X64 `equiv_asid`, `equiv_fpu` and I/O ports).

x86 has no current VCPU in `ArchState`: all VCPU state is in the heap object, so `kheap` equality covers it. The hardware FPU image
is `readFpuStateVal` of `machineStateRest`, observed for the owner only. `irqMasks` is equal unconditionally; `x64IrqState`
is compared on the readable IRQs; the allocated-port bitmap on the readable ports (`HasIoAbs.ioAbs`).
Not compared: `x64CurrentCr3`, the TLB. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.AcIntegrity
import Fl4AcBase.ConfPolicy

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- l4v `equiv_for`. -/
def EquivForX {γ α β : Type} (P : α → Prop) (f : γ → α → β) (c c' : γ) : Prop := ∀ x, P x → f c x = f c' x

theorem EquivForX.refl {γ α β : Type} {P : α → Prop} {f : γ → α → β} (c : γ) : EquivForX P f c c := fun _ _ => rfl
theorem EquivForX.symm {γ α β : Type} {P : α → Prop} {f : γ → α → β} {c c' : γ} (h : EquivForX P f c c') : EquivForX P f c' c :=
  fun x hx => (h x hx).symm
theorem EquivForX.trans {γ α β : Type} {P : α → Prop} {f : γ → α → β} {c c' c'' : γ} (h : EquivForX P f c c')
    (h' : EquivForX P f c' c'') : EquivForX P f c c'' := fun x hx => (h x hx).trans (h' x hx)
theorem EquivForX.mono {γ α β : Type} {P P' : α → Prop} {f : γ → α → β} {c c' : γ} (h : EquivForX P f c c')
    (hP : ∀ x, P' x → P x) : EquivForX P' f c c' := fun x hx => h x (hP x hx)

/-- l4v `equiv_machine_state`: memory and device state on the readable addresses. -/
def EquivMachineX (P : ObjRef → Prop) (m m' : MachineState) : Prop :=
  EquivForX P MachineState.underlyingMemory m m' ∧ EquivForX P MachineState.deviceState m m'

/-- The ASID pool at `p`, if any. -/
def asidPoolOfX (σ : State DetExt) (p : ObjRef) : Option (BitVec 9 → Option ObjRef) :=
  match σ.kheap p with
  | some (.archObj (.asidPool pool)) => some pool
  | _ => none

/-- l4v `equiv_asid` (X64): the table entry for the ASID's high bits and the pool's entry for its low bits. -/
def EquivAsidX (a : Asid) (s s' : State DetExt) : Prop :=
  s.archState.x64AsidTable (asidHighBitsOf a) = s'.archState.x64AsidTable (asidHighBitsOf a) ∧
  ∀ p, s.archState.x64AsidTable (asidHighBitsOf a) = some p →
    ((∃ q, asidPoolOfX s p = some q) ↔ (∃ q, asidPoolOfX s' p = some q)) ∧
    ∀ q q', asidPoolOfX s p = some q → asidPoolOfX s' p = some q' → q (asidLowBitsOf a) = q' (asidLowBitsOf a)

/-- l4v `hw_fpu_of`: the hardware FPU image and enable bit, visible for the current owner only. -/
def hwFpuOfX (σ : State DetExt) (t : ObjRef) : Option (FpuState × Bool) :=
  if σ.archState.x64CurrentFpuOwner = some t then some (readFpuStateVal σ.machineState.machineStateRest, σ.machineState.fpuEnabled) else none

/-- l4v `equiv_fpu`. -/
def EquivFpuX (P : ObjRef → Prop) (s s' : State DetExt) : Prop := EquivForX P hwFpuOfX s s'

/-- l4v `states_equiv_for P Q R S`, with the I/O ports `T`. The release queue is compared as its restriction to `P` (**FL4 MCS**). -/
structure StatesEquivForX (P : ObjRef → Prop) (Q : Irq → Prop) (R : Asid → Prop) (S : Domain → Prop) (T : IoPort → Prop)
    (s s' : State DetExt) : Prop where
  kheap : EquivForX P (fun σ : State DetExt => σ.kheap) s s'
  machine : EquivMachineX P s.machineState s'.machineState
  cdt : EquivForX (fun p : CslotPtr => P p.1) (fun σ : State DetExt => σ.cdt) s s'
  cdtList : EquivForX (fun p : CslotPtr => P p.1) (fun σ : State DetExt => σ.exst.cdtListInternal) s s'
  isOriginal : EquivForX (fun p : CslotPtr => P p.1) (fun σ : State DetExt => σ.isOriginalCap) s s'
  irqStates : EquivForX Q (fun σ : State DetExt => σ.interruptStates) s s'
  irqNode : EquivForX Q (fun σ : State DetExt => σ.interruptIrqNode) s s'
  x64Irq : EquivForX Q (fun σ : State DetExt => σ.archState.x64IrqState) s s'
  irqMasks : s.machineState.irqMasks = s'.machineState.irqMasks
  ioPorts : EquivForX T (fun σ : State DetExt => σ.archState.x64AllocatedIoPorts) s s'
  readyQueues : EquivForX S (fun σ : State DetExt => σ.readyQueues) s s'
  asids : ∀ a, a ≠ 0 → R a → EquivAsidX a s s'
  fpu : EquivFpuX P s s'
  releaseQueue : s.releaseQueue.filter (fun t => decide (P t)) = s'.releaseQueue.filter (fun t => decide (P t))

namespace EquivAsidX

theorem refl (a : Asid) (s : State DetExt) : EquivAsidX a s s :=
  ⟨rfl, fun _ _ => ⟨Iff.rfl, fun q q' h h' => by rw [h] at h'; cases h'; rfl⟩⟩

theorem symm {a : Asid} {s s' : State DetExt} (h : EquivAsidX a s s') : EquivAsidX a s' s := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.symm, fun p hp => ?_⟩
  obtain ⟨h3, h4⟩ := h2 p (h1 ▸ hp)
  exact ⟨h3.symm, fun q q' hq hq' => (h4 q' q hq' hq).symm⟩

theorem trans {a : Asid} {s s' s'' : State DetExt} (h : EquivAsidX a s s') (h' : EquivAsidX a s' s'') : EquivAsidX a s s'' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  refine ⟨h1.trans h1', fun p hp => ?_⟩
  obtain ⟨h3, h4⟩ := h2 p hp
  obtain ⟨h3', h4'⟩ := h2' p (h1 ▸ hp)
  refine ⟨h3.trans h3', fun q q'' hq hq'' => ?_⟩
  obtain ⟨q', hq'⟩ := h3.1 ⟨q, hq⟩
  exact (h4 q q' hq hq').trans (h4' q' q'' hq' hq'')

end EquivAsidX

namespace StatesEquivForX

variable {P P' : ObjRef → Prop} {Q Q' : Irq → Prop} {R R' : Asid → Prop} {S S' : Domain → Prop} {T T' : IoPort → Prop}
  {s s' s'' : State DetExt}

theorem refl (P Q R S T) (s : State DetExt) : StatesEquivForX P Q R S T s s where
  kheap := EquivForX.refl _
  machine := ⟨EquivForX.refl _, EquivForX.refl _⟩
  cdt := EquivForX.refl _
  cdtList := EquivForX.refl _
  isOriginal := EquivForX.refl _
  irqStates := EquivForX.refl _
  irqNode := EquivForX.refl _
  x64Irq := EquivForX.refl _
  irqMasks := rfl
  ioPorts := EquivForX.refl _
  readyQueues := EquivForX.refl _
  asids := fun a _ _ => EquivAsidX.refl a s
  fpu := EquivForX.refl _
  releaseQueue := rfl

theorem symm (h : StatesEquivForX P Q R S T s s') : StatesEquivForX P Q R S T s' s where
  kheap := h.kheap.symm
  machine := ⟨h.machine.1.symm, h.machine.2.symm⟩
  cdt := h.cdt.symm
  cdtList := h.cdtList.symm
  isOriginal := h.isOriginal.symm
  irqStates := h.irqStates.symm
  irqNode := h.irqNode.symm
  x64Irq := h.x64Irq.symm
  irqMasks := h.irqMasks.symm
  ioPorts := h.ioPorts.symm
  readyQueues := h.readyQueues.symm
  asids := fun a ha hr => (h.asids a ha hr).symm
  fpu := h.fpu.symm
  releaseQueue := h.releaseQueue.symm

theorem trans (h : StatesEquivForX P Q R S T s s') (h' : StatesEquivForX P Q R S T s' s'') : StatesEquivForX P Q R S T s s'' where
  kheap := h.kheap.trans h'.kheap
  machine := ⟨h.machine.1.trans h'.machine.1, h.machine.2.trans h'.machine.2⟩
  cdt := h.cdt.trans h'.cdt
  cdtList := h.cdtList.trans h'.cdtList
  isOriginal := h.isOriginal.trans h'.isOriginal
  irqStates := h.irqStates.trans h'.irqStates
  irqNode := h.irqNode.trans h'.irqNode
  x64Irq := h.x64Irq.trans h'.x64Irq
  irqMasks := h.irqMasks.trans h'.irqMasks
  ioPorts := h.ioPorts.trans h'.ioPorts
  readyQueues := h.readyQueues.trans h'.readyQueues
  asids := fun a ha hr => (h.asids a ha hr).trans (h'.asids a ha hr)
  fpu := h.fpu.trans h'.fpu
  releaseQueue := h.releaseQueue.trans h'.releaseQueue

/-- The filtered-list equality shrinks with the predicate. -/
theorem filter_decide_mono {α : Type} {P P' : α → Prop} (hP : ∀ x, P' x → P x) {l l' : List α}
    (e : l.filter (fun t => decide (P t)) = l'.filter (fun t => decide (P t))) :
    l.filter (fun t => decide (P' t)) = l'.filter (fun t => decide (P' t)) := by
  have key : ∀ m : List α, m.filter (fun t => decide (P' t)) = (m.filter (fun t => decide (P t))).filter (fun t => decide (P' t)) := by
    intro m
    rw [List.filter_filter]; apply List.filter_congr; intro x _
    by_cases hx : P' x <;> simp [hx, hP x]
  rw [key l, key l', e]

/-- Equality on larger sets implies equality on smaller ones. -/
theorem mono (h : StatesEquivForX P Q R S T s s') (hP : ∀ x, P' x → P x) (hQ : ∀ x, Q' x → Q x) (hR : ∀ x, R' x → R x)
    (hS : ∀ x, S' x → S x) (hT : ∀ x, T' x → T x) : StatesEquivForX P' Q' R' S' T' s s' where
  kheap := h.kheap.mono hP
  machine := ⟨h.machine.1.mono hP, h.machine.2.mono hP⟩
  cdt := h.cdt.mono fun _ hx => hP _ hx
  cdtList := h.cdtList.mono fun _ hx => hP _ hx
  isOriginal := h.isOriginal.mono fun _ hx => hP _ hx
  irqStates := h.irqStates.mono hQ
  irqNode := h.irqNode.mono hQ
  x64Irq := h.x64Irq.mono hQ
  irqMasks := h.irqMasks
  ioPorts := h.ioPorts.mono hT
  readyQueues := h.readyQueues.mono hS
  asids := fun a ha hr => h.asids a ha (hR a hr)
  fpu := h.fpu.mono hP
  releaseQueue := filter_decide_mono hP h.releaseQueue

end StatesEquivForX

variable {L : Type} [HasIoAbs L]

/-- l4v `states_equiv_for_labels`: equality on everything labelled in `P`. -/
def StatesEquivForLabelsX (aag : PASX L) (P : L → Prop) (s s' : State DetExt) : Prop :=
  StatesEquivForX (fun x => P (aag.objAbs x)) (fun i => P (aag.irqAbs i)) (fun a => P (aag.asidAbs a))
    (fun d => ∃ l ∈ aag.domainAbs d, P l) (fun p => P (HasIoAbs.ioAbs p)) s s'

theorem StatesEquivForLabelsX.refl (aag : PASX L) (P : L → Prop) (s : State DetExt) : StatesEquivForLabelsX aag P s s :=
  StatesEquivForX.refl _ _ _ _ _ s
theorem StatesEquivForLabelsX.symm {aag : PASX L} {P : L → Prop} {s s' : State DetExt} (h : StatesEquivForLabelsX aag P s s') :
    StatesEquivForLabelsX aag P s' s := StatesEquivForX.symm h
theorem StatesEquivForLabelsX.trans {aag : PASX L} {P : L → Prop} {s s' s'' : State DetExt} (h : StatesEquivForLabelsX aag P s s')
    (h' : StatesEquivForLabelsX aag P s' s'') : StatesEquivForLabelsX aag P s s'' := StatesEquivForX.trans h h'
theorem StatesEquivForLabelsX.mono {aag : PASX L} {P P' : L → Prop} {s s' : State DetExt} (h : StatesEquivForLabelsX aag P s s')
    (hP : ∀ l, P' l → P l) : StatesEquivForLabelsX aag P' s s' :=
  StatesEquivForX.mono h (fun _ hx => hP _ hx) (fun _ hx => hP _ hx) (fun _ hx => hP _ hx)
    (fun _ ⟨l, hl, hx⟩ => ⟨l, hl, hP _ hx⟩) (fun _ hx => hP _ hx)

end

end Fl4Proofs.P4
