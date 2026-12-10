/-
P4 (DESIGN.md §9), S3a, AArch64: **integrity with one thread deferred** (the receiver of a send).

A send writes the receiver `p` several times (registers, IPC buffer, state, scheduling context), and the intermediate TCBs
are covered by no `IntegrityAtomic` rule; only the final one is. `HoldBut aag σ0 p σ` is `Hold` from the entry state `σ0`
of the state `σ` with `p`'s object and the memory put back to `σ0`'s. Writes to `p` and the message transfer keep it;
writes to another object keep it with an object chain from `σ0`; `HoldBut.close` recovers `Integrity` from the one rule
for `p` and the memory clause.

No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcHist
import Fl4ProofsA64.P4.AcIpcXfer

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- `σ` with `p`'s object and the memory put back to `σ0`'s. -/
def restoreAt (σ0 : State Z) (p : ObjRef) (σ : State Z) : State Z :=
  { σ with
    kheap := Function.update σ.kheap p (σ0.kheap p)
    machineState := { σ.machineState with underlyingMemory := σ0.machineState.underlyingMemory } }

def HoldBut (aag : PASA L) (σ0 : State Z) (p : ObjRef) (σ : State Z) : Prop := Hold aag σ0 (restoreAt σ0 p σ)

variable {σ0 σ σ' : State Z} {p : ObjRef}

theorem HoldBut.start (σ0 : State Z) (p : ObjRef) : HoldBut aag σ0 p σ0 := by
  have e : restoreAt σ0 p σ0 = σ0 := by
    unfold restoreAt
    rw [Function.update_eq_self]
  unfold HoldBut
  rw [e]
  exact Hold.refl _ _

/-- A write to the deferred thread is invisible. -/
theorem HoldBut.self (h : HoldBut aag σ0 p σ) (new : KernelObject) : HoldBut aag σ0 p (updHeap σ p new) := by
  have e : restoreAt σ0 p (updHeap σ p new) = restoreAt σ0 p σ := by
    simp only [restoreAt, updHeap, Function.update_idem]
  unfold HoldBut
  rw [e]
  exact h

/-- A write to another (non-arch) object, with its object chain from the entry state. -/
theorem HoldBut.other (hm : aag.mayEditReadyQueues) (h : HoldBut aag σ0 p σ) {q : ObjRef} (hq : q ≠ p)
    {old new : KernelObject} (hold : σ.kheap q = some old) (ho : NonArchObj old) (hn : NonArchObj new)
    (hfpu : ∀ hw, objFpu hw old = objFpu hw new)
    (hobj : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs q)) (σ0.kheap q) (some new)) :
    HoldBut aag σ0 p (updHeap σ q new) := by
  have e : (restoreAt σ0 p (updHeap σ q new)).kheap = Function.update (restoreAt σ0 p σ).kheap q (some new) := by
    show Function.update (Function.update σ.kheap q (some new)) p (σ0.kheap p) =
      Function.update (Function.update σ.kheap p (σ0.kheap p)) q (some new)
    exact Function.update_comm hq _ _ _
  have hold' : (restoreAt σ0 p σ).kheap q = some old := by
    show Function.update σ.kheap p (σ0.kheap p) q = some old
    rw [Function.update_of_ne hq]
    exact hold
  exact Integrity.update_obj hm h hold' e rfl rfl rfl rfl (MachineKeep.refl _) rfl ho hn hfpu hobj

/-- The chain from the entry state, extended by one rule from the current object. -/
theorem HoldBut.chain (h : HoldBut aag σ0 p σ) {q : ObjRef} (hq : q ≠ p) {old new : KernelObject}
    (hold : σ.kheap q = some old)
    (hat : IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs q) (some old) (some new)) :
    IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs q)) (σ0.kheap q) (some new) := by
  have c := h.int.obj q
  have e : (restoreAt σ0 p σ).kheap q = some old := by
    show Function.update σ.kheap p (σ0.kheap p) q = some old
    rw [Function.update_of_ne hq]
    exact hold
  rw [e] at c
  exact Relation.ReflTransGen.tail c hat

/-- A scheduler / queue step. -/
theorem HoldBut.frameC (hm : aag.mayEditReadyQueues) (h : HoldBut aag σ0 p σ) (f : FrameC σ σ') :
    HoldBut aag σ0 p σ' := by
  have f' : FrameC (restoreAt σ0 p σ) (restoreAt σ0 p σ') := by
    refine ⟨fun x => ?_, f.cdt, f.orig, f.irqNode, f.irqState, ⟨rfl, f.machine.dev, f.machine.vcpu, f.machine.fpu⟩, f.arch⟩
    by_cases hx : x = p
    · subst hx
      left
      show Function.update σ'.kheap x (σ0.kheap x) x = Function.update σ.kheap x (σ0.kheap x) x
      rw [Function.update_self, Function.update_self]
    · show Function.update σ'.kheap p (σ0.kheap p) x = Function.update σ.kheap p (σ0.kheap p) x ∨
        ChargeUpd (Function.update σ.kheap p (σ0.kheap p) x) (Function.update σ'.kheap p (σ0.kheap p) x)
      rw [Function.update_of_ne hx, Function.update_of_ne hx]
      exact f.kheap x
  exact ⟨Integrity.trans h.int (Integrity.of_frameC f' hm), h.mach.trans f'.machine⟩

/-- The message transfer to the deferred thread. -/
theorem HoldBut.xfer (hm : aag.mayEditReadyQueues) {B : Set ObjRef} (h : HoldBut aag σ0 p σ) (x : XferA p B σ σ') :
    HoldBut aag σ0 p σ' := by
  have f : FrameQ (restoreAt σ0 p σ) (restoreAt σ0 p σ') := by
    refine ⟨?_, x.cdt, x.orig, x.irqNode, x.irqState, ⟨rfl, x.mach.dev, x.mach.vcpu, x.mach.fpu⟩, x.arch⟩
    show Function.update σ'.kheap p (σ0.kheap p) = Function.update σ.kheap p (σ0.kheap p)
    rcases x.heap with e | ⟨t, regs, _, e⟩
    · rw [e]
    · rw [e, Function.update_idem]
  exact Hold.frameQ h f hm

/-- Memory changed only in `B` by the transfer is unchanged outside `B`. -/
theorem XferA.mem_keep {B B' : Set ObjRef} (x : XferA p B σ σ') (hB : B ⊆ B')
    (h : ∀ a, a ∉ B' → σ.machineState.underlyingMemory a = σ0.machineState.underlyingMemory a) :
    ∀ a, a ∉ B' → σ'.machineState.underlyingMemory a = σ0.machineState.underlyingMemory a :=
  fun a ha => (x.mem a (fun hb => ha (hB hb))).trans (h a ha)

/-- **Close**: one rule for the deferred thread from its entry TCB, and the memory clause. -/
theorem HoldBut.close (hm : aag.mayEditReadyQueues) (h : HoldBut aag σ0 p σ) {t0 t : Tcb}
    (h0 : σ0.kheap p = some (.tcb t0)) (ht : σ.kheap p = some (.tcb t))
    (hfpu : ∀ hw, objFpu hw (.tcb t0) = objFpu hw (.tcb t))
    (hat : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs p)) (some (.tcb t0))
      (some (.tcb t)))
    (hmem : ∀ x, IntegrityMem aag {aag.subject} aag.objAbs canReceiveIpc (· = ThreadState.running) blockedBR
      (· = ThreadState.ext ExtThreadState.runningVM) aag.mayActivate (tcbStates σ0) (tcbStates σ) (authIpcBuffers σ0) (vmRunBuffers σ0) x (σ0.machineState.underlyingMemory x)
      (σ.machineState.underlyingMemory x)) : Integrity aag σ0 σ := by
  have hold : (restoreAt σ0 p σ).kheap p = some (.tcb t0) := by
    show Function.update σ.kheap p (σ0.kheap p) p = some (.tcb t0)
    rw [Function.update_self, h0]
  let σm : State Z := { σ with machineState :=
    { σ.machineState with underlyingMemory := σ0.machineState.underlyingMemory } }
  have hk : σm.kheap = Function.update (restoreAt σ0 p σ).kheap p (some (.tcb t)) := by
    show σ.kheap = Function.update (Function.update σ.kheap p (σ0.kheap p)) p (some (.tcb t))
    rw [Function.update_idem, ← ht, Function.update_eq_self]
  have H : Hold aag σ0 σm :=
    Integrity.update_obj hm h hold hk rfl rfl rfl rfl (MachineKeep.refl _) rfl trivial trivial hfpu
      (by rw [h0]; exact hat)
  have i := H.int
  exact
  { obj := i.obj
    cdt := i.cdt
    irq := i.irq
    rq := i.rq
    relq := i.relq
    mem := hmem
    dev := i.dev
    asids := i.asids
    hyp := i.hyp
    fpu := i.fpu }

end

end Fl4ProofsA64.P4
