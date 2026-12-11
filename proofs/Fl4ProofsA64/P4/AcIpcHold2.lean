/-
P4 (DESIGN.md §9), S3a-β2, AArch64: **integrity with two threads deferred.**

The timeout fault of a replied-to caller `c`, delivered to a handler `d` that is already waiting, writes two non-subject TCBs
several times: `c` (reply phase, fault, `blockedOnReply`) and `d` (message registers, `.inactive` by `replyUnlinkTcb`, `.running`).
Each is justified only by one composite rule from its TCB at the start of the delivery (`tcbTimeoutReply` from `c`'s entry TCB,
`tcbSendVia` from `d`'s TCB at `σb`, to which the reply phase's own `HoldBut` already gives an object chain from `σ0`).
`HoldBut2 σ0 σb p q σ` is `HoldBut` of the state with `q`'s object put back to `σb`'s, so the single-deferral lemmas apply to it;
`HoldBut2.close2` closes both threads with one rule each and the memory clause.

No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcHold

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ0 σ σ' : State Z} {p q : ObjRef}

/-- `σ` with `q`'s object put back to `σb`'s. -/
def restoreQ (σb : State Z) (q : ObjRef) (σ : State Z) : State Z :=
  { σ with kheap := Function.update σ.kheap q (σb.kheap q) }

/-- Two deferred threads: `p` (with respect to the entry state `σ0`) and `q` (with respect to `σb`). -/
def HoldBut2 (aag : PASA L) (σ0 σb : State Z) (p q : ObjRef) (σ : State Z) : Prop :=
  HoldBut aag σ0 p (restoreQ σb q σ)

variable {σb : State Z}

theorem restoreQ_updHeap_ne {r : ObjRef} (hr : r ≠ q) (new : KernelObject) :
    restoreQ σb q (updHeap σ r new) = updHeap (restoreQ σb q σ) r new := by
  unfold restoreQ updHeap
  rw [Function.update_comm hr]

theorem HoldBut2.base (h : HoldBut aag σ0 p σb) (q : ObjRef) : HoldBut2 aag σ0 σb p q σb := by
  have e : restoreQ σb q σb = σb := by
    unfold restoreQ
    rw [Function.update_eq_self]
  unfold HoldBut2
  rw [e]
  exact h

theorem HoldBut2.self_q (h : HoldBut2 aag σ0 σb p q σ) (new : KernelObject) :
    HoldBut2 aag σ0 σb p q (updHeap σ q new) := by
  have e : restoreQ σb q (updHeap σ q new) = restoreQ σb q σ := by
    simp only [restoreQ, updHeap, Function.update_idem]
  unfold HoldBut2
  rw [e]
  exact h

theorem HoldBut2.self_p (h : HoldBut2 aag σ0 σb p q σ) (hpq : p ≠ q) (new : KernelObject) :
    HoldBut2 aag σ0 σb p q (updHeap σ p new) := by
  unfold HoldBut2
  rw [restoreQ_updHeap_ne hpq]
  exact HoldBut.self h new

theorem HoldBut2.other (hm : aag.mayEditReadyQueues) (h : HoldBut2 aag σ0 σb p q σ) {r : ObjRef} (hrp : r ≠ p)
    (hrq : r ≠ q) {old new : KernelObject} (hold : σ.kheap r = some old) (ho : NonArchObj old) (hn : NonArchObj new)
    (hfpu : ∀ hw, objFpu hw old = objFpu hw new)
    (hobj : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs r)) (σ0.kheap r) (some new)) :
    HoldBut2 aag σ0 σb p q (updHeap σ r new) := by
  have hold' : (restoreQ σb q σ).kheap r = some old := by
    show Function.update σ.kheap q (σb.kheap q) r = some old
    rw [Function.update_of_ne hrq]
    exact hold
  unfold HoldBut2
  rw [restoreQ_updHeap_ne hrq]
  exact HoldBut.other hm h hrp hold' ho hn hfpu hobj

theorem HoldBut2.chain (h : HoldBut2 aag σ0 σb p q σ) {r : ObjRef} (hrp : r ≠ p) (hrq : r ≠ q) {old new : KernelObject}
    (hold : σ.kheap r = some old)
    (hat : IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs r) (some old) (some new)) :
    IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs r)) (σ0.kheap r) (some new) := by
  have hold' : (restoreQ σb q σ).kheap r = some old := by
    show Function.update σ.kheap q (σb.kheap q) r = some old
    rw [Function.update_of_ne hrq]
    exact hold
  exact HoldBut.chain h hrp hold' hat

theorem FrameC.toRestoreQ (f : FrameC σ σ') (σb : State Z) (q : ObjRef) :
    FrameC (restoreQ σb q σ) (restoreQ σb q σ') := by
  refine ⟨fun x => ?_, f.cdt, f.orig, f.irqNode, f.irqState, f.machine, f.arch⟩
  by_cases hx : x = q
  · subst hx
    left
    show Function.update σ'.kheap x (σb.kheap x) x = Function.update σ.kheap x (σb.kheap x) x
    rw [Function.update_self, Function.update_self]
  · show Function.update σ'.kheap q (σb.kheap q) x = Function.update σ.kheap q (σb.kheap q) x ∨
      ChargeUpd (Function.update σ.kheap q (σb.kheap q) x) (Function.update σ'.kheap q (σb.kheap q) x)
    rw [Function.update_of_ne hx, Function.update_of_ne hx]
    exact f.kheap x

theorem HoldBut2.frameC (hm : aag.mayEditReadyQueues) (h : HoldBut2 aag σ0 σb p q σ) (f : FrameC σ σ') :
    HoldBut2 aag σ0 σb p q σ' :=
  HoldBut.frameC hm h (f.toRestoreQ σb q)

/-- The message transfer to the second deferred thread. -/
theorem HoldBut2.xferQ (hm : aag.mayEditReadyQueues) {B : Set ObjRef} (h : HoldBut2 aag σ0 σb p q σ)
    (x : XferA q B σ σ') : HoldBut2 aag σ0 σb p q σ' := by
  unfold HoldBut2 HoldBut at *
  have f : FrameQ (restoreAt σ0 p (restoreQ σb q σ)) (restoreAt σ0 p (restoreQ σb q σ')) := by
    refine ⟨?_, x.cdt, x.orig, x.irqNode, x.irqState, ⟨rfl, x.mach.dev, x.mach.vcpu, x.mach.fpu⟩, x.arch⟩
    show Function.update (Function.update σ'.kheap q (σb.kheap q)) p (σ0.kheap p) =
      Function.update (Function.update σ.kheap q (σb.kheap q)) p (σ0.kheap p)
    rcases x.heap with e | ⟨t, regs, _, e⟩
    · rw [e]
    · rw [e, Function.update_idem]
  exact Hold.frameQ h f hm

/-- **Close both**: one rule for `p` from its entry TCB, one for `q` from its TCB at `σb` (reached from the entry state by
`hchq`), and the memory clause. -/
theorem HoldBut2.close2 (hm : aag.mayEditReadyQueues) (h : HoldBut2 aag σ0 σb p q σ) (hpq : p ≠ q)
    {tp0 tp tqb tq : Tcb} (hp0 : σ0.kheap p = some (.tcb tp0)) (hqb : σb.kheap q = some (.tcb tqb))
    (hp : σ.kheap p = some (.tcb tp)) (hq : σ.kheap q = some (.tcb tq))
    (hfpup : ∀ hw, objFpu hw (.tcb tp0) = objFpu hw (.tcb tp))
    (hfpuq : ∀ hw, objFpu hw (.tcb tqb) = objFpu hw (.tcb tq))
    (hatp : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs p)) (some (.tcb tp0))
      (some (.tcb tp)))
    (hchq : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs q)) (σ0.kheap q)
      (some (.tcb tqb)))
    (hatq : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs q)) (some (.tcb tqb))
      (some (.tcb tq)))
    (hmem : ∀ x, IntegrityMem aag {aag.subject} aag.objAbs canReceiveIpc (· = ThreadState.running) blockedBR
      (· = ThreadState.ext ExtThreadState.runningVM) aag.mayActivate (tcbStates σ0) (tcbStates σ) (authIpcBuffers σ0) (vmRunBuffers σ0) x (σ0.machineState.underlyingMemory x)
      (σ.machineState.underlyingMemory x)) : Integrity aag σ0 σ := by
  have hold : (restoreAt σ0 p (restoreQ σb q σ)).kheap p = some (.tcb tp0) := by
    show Function.update (Function.update σ.kheap q (σb.kheap q)) p (σ0.kheap p) p = some (.tcb tp0)
    rw [Function.update_self, hp0]
  let σm : State Z := { σ with machineState :=
    { σ.machineState with underlyingMemory := σ0.machineState.underlyingMemory } }
  let T : State Z := { σm with kheap := Function.update σm.kheap q (σb.kheap q) }
  have hk1 : T.kheap = Function.update (restoreAt σ0 p (restoreQ σb q σ)).kheap p (some (.tcb tp)) := by
    funext x
    show Function.update σ.kheap q (σb.kheap q) x =
      Function.update (Function.update (Function.update σ.kheap q (σb.kheap q)) p (σ0.kheap p)) p (some (.tcb tp)) x
    rw [Function.update_idem]
    by_cases hx : x = p
    · subst hx
      rw [Function.update_self, Function.update_of_ne hpq, hp]
    · rw [Function.update_of_ne hx]
  have H1 : Hold aag σ0 T :=
    Integrity.update_obj hm h hold hk1 rfl rfl rfl rfl (MachineKeep.refl _) rfl trivial trivial hfpup
      (by rw [hp0]; exact hatp)
  have hoT : T.kheap q = some (.tcb tqb) := by
    show Function.update σ.kheap q (σb.kheap q) q = some (.tcb tqb)
    rw [Function.update_self, hqb]
  have hk2 : σm.kheap = Function.update T.kheap q (some (.tcb tq)) := by
    show σ.kheap = Function.update (Function.update σ.kheap q (σb.kheap q)) q (some (.tcb tq))
    rw [Function.update_idem, ← hq, Function.update_eq_self]
  have H2 : Hold aag σ0 σm :=
    Integrity.update_obj hm H1 hoT hk2 rfl rfl rfl rfl (MachineKeep.refl _) rfl trivial trivial hfpuq
      (Relation.ReflTransGen.trans hchq hatq)
  have i := H2.int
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
