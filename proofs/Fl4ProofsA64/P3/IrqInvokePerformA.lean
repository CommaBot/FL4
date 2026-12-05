/-
P3 (AArch64): the machine operations used by IRQ invocation.
[P] IrqHwA matches configure and mask at the Arch boundary on the actual
successor machine state. IrqRelA remains a software relation.
-/
import Fl4ProofsA64.P3.IrqInvokeDispatchA
import Fl4ProofsA64.P3.IpcInvokeDispatchA
import Fl4ProofsA64.P3.FrontEndExtraA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched
open Fl4Spec

noncomputable section

/-- The related abstract index of a bounded FL4 IRQ. -/
private abbrev irqIndexA (irq : U64) : Irq := BitVec.ofNat 13 irq.val

/-- [P] The IRQ machine operations match at the platform boundary. The relation
can observe routing as well as masks and is independent of the kernel store. -/
structure IrqHwA {A : Type} (ar : machine.Arch A) (MR : A → MachineState → Prop) : Prop where
  configure : ∀ a ms irq trigger cpu, MR a ms → irq.val < 5376 →
    ar.configure_irq a irq trigger cpu ⦃ a' =>
      ∃ ms', ((), ms') ∈ (setIRQTriggerCore (irqIndexA irq) trigger cpu.bv ms).1 ∧ MR a' ms' ⦄
  mask : ∀ a ms irq masked, MR a ms → irq.val < 5376 →
    ar.mask_irq a irq masked ⦃ a' =>
      ∃ ms', ((), ms') ∈ (maskInterrupt masked (irqIndexA irq) ms).1 ∧ MR a' ms' ⦄

/-- Both configured spec branches implement Ack by unmasking the interrupt. -/
theorem archInvokeIrqHandler_ackA (irq : Irq) :
    archInvokeIrqHandler (Z := Unit) (.aCKIrq irq) = doMachineOp (maskInterrupt false irq) := by
  change doMachineOp (Z := Unit)
      (if config_ARM_GIC_V3 = true then deactivateInterrupt irq else maskInterrupt false irq) = _
  by_cases h : config_ARM_GIC_V3 = true
  · rw [if_pos h]
    congr 1
    funext ms
    unfold deactivateInterrupt
    exact nd_bind_oneA (assert_trueA h ms) _
  · rw [if_neg h]

/-- A machine outcome embeds into the kernel state with the software fields preserved. -/
theorem irqMachine_memA (op : MachineMonad Unit) (σ : State Unit) {ms' : MachineState}
    (h : ((), ms') ∈ (op σ.machineState).1) :
    ((), {σ with machineState := ms'}) ∈ (doMachineOp op σ).1 := by
  unfold doMachineOp
  rw [nd_gets_bindA]
  refine mem_bind_ndD (x := (((), ms'), σ)) ?_ ?_
  · exact ⟨h, rfl⟩
  · change ((), {σ with machineState := ms'}) ∈
        ((NonDet.modify (fun state : State Unit => {state with machineState := ms'}) >>= fun _ =>
          NonDet.pure ()) σ).1
    rw [nd_modify_bindA]
    rfl

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {MR : A → MachineState → Prop} (hw : IrqHwA ar MR)
include hw

/-- Ack's operation body is a machine-only step. -/
theorem invokeIrqAck_refinesA (s : S) (a : A) (σ : State Unit) (irq : U64)
    (hi : irq.val < 5376) (hm : MR a σ.machineState)
    (h : IrqRelA (L.mem s) (L.ksb s) σ) :
    ar.mask_irq a irq false ⦃ a' =>
      ∃ ms', ((), {σ with machineState := ms'}) ∈ (invokeIrqHandler (.aCKIrq (irqIndexA irq)) σ).1 ∧
        MR a' ms' ∧ IrqRelA (L.mem s) (L.ksb s) {σ with machineState := ms'} ⦄ := by
  refine WP.spec_mono (hw.mask a σ.machineState irq false hm hi) ?_
  rintro a' ⟨ms', hms, hr⟩
  refine ⟨ms', ?_, hr, ⟨h.st, h.node, h.nodeHi⟩⟩
  change ((), {σ with machineState := ms'}) ∈ (archInvokeIrqHandler (.aCKIrq (irqIndexA irq)) σ).1
  rw [archInvokeIrqHandler_ackA]
  exact irqMachine_memA _ _ hms

/-- The software state update followed by the spec's unmask step. -/
def irqSignalStateA (σ : State Unit) (irq : U64) : State Unit :=
  { σ with interruptStates := Function.update σ.interruptStates (irqIndexA irq) .irqSignal }

/-- The concrete state write and the shared hardware unmask for an issue. -/
theorem setIrqSignal_refinesA (s : S) (a : A) (σ : State Unit) (irq : U64)
    (hi : irq.val < 5376) (hm : MR a σ.machineState)
    (h : IrqRelA (L.mem s) (L.ksb s) σ) (hf : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hal : ∀ i : U64, i.val < 5376 → Aligned (irqWordA (L.ksb s) i)) :
    interrupt.set_irq_state st ar s a interrupt.IRQ_SIGNAL irq ⦃ r =>
      ∃ ms', ((), {irqSignalStateA σ irq with machineState := ms'}) ∈
          (setIrqState .irqSignal (irqIndexA irq) σ).1 ∧
        MR r.2 ms' ∧ IrqRelA (L.mem r.1) (L.ksb r.1) {irqSignalStateA σ irq with machineState := ms'} ∧
        WritesIn st s r.1 (· = irqWordA (L.ksb s) irq) ⦄ := by
  have hs : interrupt.state_off irq = ok (irqOffA irq) := by
    unfold interrupt.state_off
    obtain ⟨v, hv, e⟩ := spec_existsA P0.Consts.layout.ks.IRQ_STATE.spec
    subst v
    simp only [lift, bind_ok, hv, irqOffA]
  have hn : (interrupt.IRQ_SIGNAL : U64) ≠ interrupt.IRQ_INACTIVE := by
    rw [interrupt.IRQ_SIGNAL, interrupt.IRQ_INACTIVE]
    decide
  unfold interrupt.set_irq_state
  simp only [hs, bind_ok, decide_eq_false hn]
  refine WP.spec_bind (obj.ks_set.spec s (irqOffA irq) interrupt.IRQ_SIGNAL) ?_
  rintro s' rfl
  refine WP.spec_bind (hw.mask a σ.machineState irq false hm hi) ?_
  rintro a' ⟨ms', hm', ha'⟩
  refine (WP.spec_ok _).2 ⟨ms', ?_, ha', ?_, writesIn_wr (hal irq hi)⟩
  · unfold setIrqState
    rw [nd_modify_bindA]
    have hm'': (.irqSignal : IrqState) ≠ .irqInactive := by decide
    simp only [decide_eq_false hm'']
    exact irqMachine_memA _ _ hm'
  · have hk : L.ksb (L.wr s (irqWordA (L.ksb s) irq) interrupt.IRQ_SIGNAL) = L.ksb s :=
      (writesIn_wr (st := st) (v := interrupt.IRQ_SIGNAL) (s := s) (hal irq hi)).1
    change IrqRelA (L.mem (L.wr s (irqWordA (L.ksb s) irq) interrupt.IRQ_SIGNAL))
      (L.ksb (L.wr s (irqWordA (L.ksb s) irq) interrupt.IRQ_SIGNAL)) _
    rw [hk]
    constructor
    · intro i hib
      rw [L.mem_wr _ _ _ _ (hal irq hi) (hal i hib)]
      change Function.update σ.interruptStates (irqIndexA irq) .irqSignal (irqIndexA i) = _
      by_cases e : i = irq
      · subst i
        simp [irqStOfA, interrupt.IRQ_SIGNAL]
      · have en : irqWordA (L.ksb s) i ≠ irqWordA (L.ksb s) irq := by
          intro eq
          apply e
          apply UScalar.eq_of_val_eq
          have q := congrArg (fun u : U64 => u.val) eq
          rw [irqWordA_val hf hib, irqWordA_val hf hi] at q
          omega
        have ei : irqIndexA i ≠ irqIndexA irq := by
          intro eq
          apply e
          apply UScalar.eq_of_val_eq
          have q := congrArg BitVec.toNat eq
          have h1 : i.val < 2 ^ 13 := by omega
          have h2 : irq.val < 2 ^ 13 := by omega
          change i.val % 2 ^ 13 = irq.val % 2 ^ 13 at q
          rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at q
        simp only [Function.update_of_ne ei, if_neg (Ne.symm en), h.st i hib]
    · exact h.node
    · exact h.nodeHi

/-- A direct Ack decoder proof. [J] The scheduler Restart continuation supplies
the machine and IRQ views at its actual successor. -/
theorem irqAck_refinesA {s : S} {a : A} {σ : State Unit} {irq : U64} {Z : XSetsA}
    {m : McState} {κ : U64 → U64} {extra : Std.Array obj.Slot 3#usize}
    (H : Sched.SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    (ht : L.curW s ∈ Z.T) (hc : σ.curThread = specPtr (L.curW s))
    {tcb : Tcb} (hk : σ.kheap σ.curThread = some (.tcb tcb)) (hr : runnable tcb.tcbState = true)
    (hi : irq.val < 5376)
    (frame : ∀ s1 σ1, sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 →
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) →
      MR a σ1.machineState ∧ IrqRelA (L.mem s1) (L.ksb s1) σ1) :
    interrupt.decode_irq_handler st ar s a fl4_abi.label.IRQAckIRQ irq extra ⦃ r =>
      r.1 = .Ok () ∧ ∃ σ1 σ2,
        setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        ((), σ2) ∈ (invokeIrqHandler (.aCKIrq (irqIndexA irq)) σ1).1 ∧
        MR r.2.2 σ2.machineState ∧ IrqRelA (L.mem r.2.1) (L.ksb r.2.1) σ2 ∧
        Sched.SchedSRA st Z m κ r.2.1 σ2 ∧ StEqA Z.T (L.mem r.2.1) σ2 ⦄ := by
  have hv : sched.TS_RESTART.val = tsCodeA .restart := by
    rw [ts_vals.2.1]
    rfl
  rw [hc] at hk
  obtain ⟨s1, hR, σ1, hs, HS, HE, -, -⟩ :=
    spec_existsA (Sched.sc_set_runnable_stateA H hst ht hk hr (ts := .restart) rfl hv)
  have hs' : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) := by
    simpa only [hc] using hs
  obtain ⟨hm, hirq⟩ := frame s1 σ1 hR hs'
  rw [irqAck_programA, hR]
  simp only [bind_ok]
  refine WP.spec_bind (invokeIrqAck_refinesA hw s1 a σ1 irq hi hm hirq) ?_
  rintro a' ⟨ms', hstep, hMR, hIrq⟩
  refine (WP.spec_ok _).2 ⟨rfl, σ1, {σ1 with machineState := ms'}, hs', hstep, hMR, hIrq, ?_, HE⟩
  refine ⟨⟨⟨HS.sch.core, HS.sch.cpuCs, HS.sch.curOfW, HS.sch.curScOfW, HS.sch.cur, HS.sch.csc,
    HS.sch.idle, HS.sch.idleOf, HS.sch.idleScOf, HS.sch.act, HS.sch.time, HS.sch.aff, HS.sch.affT,
    HS.sch.tcb, HS.sch.sc, HS.sch.scOff⟩,
    ⟨HS.rest.rq, HS.rest.rqDom, HS.rest.rel, HS.rest.consumed, HS.rest.repr, HS.rest.curDom,
      HS.rest.domTime, HS.rest.prio, HS.rest.scMem, HS.rest.refillMax⟩,
    ⟨HS.scr.sc⟩, ⟨HS.scp.inj, HS.scp.disj, HS.scp.out⟩, HS.thT, HS.place, HS.csN, HS.ksFit,
    HS.curT, HS.core, HS.curOn, HS.run, HS.actOn, HS.cscC, ?_, HS.scCore, HS.cscAll⟩, HS.rd.of_eq rfl rfl rfl⟩
  exact HS.inv.of_kheap rfl rfl

/-- The issue tail shared by the plain and routed invocations. [J] The typed
CSpace frame runs the insertion on the exact state after the IRQ-state write. -/
theorem invokeIrqControlTail_refinesA (s : S) (a : A) (σ : State Unit) (irq : U64)
    (src dest : CslotPtr) (hi : irq.val < 5376) (hm : MR a σ.machineState)
    (hirq : IrqRelA (L.mem s) (L.ksb s) σ) (hf : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hal : ∀ i : U64, i.val < 5376 → Aligned (irqWordA (L.ksb s) i))
    {R : S → A → State Unit → Prop}
    (insert : ∀ s1 a1 ms, MR a1 ms →
      IrqRelA (L.mem s1) (L.ksb s1) {irqSignalStateA σ irq with machineState := ms} →
      WritesIn st s s1 (· = irqWordA (L.ksb s) irq) →
      cdt.insert st s1 (.IrqHandler irq) (cslotAddrA src) (cslotAddrA dest) ⦃ s2 =>
        ∃ σ2, ((), σ2) ∈ (capInsert (.irqHandlerCap (irqIndexA irq)) src dest
          {irqSignalStateA σ irq with machineState := ms}).1 ∧ R s2 a1 σ2 ⦄) :
    interrupt.invoke_irq_control st ar s a irq (cslotAddrA dest) (cslotAddrA src) ⦃ r =>
      ∃ σ', ((), σ') ∈ ((setIrqState (Z := Unit) .irqSignal (irqIndexA irq) >>= fun _ =>
        capInsert (.irqHandlerCap (irqIndexA irq)) src dest) σ).1 ∧ R r.1 r.2 σ' ⦄ := by
  unfold interrupt.invoke_irq_control
  refine WP.spec_bind (setIrqSignal_refinesA hw s a σ irq hi hm hirq hf hal) ?_
  rintro ⟨s1, a1⟩ ⟨ms', hms, hMR, hIrq, hW⟩
  refine WP.spec_bind (insert s1 a1 ms' hMR hIrq hW) ?_
  rintro s2 ⟨σ2, h2, hR⟩
  exact (WP.spec_ok _).2 ⟨σ2, mem_bind_ndD hms h2, hR⟩

/-- Labels 65 and 66 share the same routed perform path. [J] The
insertion carries the CDT ghost after the actual configure and unmask. -/
theorem invokeIrqTriggerCore_refinesA (s : S) (a : A) (σ : State Unit) (irq cpu : U64)
    (trigger : Bool) (src dest : CslotPtr) (hi : irq.val < 5376) (hm : MR a σ.machineState)
    (hirq : IrqRelA (L.mem s) (L.ksb s) σ) (hf : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hal : ∀ i : U64, i.val < 5376 → Aligned (irqWordA (L.ksb s) i))
    {R : S → A → State Unit → Prop}
    (insert : ∀ s1 a1 ms, MR a1 ms →
      IrqRelA (L.mem s1) (L.ksb s1) {irqSignalStateA σ irq with machineState := ms} →
      WritesIn st s s1 (· = irqWordA (L.ksb s) irq) →
      cdt.insert st s1 (.IrqHandler irq) (cslotAddrA src) (cslotAddrA dest) ⦃ s2 =>
        ∃ σ2, ((), σ2) ∈ (capInsert (.irqHandlerCap (irqIndexA irq)) src dest
          {irqSignalStateA σ irq with machineState := ms}).1 ∧ R s2 a1 σ2 ⦄) :
    (do
      let a1 ← ar.configure_irq a irq trigger cpu
      interrupt.invoke_irq_control st ar s a1 irq (cslotAddrA dest) (cslotAddrA src)) ⦃ r =>
      ∃ σ', (.ok (), σ') ∈ ((invokeFl4IrqControl (Z := Unit)
        (.triggerCore (irqIndexA irq) dest src trigger cpu.bv)).run σ).1 ∧ R r.1 r.2 σ' ⦄ := by
  refine WP.spec_bind (hw.configure a σ.machineState irq trigger cpu hm hi) ?_
  rintro a1 ⟨ms, hms, hMR⟩
  have hi' : IrqRelA (L.mem s) (L.ksb s) {σ with machineState := ms} := ⟨hirq.st, hirq.node, hirq.nodeHi⟩
  refine WP.spec_mono (invokeIrqControlTail_refinesA hw s a1 {σ with machineState := ms}
    irq src dest hi hMR hi' hf hal insert) ?_
  rintro r ⟨σ', hstep, hR⟩
  refine ⟨σ', ?_, hR⟩
  apply mem_liftED
  exact mem_bind_ndD (irqMachine_memA _ _ hms) hstep

/-- Label 29 uses the same issue tail with no preceding configure step. -/
theorem invokeIrqPlain_refinesA (s : S) (a : A) (σ : State Unit) (irq : U64)
    (src dest : CslotPtr) (hi : irq.val < 5376) (hm : MR a σ.machineState)
    (hirq : IrqRelA (L.mem s) (L.ksb s) σ) (hf : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hal : ∀ i : U64, i.val < 5376 → Aligned (irqWordA (L.ksb s) i))
    {R : S → A → State Unit → Prop}
    (insert : ∀ s1 a1 ms, MR a1 ms →
      IrqRelA (L.mem s1) (L.ksb s1) {irqSignalStateA σ irq with machineState := ms} →
      WritesIn st s s1 (· = irqWordA (L.ksb s) irq) →
      cdt.insert st s1 (.IrqHandler irq) (cslotAddrA src) (cslotAddrA dest) ⦃ s2 =>
        ∃ σ2, ((), σ2) ∈ (capInsert (.irqHandlerCap (irqIndexA irq)) src dest
          {irqSignalStateA σ irq with machineState := ms}).1 ∧ R s2 a1 σ2 ⦄) :
    interrupt.invoke_irq_control st ar s a irq (cslotAddrA dest) (cslotAddrA src) ⦃ r =>
      ∃ σ', (.ok (), σ') ∈ ((invokeFl4IrqControl (Z := Unit)
        (.spec (.irqControl (irqIndexA irq) dest src))).run σ).1 ∧ R r.1 r.2 σ' ⦄ := by
  refine WP.spec_mono (invokeIrqControlTail_refinesA hw s a σ irq src dest hi hm hirq hf hal insert) ?_
  rintro r ⟨σ', hstep, hR⟩
  exact ⟨σ', mem_liftED hstep, hR⟩

end

end

end Fl4ProofsA64.P3
