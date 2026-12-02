/-
P3 (AArch64): IRQControl and IRQHandler decoder boundaries.
The configured trigger and route remain explicit in the concrete result.
[P] Relating the architecture part requires the hardware operations:
label 65 also routes the SPI to core zero, and FL4 Ack unmasks the IRQ.
The spec's existing IRQ state and node relation is used for active tests.
-/
import Fl4ProofsA64.P3.DelSpecA
import Fl4ProofsA64.P3.JointA
import Fl4ProofsA64.P3.ScSpecA
import Fl4ProofsA64.P1.QueueDecIrq

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {s : S} {a : A} {lbl len src buf irq : U64} {b c d fp : Bool}
variable {extra : Array obj.Slot 3#usize}

theorem decodeIrqControl_programA :
    syscall.decode_invocation st ar s a lbl len src .IrqControl b c d fp buf extra =
      interrupt.decode_irq_control st ar s a lbl len src buf extra := by
  simp only [syscall.decode_invocation, cur_thread_ok, bind_ok]

theorem decodeIrqHandler_programA :
    syscall.decode_invocation st ar s a lbl len src (.IrqHandler irq) b c d fp buf extra =
      interrupt.decode_irq_handler st ar s a lbl irq extra := by
  simp only [syscall.decode_invocation, cur_thread_ok, bind_ok]

/-- The IRQ issue write sequence, after the argument, active and slot guards. -/
def irqIssueProgramA (st : machine.Store S) (ar : machine.Arch A) (s : S) (a : A)
    (ct irq dest src : U64) (edge : Bool) (cpu : U64) : Result (core.result.Result Unit error.Exc × S × A) := do
  let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
  let a1 ← ar.configure_irq a irq edge cpu
  let (s2, a2) ← interrupt.invoke_irq_control st ar s1 a1 irq dest src
  ok (.Ok (), s2, a2)

/-- The plain issue sequence leaves the IRQ route and trigger untouched. -/
def irqIssuePlainProgramA (st : machine.Store S) (ar : machine.Arch A) (s : S) (a : A)
    (ct irq dest src : U64) : Result (core.result.Result Unit error.Exc × S × A) := do
  let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
  let (s2, a2) ← interrupt.invoke_irq_control st ar s1 a irq dest src
  ok (.Ok (), s2, a2)

local macro "irq_label_simp" : tactic => `(tactic| simp only [
  if_neg (show fl4_abi.label.ARMIRQIssueIRQHandlerTrigger ≠ fl4_abi.label.ARMIRQIssueIRQHandlerMSI from by rw [fl4_abi.label.ARMIRQIssueIRQHandlerTrigger, fl4_abi.label.ARMIRQIssueIRQHandlerMSI]; decide),
  if_neg (show fl4_abi.label.ARMIRQIssueIRQHandlerTrigger ≠ fl4_abi.label.IRQIssueIRQHandler from by rw [fl4_abi.label.ARMIRQIssueIRQHandlerTrigger, fl4_abi.label.IRQIssueIRQHandler]; decide),
  if_neg (show fl4_abi.label.ARMIRQIssueIRQHandlerTrigger ≠ fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore from by rw [fl4_abi.label.ARMIRQIssueIRQHandlerTrigger, fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore]; decide),
  if_neg (show fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore ≠ fl4_abi.label.ARMIRQIssueIRQHandlerMSI from by rw [fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore, fl4_abi.label.ARMIRQIssueIRQHandlerMSI]; decide),
  if_neg (show fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore ≠ fl4_abi.label.IRQIssueIRQHandler from by rw [fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore, fl4_abi.label.IRQIssueIRQHandler]; decide),
  if_neg (show fl4_abi.label.IRQSetIRQHandler ≠ fl4_abi.label.IRQAckIRQ from by rw [fl4_abi.label.IRQSetIRQHandler, fl4_abi.label.IRQAckIRQ]; decide),
  if_neg (show fl4_abi.label.IRQClearIRQHandler ≠ fl4_abi.label.IRQAckIRQ from by rw [fl4_abi.label.IRQClearIRQHandler, fl4_abi.label.IRQAckIRQ]; decide),
  if_neg (show fl4_abi.label.IRQClearIRQHandler ≠ fl4_abi.label.IRQSetIRQHandler from by rw [fl4_abi.label.IRQClearIRQHandler, fl4_abi.label.IRQSetIRQHandler]; decide),
  if_pos rfl, if_true, if_false, cur_thread_ok, bind_ok, uncurry_apply_pair])

theorem irqIssuePlain_acceptA {id index depth max dest : U64} {root : capability.Cap}
    (he : interrupt.extra0 st s extra = ok (some root)) (hlen : len ≥ 3#u64)
    (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok id)
    (h1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok index)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok depth)
    (hm : ar.max_spi a = ok max) (hi : ¬ id > max)
    (hnum : layout.irq.of id 0#u64 = ok irq)
    (hactive : interrupt.is_irq_active st s irq = ok false)
    (hslot : cspace.lookup_target_slot st s root index depth = ok (.Ok dest))
    (hempty : cdt.ensure_empty_slot st s dest = ok (.Ok ())) :
    interrupt.decode_irq_control st ar s a fl4_abi.label.IRQIssueIRQHandler len src buf extra =
      irqIssuePlainProgramA st ar s a (L.curW s) irq dest src := by
  have hmsi : fl4_abi.label.IRQIssueIRQHandler ≠ fl4_abi.label.ARMIRQIssueIRQHandlerMSI := by
    rw [fl4_abi.label.IRQIssueIRQHandler, fl4_abi.label.ARMIRQIssueIRQHandlerMSI]
    decide
  have hcore : fl4_abi.label.IRQIssueIRQHandler ≠ fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore := by
    rw [fl4_abi.label.IRQIssueIRQHandler, fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore]
    decide
  unfold interrupt.decode_irq_control
  simp only [if_neg hmsi, if_neg hcore, if_pos rfl, cur_thread_ok, bind_ok, uncurry_apply_pair,
    he, h0, h1, h2, hm, if_pos hlen, if_neg hi, hnum, hactive, hslot, hempty, P1.irq_branch_ok,
    Bool.false_eq_true, ↓reduceIte, irqIssuePlainProgramA]

theorem irqTrigger_acceptA {id trigger index depth max dest : U64} {root : capability.Cap}
    (he : interrupt.extra0 st s extra = ok (some root)) (hlen : len ≥ 4#u64)
    (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok id)
    (h1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok trigger)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok index)
    (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok depth)
    (hm : ar.max_spi a = ok max) (hi : ¬ id > max) (hspi : ¬ id < layout.irq.SPI_MIN)
    (hnum : layout.irq.of id 0#u64 = ok irq)
    (hactive : interrupt.is_irq_active st s irq = ok false)
    (hslot : cspace.lookup_target_slot st s root index depth = ok (.Ok dest))
    (hempty : cdt.ensure_empty_slot st s dest = ok (.Ok ())) :
    interrupt.decode_irq_control st ar s a fl4_abi.label.ARMIRQIssueIRQHandlerTrigger len src buf extra =
      irqIssueProgramA st ar s a (L.curW s) irq dest src (trigger != 0#u64) 0#u64 := by
  unfold interrupt.decode_irq_control
  irq_label_simp
  simp only [he, h0, h1, h2, h3, hm, if_pos hlen, if_neg hi, if_neg hspi, bne_self_eq_false,
    hnum, hactive, hslot, hempty, P1.irq_branch_ok, if_true, if_false, Bool.false_eq_true, ↓reduceIte,
    bind_ok, uncurry_apply_pair, irqIssueProgramA]

theorem irqTriggerCore_acceptA {id trigger index depth cpu max nodes dest : U64} {root : capability.Cap}
    (he : interrupt.extra0 st s extra = ok (some root)) (hlen : len ≥ 5#u64)
    (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok id)
    (h1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok trigger)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok index)
    (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok depth)
    (h4 : msg.syscall_arg st s (L.curW s) buf 4#u64 = ok cpu)
    (hm : ar.max_spi a = ok max) (hi : ¬ id > max)
    (hn : obj.ks_get st s layout.ks.NUM_NODES = ok nodes) (hcpu : ¬ cpu ≥ nodes)
    (hnum : layout.irq.of id cpu = ok irq)
    (hactive : interrupt.is_irq_active st s irq = ok false)
    (hslot : cspace.lookup_target_slot st s root index (depth &&& 255#u64) = ok (.Ok dest))
    (hempty : cdt.ensure_empty_slot st s dest = ok (.Ok ())) :
    interrupt.decode_irq_control st ar s a fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore len src buf extra =
      irqIssueProgramA st ar s a (L.curW s) irq dest src (trigger != 0#u64) cpu := by
  unfold interrupt.decode_irq_control
  irq_label_simp
  simp only [he, h0, h1, h2, h3, h4, hm, if_pos hlen, if_neg hi, hn, if_neg hcpu,
    hnum, hactive, hslot, hempty, P1.irq_branch_ok, if_true, if_false, Bool.false_eq_true, ↓reduceIte,
    bind_ok, uncurry_apply_pair, irqIssueProgramA]

theorem irqAck_programA :
    interrupt.decode_irq_handler st ar s a fl4_abi.label.IRQAckIRQ irq extra = (do
      let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
      let a1 ← ar.mask_irq a irq false
      ok (.Ok (), s1, a1)) := by
  simp only [interrupt.decode_irq_handler, cur_thread_ok, bind_ok, if_pos rfl, if_true]

theorem irqSet_programA {slot p badge : U64} {recv : Bool}
    (he : Array.index_usize extra 0#usize = ok slot) (hx : slot ≠ 0#u64)
    (hc : obj.Slot.cap st slot s = ok (.Notification p badge true recv)) :
    interrupt.decode_irq_handler st ar s a fl4_abi.label.IRQSetIRQHandler irq extra = (do
      let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
      let isl ← interrupt.irq_slot st s1 irq
      let (s2, a1) ← cdt.delete_one st ar s1 a isl
      let s3 ← cdt.insert st s2 (.Notification p badge true recv) slot isl
      ok (.Ok (), s3, a1)) := by
  unfold interrupt.decode_irq_handler
  irq_label_simp
  simp only [he, obj.Slot.is_null, bind_ok, decide_eq_true_eq, if_neg hx, hc, ↓reduceIte]

theorem irqClear_programA :
    interrupt.decode_irq_handler st ar s a fl4_abi.label.IRQClearIRQHandler irq extra = (do
      let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
      let isl ← interrupt.irq_slot st s1 irq
      let (s2, a1) ← cdt.delete_one st ar s1 a isl
      ok (.Ok (), s2, a1)) := by
  unfold interrupt.decode_irq_handler
  irq_label_simp

/-- The active check uses the same bounded IRQ as the spec relation. -/
theorem irqActive_refinesA {σ : State Unit} (H : IrqRelA (L.mem s) (L.ksb s) σ) (hi : irq.val < 5376) :
    interrupt.is_irq_active st s irq ⦃ active =>
      isIrqActive (Z := Unit) (BitVec.ofNat 13 irq.val) σ = ({(active, σ)}, False) ⦄ := by
  have off : interrupt.state_off irq = ok (irqOffA irq) := by
    have const : layout.ks.IRQ_STATE = ok 224#u64 :=
      eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.ks.IRQ_STATE.spec
    unfold interrupt.state_off irqOffA
    simp only [lift, bind_ok, const]
  unfold interrupt.is_irq_active interrupt.irq_state
  rw [off, bind_ok, eq_of_spec_fd (obj.ks_get.spec (L := L) s _), bind_ok]
  rw [WP.spec_ok]
  have hactive : (L.mem s (irqWordA (L.ksb s) irq) != interrupt.IRQ_INACTIVE) =
      decide (σ.interruptStates (BitVec.ofNat 13 irq.val) ≠ .irqInactive) := by
    rw [interrupt.IRQ_INACTIVE, H.st irq hi]
    apply Bool.eq_iff_iff.2
    simp [bne_iff_ne, irqStOfA_inactive]
  change _ = ({(L.mem s (irqWordA (L.ksb s) irq) != interrupt.IRQ_INACTIVE, σ)}, False)
  rw [hactive]
  change (Fl4Spec.NonDet.gets
    (fun s : State Unit => s.interruptStates (BitVec.ofNat 13 irq.val)) >>= fun state =>
      pure (decide (state ≠ IrqState.irqInactive))) σ = _
  rw [Sched.nd_gets_bindSc]
  rfl

end

/-- The ABI uses 65 for GetTrigger and 66 for GetTriggerCore. Translate
before dispatch: GetTriggerCore is an FL4 extension label. -/
theorem irqIssue_labelsA :
    fl4LabelOf fl4_abi.label.ARMIRQIssueIRQHandlerTrigger.bv =
      .spec (.archInvocationLabel .armIRQIssueIRQHandlerTrigger) ∧
    fl4LabelOf fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore.bv =
      .ext .armIRQIssueIRQHandlerTriggerCore := by
  constructor
  · rw [fl4_abi.label.ARMIRQIssueIRQHandlerTrigger]
    rfl
  · rw [fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore]
    rfl

open Classical in
/-- Label 29 selects the plain issue operation after the target checks. -/
theorem irqIssuePlain_specA {σ : State Unit} {id index depth : Data}
    {src dest : CslotPtr} {cap : Cap} (args : List Data) (caps : List (Cap × CslotPtr))
    (hmax : ¬ id > fl4A64Platform.maxSpi)
    (ht : (fl4IrqTarget (Z := Unit) (ucast irqLen (fl4IrqOf id 0)) cap index depth).run σ =
      ({(.ok dest, σ)}, False)) :
    (fl4DecodeInvocation (Z := Unit) false false fl4_abi.label.IRQIssueIRQHandler.bv
      (id :: index :: depth :: args) [] src .irqControlCap ((cap, src) :: caps) none).run σ =
      ({(.ok (.invokeIRQControl (.spec (.irqControl (ucast irqLen (fl4IrqOf id 0)) dest src))), σ)}, False) := by
  have hl : fl4LabelOf fl4_abi.label.IRQIssueIRQHandler.bv =
      .spec (.genInvocationLabel .irqIssueIRQHandler) := by
    rw [fl4_abi.label.IRQIssueIRQHandler]
    rfl
  simp only [fl4DecodeInvocation, hl, decodeFl4IrqControl, decodeFl4IrqIssue]
  change (Fl4Spec.NonDetE.liftME Fl4Invocation.invokeIRQControl (do
    Fl4Spec.NonDetE.whenE (id > fl4A64Platform.maxSpi) (Fl4Spec.NonDetE.throwError (.rangeError 0 fl4A64Platform.maxSpi))
    Fl4Spec.NonDetE.whenE (0 = 2 ∧ (0 : Word).toNat ≥ fl4A64Platform.numNodes)
      (Fl4Spec.NonDetE.throwError (.invalidArgument 4))
    Fl4Spec.NonDetE.whenE (0 = 1 ∧ id < 32) (Fl4Spec.NonDetE.throwError .illegalOperation)
    let out ← fl4IrqTarget (Z := Unit) (ucast irqLen (fl4IrqOf id 0)) cap index depth
    Fl4Spec.NonDetE.returnOk (.spec (.irqControl (ucast irqLen (fl4IrqOf id 0)) out src)))).run σ = _
  simp only [Fl4Spec.NonDetE.whenE, if_neg hmax, Nat.reduceEqDiff, false_and, if_false,
    Fl4Spec.NonDetE.liftME, Fl4Spec.NonDetE.returnOk, ndE_pure_bindD]
  rw [run_bind_okD (run_bind_okD ht _)]
  rfl

open Classical in
/-- A valid label-65 request selects the trigger-and-route operation on core zero. The target
premise is the abstract CSpace lookup and ensure-empty result. -/
theorem irqTrigger_specA {σ : State Unit} {id trigger index depth : Data}
    {src dest : CslotPtr} {cap : Cap} (args : List Data) (caps : List (Cap × CslotPtr))
    (hmax : ¬ id > fl4A64Platform.maxSpi) (hspi : ¬ id < 32)
    (ht : (fl4IrqTarget (Z := Unit) (ucast irqLen (fl4IrqOf id 0)) cap index depth).run σ =
      ({(.ok dest, σ)}, False)) :
    (fl4DecodeInvocation (Z := Unit) false false fl4_abi.label.ARMIRQIssueIRQHandlerTrigger.bv
      (id :: trigger :: index :: depth :: args) [] src .irqControlCap ((cap, src) :: caps) none).run σ =
      ({(.ok (.invokeIRQControl (.triggerCore
        (ucast irqLen (fl4IrqOf id 0)) dest src (decide (trigger ≠ 0)) 0)), σ)}, False) := by
  simp only [fl4DecodeInvocation, irqIssue_labelsA.1, decodeFl4IrqControl, decodeFl4IrqIssue]
  change (Fl4Spec.NonDetE.liftME Fl4Invocation.invokeIRQControl (do
    Fl4Spec.NonDetE.whenE (id > fl4A64Platform.maxSpi) (Fl4Spec.NonDetE.throwError (.rangeError 0 fl4A64Platform.maxSpi))
    Fl4Spec.NonDetE.whenE (1 = 2 ∧ (0 : Word).toNat ≥ fl4A64Platform.numNodes)
      (Fl4Spec.NonDetE.throwError (.invalidArgument 4))
    Fl4Spec.NonDetE.whenE (1 = 1 ∧ id < 32) (Fl4Spec.NonDetE.throwError .illegalOperation)
    let out ← fl4IrqTarget (Z := Unit) (ucast irqLen (fl4IrqOf id 0)) cap index depth
    Fl4Spec.NonDetE.returnOk (.triggerCore (ucast irqLen (fl4IrqOf id 0)) out src
      (decide (1 ≠ 0 ∧ trigger ≠ 0)) 0))).run σ = _
  simp only [Fl4Spec.NonDetE.whenE, if_neg hmax, Nat.reduceEqDiff, false_and, true_and, if_false,
    if_neg hspi, Fl4Spec.NonDetE.liftME, Fl4Spec.NonDetE.returnOk, ndE_pure_bindD]
  rw [run_bind_okD (run_bind_okD ht _)]
  rfl

open Classical in
/-- Label 66 selects the core-specific operation and masks the supplied
depth to eight bits before the target lookup. -/
theorem irqTriggerCore_specA {σ : State Unit} {id trigger index depth cpu : Data}
    {src dest : CslotPtr} {cap : Cap} (args : List Data) (caps : List (Cap × CslotPtr))
    (hmax : ¬ id > fl4A64Platform.maxSpi) (hcpu : ¬ cpu.toNat ≥ fl4A64Platform.numNodes)
    (ht : (fl4IrqTarget (Z := Unit) (ucast irqLen (fl4IrqOf id cpu)) cap index (depth &&& 0xff)).run σ =
      ({(.ok dest, σ)}, False)) :
    (fl4DecodeInvocation (Z := Unit) false false fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore.bv
      (id :: trigger :: index :: depth :: cpu :: args) [] src .irqControlCap ((cap, src) :: caps) none).run σ =
      ({(.ok (.invokeIRQControl (.triggerCore (ucast irqLen (fl4IrqOf id cpu)) dest src
        (decide (trigger ≠ 0)) cpu)), σ)}, False) := by
  simp only [fl4DecodeInvocation, irqIssue_labelsA.2, decodeFl4IrqControl, decodeFl4IrqIssue]
  change (Fl4Spec.NonDetE.liftME Fl4Invocation.invokeIRQControl (do
    Fl4Spec.NonDetE.whenE (id > fl4A64Platform.maxSpi) (Fl4Spec.NonDetE.throwError (.rangeError 0 fl4A64Platform.maxSpi))
    Fl4Spec.NonDetE.whenE (2 = 2 ∧ cpu.toNat ≥ fl4A64Platform.numNodes)
      (Fl4Spec.NonDetE.throwError (.invalidArgument 4))
    Fl4Spec.NonDetE.whenE (2 = 1 ∧ id < 32) (Fl4Spec.NonDetE.throwError .illegalOperation)
    let out ← fl4IrqTarget (Z := Unit) (ucast irqLen (fl4IrqOf id cpu)) cap index (depth &&& 0xff)
    Fl4Spec.NonDetE.returnOk (.triggerCore (ucast irqLen (fl4IrqOf id cpu)) out src
      (decide (2 ≠ 0 ∧ trigger ≠ 0)) cpu))).run σ = _
  simp only [Fl4Spec.NonDetE.whenE, if_neg hmax, Nat.reduceEqDiff, false_and, true_and, if_false,
    if_neg hcpu, Fl4Spec.NonDetE.liftME, Fl4Spec.NonDetE.returnOk, ndE_pure_bindD]
  rw [run_bind_okD (run_bind_okD ht _)]
  rfl

private theorem irqDecode_run_iteA {p : Prop} [Decidable p]
    (m n : SEMonad Unit IrqHandlerInvocation) (σ : State Unit) :
    (if p then m else n).run σ = if p then m.run σ else n.run σ := by
  by_cases h : p
  · simp only [if_pos h]
  · simp only [if_neg h]

open Classical in
/-- Exact abstract branch selection on IRQHandler, including the
truncated and invalid-cap outcomes of Set. -/
theorem irqHandler_specA {σ : State Unit} {label : Data} {irq : Irq}
    (caps : List (Cap × CslotPtr)) :
    (decodeIrqHandlerInvocation (Z := Unit) label irq caps).run σ =
      ({((match genInvocationType label with
        | .irqAckIRQ => .ok (.aCKIrq irq)
        | .irqSetIRQHandler => match caps with
          | [] => .error .truncatedMessage
          | (cap, slot) :: _ =>
            if isNtfnCap cap ∧ AllowSend ∈ capRights cap
            then .ok (.setIRQHandler irq cap slot)
            else .error (.invalidCapability 0)
        | .irqClearIRQHandler => .ok (.clearIRQHandler irq)
        | _ => .error .illegalOperation), σ)}, False) := by
  classical
  unfold decodeIrqHandlerInvocation
  cases genInvocationType label <;> simp only [reduceCtorEq, ↓reduceIte]
  case irqSetIRQHandler =>
    cases caps with
    | nil => rfl
    | cons p xs =>
      obtain ⟨cap, slot⟩ := p
      rw [if_pos (show (cap, slot) :: xs ≠ [] from List.cons_ne_nil _ _)]
      simp only [List.head?_cons, Sched.the_someA]
      change (if isNtfnCap cap = true ∧ AllowSend ∈ capRights cap
        then (Fl4Spec.NonDetE.returnOk (.setIRQHandler irq cap slot) : SEMonad Unit IrqHandlerInvocation)
        else Fl4Spec.NonDetE.throwError (.invalidCapability 0)).run σ = _
      rw [irqDecode_run_iteA]
      split_ifs <;> rfl
  all_goals rfl

end

end Fl4ProofsA64.P3
