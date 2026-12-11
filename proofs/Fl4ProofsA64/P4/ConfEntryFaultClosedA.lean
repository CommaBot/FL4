/-
P4 (DESIGN.md §9), confidentiality **W12-S3 Phase 3b-2, AArch64: the fault entries at the pair** (`ConfEntryFaultClosedA`; prefix `cefc_`; over `ConfEntryFinIdleA`,
`ConfEntryRunExitA`, `ConfEntryWitSA`).

At `witSA` the root thread's fault handler is `Null`, so `fl4BudgetFault f` ends with `handle_no_fault`: the root TCB `inactive`, the action `chooseNewThread`.
* `cefc_body`: the exact outcome of `fl4BudgetFault f` from any state (of any extension `Z`) with the abstract part of `witSA`: the timestamp (`outs_fl4UpdateTimestamp`),
  the budget check (sufficient: `outs_fl4CheckBudget`), the `Null` handler (`getCap_tcb_eqAD`), `handle_no_fault`: the state `cefcB T s`.
* `cefc_finPre`: `FinPreD` at `cefcB T s` (`ConfEntryFinIdleA`), hence `cefc_outs`: the outcomes of the entry are exactly `CfOut` (`cefi_outs_finish`).
Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, the clocks `ha`, `ha'`. No [J], no [W], no oracle premise. New module.
-/
import Fl4ProofsA64.P4.ConfEntryFinIdleA
import Fl4ProofsA64.P4.ConfEntryRunExitA
import Fl4ProofsA64.P4.AcWitFaultE1
import Fl4ProofsA64.P4.AcWitUnknownS3b

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

section
variable {Z : Type} [StateExt Z] {sl : U64} {uw : U64 → U64}

/-- The root TCB after `handle_no_fault` from `T`. -/
def cefcI (T : Tcb) : Tcb := { T with tcbState := .inactive }

/-- The state after the budget-fault body, when the root TCB before `handle_no_fault` is `T`. -/
def cefcB (T : Tcb) (s : State Z) : State Z :=
  {tsS s with kheap := Function.update (tsS s).kheap (tsS s).curThread (some (.tcb (cefcI T))), schedulerAction := .chooseNewThread}

theorem cefc_hc3 : tcbCnodeMap (witTcbA WitMsg.copy) (tcbCnodeIndex 3) = some Cap.nullCap := by
  simp (config := {decide := true}) [tcbCnodeMap, witTcbA, rootTcbA, defaultTcb, ExtTcb.default, Function.update_apply, tcbCnodeIndex,
    tcbStage2Slot, tcbHighVSpaceSlot]

theorem cefc_hT : (witTcbA WitMsg.copy).tcbBoundNotification = none := by simp [witTcbA, rootTcbA, defaultTcb]

theorem cefc_setObject {s : State Z} {p : ObjRef} {o o' : KernelObject} (h : s.kheap p = some o') (ha : aType o' = aType o) :
    Outs (setObject p o : SMonad Z Unit) s {((), {s with kheap := Function.update s.kheap p (some o)})} := by
  unfold setObject
  refine Outs.bind1 (m := getObject p) (a := o') (s' := s) (Outs.getsThe' s h) ?_
  refine Outs.bind1 (Outs.assert_true ha s) ?_
  refine Outs.bind1 (m := NonDet.get) (a := s) (s' := s) (fun _ => Iff.rfl) ?_
  exact fun x => Iff.rfl

theorem cefc_threadSet {s : State Z} {p : ObjRef} {T : Tcb} (h : s.kheap p = some (.tcb T)) (f : Tcb → Tcb) :
    Outs (threadSet f p : SMonad Z Unit) s {((), {s with kheap := Function.update s.kheap p (some (.tcb (f T)))})} := by
  unfold threadSet
  have hg : getTcb (Z := Z) p s = some T := by simp [getTcb, readObject, h]
  exact Outs.bind1 (m := NonDet.getsThe (getTcb p)) (a := T) (s' := s) (Outs.getsThe' s hg) (cefc_setObject h rfl)

theorem cefc_threadGet {s : State Z} {p : ObjRef} {T : Tcb} (h : s.kheap p = some (.tcb T)) {α : Type} (f : Tcb → α) :
    Outs (threadGet f p : SMonad Z α) s {(f T, s)} := by
  unfold threadGet
  have hg : getTcb (Z := Z) p s = some T := by simp [getTcb, readObject, h]
  exact Outs.bind1 (m := NonDet.getsThe (getTcb p)) (a := T) (s' := s) (Outs.getsThe' s hg) (Outs.pure' _ _)

theorem cefc_schedFalse {s : State Z} {p : ObjRef} {T : Tcb} (hk : s.kheap p = some (.tcb T)) (hr : runnable T.tcbState = false) :
    schedulable p s = false := by
  unfold schedulable
  simp [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4SpecA64.tcbOf, hk, hr]

/-- **`handle_fault` with a `Null` handler**: the current thread becomes `inactive`, the action `chooseNewThread`. -/
theorem cefc_hf {t : State Z} {T : Tcb} (hk : t.kheap t.curThread = some (.tcb T))
    (hc3 : tcbCnodeMap T (tcbCnodeIndex 3) = some Cap.nullCap) (hact : t.schedulerAction = .resumeCurThread) (f : Fault) :
    Outs (handleFault t.curThread f : SMonad Z Unit) t
      {((), {t with kheap := Function.update t.kheap t.curThread (some (.tcb (cefcI T))), schedulerAction := .chooseNewThread})} := by
  unfold handleFault
  refine Outs.bind1 (Outs.pure' _ _) ?_
  have hcap : Outs (getCap (getTcbFaultHandlerPtr t.curThread) : SMonad Z Cap) t {(Cap.nullCap, t)} := by
    have e : getCap (Z := Z) (getTcbFaultHandlerPtr t.curThread) t = ({(Cap.nullCap, t)}, False) := getCap_tcb_eqAD hk hc3
    intro x
    rw [e]
  refine Outs.bind1 hcap ?_
  refine Outs.bind1 (cefc_threadGet hk _) ?_
  refine Outs.bind1 (m := sendFaultIpc t.curThread Cap.nullCap f _) (a := false) (s' := t) (Outs.pure' _ _) ?_
  have hfin : Outs (NonDet.unless false (handleNoFault t.curThread) : SMonad Z Unit) t
      {((), {t with kheap := Function.update t.kheap t.curThread (some (.tcb (cefcI T))), schedulerAction := .chooseNewThread})} := by
    unfold NonDet.unless handleNoFault setThreadState
    rw [if_neg (by simp)]
    have ht := cefc_threadSet (s := t) (p := t.curThread) hk (fun tcb => { tcb with tcbState := .inactive })
    refine Outs.bind1 ht ?_
    unfold setThreadStateAct
    refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curThread) _) ?_
    refine Outs.bind1 (Outs.gets' (fun s : State Z => s.schedulerAction) _) ?_
    refine Outs.bind1 (Outs.gets' (schedulable t.curThread) _) ?_
    have hsch : schedulable t.curThread
        ({t with kheap := Function.update t.kheap t.curThread (some (.tcb (cefcI T)))} : State Z) = false :=
      cefc_schedFalse (T := cefcI T) (by simp) (by simp [cefcI, runnable])
    unfold NonDet.when
    rw [if_pos ⟨rfl, hact, fun hh => Bool.false_ne_true (hsch.symm.trans hh)⟩]
    exact Outs.modify' _ _
  refine Outs.bind1 hfin ?_
  exact Outs.pure' _ _

/-- The budget gate at the pair's states: one outcome, `true`, at the timestamped state. -/
theorem cefc_ok (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) :
    Outs (fl4BudgetOk : SMonad Z Bool) s {(true, tsS s)} := by
  have hP := cere_finPre (sl := sl) (uw := uw) hW
  obtain ⟨hcs, hkh, hcons⟩ := cere_tsFacts (sl := sl) (uw := uw) hW
  have hsc : (tsS s).kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0) := hP.sc
  have hsuf : fl4RefillSufficient 0 (refillHd (rootScA wNow sl)) = true := by
    simp [fl4RefillSufficient, refillCapacity, refillHd, rootScA, O.hag, hsl, Fl4SpecA64.the]
  have hk : (tsS s).kheap (tsS s).curThread = some (.tcb (witTcbA WitMsg.copy)) := by rw [hP.ct]; exact hP.tcb
  unfold fl4BudgetOk
  refine Outs.bind1 (outs_fl4UpdateTimestamp s) ?_
  unfold fl4CheckBudgetRestart
  refine Outs.bind1 (outs_fl4CheckBudget (s := tsS s) hcs hsc hcons hsuf O.nd) ?_
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curThread) _) ?_
  refine Outs.bind1 (m := getThreadState (tsS s).curThread) (a := (witTcbA WitMsg.copy).tcbState) (s' := tsS s)
    (cefc_threadGet hk _) ?_
  refine Outs.bind1 (Outs.when_false (by simp) _) ?_
  exact Outs.pure' _ _

/-- **The budget-fault body at the pair's states**: one outcome, `cefcB s`. -/
theorem cefc_body (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) (f : Fault) :
    Outs (fl4BudgetFault f : SMonad Z Unit) s {((), cefcB (witTcbA WitMsg.copy) s)} := by
  have hP := cere_finPre (sl := sl) (uw := uw) hW
  have hk : (tsS s).kheap (tsS s).curThread = some (.tcb (witTcbA WitMsg.copy)) := by rw [hP.ct]; exact hP.tcb
  unfold fl4BudgetFault
  refine Outs.bind1 (cefc_ok O hsl hW) ?_
  unfold NonDet.when
  rw [if_pos rfl]
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curThread) (tsS s)) ?_
  exact cefc_hf hk cefc_hc3 hP.act f

theorem cefc_ipSub {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    fl4SyscallFaultIP (Z := Z) t σ =
      ({((), updK σ t (.tcb (setReg x faultRegister (x.tcbArch.tcbContext.userRegs nextInstructionRegister - 4))))}, False) := by
  unfold fl4SyscallFaultIP
  have hf : (NonDet.bind (getRegister nextInstructionRegister) (fun n => setRegister faultRegister (n - 4)) : UserMonad Unit)
      (archTcbContextGet x.tcbArch) = ({((), ⟨(archTcbContextGet x.tcbArch).userFpuState, Function.update (archTcbContextGet x.tcbArch).userRegs
        faultRegister (x.tcbArch.tcbContext.userRegs nextInstructionRegister - 4)⟩)}, False) := by
    simp only [NonDet.bind, getRegister, setRegister, NonDet.gets, NonDet.modify]
    first | done | (ext ⟨a', b'⟩ <;> simp [archTcbContextGet])
  rw [asUser_writeAD hk hf]
  try rfl

theorem cefc_ipNext {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    fl4VcpuFaultIP (Z := Z) t σ =
      ({((), updK σ t (.tcb (setReg x faultRegister (x.tcbArch.tcbContext.userRegs nextInstructionRegister))))}, False) := by
  unfold fl4VcpuFaultIP
  have hf : (NonDet.bind (getRegister nextInstructionRegister) (fun n => setRegister faultRegister n) : UserMonad Unit)
      (archTcbContextGet x.tcbArch) = ({((), ⟨(archTcbContextGet x.tcbArch).userFpuState, Function.update (archTcbContextGet x.tcbArch).userRegs
        faultRegister (x.tcbArch.tcbContext.userRegs nextInstructionRegister)⟩)}, False) := by
    simp only [NonDet.bind, getRegister, setRegister, NonDet.gets, NonDet.modify]
    first | done | (ext ⟨a', b'⟩ <;> simp [archTcbContextGet])
  rw [asUser_writeAD hk hf]
  try rfl

/-- At the witness the `FAULT_IP` write of the unknown-syscall entry is the identity. -/
theorem cefc_ip_id {s : State Z} {t : ObjRef} (hk : s.kheap t = some (.tcb (witTcbA WitMsg.copy))) :
    Outs (fl4SyscallFaultIP t : SMonad Z Unit) s {((), s)} := by
  intro x
  rw [cefc_ipSub hk]
  have hr : Function.update (witRegs WitMsg.copy) Register.faultIP (witRegs WitMsg.copy Register.nextIP - 4) = witRegs WitMsg.copy := by
    funext r
    by_cases h : r = Register.faultIP
    · subst h; simp [witRegs, rootRegsA]
    · rw [Function.update_of_ne h]
  have h1 : setReg (witTcbA WitMsg.copy) faultRegister
      ((witTcbA WitMsg.copy).tcbArch.tcbContext.userRegs nextInstructionRegister - 4) = witTcbA WitMsg.copy := by
    simp only [setReg, setRegUc, archTcbContextSet, archTcbContextGet, faultRegister, nextInstructionRegister]
    rw [show (witTcbA WitMsg.copy).tcbArch.tcbContext.userRegs = witRegs WitMsg.copy from rfl, hr]
    first | done | rfl
  have hs : updK s t (.tcb (setReg (witTcbA WitMsg.copy) faultRegister
      ((witTcbA WitMsg.copy).tcbArch.tcbContext.userRegs nextInstructionRegister - 4))) = s := by
    rw [h1]
    show ({s with kheap := Function.update s.kheap t (some (.tcb (witTcbA WitMsg.copy)))} : State Z) = s
    rw [Function.update_eq_self_iff.2 hk.symm]
  rw [hs]

/-- **The unknown-syscall body at the pair's states**: one outcome, `cefcB s`. -/
theorem cefc_unknownBody (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) (f : Fault) :
    Outs (NonDet.gets (fun s : State Z => s.curThread) >>= fun ct => fl4SyscallFaultIP ct >>= fun _ => fl4BudgetFault f : SMonad Z Unit)
      s {((), cefcB (witTcbA WitMsg.copy) s)} := by
  have hct : s.curThread = specPtr (bwv RTb) := (congrArg AbstractState.curThread hW).trans rfl
  have hk : s.kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA WitMsg.copy)) := by
    have := congrArg AbstractState.kheap hW
    rw [show s.kheap = (witSA wNow m sl uw).kheap from this]
    show Function.update _ _ _ _ = _
    exact Function.update_self ..
  refine Outs.bind1 (Outs.gets' _ s) ?_
  refine Outs.bind1 (cefc_ip_id (t := s.curThread) (by rw [hct]; exact hk)) ?_
  exact cefc_body O hsl hW f

/-- The root TCB after the VCPU fault's `FAULT_IP := NEXT_IP` write. -/
def cefcV : Tcb := setReg (witTcbA WitMsg.copy) faultRegister ((witTcbA WitMsg.copy).tcbArch.tcbContext.userRegs nextInstructionRegister)

/-- **The VCPU-fault body at the pair's states** (`hsr₃₂ ≠ UNKNOWN_FAULT`): one outcome, `cefcB cefcV s`. -/
theorem cefc_vcpuBody (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) (hsr : Word) (hne : (ucast 32 hsr : Word32) ≠ 0x2000000) :
    Outs (fl4VcpuFaultBody hsr : SMonad Z Unit) s {((), cefcB cefcV s)} := by
  have hP := cere_finPre (sl := sl) (uw := uw) hW
  have hk : (tsS s).kheap (tsS s).curThread = some (.tcb (witTcbA WitMsg.copy)) := by rw [hP.ct]; exact hP.tcb
  unfold fl4VcpuFaultBody
  refine Outs.bind1 (cefc_ok O hsl hW) ?_
  unfold NonDet.when
  rw [if_pos rfl]
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curThread) (tsS s)) ?_
  have hip := cefc_ipNext (σ := tsS s) hk
  refine Outs.bind1 (m := fl4VcpuFaultIP (tsS s).curThread) (a := ())
    (s' := updK (tsS s) (tsS s).curThread (.tcb cefcV)) (fun x => by rw [hip]; exact Iff.rfl) ?_
  rw [handleHypervisorFault_vcpu _ _ hne]
  have hk' : (updK (tsS s) (tsS s).curThread (.tcb cefcV)).kheap (updK (tsS s) (tsS s).curThread (.tcb cefcV)).curThread = some (.tcb cefcV) := by
    show Function.update _ _ _ _ = _
    exact Function.update_self ..
  refine Outs.congr' (cefc_hf hk' ?_ hP.act _) ?_
  · exact cefc_hc3
  · show _ = ({((), cefcB cefcV s)} : Set (Unit × State Z))
    simp [cefcB, updK, Function.update_idem]

theorem cefc_idleT_ne_rt : specPtr (idleTA IB 0) ≠ specPtr (bwv RTb) := fun e => by
  have hf := far_notIdleIrq (p := specPtr (bwv RTb)) (by rw [fl4Ptr_specPtr, BootWit.bwv_val (by norm_num)]; norm_num)
  exact hf.1 (Or.inr e.symm)

theorem cefc_idleSc_ne_sc : Fl4SpecA64.idleScPtr ≠ specPtr (bwv SCb) := fun e => by
  have := specPtr_eq_idleSc.1 e.symm
  rw [BootWit.bwv_val (by norm_num)] at this
  norm_num at this

theorem cefc_idleTcb (m : U64) :
    (witSA wNow m sl uw).kheap (specPtr (idleTA IB 0)) = some (.tcb (idleTcbA Fl4SpecA64.idleScPtr)) := by
  show Function.update _ _ _ _ = _
  rw [Function.update_of_ne cefc_idleT_ne_rt, w1KA_idle layA lay1 (c := 0) (by norm_num), bootRen0 layA]

/-- **`FinPreD` at the body's state** (module docstring). -/
theorem cefc_finPre (T : Tcb) (hT : T.tcbBoundNotification = none) (O : OpaqueWA) {m : U64} {s : State Z} (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) :
    FinPreD sl m (cefcB T s) := by
  have hP := cere_finPre (sl := sl) (uw := uw) hW
  obtain ⟨-, hkh, -⟩ := cere_tsFacts (sl := sl) (uw := uw) hW
  have e : ∀ {α : Type} (f : AbstractState → α), f s.toAbstractState = f (witSA wNow m sl uw).toAbstractState :=
    fun f => congrArg f hW
  have hdt : (tsS s).domainTime = s.domainTime := by simp [tsS, fl4TimestampState, O.nd]
  have hRT : (cefcB T s).kheap (specPtr (bwv RTb)) = some (.tcb (cefcI T)) := by
    show Function.update _ (tsS s).curThread _ _ = _
    rw [hP.ct]; exact Function.update_self ..
  have hoth : ∀ p, p ≠ specPtr (bwv RTb) → (cefcB T s).kheap p = (witSA wNow m sl uw).kheap p := fun p hp => by
    show Function.update _ (tsS s).curThread _ _ = _
    rw [hP.ct, Function.update_of_ne hp]; exact congrFun hkh p
  refine
    { ct := hP.ct, cs := hP.cs, rq := hP.rq, act := rfl, rt := hP.rt, cons := hP.cons, dt := ?_, q := ?_
      idle := (e AbstractState.idleThread).trans rfl, ne := cefc_idleSc_ne_sc
      sched := cefc_schedFalse (T := cefcI T) hRT (by simp [cefcI, runnable]), sc := ?_
      itcb := (hoth _ cefc_idleT_ne_rt).trans (cefc_idleTcb m), isc := ?_, nb := ?_ }
  · show (tsS s).domainTime ≠ 0
    rw [hdt, e AbstractState.domainTime]
    show (72057594037927935#64 : Word64) ≠ 0
    decide
  · intro prio
    have h1 := e AbstractState.readyQueues
    have h2 := e AbstractState.curDomain
    show s.readyQueues s.curDomain prio = []
    rw [h1, h2]; rfl
  · exact (hoth _ sc_ne_rt).trans (by rw [← hkh]; exact hP.sc)
  · exact (hoth _ idleSc_ne_rt).trans (witISA_idleSc (sl := sl) (uw := uw) m)
  · intro t tc ht
    by_cases h : t = specPtr (bwv RTb)
    · subst h
      rw [hRT] at ht
      cases ht
      exact hT
    · rw [hoth t h] at ht
      exact hP.nb t tc (by rw [hkh]; exact ht)

end

section
variable {L : Type}

theorem cefc_states_upd {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) (c : ObjRef) (a : SchedulerAction) (cs : ObjRef) :
    StatesEquivFor P Q R S {s with curThread := c, schedulerAction := a, curSc := cs} {t with curThread := c, schedulerAction := a, curSc := cs} where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

theorem cefc_reads_upd {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (c : ObjRef) (a : SchedulerAction) (cs : ObjRef) :
    ReadsEquiv aag {s with curThread := c, schedulerAction := a, curSc := cs} {t with curThread := c, schedulerAction := a, curSc := cs} :=
  { states := fun d hd => cefc_states_upd (h.states d hd) c a cs, curThread := rfl, curDomain := h.curDomain, schedulerAction := rfl, irqState := h.irqState,
    curTime := h.curTime, consumedTime := h.consumedTime, domainTime := h.domainTime, domSched := h.domSched, curSc := fun _ => rfl,
    workUnits := h.workUnits, timeState := h.timeState, lastMachineTime := h.lastMachineTime, irqMasks := h.irqMasks,
    releaseQueue := h.releaseQueue }

theorem cefc_affects_upd {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (c : ObjRef) (a : SchedulerAction)
    (cs : ObjRef) :
    AffectsEquiv aag l {s with curThread := c, schedulerAction := a, curSc := cs} {t with curThread := c, schedulerAction := a, curSc := cs} :=
  fun hc => cefc_states_upd (h hc) c a cs

/-- The states after the body and the switch to the idle thread are related when the pair is. -/
theorem cefc_equiv (T : Tcb) {aag : PASA L} {l : L} {mt mt' sl : U64} {uw : U64 → U64}
    (hRE : ReadsEquiv aag (witSA wNow mt sl uw) (witSA wNow mt' sl uw)) (hAE : AffectsEquiv aag l (witSA wNow mt sl uw) (witSA wNow mt' sl uw))
    :
    ReadsEquiv aag (cefiSw (cefcB T (emb (witSA wNow mt sl uw)))) (cefiSw (cefcB T (emb (witSA wNow mt' sl uw)))) ∧
    AffectsEquiv aag l (cefiSw (cefcB T (emb (witSA wNow mt sl uw)))) (cefiSw (cefcB T (emb (witSA wNow mt' sl uw)))) := by
  have r1 := (cere_reads_ts hRE.emb).write_same (specPtr (bwv RTb)) (NonArch.tcb (cefcI T))
  have a1 := (cere_affects_ts hAE.emb).write_same (specPtr (bwv RTb)) (NonArch.tcb (cefcI T))
  exact ⟨cefc_reads_upd r1 (specPtr (idleTA IB 0)) .resumeCurThread idleScPtr,
    cefc_affects_upd a1 (specPtr (idleTA IB 0)) .resumeCurThread idleScPtr⟩

theorem cefc_cfOut_mr {timer : State DetExt → Fl4TimerView} {m : U64} {b : State DetExt} {y : Unit × State DetExt}
    (hy : y ∈ CfOut timer m b) : ∃ r, y.2 = MrVar (cefiSw b) r false := by
  obtain ⟨x, hx, rfl⟩ := hy
  rcases hx with ⟨-, rfl⟩ | ⟨-, ms', hms, rfl⟩
  · exact ⟨(cefiSw b).machineState.machineStateRest, rfl⟩
  · obtain ⟨r, hr⟩ := mrl_out (f := ignoreFailure (setDeadlineImpl (cefiDl timer m (cefiSw b)))) (x := ((), ms')) hms
    exact ⟨r, by rw [show ms' = _ from hr]⟩

end

section
variable {L : Type} {sl : U64} {uw : U64 → U64}

/-- **`DetEmb` of an entry whose body has the exact outcome `cefcB s`**, for any extension. -/
theorem cefc_detEmb (O : OpaqueWA) {T : Tcb} (hT : T.tcbBoundNotification = none) {m : U64} {Bd : ∀ {Z : Type} [StateExt Z], SMonad Z Unit}
    (hb : ∀ {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSA wNow m sl uw).toAbstractState →
      Outs (Bd (Z := Z)) s {((), cefcB T s)}) (view : State Unit → Fl4TimerView) :
    DetEmb (Bd (Z := Unit) >>= fun _ => fl4Finish kLimitA view) (Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view (trunc s)))
      (witSA wNow m sl uw) (fun _ => True) := by
  intro τ hτ _
  have eU : Outs (Bd (Z := Unit) >>= fun _ => fl4Finish kLimitA view : SMonad Unit Unit) (witSA wNow m sl uw)
      (CfOut view m (cefcB T (witSA wNow m sl uw))) :=
    Outs.bind1 (hb (witSA wNow m sl uw) rfl) (cefi_outs_finish (cefc_finPre T hT O (sl := sl) (uw := uw) rfl) O.nd kLimitA view)
  have eD : Outs (Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view (trunc s)) : SMonad DetExt Unit)
      (emb (witSA wNow m sl uw)) (CfOut (fun s => view (trunc s)) m (cefcB T (emb (witSA wNow m sl uw)))) :=
    Outs.bind1 (hb (Z := DetExt) (emb (witSA wNow m sl uw)) rfl)
      (cefi_outs_finish (cefc_finPre T hT O (sl := sl) (uw := uw) (s := emb (witSA wNow m sl uw)) rfl) O.nd kLimitA _)
  obtain ⟨x, hx, hxe⟩ := (eU ((), τ)).1 hτ
  have hτe : τ = {x.2 with reprogramTimer := false} := (Prod.mk.inj hxe).2
  rcases hx with ⟨hk, hx⟩ | ⟨hk, ms', hms, hx⟩
  · refine ⟨{cefiSw (cefcB T (emb (witSA wNow m sl uw))) with reprogramTimer := false},
      (eD _).2 ⟨((), cefiSw (cefcB T (emb (witSA wNow m sl uw)))), Or.inl ⟨hk, rfl⟩, rfl⟩, ?_⟩
    rw [hτe, hx]; rfl
  · refine ⟨{(({cefiSw (cefcB T (emb (witSA wNow m sl uw))) with machineState := ms'}) : State DetExt) with reprogramTimer := false},
      (eD _).2 ⟨((), {cefiSw (cefcB T (emb (witSA wNow m sl uw))) with machineState := ms'}), Or.inr ⟨hk, ms', hms, rfl⟩, rfl⟩, ?_⟩
    rw [hτe, hx]; rfl

/-- **The `DetExt` two-run relation of such an entry.** -/
theorem cefc_hEV (O : OpaqueWA) {T : Tcb} (hT : T.tcbBoundNotification = none) {mt mt' : U64} {Bd : ∀ {Z : Type} [StateExt Z], SMonad Z Unit}
    (hb : ∀ {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSA wNow mt sl uw).toAbstractState →
      Outs (Bd (Z := Z)) s {((), cefcB T s)})
    (hb' : ∀ {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSA wNow mt' sl uw).toAbstractState →
      Outs (Bd (Z := Z)) s {((), cefcB T s)})
    (aag : PASA L) (l : L) (hRE : ReadsEquiv aag (witSA wNow mt sl uw) (witSA wNow mt' sl uw))
    (hAE : AffectsEquiv aag l (witSA wNow mt sl uw) (witSA wNow mt' sl uw)) (view view' : State Unit → Fl4TimerView) :
    ∀ x ∈ ((Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view (trunc s))) (emb (witSA wNow mt sl uw))).1,
      ∀ y ∈ ((Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view' (trunc s))) (emb (witSA wNow mt' sl uw))).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  have eD₁ : Outs (Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view (trunc s)) : SMonad DetExt Unit)
      (emb (witSA wNow mt sl uw)) (CfOut (fun s => view (trunc s)) mt (cefcB T (emb (witSA wNow mt sl uw)))) :=
    Outs.bind1 (hb (Z := DetExt) (emb (witSA wNow mt sl uw)) rfl)
      (cefi_outs_finish (cefc_finPre T hT O (sl := sl) (uw := uw) (s := emb (witSA wNow mt sl uw)) rfl) O.nd kLimitA _)
  have eD₂ : Outs (Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view' (trunc s)) : SMonad DetExt Unit)
      (emb (witSA wNow mt' sl uw)) (CfOut (fun s => view' (trunc s)) mt' (cefcB T (emb (witSA wNow mt' sl uw)))) :=
    Outs.bind1 (hb' (Z := DetExt) (emb (witSA wNow mt' sl uw)) rfl)
      (cefi_outs_finish (cefc_finPre T hT O (sl := sl) (uw := uw) (s := emb (witSA wNow mt' sl uw)) rfl) O.nd kLimitA _)
  obtain ⟨r₁, h₁⟩ := cefc_cfOut_mr ((eD₁ x).1 hx)
  obtain ⟨r₂, h₂⟩ := cefc_cfOut_mr ((eD₂ y).1 hy)
  obtain ⟨hb1, ha1⟩ := cefc_equiv T hRE hAE
  rw [h₁, h₂]
  exact ⟨(ReadsEquiv.of_mr aag _ r₁ false).symm.trans (hb1.trans (ReadsEquiv.of_mr aag _ r₂ false)),
    (AffectsEquiv.of_mr aag l _ r₁ false).symm.trans (ha1.trans (AffectsEquiv.of_mr aag l _ r₂ false))⟩

/-- The spec entry of the Rust run: the body, then the finish with the Rust run's timer view. -/
abbrev cefcOpU (r m sl : U64) (uw : U64 → U64) (a : WA) (e : KEventA) : NonDet (State Unit) Unit :=
  kOpA e >>= fun _ => fl4Finish kLimitA (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow m sl uw) a e))

/-- **The closed Rust-level two-run non-interference theorem of `userException`** (no-handler path): P3's `wit_userException_integrityA` at both Rust stores with the `Integrity`
conjunct dropped, `DetEmb` (`cefc_detEmb`) and `hEV` (`cefc_hEV`) discharged, at the three-label policy `aagW` and label `mid`.
Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. -/
theorem witPair_userExc_closed {r mt mt' : U64} (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (ha' : WClock a' (witSA wNow mt' sl uw).machineState) (number code : U64) :
    witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aagW (witSA wNow mt sl uw) ∧ PasRefined aagW (witSA wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧ AffectsEquiv aagW Lb3.mid (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witS r wNow mt sl uw) a (.userException number code)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witS r wNow mt' sl uw) a' (.userException number code)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ (cefcOpU r mt sl uw a (.userException number code) (witSA wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ (cefcOpU r mt' sl uw a' (.userException number code) (witSA wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  obtain ⟨hne', hR₁, hR₂, hRE, hAE⟩ := cews_policy (sl := sl) (uw := uw) h
  refine ⟨witPair_rust_ne h, hR₁, hR₂, hRE, hAE, ?_⟩
  have H₁ := (wit_userException_integrityA (r := r) (mt := mt) (uw := uw) O hsl hr a ha number code).2.2.2
  have H₂ := (wit_userException_integrityA (r := r) (mt := mt') (uw := uw) O hsl hr a' ha' number code).2.2.2
  have hb : ∀ {m : U64} {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSA wNow m sl uw).toAbstractState →
      Outs (fl4BudgetFault (.userException number.bv code.bv) : SMonad Z Unit) s {((), cefcB (witTcbA WitMsg.copy) s)} := fun s hW => cefc_body O hsl hW _
  exact conf2_spec aagW Lb3.mid (R₁ := fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ)
    (R₂ := fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ)
    (opU₁ := cefcOpU r mt sl uw a (.userException number code)) (opU₂ := cefcOpU r mt' sl uw a' (.userException number code))
    (WP.spec_mono H₁ fun o k => by obtain ⟨τ, m, rr⟩ := k; exact ⟨τ, m, rr.1⟩)
    (WP.spec_mono H₂ fun o k => by obtain ⟨τ, m, rr⟩ := k; exact ⟨τ, m, rr.1⟩)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (cefc_detEmb O cefc_hT (Bd := fun {Z : Type} [StateExt Z] => (fl4BudgetFault (.userException number.bv code.bv) : SMonad Z Unit)) (hb (m := mt)) _)
    (cefc_detEmb O cefc_hT (Bd := fun {Z : Type} [StateExt Z] => (fl4BudgetFault (.userException number.bv code.bv) : SMonad Z Unit)) (hb (m := mt')) _)
    (cefc_hEV O cefc_hT (Bd := fun {Z : Type} [StateExt Z] => (fl4BudgetFault (.userException number.bv code.bv) : SMonad Z Unit)) (hb (m := mt)) (hb (m := mt'))
      aagW Lb3.mid hRE hAE _ _)

/-- **The closed Rust-level two-run non-interference theorem of `vmFault`** (no-handler path): P3's `wit_vmFault_integrityA` at both Rust stores with the `Integrity`
conjunct dropped, `DetEmb` (`cefc_detEmb`) and `hEV` (`cefc_hEV`) discharged, at the three-label policy `aagW` and label `mid`.
Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. -/
theorem witPair_vmFault_closed {r mt mt' : U64} (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (ha' : WClock a' (witSA wNow mt' sl uw).machineState) (addr esr : U64) :
    witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aagW (witSA wNow mt sl uw) ∧ PasRefined aagW (witSA wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧ AffectsEquiv aagW Lb3.mid (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witS r wNow mt sl uw) a (.vmFault addr esr)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witS r wNow mt' sl uw) a' (.vmFault addr esr)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ (cefcOpU r mt sl uw a (.vmFault addr esr) (witSA wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ (cefcOpU r mt' sl uw a' (.vmFault addr esr) (witSA wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  obtain ⟨hne', hR₁, hR₂, hRE, hAE⟩ := cews_policy (sl := sl) (uw := uw) h
  refine ⟨witPair_rust_ne h, hR₁, hR₂, hRE, hAE, ?_⟩
  have H₁ := (wit_vmFault_integrityA (r := r) (mt := mt) (uw := uw) O hsl hr a ha addr esr).2.2.2
  have H₂ := (wit_vmFault_integrityA (r := r) (mt := mt') (uw := uw) O hsl hr a' ha' addr esr).2.2.2
  have hb : ∀ {m : U64} {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSA wNow m sl uw).toAbstractState →
      Outs (fl4BudgetFault (fl4VmFault addr.bv esr.bv) : SMonad Z Unit) s {((), cefcB (witTcbA WitMsg.copy) s)} := fun s hW => cefc_body O hsl hW _
  exact conf2_spec aagW Lb3.mid (R₁ := fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ)
    (R₂ := fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ)
    (opU₁ := cefcOpU r mt sl uw a (.vmFault addr esr)) (opU₂ := cefcOpU r mt' sl uw a' (.vmFault addr esr))
    (WP.spec_mono H₁ fun o k => by obtain ⟨τ, m, rr⟩ := k; exact ⟨τ, m, rr.1⟩)
    (WP.spec_mono H₂ fun o k => by obtain ⟨τ, m, rr⟩ := k; exact ⟨τ, m, rr.1⟩)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (cefc_detEmb O cefc_hT (Bd := fun {Z : Type} [StateExt Z] => (fl4BudgetFault (fl4VmFault addr.bv esr.bv) : SMonad Z Unit)) (hb (m := mt)) _)
    (cefc_detEmb O cefc_hT (Bd := fun {Z : Type} [StateExt Z] => (fl4BudgetFault (fl4VmFault addr.bv esr.bv) : SMonad Z Unit)) (hb (m := mt')) _)
    (cefc_hEV O cefc_hT (Bd := fun {Z : Type} [StateExt Z] => (fl4BudgetFault (fl4VmFault addr.bv esr.bv) : SMonad Z Unit)) (hb (m := mt)) (hb (m := mt'))
      aagW Lb3.mid hRE hAE _ _)

/-- **The closed Rust-level two-run non-interference theorem of `.unknownSyscall`** (no-handler path): P3's `wit_unknown_integrityA` at both Rust stores with the `Integrity`
conjunct dropped, `DetEmb` (`cefc_detEmb`) and `hEV` (`cefc_hEV`) discharged, at the three-label policy `aagW` and label `mid`.
Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. -/
theorem witPair_unknown_closed {r mt mt' : U64} (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (ha' : WClock a' (witSA wNow mt' sl uw).machineState) :
    witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aagW (witSA wNow mt sl uw) ∧ PasRefined aagW (witSA wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧ AffectsEquiv aagW Lb3.mid (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witS r wNow mt sl uw) a (.unknownSyscall witUnkNum (IScalar.hcast .U64 witUnkNum))) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witS r wNow mt' sl uw) a' (.unknownSyscall witUnkNum (IScalar.hcast .U64 witUnkNum))) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ ((kOpA (.unknownSyscall witUnkNum (IScalar.hcast .U64 witUnkNum)) >>= fun _ => fl4Finish kLimitA (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow mt sl uw) a (.unknownSyscall witUnkNum (IScalar.hcast .U64 witUnkNum))))) (witSA wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ ((kOpA (.unknownSyscall witUnkNum (IScalar.hcast .U64 witUnkNum)) >>= fun _ => fl4Finish kLimitA (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow mt' sl uw) a' (.unknownSyscall witUnkNum (IScalar.hcast .U64 witUnkNum))))) (witSA wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  obtain ⟨hne', hR₁, hR₂, hRE, hAE⟩ := cews_policy (sl := sl) (uw := uw) h
  refine ⟨witPair_rust_ne h, hR₁, hR₂, hRE, hAE, ?_⟩
  have H₁ := (wit_unknown_integrityA (r := r) (mt := mt) (uw := uw) O hsl hr a ha).2.2.2
  have H₂ := (wit_unknown_integrityA (r := r) (mt := mt') (uw := uw) O hsl hr a' ha').2.2.2
  have hb : ∀ {m : U64} {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSA wNow m sl uw).toAbstractState →
      Outs (NonDet.gets (fun s : State Z => s.curThread) >>= fun ct => fl4SyscallFaultIP ct >>= fun _ => fl4BudgetFault (.unknownSyscallException (IScalar.hcast .U64 witUnkNum).bv) : SMonad Z Unit) s {((), cefcB (witTcbA WitMsg.copy) s)} := fun s hW => cefc_unknownBody O hsl hW _
  exact conf2_spec aagW Lb3.mid (R₁ := fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ)
    (R₂ := fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ)
    (WP.spec_mono H₁ fun o k => by obtain ⟨τ, m, rr⟩ := k; exact ⟨τ, m, rr.1⟩)
    (WP.spec_mono H₂ fun o k => by obtain ⟨τ, m, rr⟩ := k; exact ⟨τ, m, rr.1⟩)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (cefc_detEmb O cefc_hT (Bd := fun {Z : Type} [StateExt Z] => (NonDet.gets (fun s : State Z => s.curThread) >>= fun ct => fl4SyscallFaultIP ct >>= fun _ => fl4BudgetFault (.unknownSyscallException (IScalar.hcast .U64 witUnkNum).bv) : SMonad Z Unit)) (hb (m := mt)) _)
    (cefc_detEmb O cefc_hT (Bd := fun {Z : Type} [StateExt Z] => (NonDet.gets (fun s : State Z => s.curThread) >>= fun ct => fl4SyscallFaultIP ct >>= fun _ => fl4BudgetFault (.unknownSyscallException (IScalar.hcast .U64 witUnkNum).bv) : SMonad Z Unit)) (hb (m := mt')) _)
    (cefc_hEV O cefc_hT (Bd := fun {Z : Type} [StateExt Z] => (NonDet.gets (fun s : State Z => s.curThread) >>= fun ct => fl4SyscallFaultIP ct >>= fun _ => fl4BudgetFault (.unknownSyscallException (IScalar.hcast .U64 witUnkNum).bv) : SMonad Z Unit)) (hb (m := mt)) (hb (m := mt'))
      aagW Lb3.mid hRE hAE _ _)

/-- **The closed Rust-level two-run non-interference theorem of `.guest (.vcpuFault 0)` (`hsr = 0`, so `hsr₃₂ ≠ UNKNOWN_FAULT` holds)** (no-handler path): P3's `wit_vcpuFault_integrityA` at both Rust stores with the `Integrity`
conjunct dropped, `DetEmb` (`cefc_detEmb`) and `hEV` (`cefc_hEV`) discharged, at the three-label policy `aagW` and label `mid`.
Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. -/
theorem witPair_vcpuFault_closed {r mt mt' : U64} (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (ha' : WClock a' (witSA wNow mt' sl uw).machineState) :
    witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aagW (witSA wNow mt sl uw) ∧ PasRefined aagW (witSA wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧ AffectsEquiv aagW Lb3.mid (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witS r wNow mt sl uw) a (.guest (.vcpuFault 0#u64) (fl4VcpuFaultBody (0#u64).bv))) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witS r wNow mt' sl uw) a' (.guest (.vcpuFault 0#u64) (fl4VcpuFaultBody (0#u64).bv))) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ ((kOpA (.guest (.vcpuFault 0#u64) (fl4VcpuFaultBody (0#u64).bv)) >>= fun _ => fl4Finish kLimitA (gapViewA bst AR1 (kGuestBodyA bst AR1 (witS r wNow mt sl uw) a (.vcpuFault 0#u64)))) (witSA wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ ((kOpA (.guest (.vcpuFault 0#u64) (fl4VcpuFaultBody (0#u64).bv)) >>= fun _ => fl4Finish kLimitA (gapViewA bst AR1 (kGuestBodyA bst AR1 (witS r wNow mt' sl uw) a' (.vcpuFault 0#u64)))) (witSA wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  obtain ⟨hne', hR₁, hR₂, hRE, hAE⟩ := cews_policy (sl := sl) (uw := uw) h
  refine ⟨witPair_rust_ne h, hR₁, hR₂, hRE, hAE, ?_⟩
  have H₁ := (wit_vcpuFault_integrityA (r := r) (mt := mt) (uw := uw) O hsl hr a ha).2.2.2
  have H₂ := (wit_vcpuFault_integrityA (r := r) (mt := mt') (uw := uw) O hsl hr a' ha').2.2.2
  have hb : ∀ {m : U64} {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSA wNow m sl uw).toAbstractState →
      Outs (fl4VcpuFaultBody (0#u64).bv : SMonad Z Unit) s {((), cefcB (cefcV) s)} := fun s hW => cefc_vcpuBody O hsl hW _ (by decide)
  exact conf2_spec aagW Lb3.mid (R₁ := fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ)
    (R₂ := fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ)
    (WP.spec_mono H₁ fun o k => by obtain ⟨τ, m, rr⟩ := k; exact ⟨τ, m, rr.1⟩)
    (WP.spec_mono H₂ fun o k => by obtain ⟨τ, m, rr⟩ := k; exact ⟨τ, m, rr.1⟩)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (cefc_detEmb O (by simp [cefcV, setReg, witTcbA, rootTcbA, defaultTcb]) (Bd := fun {Z : Type} [StateExt Z] => (fl4VcpuFaultBody (0#u64).bv : SMonad Z Unit)) (hb (m := mt)) _)
    (cefc_detEmb O (by simp [cefcV, setReg, witTcbA, rootTcbA, defaultTcb]) (Bd := fun {Z : Type} [StateExt Z] => (fl4VcpuFaultBody (0#u64).bv : SMonad Z Unit)) (hb (m := mt')) _)
    (cefc_hEV O (by simp [cefcV, setReg, witTcbA, rootTcbA, defaultTcb]) (Bd := fun {Z : Type} [StateExt Z] => (fl4VcpuFaultBody (0#u64).bv : SMonad Z Unit)) (hb (m := mt)) (hb (m := mt'))
      aagW Lb3.mid hRE hAE _ _)

end

end

end Fl4ProofsA64.P4
