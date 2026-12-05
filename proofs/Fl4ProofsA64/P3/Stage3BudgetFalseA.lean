/-
P3 (aarch64, A64-P3 dispatch restore step 6): **the body-end facts after an exhausted budget prefix**.

* `fl4EndTimeslice_blA`: `end_timeslice` (either `canTimeout`) keeps the budget frame `BLA` (current thread and SC,
  time, consumed time, last observation), including the timeout send to a handler.
* `fl4ChargeBudget_doneA`: from a state whose current thread is `schedulable`, `charge_budget … canTimeout` leaves no
  consumed time and a pending `chooseNewThread`, with the current SC, the time and the last observation kept.
* `JSyscallA.bodyOKA_budgetFalse`: so at a syscall-entry record, `Sched.BodyOKA` holds at the state of a `false`
  `budget_ok`: the guard of `BodyExitA.budget` is vacuous there.

Named premises: those of `JStage3A.timestampA`. New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryBudgetSysA
import Fl4ProofsA64.P3.Stage3SendBudgetA
import Fl4ProofsA64.P3.Stage3RecvSendCscA
import Fl4ProofsA64.P3.SpecFrameIpcA
import Fl4ProofsA64.P3.Stage3CancelBodyA
import Fl4ProofsA64.P3.Stage3SchedActResA
import Fl4ProofsA64.P3.Stage3KEntryRestartA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## The timeout send keeps the budget frame -/

instance (g : Ticks → Ticks) : ScBudFn (scConsumedUpdate g) := ⟨fun _ => ⟨rfl, rfl⟩⟩

instance (p : CslotPtr) : KPresBInst (getCap (Z := Unit) p) := ⟨by unfold getCap; kbres⟩

instance (b : Bool) (t : ObjRef) : KPresBInst (lookupIpcBuffer (Z := Unit) b t) :=
  ⟨by unfold lookupIpcBuffer; kbres⟩

instance (t : ObjRef) : KPresBInst (isValidTimeoutHandler (Z := Unit) t) :=
  ⟨by unfold isValidTimeoutHandler; kbres⟩

instance (sc : ObjRef) : KPresBInst (fl4SchedContextUpdateConsumed (Z := Unit) sc) :=
  ⟨by unfold fl4SchedContextUpdateConsumed schedContextUpdateConsumedWith setScObjRef; kbres⟩

theorem setMrs_short_blA (thread : ObjRef) (buf : Option ObjRef) (msgs : List Message)
    (h : msgs.length ≤ msg_registers.length) : PresR BLA (setMrs (Z := Unit) thread buf msgs) := by
  intro σ r hr
  obtain ⟨y1, hy1, hr⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) thread σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) thread σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, hr⟩ := hr
    obtain rfl := mem_pureA hy2
    obtain ⟨y3, hy3, hr⟩ := hr
    obtain rfl := mem_pureA hy3
    obtain ⟨y4, hy4, hr⟩ := hr
    obtain ⟨ko, hko, hr4⟩ := setObject_memA hy4
    have F : BLA σ y4.2 := by
      rw [hr4]; exact (BKeepA.upd (fun _ _ e => by cases e)).toBLA
    obtain ⟨y5, hy5, hr⟩ := hr
    obtain rfl := mem_pureA hy5
    have hd : msgs.drop msg_registers.length = [] := List.drop_eq_nil_of_le h
    have hr2 : r.2 = y4.2 := by
      cases buf with
      | none => rw [mem_pureA hr]
      | some pptr =>
        obtain ⟨y6, hy6, hr⟩ := hr
        dsimp only at hy6
        rw [hd, zipWithMx_nil_rightA] at hy6
        obtain rfl := mem_pureA hy6
        rw [mem_pureA hr]
    rw [hr2]; exact F

theorem bl_invA {α : Type} (t : ObjRef) (m : SMonad Unit α) [hb : KPresBInst m] [hk : TKInst m] :
    ∀ s, Pf t s → ∀ x ∈ (m s).1, BLA s x.2 ∧ Pf t x.2 :=
  fun s hp x hx => ⟨(hb.pres s x hx).toBLA, Pf.of_keep (hk.pres s x hx) hp⟩

theorem fl4MakeFaultMsg_timeout_blA (b : Data) (t : ObjRef) :
    ∀ σ, ∀ x ∈ (fl4MakeFaultMsg (Z := Unit) (.timeout b) t σ).1, BLA σ x.2 ∧ x.1.2.length ≤ 2 := by
  intro σ x hx
  refine ⟨?_, (fl4MakeFaultMsg_timeout_valA b t σ x hx).2⟩
  have P : KPresB (fl4MakeFaultMsg (Z := Unit) (.timeout b) t) := by
    unfold fl4MakeFaultMsg
    kbres
  exact (P σ x hx).toBLA

theorem fl4DoFaultTransfer_timeout_blA (badge : Data) (sender receiver : ObjRef) (buf : Option ObjRef) :
    PresRC BLA (Pf sender) (fl4DoFaultTransfer (Z := Unit) badge sender receiver buf) := by
  intro s hs x hx
  obtain ⟨tcb, hk, b, hb⟩ := hs
  unfold fl4DoFaultTransfer at hx
  obtain ⟨y1, hy1, hx1⟩ := hx
  have e := threadGet_valA Tcb.tcbFault hk hy1
  subst e
  simp only [hb] at hx1
  have P : PresR BLA (do
      let f ← (pure (Fault.timeout b) : SMonad Unit Fault)
      let (label, msg) ← fl4MakeFaultMsg f sender
      let sent ← setMrs receiver buf msg
      setMessageInfo receiver ⟨sent, 0, 0, label⟩
      asUser receiver <| setRegister badge_register badge) := by
    refine PresR.bind_pure _ _ ?_
    refine PresR.bind_val (Q := fun lm : Data × List Data => lm.2.length ≤ 2) (fl4MakeFaultMsg_timeout_blA b sender)
      (fun lm hlm => ?_)
    obtain ⟨label, msg⟩ := lm
    dsimp only at hlm ⊢
    refine PresR.bind (setMrs_short_blA _ _ _ (by rw [msg_registers_length_A]; omega)) fun _ => ?_
    exact PresR.blA (by unfold setMessageInfo; kbres)
  exact P s x hx1

theorem fl4DoIpcTransfer_timeout_blA (sender : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (receiver : ObjRef) :
    PresRC BLA (Pf sender) (fl4DoIpcTransfer (Z := Unit) sender ep badge grant receiver) := by
  unfold fl4DoIpcTransfer
  refine PresRC.bind_inv (bl_invA sender _) (fun rb => ?_)
  intro s hs x hx
  obtain ⟨tcb, hk, b, hb⟩ := hs
  obtain ⟨y1, hy1, hx1⟩ := hx
  have e := threadGet_valA Tcb.tcbFault hk hy1
  subst e
  simp only [hb] at hx1
  exact fl4DoFaultTransfer_timeout_blA badge sender receiver rb s ⟨tcb, hk, b, hb⟩ x hx1

theorem fl4SendIpc_timeout_blA (block call : Bool) (badge : Badge) (cg cgr cd : Bool) (thread epptr : ObjRef) :
    PresRC BLA (Pf thread) (fl4SendIpc (Z := Unit) block call badge cg cgr cd thread epptr) := by
  unfold fl4SendIpc
  refine PresRC.bind_inv (bl_invA thread _) (fun ep => ?_)
  cases ep with
  | idleEP => cases block <;> exact PresRC.of_pres (PresR.blA (by unfold sendIpcBlocked; kbres))
  | sendEP q => cases block <;> exact PresRC.of_pres (PresR.blA (by unfold sendIpcBlocked; kbres))
  | recvEP q =>
    cases q with
    | nil => exact PresRC.of_pres (PresR.blA (by kbres))
    | cons dest q =>
      refine PresRC.bind_inv (bl_invA thread _) (fun _ => ?_)
      refine PresRC.bind_inv (bl_invA thread _) (fun recvState => ?_)
      cases recvState with
      | blockedOnReceive a r d =>
        dsimp only
        refine PresRC.bind_inv (bl_invA thread _) (fun reply => ?_)
        refine PresRC.bind_last (fl4DoIpcTransfer_timeout_blA _ _ _ _ _) (fun _ => ?_)
        exact PresR.blA (by kbres)
      | _ => dsimp only; exact PresRC.bind_fail

theorem fl4HandleTimeout_blA (t : ObjRef) (b : Data) : PresR BLA (fl4HandleTimeout (Z := Unit) t (.timeout b)) := by
  have send : ∀ (c : Cap) (d : Bool), PresR BLA (fl4SendFaultIpc (Z := Unit) t c (.timeout b) d) := fun c d => by
    unfold fl4SendFaultIpc
    cases c with
    | endpointCap r bd rights =>
      dsimp only
      refine PresR.bind_est (PresR.blA (threadSet_bkA _ t)) (threadSet_fault_PfA t b) (fun _ => ?_)
      refine PresRC.bind_last (fl4SendIpc_timeout_blA _ _ _ _ _ _ _ _) (fun _ => ?_)
      exact PresR.blA (by kbres)
    | _ => dsimp only; exact PresR.blA (by kbres)
  unfold fl4HandleTimeout isValidTimeoutHandler getCap
  refine PresR.bind (PresR.blA (by kbres)) fun _ => ?_
  refine PresR.bind (PresR.blA (by kbres)) fun _ => ?_
  refine PresR.bind (PresR.blA (by kbres)) fun _ => ?_
  refine PresR.bind (PresR.blA (by kbres)) fun _ => ?_
  exact PresR.bind (send _ _) fun _ => PresR.blA (by kbres)

theorem fl4EndTimeslice_blA {canTimeout : Bool} : PresR BLA (fl4EndTimeslice (Z := Unit) canTimeout) := by
  unfold fl4EndTimeslice
  refine PresR.bind (PresR.gets _) fun p => ?_
  refine PresR.bind (PresR.blA (by kbres)) fun _ => ?_
  refine PresR.bind (PresR.gets _) fun ct => ?_
  refine PresR.bind (PresR.blA (by kbres)) fun ts => ?_
  dsimp only
  split
  all_goals first
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind (PresR.blA KPresBInst.pres) fun valid => ?_
  all_goals refine PresR.ite' ?_ (PresR.blA (by kbres))
  all_goals exact PresR.bind (PresR.blA (by kbres)) fun _ => fl4HandleTimeout_blA _ _

/-! ## The charge -/

theorem updateSchedContext_bsA (p : ObjRef) (f : SchedContext → SchedContext) :
    PresR BScalA (updateSchedContext (Z := Unit) p f) := fun σ r hr =>
  (updateSchedContext_onlyA (p := p) f σ r hr).toBScalA

macro "bsres" : tactic => `(tactic|
  repeat' (first
    | exact updateSchedContext_bsA _ _
    | exact PresR.gets _
    | exact PresR.get
    | exact PresR.pure _
    | exact PresR.assert _
    | exact PresR.assertOpt _
    | exact PresR.getsThe _
    | exact PresR.fail
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | refine PresR.whileLoop (fun _ => ?_) _
    | dsimp only
    | split
    | unfold refillResetRr
    | unfold fl4RefillBudgetCheck
    | unfold refillBudgetCheckWith
    | unfold handleOverrunWith
    | unfold chargeEntireHeadRefill
    | unfold headInsufficientLoopWith
    | unfold mergeNonoverlappingHeadRefill
    | unfold scheduleUsed
    | unfold refillAddTail
    | unfold refillPopHead
    | unfold mergeOverlappingRefills
    | unfold refillHeadOverlappingLoop
    | unfold refillFull
    | unfold refillSingle
    | unfold refillSize
    | unfold updateRefillHd
    | unfold updateRefillTl
    | unfold getRefillHead
    | unfold getRefillTail
    | unfold getRefills
    | unfold isRoundRobin
    | unfold getSchedContext
    | unfold getObject))

instance : PreO BScalA := ⟨BScalA.refl, BScalA.trans⟩

theorem fl4ChargeHead_bsA (p : ObjRef) (c : Ticks) : PresR BScalA (fl4ChargeHead (Z := Unit) p c) := by
  unfold fl4ChargeHead
  bsres

theorem fl4ChargeHead_actKeepA (p : ObjRef) (c : Ticks) : APres (fl4ChargeHead (Z := Unit) p c) := by
  unfold fl4ChargeHead refillResetRr
  apres

/-- `ActKeepA` keeps `schedulable`. -/
theorem Sched.ActKeepA.schedulableA {σ σ' : State Unit} (K : ActKeepA σ σ') {t : ObjRef} (h : schedulable t σ = true) :
    schedulable t σ' = true := by
  obtain ⟨⟨x, sc, hx, hs, y, k, hy, ha⟩, nr, x', hx', hr⟩ := schedulable_actA h
  obtain ⟨y', hy', ha'⟩ := K.2.2.2.2.2.2 sc y k hy
  refine schedulable_of_act ⟨x, sc, (K.2.2.2.1 _ _).2 hx, hs, y', k, hy', ha'.trans ha⟩ ?_
    ⟨x', (K.2.2.2.1 _ _).2 hx', hr⟩
  rw [K.2.2.1]; exact nr

/-- What the exit reads of a charged state. -/
structure ChargedA (σ σ' : State Unit) : Prop where
  used : σ'.consumedTime = 0
  act : σ'.schedulerAction = .chooseNewThread
  csc : σ'.curSc = σ.curSc
  time : σ'.curTime = σ.curTime
  lmt : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime

theorem fl4ChargeBudget_doneA {σ τ : State Unit} {c : Ticks} {canTimeout : Bool} (h : schedulable σ.curThread σ = true)
    (m : ((), τ) ∈ (fl4ChargeBudget (Z := Unit) c canTimeout σ).1) : ChargedA σ τ := by
  unfold fl4ChargeBudget at m
  rw [nd_gets_bindSc] at m
  obtain ⟨⟨⟨⟩, σ1⟩, h1, m⟩ := mem_bindA.1 m
  have B1 : BScalA σ σ1 := fl4ChargeHead_bsA _ _ σ _ h1
  have K1 : ActKeepA σ σ1 := fl4ChargeHead_actKeepA _ _ σ _ h1
  obtain ⟨⟨⟨⟩, σ2⟩, h2, m⟩ := mem_bindA.1 m
  have e2 : σ2 = { σ1 with consumedTime := 0 } := (Prod.mk.inj (show ((), σ2) = ((), { σ1 with consumedTime := 0 })
    from h2)).2
  rw [nd_gets_bindSc, nd_gets_bindSc] at m
  have K2 : ActKeepA σ σ2 := by
    refine PreO.trans K1 ?_
    rw [e2]
    exact ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, rfl, rfl, fun _ y _ h => ⟨y, h, rfl⟩⟩
  have sch : schedulable σ2.curThread σ2 = true := by
    rw [K2.2.1]; exact K2.schedulableA h
  unfold NonDet.when at m
  rw [if_pos sch] at m
  obtain ⟨⟨⟨⟩, σ3⟩, h3, m⟩ := mem_bindA.1 m
  obtain ⟨⟨⟨⟩, σ4⟩, h4, h5⟩ := mem_bindA.1 m
  have B3 : BLA σ2 σ3 := fl4EndTimeslice_blA σ2 _ h3
  have P4 : KPresB (rescheduleRequired (Z := Unit)) := KPresBInst.pres
  have B4 : BLA σ3 σ4 := (P4 σ3 _ h4).toBLA
  have a4 : σ4.schedulerAction = .chooseNewThread := rescheduleRequired_chooseA h4
  have B := PreO.trans B3 B4
  have e5 : τ = { σ4 with reprogramTimer := true } := (Prod.mk.inj (show ((), τ) = ((), { σ4 with reprogramTimer := true })
    from h5)).2
  rw [e5]
  refine ⟨?_, a4, ?_, ?_, ?_⟩
  · show σ4.consumedTime = 0
    rw [B.used, e2]
  · show σ4.curSc = σ.curSc
    rw [B.csc, e2]; exact B1.csc
  · show σ4.curTime = σ.curTime
    rw [B.time, e2]; exact B1.time
  · show σ4.machineState.lastMachineTime = _
    rw [B.lmt, e2]; exact congrArg (·.lastMachineTime) B1.ms

/-- **A `false` `check_budget_restart` charged**: from a state with a `schedulable` current thread and an
insufficient head. -/
theorem fl4CheckBudgetRestart_chargedA {σ τ : State Unit} {b : Bool}
    (h : schedulable σ.curThread σ = true)
    (spec : fl4GetScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(false, σ)}, False))
    (m : (b, τ) ∈ (fl4CheckBudgetRestart (Z := Unit) σ).1) : ChargedA σ τ := by
  unfold fl4CheckBudgetRestart at m
  obtain ⟨⟨r, σ1⟩, h1, m⟩ := mem_bindA.1 m
  have c1 : r = false ∧ ChargedA σ σ1 := by
    unfold fl4CheckBudget at h1
    rw [nd_gets_bindSc, nd_gets_bindSc, nd_bind_oneSc spec] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    rw [nd_gets_bindSc] at h1
    obtain ⟨⟨⟨⟩, σ2⟩, h2, h3⟩ := mem_bindA.1 h1
    have e : (r, σ1) = (false, σ2) := h3
    obtain ⟨er, es⟩ := Prod.mk.inj e
    subst es
    exact ⟨er, fl4ChargeBudget_doneA h h2⟩
  obtain ⟨er, C⟩ := c1
  subst er
  rw [nd_gets_bindSc] at m
  obtain ⟨⟨ts, σ2⟩, h2, m⟩ := mem_bindA.1 m
  have P2 : KPresB (getThreadState (Z := Unit) σ1.curThread) := KPresBInst.pres
  have B2 : BLA σ1 σ2 := (P2 σ1 _ h2).toBLA
  have a2 : σ2.schedulerAction = .chooseNewThread := by
    have P : APres (getThreadState (Z := Unit) σ1.curThread) := APresInst.pres
    exact (P σ1 _ h2).1.trans C.act
  obtain ⟨⟨⟨⟩, σ3⟩, h3, h4⟩ := mem_bindA.1 m
  have e4 : (b, τ) = (false, σ3) := h4
  obtain ⟨-, es⟩ := Prod.mk.inj e4
  subst es
  have w : BLA σ2 τ ∧ τ.schedulerAction = .chooseNewThread := by
    unfold NonDet.when at h3
    split at h3
    · have P : KPresB (setThreadState (Z := Unit) σ1.curThread .restart) := KPresBInst.pres
      refine ⟨(P σ2 _ h3).toBLA, ?_⟩
      unfold setThreadState setThreadStateAct at h3
      obtain ⟨⟨⟨⟩, σt⟩, ht, h3⟩ := mem_bindA.1 h3
      have at_ : σt.schedulerAction = .chooseNewThread := by
        obtain ⟨y1, hy1, hs⟩ := ht
        have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) σ1.curThread σ2) σ2).1 := hy1
        cases hg : getTcb (Z := Unit) σ1.curThread σ2 with
        | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
        | some x =>
          rw [hg] at hy1'
          have e1 : y1 = (x, σ2) := hy1'
          subst e1
          obtain ⟨ko, -, hr2⟩ := setObject_memA hs
          change σt = _ at hr2
          rw [hr2]; exact a2
      rw [nd_gets_bindSc, nd_gets_bindSc, nd_gets_bindSc] at h3
      unfold NonDet.when at h3
      split at h3
      · have e : ((), τ) = ((), { σt with schedulerAction := .chooseNewThread }) := h3
        rw [(Prod.mk.inj e).2]
      · have e : ((), τ) = ((), σt) := h3
        rw [(Prod.mk.inj e).2]; exact at_
    · have e : ((), τ) = ((), σ2) := h3
      rw [(Prod.mk.inj e).2]
      exact ⟨PreO.refl _, a2⟩
  have B := PreO.trans B2 w.1
  exact ⟨B.used.trans C.used, w.2, B.csc.trans C.csc, B.time.trans C.time, B.lmt.trans C.lmt⟩

/-! ## The body end -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ τ : State Unit} {m : McState}

/-- **The body-end facts at a `false` `budget_ok`** from the syscall-entry record (module docstring). -/
theorem JSyscallA.bodyOKA_budgetFalse
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (C : CounterStepA σ)
    (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄)
    (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (h : fl4BudgetOk (Z := Unit) σ = ({(false, τ)}, False)) : Sched.BodyOKA τ m := by
  obtain ⟨r, -, σ1, e1, J1, -, -, V1, CI1, -, -, -, -⟩ := spec_existsA (J.toJStage3A.timestampA (AR' := AR') J.sact
    J.noSwitch hvp P hClock hnd J.validTime C J.curInv J.offReady J.actIdle hNow hAr)
  have m1 : ((), σ1) ∈ (fl4UpdateTimestamp (Z := Unit) σ).1 := by rw [e1]; exact Set.mem_singleton _
  have T : APres (fl4UpdateTimestamp (Z := Unit)) := by
    unfold fl4UpdateTimestamp
    exact PresR.bind (doMachineOp_apres _) fun _ => APres.modify_fix _ (fun _ =>
      ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, rfl, rfl, fun _ y _ h => ⟨y, h, rfl⟩⟩)
  have K : ActKeepA σ σ1 := T σ _ m1
  have csc : σ1.curSc = σ.curSc := by
    have e := fl4UpdateTimestamp_eqA σ
    rw [e1] at e
    rw [(Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst e))).2]
    rfl
  have sch : schedulable σ1.curThread σ1 = true := by
    rw [K.2.1]
    exact K.schedulableA (J.toJStage3A.curSchedulableA J.chargeEntryA J.running)
  have m2 : (false, τ) ∈ (fl4CheckBudgetRestart (Z := Unit) σ1).1 := by
    have h' := h
    unfold fl4BudgetOk at h'
    rw [nd_bind_oneSc e1] at h'
    rw [h']; exact Set.mem_singleton _
  -- the head is insufficient: a sufficient one answers `true`
  obtain ⟨b, -, spec, -⟩ := spec_existsA (entryBudgetDecisionA J1.sr.toSchedSRN CI1 J1.sinv.mc r.2 (hmb r.2))
  have hb : b = false := by
    cases b
    · rfl
    have hc : fl4CheckBudget (Z := Unit) σ1 = ({(true, σ1)}, False) := by
      unfold fl4CheckBudget
      rw [nd_gets_bindSc, nd_gets_bindSc, nd_bind_oneSc spec, if_pos rfl, nd_gets_bindSc]
      simp [Fl4Spec.NonDet.gets, Fl4Spec.NonDet.pure, isCurDomainExpired, hnd]
    unfold fl4CheckBudgetRestart at m2
    rw [nd_bind_oneSc hc, nd_gets_bindSc] at m2
    obtain ⟨y, -, hy⟩ := mem_bindA.1 m2
    exact absurd (mem_bind_pureA hy) (by simp)
  subst hb
  have D := fl4CheckBudgetRestart_chargedA sch spec m2
  have na : ¬ τ.schedulerAction = .resumeCurThread := by rw [D.act]; intro e; cases e
  refine ⟨⟨?_, fun y k _ _ g => ?_, fun e => absurd e na⟩, fun t e => ?_, fun hn => ?_,
    fun y k _ _ _ hc => absurd D.used hc⟩
  · unfold ValidMachineTimeA at V1 ⊢
    rw [D.time, D.lmt]; exact V1
  · exact (g.elim (fun g => g D.used) na).elim
  · rw [D.act] at e; cases e
  · rw [D.csc, csc] at hn ⊢
    exact J.curScNotIdle hn

end

end

end Fl4ProofsA64.P3
