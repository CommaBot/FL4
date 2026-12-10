/-
P4 (DESIGN.md §9), x86_64 confidentiality **W25 Slot 3 (2/4): the body of `SysCall` with `TCBSuspend` on the root thread itself** (`ConfEntrySuspBodyX`; prefix `sus_`).
`sus_susp`: `suspend` of the restarted current thread: `cancelIpc` writes the already-empty fault, nothing is queued or released, no yield partner, and `setThreadState .inactive` sets `chooseNewThread`.
`sus_sys`: `fl4HandleSyscall` has exactly one outcome, `ok ()` at `cewu_post x σ` (root `inactive`, action `chooseNewThread`). **The kernel writes no reply** (the thread is no longer `Restart`).
Named premises: none. No [J]/[P]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntrySuspLookX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

/-- **`suspend` of the current thread in state `Restart`** with nothing queued. -/
theorem sus_susp {τ : State Unit} {x : Tcb} (h : τ.kheap rT.bv = some (.tcb (scb_xr x))) (hcur : τ.curThread = rT.bv)
    (hf : x.tcbFault = none) (hy : x.tcbYieldTo = none) (hrq : τ.releaseQueue = []) (hq : ∀ d p, τ.readyQueues d p = [])
    (hact : τ.schedulerAction = .resumeCurThread ∨ τ.schedulerAction = .chooseNewThread) :
    suspend (Z := Unit) rT.bv τ =
      ({((), { τ with kheap := Function.update τ.kheap rT.bv (some (.tcb { x with tcbState := .inactive })),
                      schedulerAction := .chooseNewThread })}, False) := by
  have hgs : getThreadState (Z := Unit) rT.bv τ = ({(ThreadState.restart, τ)}, False) := by
    unfold getThreadState; rw [threadGet_eq _ h]; rfl
  have e1 : cancelIpc (Z := Unit) rT.bv τ = ({((), τ)}, False) := by
    have hx : ({ scb_xr x with tcbFault := none } : Tcb) = scb_xr x := by
      unfold scb_xr; cases x; simp_all
    have hu : updK τ rT.bv (.tcb { scb_xr x with tcbFault := none }) = τ := by
      rw [hx]; unfold updK; rw [Function.update_eq_self_iff.2 h.symm]
    unfold cancelIpc
    rw [Notif.nd_bind_one hgs, Notif.nd_bind_one (Notif.threadSet_eq _ h), hu]
    rfl
  have e2 : (NonDet.when (ThreadState.restart = ThreadState.running) (updateRestartPc (Z := Unit) rT.bv)) τ =
      ({((), τ)}, False) := by
    unfold NonDet.when; rw [ite_eq_right (by decide)]; rfl
  have e3 : tcbSchedAction (Z := Unit) tcbSchedDequeue rT.bv τ = ({((), τ)}, False) := by
    unfold tcbSchedAction
    rw [Notif.nd_bind_one (threadGet_eq _ h), Notif.nd_bind_one (threadGet_eq _ h)]
    have hg : getTcbQueue (Z := Unit) (scb_xr x).tcbDomain (scb_xr x).tcbPriority τ = ({([], τ)}, False) := by
      unfold getTcbQueue; rw [nd_gets_bind, hq]; rfl
    rw [Notif.nd_bind_one hg, nd_pure_bind']
    have hr : (fun d' p => if d' = (scb_xr x).tcbDomain ∧ p = (scb_xr x).tcbPriority then tcbSchedDequeue rT.bv []
        else τ.readyQueues d' p) = τ.readyQueues := by
      funext d' p
      split
      · rw [hq]; rfl
      · rfl
    show ({((), { τ with readyQueues := _ })}, False) = _
    rw [hr]
  have e4 : tcbReleaseRemove (Z := Unit) rT.bv τ = ({((), τ)}, False) := by
    unfold tcbReleaseRemove
    rw [nd_gets_bind]
    have hw : (NonDet.when (τ.releaseQueue ≠ [] ∧ the τ.releaseQueue.head? = rT.bv)
        (NonDet.modify fun s : State Unit => { s with reprogramTimer := true })) τ = ({((), τ)}, False) := by
      unfold NonDet.when; rw [ite_eq_right (fun c => c.1 hrq)]; rfl
    rw [Notif.nd_bind_one hw, nd_pure_bind']
    show ({((), { τ with releaseQueue := tcbSchedDequeue rT.bv τ.releaseQueue })}, False) = _
    have hr : tcbSchedDequeue rT.bv τ.releaseQueue = τ.releaseQueue := by rw [hrq]; rfl
    rw [hr]
  have e5 : schedContextCancelYieldTo (Z := Unit) rT.bv τ = ({((), τ)}, False) := by
    unfold schedContextCancelYieldTo getTcbObjRef
    rw [Notif.nd_bind_one (threadGet_eq _ h)]
    have hn : (scb_xr x).tcbYieldTo = none := hy
    rw [hn]; rfl
  unfold suspend
  rw [Notif.nd_bind_one e1, Notif.nd_bind_one hgs, Notif.nd_bind_one e2, Notif.nd_bind_one e3, Notif.nd_bind_one e4,
    Notif.nd_bind_one e5, setThreadState_eq' h]
  have hs : schedulable rT.bv (updK τ rT.bv (.tcb { scb_xr x with tcbState := .inactive })) = false :=
    cewu_schedFalse (T := { x with tcbState := .inactive }) (by simp [updK, scb_xr]) (by simp [runnable])
  unfold stsAct
  rcases hact with ha | ha
  · rw [ite_eq_left ⟨hcur.symm, ha, by rw [hs]; exact Bool.false_ne_true⟩]; rfl
  · rw [ite_eq_right (fun c => by have := c.2.1; simp [updK, ha] at this)]
    unfold updK scb_xr
    rw [← ha]

/-- The fields of the state after `setThreadState rT .restart`. -/
theorem sus_a_fields (σ : State Unit) (x : Tcb) :
    (scb_a σ x).releaseQueue = σ.releaseQueue ∧ (scb_a σ x).readyQueues = σ.readyQueues ∧
      ((scb_a σ x).schedulerAction = σ.schedulerAction ∨ (scb_a σ x).schedulerAction = .chooseNewThread) := by
  unfold scb_a stsAct
  split
  · exact ⟨rfl, rfl, Or.inr rfl⟩
  · exact ⟨rfl, rfl, Or.inl rfl⟩

/-- **What the body needs of the state.** -/
structure SusH (σ : State Unit) (x : Tcb) : Prop where
  cur : σ.curThread = rT.bv
  tcb : σ.kheap rT.bv = some (.tcb x)
  ctab : x.tcbCtable = rootCnCap
  capReg : x.tcbArch.tcbContext.userRegs cap_register = sus_c
  msgReg : x.tcbArch.tcbContext.userRegs msg_info_register = sus_m
  buf0 : ipcBufOf false x = none
  slot : capOpt (σ.kheap rC.bv) [false] = some (.threadCap rT.bv)
  fault : x.tcbFault = none
  yld : x.tcbYieldTo = none
  rq : σ.releaseQueue = []
  rqs : ∀ d p, σ.readyQueues d p = []
  act : σ.schedulerAction = .resumeCurThread

theorem sus_getMrs {σ : State Unit} {x : Tcb} (hk : σ.kheap rT.bv = some (.tcb x)) :
    getMrs (Z := Unit) rT.bv none (dataToMessageInfo sus_m) σ = ({([], σ)}, False) := by
  unfold getMrs
  rw [Notif.nd_bind_one (threadGet_eq _ hk)]
  simp only [nd_pure_bind', sus_info.2.1]
  rfl

/-- **`fl4HandleInvocationR` at the self-`Suspend`, any `calling`/`blocking`/`canDonate`**: exactly one outcome (those flags are only read by error/reply branches this path does not take). -/
theorem sus_runG (cl bl dn : Bool) {σ : State Unit} {x : Tcb} (h : SusH σ x) :
    scb_E (fl4HandleInvocationR (Z := Unit) true cl bl dn false (toBl sus_c)) σ () (cewu_post x σ) := by
  unfold fl4HandleInvocationR
  refine scb_E_bind (a := σ.curThread) (scb_E_liftE (σ' := σ) rfl) ?_
  try dsimp only
  rw [h.cur]
  refine scb_E_bind (a := dataToMessageInfo sus_m) (scb_E_liftE (σ' := σ) ?_) ?_
  · rw [getMessageInfo_eq h.tcb, h.msgReg]
  unfold syscall
  refine scb_E_bind (a := Except.ok ((rC.bv, [false]), Cap.threadCap rT.bv, ([] : List (Cap × CslotPtr)), (none : Option ObjRef)))
    (scb_E_run ?_) ?_
  · refine r1_D_bind (a := (Cap.threadCap rT.bv, (rC.bv, [false]))) (sus_look_gen h.tcb h.ctab h.slot) ?_
    try dsimp only
    refine r1_D_bind (a := (none : Option ObjRef)) (r1_D_liftE fun y => ?_) ?_
    · rw [lookupIpcBuffer_eq h.tcb, h.buf0]; exact Set.mem_singleton_iff
    refine r1_D_bind (a := ([] : List (Cap × CslotPtr))) ?_ ?_
    · unfold lookupExtraCaps
      refine r1_D_bind (a := ([] : List CapRef)) (r1_D_liftE fun y => Iff.rfl) ?_
      exact fun _ => Iff.rfl
    · exact fun _ => Iff.rfl
  try dsimp only
  refine scb_E_bind (a := Except.ok (Fl4Invocation.invokeTCB (.suspend rT.bv))) (scb_E_run ?_) ?_
  · refine r1_D_bind (a := ([] : List Word)) (r1_D_liftE fun y => ?_) ?_
    · rw [sus_getMrs h.tcb]; exact Set.mem_singleton_iff
    exact sus_decode [] (toBl sus_c) _ _ _ σ
  try dsimp only
  refine scb_E_bind (a := ()) (scb_E_liftE (scb_restart h.tcb)) ?_
  obtain ⟨f1, f2, f3⟩ := sus_a_fields σ x
  have hS := sus_susp (τ := scb_a σ x) (x := x) (scb_a_rT σ x) (by unfold scb_a; rw [scb_sts_cur]; exact h.cur)
    h.fault h.yld (by rw [f1]; exact h.rq) (by rw [f2]; exact h.rqs)
    (f3.imp (fun e => e.trans h.act) id)
  have e : ({ scb_a σ x with kheap := Function.update (scb_a σ x).kheap rT.bv (some (.tcb { x with tcbState := .inactive })), schedulerAction := .chooseNewThread } : State Unit) = cewu_post x σ := by
    unfold cewu_post scb_a stsAct
    rw [h.cur]
    split <;> simp [updK, Function.update_idem] <;> exact h.cur
  rw [e] at hS
  refine scb_E_bind (a := ([] : List Data)) (?_ : scb_E (fl4PerformInvocation bl cl dn
    (Fl4Invocation.invokeTCB (.suspend rT.bv)) : PMonad Unit (List Data)) (scb_a σ x) [] (cewu_post x σ)) ?_
  · refine scb_E_liftE ?_
    rw [Notif.nd_bind_one hS]
    rfl
  have hk : (cewu_post x σ).kheap rT.bv = some (.tcb { x with tcbState := .inactive }) := by
    unfold cewu_post
    show Function.update _ _ _ _ = _
    rw [h.cur, Function.update_self]
  refine scb_E_liftE ?_
  unfold getThreadState
  rw [Notif.nd_bind_one (threadGet_eq _ hk)]
  rfl

/-- **`fl4HandleInvocationR` at the self-`Suspend`** has exactly one outcome. -/
theorem sus_run {σ : State Unit} {x : Tcb} (h : SusH σ x) :
    scb_E (fl4HandleInvocationR (Z := Unit) true true true true false (toBl sus_c)) σ () (cewu_post x σ) :=
  sus_runG true true true h

/-- **`SysCall`/`SysSend`/`SysNBSend` (`fl4HandleSyscall`) at the self-`Suspend` state have exactly one outcome.** -/
theorem sus_sysG (c : Syscall) (hc : c = .sysCall ∨ c = .sysSend ∨ c = .sysNBSend) {σ : State Unit} {x : Tcb} (h : SusH σ x) :
    scb_E (fl4HandleSyscall (Z := Unit) true c : PMonad Unit Unit) σ () (cewu_post x σ) := by
  have hcr : getCapReg (Z := Unit) cap_register σ = ({(toBl sus_c, σ)}, False) := by
    unfold getCapReg
    rw [Notif.nd_bind_one (show (NonDet.gets fun s : State Unit => s.curThread : SMonad Unit ObjRef) σ = ({(σ.curThread, σ)}, False) from rfl)]
    show (asUser σ.curThread (getRegister cap_register) >>= fun y => (pure (dataToCptr y) : SMonad Unit CapRef)) σ = _
    rw [h.cur, Notif.nd_bind_one (asUser_getRegister_eq h.tcb _), h.capReg]
    rfl
  rcases hc with rfl | rfl | rfl <;> (unfold fl4HandleSyscall; refine scb_E_bind (a := toBl sus_c) (scb_E_liftE (σ' := σ) hcr) ?_; exact sus_runG _ _ _ h)

/-- **`SysCall` (`fl4HandleSyscall`) at the self-`Suspend` state has exactly one outcome.** -/
theorem sus_sys {σ : State Unit} {x : Tcb} (h : SusH σ x) :
    scb_E (fl4HandleSyscall (Z := Unit) true .sysCall : PMonad Unit Unit) σ () (cewu_post x σ) :=
  sus_sysG .sysCall (Or.inl rfl) h

end

end Fl4Proofs.P4
