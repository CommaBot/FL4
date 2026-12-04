/-
P3 (AArch64, delete hooks, contract §79): **the spec Thread finaliser keeps the time** (`finTimeSpec_threadA :
FinTimeSpecA fl4FinaliseCap .thread`), a spec-only frame over the `threadCap` arm of `Ext/Finalise`.

`MTmA mop`: every outcome of the machine operation keeps `timeState` and `lastMachineTime`. The tactic `tm` walks a
spec program (`NdTmA` / `MTmA`), unfolding each called operation. No named premise. New module.
-/
import Fl4ProofsA64.P3.DelTimeSpecA

namespace Fl4ProofsA64.P3
open Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64

noncomputable section

set_option maxHeartbeats 1600000

/-- **A machine operation keeping the time fields** (module docstring). -/
def MTmA {α : Type} (m : NonDet MachineState α) : Prop :=
  ∀ ms r, r ∈ (m ms).1 → r.2.timeState = ms.timeState ∧ r.2.lastMachineTime = ms.lastMachineTime

section
variable {α β γ : Type}

theorem MTmA.ro {m : NonDet MachineState α} (h : ∀ ms r, r ∈ (m ms).1 → r.2 = ms) : MTmA m := fun ms r hr => by
  rw [h ms r hr]; exact ⟨rfl, rfl⟩

theorem MTmA.pure (a : α) : MTmA (Pure.pure a : NonDet MachineState α) :=
  MTmA.ro fun _ _ h => by rw [Set.mem_singleton_iff.1 h]

theorem MTmA.bind {m : NonDet MachineState α} {f : α → NonDet MachineState β} (hm : MTmA m) (hf : ∀ a, MTmA (f a)) :
    MTmA (m >>= f) := fun ms r hr => by
  obtain ⟨x, hx, hr⟩ := (show ∃ x ∈ (m ms).1, r ∈ (f x.1 x.2).1 from hr)
  have h1 := hm ms x hx
  have h2 := hf x.1 x.2 r hr
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem MTmA.gets (g : MachineState → α) : MTmA (NonDet.gets g) :=
  MTmA.ro fun _ _ h => by rw [Set.mem_singleton_iff.1 h]

theorem MTmA.assert (P : Prop) : MTmA (NonDet.assert P : NonDet MachineState Unit) :=
  MTmA.ro fun _ _ h => by rw [h.2]

theorem MTmA.stateAssert (P : MachineState → Prop) : MTmA (NonDet.stateAssert P) :=
  MTmA.ro fun _ _ h => by rw [h.2]

theorem MTmA.modify {g : MachineState → MachineState}
    (h : ∀ ms, (g ms).timeState = ms.timeState ∧ (g ms).lastMachineTime = ms.lastMachineTime) :
    MTmA (NonDet.modify g) := fun ms r hr => by rw [Set.mem_singleton_iff.1 hr]; exact h ms

theorem MTmA.lift (f : MachineRestMonad Unit) : MTmA (machineOpLift f) := by
  unfold machineOpLift machineRestLift
  refine MTmA.bind (MTmA.gets _) fun _ => MTmA.bind (MTmA.ro fun _ _ h => h.2) fun x => ?_
  exact MTmA.bind (MTmA.modify fun _ => ⟨rfl, rfl⟩) fun _ => MTmA.pure _

theorem doMachineOp_mtmA {m : NonDet MachineState α} (h : MTmA m) : NdTmA (doMachineOp (Z := Unit) m) := by
  intro σ r hr
  unfold doMachineOp at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  rw [Set.mem_singleton_iff.1 hx] at hr
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
  rw [Set.mem_singleton_iff.1 hz] at hr
  rw [Set.mem_singleton_iff.1 hr, hy2]
  have := h _ _ hy1
  exact ⟨rfl, this.2, this.1⟩

theorem NdTmA.mapMx {f : α → NonDet (State Unit) β} (h : ∀ a, NdTmA (f a)) :
    ∀ l : List α, NdTmA (NonDet.mapMx f l)
  | [] => NdTmA.npure _
  | a :: l => NdTmA.nbind (h a) fun _ => NdTmA.mapMx h l

theorem MTmA.mapM {f : α → NonDet MachineState β} (h : ∀ a, MTmA (f a)) : ∀ l : List α, MTmA (NonDet.mapM f l)
  | [] => MTmA.pure _
  | a :: l => MTmA.bind (h a) fun _ => MTmA.bind (MTmA.mapM h l) fun _ => MTmA.pure _

theorem MTmA.mapMx {f : α → NonDet MachineState β} (h : ∀ a, MTmA (f a)) : ∀ l : List α, MTmA (NonDet.mapMx f l)
  | [] => MTmA.pure _
  | a :: l => MTmA.bind (h a) fun _ => MTmA.mapMx h l

theorem NdTmA.zipWithMx {f : α → β → NonDet (State Unit) γ} (h : ∀ a b, NdTmA (f a b)) :
    ∀ (l : List α) (l' : List β), NdTmA (NonDet.zipWithMx f l l')
  | a :: l, b :: l' => NdTmA.nbind (h a b) fun _ => NdTmA.zipWithMx h l l'
  | [], _ => by unfold NonDet.zipWithMx; exact NdTmA.npure _
  | _ :: _, [] => by unfold NonDet.zipWithMx; exact NdTmA.npure _

end

macro "tm0" : tactic => `(tactic| repeat' first
  | with_reducible exact NdTmA.pure _ | with_reducible exact NdTmA.npure _ | with_reducible exact NdTmA.gets _ | with_reducible exact NdTmA.get
  | with_reducible exact NdTmA.assert _ | with_reducible exact NdTmA.assertOpt _ | with_reducible exact NdTmA.getsThe _ | with_reducible exact NdTmA.getsMap _ _
  | with_reducible exact NdTmA.selectF _ | with_reducible exact getObject_tmA _ | with_reducible exact setObject_tmA _ _
  | with_reducible refine NdTmA.modify (fun _ => ?_) | exact ⟨rfl, rfl, rfl⟩
  | with_reducible refine NdTmA.bind ?_ (fun _ => ?_) | with_reducible refine NdTmA.nbind ?_ (fun _ => ?_) | split)

theorem threadGet_tmA {α : Type} (f : Fl4SpecA64.Tcb → α) (p : ObjRef) : NdTmA (threadGet (Z := Unit) f p) := by
  unfold threadGet getTcb; tm0

theorem threadSet_tmA (f : Fl4SpecA64.Tcb → Fl4SpecA64.Tcb) (p : ObjRef) : NdTmA (threadSet (Z := Unit) f p) := by
  unfold threadSet; tm0

theorem asUser_tmA {α : Type} (p : ObjRef) (f : UserMonad α) : NdTmA (asUser (Z := Unit) p f) := by
  unfold asUser; tm0

theorem tcbSchedAction_tmA (g : ObjRef → List ObjRef → List ObjRef) (p : ObjRef) :
    NdTmA (tcbSchedAction (Z := Unit) g p) := by
  unfold tcbSchedAction getTcbQueue setTcbQueue
  refine NdTmA.bind (threadGet_tmA _ _) fun _ => NdTmA.bind (threadGet_tmA _ _) fun _ => ?_
  tm0

/-- Walk a spec program (module docstring). -/
macro "tm" : tactic => `(tactic| repeat' first
  | with_reducible exact NdTmA.pure _ | with_reducible exact NdTmA.npure _ | with_reducible exact NdTmA.gets _ | with_reducible exact NdTmA.get | with_reducible exact NdTmA.assert _
  | with_reducible exact NdTmA.assertOpt _ | with_reducible exact NdTmA.getsThe _ | with_reducible exact NdTmA.getsMap _ _ | with_reducible exact NdTmA.selectF _
  | with_reducible exact NdTmA.fail | with_reducible exact getObject_tmA _ | with_reducible exact setObject_tmA _ _ | with_reducible exact setVmRoot_tmA _
  | with_reducible refine NdTmA.modify (fun _ => ?_) | exact ⟨rfl, rfl, rfl⟩
  | with_reducible exact MTmA.pure _ | with_reducible exact MTmA.gets _ | with_reducible exact MTmA.assert _ | with_reducible exact MTmA.stateAssert _ | with_reducible exact MTmA.lift _
  | with_reducible refine MTmA.modify (fun _ => ?_) | exact ⟨rfl, rfl⟩
  | with_reducible refine doMachineOp_mtmA ?_
  | with_reducible refine NdTmA.when ?_ | with_reducible refine NdTmA.mapMx (fun _ => ?_) _ | with_reducible refine NdTmA.mapM (fun _ => ?_) _ | with_reducible refine NdTmA.zipWithMx (fun _ _ => ?_) _ _
  | with_reducible refine MTmA.mapM (fun _ => ?_) _ | with_reducible refine MTmA.mapMx (fun _ => ?_) _
  | with_reducible refine NdTmA.bind ?_ (fun _ => ?_) | with_reducible refine NdTmA.nbind ?_ (fun _ => ?_) | with_reducible refine MTmA.bind ?_ (fun _ => ?_)
  | split
  | unfold NonDet.maybeM | unfold NonDet.liftM
  | with_reducible exact threadGet_tmA _ _ | with_reducible exact threadSet_tmA _ _ | with_reducible exact asUser_tmA _ _ | with_reducible exact tcbSchedAction_tmA _ _
  | unfold getTcb | unfold getRunVcpu | unfold getVcpu | unfold setVcpu | unfold fl4VcpuExtUpdate | unfold setRunVcpu
  | unfold fl4CancelRun | unfold getThreadState | unfold dsb | unfold readVCPUHardwareReg | unfold vcpuUpdate
  | unfold vcpuSaveReg | unfold getGicVcpuCtrlHcr | unfold vgicUpdate | unfold writeVCPUHardwareReg
  | unfold checkExportArchTimer | unfold disableVirtTimer | unfold getGicVcpuCtrlVmcr | unfold getGicVcpuCtrlApr
  | unfold getGicVcpuCtrlLr | unfold vgicUpdateLr | unfold vcpuSaveRegRange | unfold vcpuSave
  | unfold setGicVcpuCtrlHcr | unfold setSCTLR | unfold writeTCR | unfold setHCR | unfold isb | unfold enableFpuEL01
  | unfold maskInterrupt | unfold vcpuDisable | unfold vcpuInvalidateActive | unfold vcpuFlush | unfold fl4VcpuFlush
  | unfold getCap | unfold fl4VcpuGet | unfold storeWord | unfold storeWordOffs | unfold copyRegsToFrame
  | unfold getRegister | unfold fl4ReadStateToFrame | unfold setRegister | unfold setMessageInfo
  | unfold setSchedulerAction | unfold setThreadStateAct | unfold setThreadState | unfold fl4CompleteRun
  | unfold fl4VcpuEndRun | unfold getTcbObjRef | unfold getSimpleKo | unfold setSimpleKo | unfold updateSkObjRef
  | unfold setNtfnObjRef | unfold setTcbObjRef | unfold doUnbindNotification | unfold unbindNotification
  | unfold getSchedContext | unfold readSchedContext | unfold readRefillHead | unfold readScRefillSufficient
  | unfold getScRefillSufficient | unfold readScRefillReady | unfold getScRefillReady | unfold getTcbQueue
  | unfold setTcbQueue | unfold rescheduleRequired | unfold setReleaseQueue | unfold tcbReleaseRemove
  | unfold setSchedContext | unfold updateSchedContext | unfold setScObjRef | unfold schedContextUnbindTcb
  | unfold schedContextUpdateConsumed | unfold lookupIpcBuffer | unfold setMrs | unfold replyFromKernel
  | unfold setConsumed | unfold schedContextCancelYieldTo | unfold completeYieldTo | unfold unbindFromSc
  | unfold getBlockingObject | unfold getEndpoint | unfold setEndpoint | unfold tcbEpDequeue | unfold getReply
  | unfold setReplyObjRef | unfold replyUnlinkTcb | unfold blockedCancelIpc | unfold getNotification
  | unfold setNotification | unfold tcbNtfnDequeue | unfold cancelSignal | unfold getSkObjRef | unfold getReplyObjRef
  | unfold replyRemoveTcb | unfold cancelIpc | unfold updateRestartPc | unfold suspend | unfold archThreadGet
  | unfold archThreadSet | unfold dissociateVcpuTcb | unfold enableFpu | unfold readFpuState | unfold setFPUState
  | unfold saveFpuState | unfold disableFpu | unfold getFPUState | unfold writeFpuState | unfold loadFpuState
  | unfold setArmCurrentFpuOwner | unfold switchLocalFpuOwner | unfold fpuRelease | unfold prepareThreadDelete)

theorem fl4CancelRun_tmA (t : ObjRef) : NdTmA (fl4CancelRun (Z := Unit) t) := by unfold fl4CancelRun; tm
theorem fl4VcpuEndRun_tmA (v : ObjRef) : NdTmA (fl4VcpuEndRun (Z := Unit) v) := by unfold fl4VcpuEndRun; tm
theorem unbindNotification_tmA (t : ObjRef) : NdTmA (unbindNotification (Z := Unit) t) := by
  unfold unbindNotification; tm
theorem unbindFromSc_tmA (t : ObjRef) : NdTmA (unbindFromSc (Z := Unit) t) := by unfold unbindFromSc; tm
theorem suspend_tmA (t : ObjRef) : NdTmA (Fl4SpecA64.suspend (Z := Unit) t) := by unfold Fl4SpecA64.suspend; tm
theorem prepareThreadDelete_tmA (t : ObjRef) : NdTmA (prepareThreadDelete (Z := Unit) t) := by
  unfold prepareThreadDelete; tm

/-- **The `threadCap` arm of `fl4FinaliseCap` keeps the time.** -/
theorem fl4FinaliseCap_thread_tmA (t : ObjRef) (d : Bool) : NdTmA (fl4FinaliseCap (Z := Unit) (.threadCap t) d) := by
  have hF : NdTmA (finaliseCap (Z := Unit) (.threadCap t) d) := by
    unfold finaliseCap
    exact NdTmA.bind (NdTmA.when (unbindNotification_tmA t)) fun _ =>
      NdTmA.bind (NdTmA.when (unbindFromSc_tmA t)) fun _ => NdTmA.bind (NdTmA.when (suspend_tmA t)) fun _ =>
        NdTmA.bind (NdTmA.when (prepareThreadDelete_tmA t)) fun _ => NdTmA.pure _
  simp only [fl4FinaliseCap]
  refine NdTmA.bind (NdTmA.when ?_) fun _ => hF
  refine NdTmA.bind (fl4CancelRun_tmA t) fun _ => NdTmA.bind (by unfold archThreadGet; tm) fun o => ?_
  cases o with
  | some v => exact fl4VcpuEndRun_tmA v
  | none => exact NdTmA.pure _

/-- **`FinTimeSpecA` for the Thread kind** (module docstring). -/
theorem finTimeSpec_threadA : FinTimeSpecA fl4FinaliseCap .thread := by
  intro c ac d σ x σ' hck hac hmem
  have hA : ∃ t, ac = .threadCap t := by
    rcases hac.eq_or_pt with e | ⟨p', a', v', e⟩
    · subst e
      cases c <;> simp [finKindA] at hck
      exact ⟨_, rfl⟩
    · subst e
      cases c <;> simp [finKindA] at hck
      simp [CapEqA, absCapA] at hac
  obtain ⟨t, rfl⟩ := hA
  exact fl4FinaliseCap_thread_tmA t d σ (x, σ') hmem

end

end Fl4ProofsA64.P3
