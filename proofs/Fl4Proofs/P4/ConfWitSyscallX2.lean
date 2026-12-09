/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the system-call witness, the run of the event stage** on `ConfWitSyscallX1`'s worlds:
`setThreadState`, `sendSignal` (the notification becomes active; its bound thread is running, so nobody is woken), `handleSend false` and
`evStageX (.syscallEvent .sysNBSend)` each have one outcome. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitSyscallX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

theorem xwsy_sts1 (b : Bool) : (setThreadState xwp_t1 .restart : SMonad DetExt Unit) (xwsy_e0 b) = ({((), xwsy_s1 b)}, False) := by
  rw [setThreadState_eq .restart (show (xwsy_e0 b).kheap xwp_t1 = some (.tcb xwsy_tcb) from xwsy_k1 b)]
  have e : stsAct (xwsy_s1 b) xwp_t1 = xwsy_s1 b := by
    refine xwsy_sched (x := xwsy_tcbR) (by simp [xwsy_s1, updK]) ?_ rfl rfl rfl
    show Function.update (xwsy_e0 b).kheap xwp_t1 (some (KernelObject.tcb xwsy_tcbR)) xwp_s1 = _
    rw [Function.update_of_ne xwsy_ne1.1]; exact xwsy_ks b
  exact congrArg (fun s => ({((), s)}, False)) e

theorem xwsy_k1s2 (b : Bool) : (xwsy_s2 b).kheap xwp_t1 = some (.tcb xwsy_tcbR) := by
  show Function.update (xwsy_s1 b).kheap xwp_n1 (some (KernelObject.notification xwsy_nt)) xwp_t1 = _
  rw [Function.update_of_ne xwsy_ne1.2.2.1]; simp [xwsy_s1, updK]

theorem xwsy_sig (b : Bool) : (sendSignal xwp_n1 0 : SMonad DetExt Unit) (xwsy_s1 b) = ({((), xwsy_s2 b)}, False) := by
  have hn : (xwsy_s1 b).kheap xwp_n1 = some (.notification (xww_ntfn xwp_t1)) := by
    show Function.update (xwsy_e0 b).kheap xwp_t1 (some (KernelObject.tcb xwsy_tcbR)) xwp_n1 = _
    rw [Function.update_of_ne xwsy_ne1.2.1]; exact xwsy_kn b
  have p : SigPending xwp_n1 (xwsy_s1 b) :=
    ⟨_, hn, Or.inr ⟨rfl, Or.inr ⟨xwp_t1, xwsy_tcbR, rfl, by simp [xwsy_s1, updK], rfl⟩⟩⟩
  obtain ⟨x, hx, he⟩ := sendSignal_pending_eq 0 p
  rw [hn] at hx
  cases hx
  exact he

theorem xwsy_sts2 (b : Bool) : (setThreadState xwp_t1 .running : SMonad DetExt Unit) (xwsy_s2 b) = ({((), xwsy_fin b)}, False) := by
  rw [setThreadState_eq .running (xwsy_k1s2 b)]
  have e : stsAct (xwsy_fin b) xwp_t1 = xwsy_fin b := by
    refine xwsy_sched (x := xwsy_tcb) (by simp [xwsy_fin, updK]) ?_ rfl rfl rfl
    show Function.update (Function.update (Function.update (xwsy_e0 b).kheap xwp_t1 (some (KernelObject.tcb xwsy_tcbR)))
      xwp_n1 (some (KernelObject.notification xwsy_nt))) xwp_t1 (some (KernelObject.tcb xwsy_tcb)) xwp_s1 = _
    rw [Function.update_of_ne xwsy_ne1.1, Function.update_of_ne xwsy_ne1.2.2.2, Function.update_of_ne xwsy_ne1.1]; exact xwsy_ks b
  exact congrArg (fun s => ({((), s)}, False)) e

theorem xwsy_send (b : Bool) : (handleSend false : PMonad DetExt Unit) (xwsy_e0 b) = ({(Except.ok (), xwsy_fin b)}, False) := by
  have k1 : (xwsy_e0 b).kheap xwp_t1 = some (.tcb xwsy_tcb) := xwsy_k1 b
  have ct : (NonDet.gets fun s : State DetExt => s.curThread : SMonad DetExt ObjRef) (xwsy_e0 b) = ({(xwp_t1, xwsy_e0 b)}, False) := rfl
  have creg : (getCapReg cap_register : SMonad DetExt CapRef) (xwsy_e0 b) = ({(xwsy_cref, xwsy_e0 b)}, False) := by
    unfold getCapReg
    rw [nd_bind_one ct]
    show (asUser xwp_t1 (getRegister cap_register) >>= fun x => (pure (dataToCptr x) : SMonad DetExt CapRef)) (xwsy_e0 b) = _
    rw [nd_bind_one (asUser_getRegister_eq k1 _)]
    rfl
  have mi : (getMessageInfo xwp_t1 : SMonad DetExt MessageInfo) (xwsy_e0 b) = ({(xwsy_mi, xwsy_e0 b)}, False) :=
    getMessageInfo_eq k1
  have buf : (lookupIpcBuffer false xwp_t1 : SMonad DetExt (Option ObjRef)) (xwsy_e0 b) = ({(none, xwsy_e0 b)}, False) :=
    lookupIpcBuffer_eq k1 false
  have ex : (lookupExtraCaps xwp_t1 none xwsy_mi : FMonad DetExt (List (Cap × CslotPtr))) (xwsy_e0 b)
      = ({(Except.ok [], xwsy_e0 b)}, False) := by
    unfold lookupExtraCaps
    rw [xwsy_okE (xwsy_lift (show (getExtraCptrs none xwsy_mi : SMonad DetExt (List CapRef)) (xwsy_e0 b) = ({([], xwsy_e0 b)}, False) from rfl))]
    rfl
  have mrs : (getMrs xwp_t1 none xwsy_mi : SMonad DetExt (List Message)) (xwsy_e0 b) = ({([], xwsy_e0 b)}, False) := by
    unfold getMrs
    rw [nd_bind_one (threadGet_eq _ k1), nd_pure_bind']
    dsimp only
    rw [nd_pure_bind']
    rfl
  have dec : (decodeInvocation false xwsy_mi.miLabel [] xwsy_cref xwsy_slot xwsy_cap [] none : SEMonad DetExt Invocation) (xwsy_e0 b)
      = ({(Except.ok (.invokeNotification xwp_n1 0), xwsy_e0 b)}, False) := by
    unfold decodeInvocation xwsy_cap
    dsimp only
    rw [if_pos (show AllowSend ∈ ({AllowSend} : CapRights) from rfl)]
    rfl
  have look : (capFaultOnFailure (ofBl xwsy_cref) false (lookupCapAndSlot xwp_t1 xwsy_cref) : FMonad DetExt (Cap × CslotPtr))
      (xwsy_e0 b) = ({(Except.ok (xwsy_cap, xwsy_slot), xwsy_e0 b)}, False) := by
    unfold capFaultOnFailure NonDetE.handleE
    show (NonDet.bind (lookupCapAndSlot xwp_t1 xwsy_cref : LFMonad DetExt (Cap × CslotPtr)) _) (xwsy_e0 b) = _
    rw [nd_bind_one' (xwsy_look b)]
    rfl
  unfold handleSend
  rw [xwsy_okE (xwsy_lift creg)]
  unfold handleInvocation
  rw [xwsy_okE (xwsy_lift ct)]
  unfold withoutPreemption
  rw [xwsy_okE (xwsy_lift mi)]
  unfold syscall withoutPreemption
  rw [xwsy_okE (a := Except.ok (xwsy_slot, xwsy_cap, [], none)) (s' := xwsy_e0 b) (xwsy_lift (by
    show (ExceptT.run _ : SMonad DetExt _) (xwsy_e0 b) = _
    show ((_ >>= _ : FMonad DetExt _)) (xwsy_e0 b) = _
    rw [xwsy_okE look]
    dsimp only
    rw [xwsy_okE (xwsy_lift buf), xwsy_okE ex]
    rfl))]
  dsimp only
  rw [xwsy_okE (a := Except.ok (.invokeNotification xwp_n1 0)) (s' := xwsy_e0 b) (xwsy_lift (by
    show ((_ >>= _ : SEMonad DetExt _)) (xwsy_e0 b) = _
    rw [xwsy_okE (xwsy_lift mrs)]
    exact dec))]
  dsimp only
  rw [xwsy_okE (xwsy_lift (xwsy_sts1 b))]
  unfold performInvocation
  dsimp only
  rw [xwsy_okE (a := ([] : List Data)) (s' := xwsy_s2 b) (by unfold withoutPreemption; rw [xwsy_okE (xwsy_lift (xwsy_sig b))]; rfl)]
  refine xwsy_lift ?_
  have gs : (getThreadState xwp_t1 : SMonad DetExt ThreadState) (xwsy_s2 b) = ({(.restart, xwsy_s2 b)}, False) :=
    threadGet_eq _ (xwsy_k1s2 b)
  rw [nd_bind_one gs]
  dsimp only
  unfold NonDet.when
  rw [if_neg (by simp), nd_bind_one (show (NonDet.pure () : SMonad DetExt Unit) (xwsy_s2 b) = ({((), xwsy_s2 b)}, False) from rfl)]
  exact xwsy_sts2 b

/-! ### The event stage -/

theorem xwsy_ev (b : Bool) : (∀ x ∈ (evStageX (.syscallEvent .sysNBSend) (xwsy_st b)).1, x = (Except.ok (), xwsy_fin b)) ∧
    (Except.ok (), xwsy_fin b) ∈ (evStageX (.syscallEvent .sysNBSend) (xwsy_st b)).1 := by
  have e : (handleEvent (.syscallEvent .sysNBSend) : PMonad DetExt Unit) = (do
      NonDetE.liftE updateTimeStamp
      let restart ← NonDetE.liftE checkBudgetRestart
      NonDetE.whenE restart (handleSend false)) := rfl
  have uniq : ∀ z ∈ ((handleEvent (.syscallEvent .sysNBSend) : PMonad DetExt Unit) (xwsy_st b)).1, z = (Except.ok (), xwsy_fin b) := by
    intro z hz
    rw [e] at hz
    obtain ⟨a, ha, h1⟩ := bind_mem (show z ∈ ((NonDet.bind (NonDetE.liftE updateTimeStamp : PMonad DetExt Unit) _) (xwsy_st b)).1 from hz)
    obtain ⟨y, hy, ea⟩ := bind_mem (show a ∈ ((updateTimeStamp >>= fun x => (pure (Except.ok x) : SMonad DetExt (Except Unit Unit))) (xwsy_st b)).1 from ha)
    rw [uts_mem hy] at ea
    rw [show a = (Except.ok (), xwsy_e0 b) from ea] at h1
    obtain ⟨c, hc, h2⟩ := bind_mem (show z ∈ ((NonDet.bind (NonDetE.liftE checkBudgetRestart : PMonad DetExt Bool) _) (xwsy_e0 b)).1 from h1)
    obtain ⟨w, hw, ec⟩ := bind_mem (show c ∈ ((checkBudgetRestart >>= fun x => (pure (Except.ok x) : SMonad DetExt (Except Unit Bool))) (xwsy_e0 b)).1 from hc)
    rw [checkBudgetRestart_suffX (xwsy_suff b) (xwsy_nexp b) hw] at ec
    rw [show c = (Except.ok true, xwsy_e0 b) from ec] at h2
    have h3 : z ∈ ((handleSend false : PMonad DetExt Unit) (xwsy_e0 b)).1 := h2
    rw [xwsy_send] at h3
    exact h3
  have ne : ∃ z, z ∈ ((handleEvent (.syscallEvent .sysNBSend) : PMonad DetExt Unit) (xwsy_st b)).1 := by
    have cb : ∃ w, w ∈ ((checkBudgetRestart : SMonad DetExt Bool) (xwsy_e0 b)).1 := by
      unfold checkBudgetRestart
      refine xne_bind ⟨_, xne_checkBudget (xwsy_suff b)⟩ fun a ha => ?_
      rw [checkBudget_suffX (xwsy_suff b) ha, xwsy_nexp]
      refine xne_bind (xne_gets _ _) fun c hc => ?_
      rw [show c = (xwp_t1, xwsy_e0 b) from hc]
      refine xne_bind ⟨(.running, xwsy_e0 b), by
        show _ ∈ ((threadGet Tcb.tcbState xwp_t1 : SMonad DetExt ThreadState) (xwsy_e0 b)).1
        rw [threadGet_eq _ (show (xwsy_e0 b).kheap xwp_t1 = some (.tcb xwsy_tcb) from xwsy_k1 b)]; exact rfl⟩ fun d hd => ?_
      unfold NonDet.when
      rw [if_neg (by simp)]
      exact xne_bind (xne_pure _ _) fun _ _ => xne_pure _ _
    obtain ⟨w, hw⟩ := cb
    rw [checkBudgetRestart_suffX (xwsy_suff b) (xwsy_nexp b) hw] at hw
    refine ⟨(Except.ok (), xwsy_fin b), ?_⟩
    rw [e]
    refine ⟨(Except.ok (), xwsy_e0 b), ⟨((), xwsy_e0 b), xne_uts _, rfl⟩, (Except.ok true, xwsy_e0 b), ⟨(true, xwsy_e0 b), hw, rfl⟩, ?_⟩
    show _ ∈ ((handleSend false : PMonad DetExt Unit) (xwsy_e0 b)).1
    rw [xwsy_send]; exact rfl
  refine ⟨fun x hx => ?_, ?_⟩
  · unfold evStageX NonDetE.handleE at hx
    obtain ⟨z, hz, h⟩ := bind_mem (show x ∈ ((ExceptT.run (handleEvent (.syscallEvent .sysNBSend) : PMonad DetExt Unit) >>= _) (xwsy_st b)).1 from hx)
    rw [uniq z hz] at h
    exact h
  · obtain ⟨z, hz⟩ := ne
    have ez := uniq z hz
    rw [ez] at hz
    unfold evStageX NonDetE.handleE
    exact ⟨(Except.ok (), xwsy_fin b), hz, rfl⟩

end

end Fl4Proofs.P4
