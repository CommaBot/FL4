/-
P4 (DESIGN.md §9), S2f, AArch64: **`BlkQ` across every `finaliseCap` arm** (`P4/AcFinBlk`, `P4/AcFinBlkCancel`): the cap
writes of `recDel`, the VCPU arm and the final arms keep "blocked ⇒ in queue". No `FinK`, no premise: `fl4FinaliseCap_Q`,
`finStable_blk`.
-/
import Fl4ProofsA64.P4.AcFinBlkCancel
import Fl4ProofsA64.P4.AcFinInvArms
import Fl4ProofsA64.P4.AcFinRec

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

/-! ## Field updates -/

theorem KB.setNtfnRef (upd : (Option ObjRef → Option ObjRef) → Notification → Notification)
    (hu : ∀ g y, (upd g y).ntfnObj = y.ntfnObj) (hu2 : ∀ g y, (upd g y).ntfnSc = y.ntfnSc)
    (p : ObjRef) (v : Option ObjRef) :
    KB (setNtfnObjRef upd p v : SMonad Unit Unit) := by
  intro σ x hx
  unfold setNtfnObjRef updateSkObjRef at hx
  obtain ⟨⟨nt, s0⟩, hg, g⟩ := bind_mem hx
  obtain ⟨h, es⟩ := getNotification_mem hg
  dsimp only at h es g
  subst es
  obtain ⟨_, -, e⟩ := setNotification_mem g
  rw [e]
  exact brl_ntfn h (fun q hq => by rw [hu]; exact hq) (hu2 _ _)

theorem KB.setReplyRef (upd : (Option ObjRef → Option ObjRef) → Reply → Reply) (p : ObjRef) (v : Option ObjRef) :
    KB (setReplyObjRef upd p v : SMonad Unit Unit) := by
  intro σ x hx
  unfold setReplyObjRef updateSkObjRef at hx
  obtain ⟨⟨rep, s0⟩, hg, g⟩ := bind_mem hx
  obtain ⟨h, es⟩ := getReply_mem hg
  dsimp only at h es g
  subst es
  obtain ⟨_, -, e⟩ := setReply_mem g
  rw [e]
  exact brl_reply h

theorem KB.doUnbindNotification (n t : ObjRef) : KB (Fl4SpecA64.doUnbindNotification n t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.doUnbindNotification
  exact KB.bind (KB.setNtfnRef ntfnBoundTcbUpdate (fun _ _ => rfl) (fun _ _ => rfl) _ _) fun _ => KB.threadSet _ _ (fun _ => rfl)

theorem KB.unbindNotification (t : ObjRef) : KB (Fl4SpecA64.unbindNotification t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.unbindNotification
  exact KB.bind (KB.threadGet _ _) fun _ => KB.maybeM (fun _ => KB.doUnbindNotification _ _) _

theorem KB.unbindMaybeNotification (n : ObjRef) : KB (Fl4SpecA64.unbindMaybeNotification n : SMonad Unit Unit) := by
  unfold Fl4SpecA64.unbindMaybeNotification
  exact KB.bind (KB.getSkObjRef _ _ _) fun _ => KB.maybeM (fun _ => KB.doUnbindNotification _ _) _

/-! ## Cap writes -/

theorem KBb.setCap (c : Cap) (slot : CslotPtr) : KBb (Fl4SpecA64.setCap c slot : SMonad Unit Unit) := by
  intro σ x hx
  obtain ⟨p, cref⟩ := slot
  obtain ⟨ko, ko', hk, hup, e⟩ := setCap_mem hx
  rw [e]
  refine BR.write hk (fun x' e => ?_) (fun y e => ?_) (fun y q e _ => ?_)
  · subst e
    cases ko with
    | tcb t =>
      obtain ⟨i, hi, -, rfl⟩ := hup
      exact ⟨t, rfl, (tcbSetField_same t c hi).state⟩
    | _ => simp only [CapSlotUpd] at hup
  · subst e; simp only [CapSlotUpd] at hup
  · subst e; simp only [CapSlotUpd] at hup

/-- Writing a cap that names no queue keeps everything `BRL` speaks of. -/
theorem KB.setCapQ (c : Cap) (slot : CslotPtr) (hc : ¬ NamesQS c) :
    KB (Fl4SpecA64.setCap c slot : SMonad Unit Unit) := by
  intro σ x hx
  obtain ⟨p, cref⟩ := slot
  obtain ⟨o, a⟩ := setCap_keep hx
  obtain ⟨ko, ko', hk, hup, e⟩ := setCap_mem hx
  have hcap : CapKeepS σ x.2 := fun c' hn hav =>
    (a c' hav).elim (fun h => absurd (h ▸ hn) hc) id
  rw [e] at hcap ⊢
  refine BRL.write hk (fun x' e => ?_) (fun y e => ?_) (fun y q e _ => ?_)
    (fun _ _ e => ?_) (fun _ _ e => ?_) (fun _ e => ?_) (fun _ e => ?_)
    (fun x' e => ?htY) (fun x0 e => ?htYF) (fun _ _ e => ?_) (fun _ _ e => ?_) hcap
  case htY =>
    subst e
    cases ko with
    | tcb t =>
      obtain ⟨i, hi, -, rfl⟩ := hup
      exact ⟨t, rfl, by interval_cases i <;> rfl⟩
    | _ => simp only [CapSlotUpd] at hup
  case htYF =>
    subst e
    cases ko' with
    | tcb t' =>
      obtain ⟨i, hi, -, rfl⟩ := hup
      exact ⟨_, rfl, by interval_cases i <;> rfl⟩
    | _ => simp only [CapSlotUpd] at hup
  · subst e
    cases ko with
    | tcb t =>
      obtain ⟨i, hi, -, rfl⟩ := hup
      exact ⟨t, rfl, (tcbSetField_same t c hi).state⟩
    | _ => simp only [CapSlotUpd] at hup
  all_goals (subst e; simp only [CapSlotUpd] at hup)

theorem KB.setCdt (t : Cdt) : KB (Fl4SpecA64.setCdt t : SMonad Unit Unit) :=
  KB.ofKH fun σ x hx => by rw [setCdt_mem hx]; exact ⟨rfl, rfl⟩

theorem KB.setOriginal (slot : CslotPtr) (v : Bool) : KB (Fl4SpecA64.setOriginal slot v : SMonad Unit Unit) :=
  KB.ofKH fun σ x hx => by rw [setOriginal_mem hx]; exact ⟨rfl, rfl⟩

theorem KB.ite {α : Type} {c : Prop} [Decidable c] {a b : SMonad Unit α} (h1 : KB a) (h2 : KB b) :
    KB (if c then a else b) := by split <;> assumption

theorem KB.mapM {α β : Type} {f : α → SMonad Unit β} (h : ∀ a, KB (f a)) : ∀ l, KB (NonDet.mapM f l)
  | [] => KB.pure _
  | a :: l => show KB (f a >>= fun b => NonDet.mapM f l >>= fun bs => Pure.pure (b :: bs)) from
      KB.bind (h a) fun _ => KB.bind (KB.mapM h l) fun _ => KB.pure _

theorem KBb.when {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : KBb m) : KBb (NonDet.when c m) := by
  unfold NonDet.when
  split
  · exact h
  · exact KB.toB (KB.pure _)

theorem KBb.capSwap (c1 : Cap) (s1 : CslotPtr) (c2 : Cap) (s2 : CslotPtr) :
    KBb (Fl4SpecA64.capSwap c1 s1 c2 s2 : SMonad Unit Unit) := by
  unfold Fl4SpecA64.capSwap
  refine KBb.bind (KBb.setCap _ _) fun _ => KBb.bind (KBb.setCap _ _) fun _ => KB.toB ?_
  exact KB.bind (KB.gets _) fun _ => KB.bind (KB.gets _) fun _ => KB.bind (KB.gets _) fun _ =>
    KB.bind (KB.pure _) fun _ => KB.bind (KB.setCdt _) fun _ => KB.bind (KB.ofKH (KH.doExtendedOp _)) fun _ =>
    KB.bind (KB.gets _) fun _ => KB.bind (KB.setOriginal _ _) fun _ => KB.setOriginal _ _

theorem KBb.capSwapForDelete (s1 s2 : CslotPtr) :
    KBb (Fl4SpecA64.capSwapForDelete s1 s2 : SMonad Unit Unit) := by
  unfold Fl4SpecA64.capSwapForDelete
  exact KBb.when (KBb.bind (KB.toB (KB.getCap _)) fun _ => KBb.bind (KB.toB (KB.getCap _)) fun _ => KBb.capSwap _ _ _ _)

theorem KB.emptySlot (slot : CslotPtr) (cl : Cap) : KB (Fl4SpecA64.emptySlot slot cl : SMonad Unit Unit) := by
  unfold Fl4SpecA64.emptySlot
  refine KB.bind (KB.getCap _) fun c => ?_
  split
  · exact KB.pure _
  · exact KB.bind (KB.gets _) fun _ => KB.bind (KB.gets _) fun _ => KB.bind (KB.pure _) fun _ =>
      KB.bind (KB.setCdt _) fun _ => KB.bind (KB.ofKH (KH.doExtendedOp _)) fun _ =>
      KB.bind (KB.setOriginal _ _) fun _ => KB.bind (KB.setCapQ _ _ not_namesQS_null) fun _ =>
      KB.ofKH fun σ x hx => postCapDeletion_kheap hx

/-! ## The VCPU arm's leaves -/

theorem KB.setVcpu (p : ObjRef) (v : Vcpu) : KB (Fl4SpecA64.setVcpu p v : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4SpecA64.setVcpu at hx
  obtain ⟨old, hk, ht, hx2⟩ := setObject_type hx
  rw [hx2]
  have hold : ∃ a, old = .archObj a := by
    cases old <;> simp [aType] at ht ⊢
    all_goals (split at ht <;> simp at ht)
  obtain ⟨a, rfl⟩ := hold
  exact BRL.write hk (fun _ e => by cases e) (fun _ e => by cases e) (fun _ _ e => by cases e)
    (fun _ _ e => by cases e) (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)
    (fun _ e => by cases e) (fun _ e => by cases e) (fun _ _ e => by cases e) (fun _ _ e => by cases e)
    (fun c _ hav => avail_write (new := .archObj (.vcpu v)) hk ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ c hav)

theorem KB.archThreadSet (f : ArchTcb → ArchTcb) (t : ObjRef) :
    KB (Fl4SpecA64.archThreadSet f t : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4SpecA64.archThreadSet at hx
  obtain ⟨⟨tc, s0⟩, h1, g1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getsTheTcb_mem h1
  dsimp only at hk es g1
  subst es
  obtain ⟨-, -, e⟩ := setObject_memC g1
  rw [e]
  exact brl_tcb (x' := { tc with tcbArch := f tc.tcbArch }) hk rfl rfl

theorem KB.setRunVcpu (t : ObjRef) (v : Option ObjRef) : KB (Fl4SpecA64.setRunVcpu t v : SMonad Unit Unit) :=
  KB.threadSet _ _ (fun _ => rfl)

theorem KB.getVcpu (p : ObjRef) : KB (Fl4SpecA64.getVcpu p : SMonad Unit Vcpu) :=
  KB.same fun _ _ hx => getVcpu_same hx

/-- Closes `KB` goals made of binds, guards, loops and the cheap leaves. -/
macro "kbsteps" : tactic => `(tactic| repeat' first
  | exact KB.pure _
  | exact KB.gets _
  | exact KB.get
  | exact KB.fail
  | exact KB.assert _
  | exact KB.doMachineOp _
  | exact KB.getVcpu _
  | exact KB.getsTheTcb _
  | exact KB.setVcpu _ _
  | exact KB.asUser _ _
  | exact KB.archThreadSet _ _
  | exact KB.setRunVcpu _ _
  | exact KB.storeWordOffs _ _ _
  | exact KB.setCdt _
  | exact KB.setOriginal _ _
  | exact KB.ofKH (KH.modify _ (fun _ => rfl))
  | refine KB.when ?_
  | refine KB.mapMx (fun _ => ?_) _
  | refine KB.mapM (fun _ => ?_) _
  | refine KB.ite ?_ ?_
  | refine KB.bind ?_ (fun _ => ?_)
  | split)

theorem KB.vcpuDisable (o : Option ObjRef) : KB (Fl4SpecA64.vcpuDisable o : SMonad Unit Unit) := by
  unfold Fl4SpecA64.vcpuDisable vgicUpdate Fl4SpecA64.vcpuUpdate Fl4SpecA64.vcpuSaveReg
  kbsteps

theorem KB.vcpuInvalidateActive : KB (Fl4SpecA64.vcpuInvalidateActive : SMonad Unit Unit) := by
  unfold Fl4SpecA64.vcpuInvalidateActive
  refine KB.bind (KB.gets _) fun c => ?_
  rcases c with _ | ⟨p, b⟩
  swap
  cases b
  all_goals
    dsimp only
    repeat' first
      | exact KB.vcpuDisable _
      | exact KB.pure _
      | exact KB.ofKH (KH.modify _ (fun _ => rfl))
      | refine KB.bind ?_ (fun _ => ?_)

theorem KB.vcpuSave (o : Option (ObjRef × Bool)) : KB (Fl4SpecA64.vcpuSave o : SMonad Unit Unit) := by
  unfold Fl4SpecA64.vcpuSave disableVirtTimer vcpuSaveRegRange vgicUpdateLr vgicUpdate Fl4SpecA64.vcpuUpdate
    Fl4SpecA64.vcpuSaveReg
  kbsteps

theorem KB.fl4VcpuFlush (vc : ObjRef) : KB (Fl4SpecA64.fl4VcpuFlush vc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.fl4VcpuFlush
  refine KB.bind (KB.gets _) fun _ => KB.when ?_
  unfold vcpuFlush
  exact KB.bind (KB.gets _) fun c => KB.when (KB.bind (KB.vcpuSave c) fun _ => KB.vcpuInvalidateActive)

theorem KB.dissociateVcpuTcb (vr t : ObjRef) : KB (Fl4SpecA64.dissociateVcpuTcb vr t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.dissociateVcpuTcb Fl4SpecA64.archThreadGet
  refine KB.bind (KB.bind (KB.getsTheTcb _) fun _ => KB.pure _) fun _ => KB.bind (KB.getVcpu _) fun _ =>
    KB.bind (KB.assert _) fun _ => KB.bind (KB.gets _) fun _ =>
    KB.bind (KB.when KB.vcpuInvalidateActive) fun _ => KB.bind (KB.archThreadSet _ _) fun _ =>
    KB.bind (KB.setVcpu _ _) fun _ => KB.asUser _ _

theorem KB.vcpuFinalise (vr : ObjRef) : KB (Fl4SpecA64.vcpuFinalise vr : SMonad Unit Unit) := by
  unfold Fl4SpecA64.vcpuFinalise
  refine KB.bind (KB.getVcpu _) fun v => ?_
  cases v.vcpuTcb with
  | none => exact KB.pure _
  | some t => exact KB.dissociateVcpuTcb _ _

theorem KB.fl4ReadStateToFrame (vc frame : ObjRef) (m : Word) :
    KB (Fl4SpecA64.fl4ReadStateToFrame vc frame m : SMonad Unit Unit) := by
  unfold Fl4SpecA64.fl4ReadStateToFrame copyRegsToFrame fl4VcpuGet
  kbsteps

/-! ## The end of a run -/
theorem KB.fpuRelease (t : ObjRef) : KB (Fl4SpecA64.fpuRelease t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.fpuRelease switchLocalFpuOwner saveFpuState loadFpuState setArmCurrentFpuOwner
  refine KB.bind (KB.gets _) fun _ => KB.when ?_
  refine KB.bind (KB.gets _) fun _ => KB.bind (KB.doMachineOp _) fun _ =>
    KB.bind (KB.maybeM (fun _ => KB.bind (KB.doMachineOp _) fun _ => KB.asUser _ _) _) fun _ => ?_
  exact KB.bind (KB.doMachineOp _) fun _ => KB.bind (KB.gets _) fun _ =>
    KB.bind (KB.maybeM (fun _ => KB.archThreadSet _ _) _) fun _ =>
    KB.bind (KB.modify _ fun _ => rfl) fun _ => KB.maybeM (fun _ => KB.archThreadSet _ _) _


/-! ## The cancellation steps -/

theorem KX.maybeM {t : ObjRef} {α : Type} {f : α → SMonad Unit Unit} (h : ∀ a, KX t (f a)) (o : Option α) :
    KX t (NonDet.maybeM f o) := by
  unfold NonDet.maybeM
  cases o with
  | none => exact KB.kx (KB.pure _)
  | some a => exact h a

theorem KF.replyUnlinkTcb (t r : ObjRef) : KF t (Fl4SpecA64.replyUnlinkTcb t r : SMonad Unit Unit) := by
  unfold Fl4SpecA64.replyUnlinkTcb
  refine KF.bindX (KB.kx (KB.same fun _ _ hx => (getReply_mem hx).2)) fun _ => ?_
  refine KF.bindX (KB.kx (KB.assert _)) fun _ => ?_
  refine KF.bindX (KB.kx (by unfold getThreadState; exact KB.threadGet _ _)) fun _ => ?_
  refine KF.bindX (KB.kx (KB.assert _)) fun _ => ?_
  exact KF.bindX (KB.kx (KB.setReplyRef _ _ _)) fun _ => KF.setState t unblk_inactive

theorem KF.restartThreadIfNoFault (hS : SchedKeepB) (t : ObjRef) :
    KF t (Fl4SpecA64.restartThreadIfNoFault t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.restartThreadIfNoFault
  refine KF.bindX (KB.kx (KB.threadGet _ _)) fun f => ?_
  split
  · exact KF.bindB (KF.setState t unblk_restart) fun _ =>
      KB.bind (KB.threadGet _ _) fun _ => KB.bind (hS.unblock _) fun _ => hS.switch _
  · exact KF.setState t unblk_inactive

theorem KF.removeAndRestartEp (hS : SchedKeepB) (t p : ObjRef) :
    KF t (Fl4SpecA64.removeAndRestartEpQueuedThread t p : SMonad Unit Unit) := by
  unfold Fl4SpecA64.removeAndRestartEpQueuedThread
  refine KF.bindX (KX.epDequeue t p) fun _ => ?_
  refine KF.bindX (KB.kx (by unfold getThreadState; exact KB.threadGet _ _)) fun st => ?_
  refine KF.bindX (KB.kx (KB.pure _)) fun ro => ?_
  exact KF.bindX (KX.maybeM (fun r => (KF.replyUnlinkTcb t r).kx) ro) fun _ => KF.restartThreadIfNoFault hS t

theorem KQ.cancelAllIpc (hS : SchedKeepB) (p : ObjRef) : KQ (Fl4SpecA64.cancelAllIpc p : SMonad Unit Unit) := by
  unfold Fl4SpecA64.cancelAllIpc
  refine KQ.bind (KB.kq (KB.same fun _ _ hx => (getEndpoint_mem hx).2)) fun ep => ?_
  cases ep with
  | idleEP => exact KB.kq (KB.pure _)
  | sendEP q =>
    exact KQ.bind (KB.kq (KB.pure _)) fun _ => KQ.bind (KQ.mapMx (fun a => (KF.removeAndRestartEp hS a p).kq) _)
      fun _ => KB.kq hS.resched
  | recvEP q =>
    exact KQ.bind (KB.kq (KB.pure _)) fun _ => KQ.bind (KQ.mapMx (fun a => (KF.removeAndRestartEp hS a p).kq) _)
      fun _ => KB.kq hS.resched

theorem KF.removeAndRestartNtfn (hS : SchedKeepB) (t n : ObjRef) :
    KF t (Fl4SpecA64.removeAndRestartNtfnQueuedThread t n : SMonad Unit Unit) := by
  unfold Fl4SpecA64.removeAndRestartNtfnQueuedThread
  refine KF.bindX (KX.ntfnDequeue t n) fun _ => ?_
  exact KF.bindB (KF.setState t unblk_restart) fun _ =>
    KB.bind (KB.threadGet _ _) fun _ => KB.bind (hS.unblock _) fun _ => hS.switch _

theorem KQ.cancelAllSignals (hS : SchedKeepB) (n : ObjRef) :
    KQ (Fl4SpecA64.cancelAllSignals n : SMonad Unit Unit) := by
  unfold Fl4SpecA64.cancelAllSignals
  refine KQ.bind (KB.kq (KB.same fun _ _ hx => (getNotification_mem hx).2)) fun nt => ?_
  cases h : nt.ntfnObj with
  | waitingNtfn q =>
    exact KQ.bind (KQ.mapMx (fun a => (KF.removeAndRestartNtfn hS a n).kq) _) fun _ => KB.kq hS.resched
  | idleNtfn => exact KB.kq (KB.pure _)
  | activeNtfn b => exact KB.kq (KB.pure _)

theorem KF.blockedCancelIpc (st : ThreadState) (t : ObjRef) (ro : Option ObjRef) :
    KF t (Fl4SpecA64.blockedCancelIpc st t ro : SMonad Unit Unit) := by
  unfold Fl4SpecA64.blockedCancelIpc getBlockingObject
  refine KF.bindX (KB.kx (KB.assertOpt _)) fun e => ?_
  refine KF.bindX (KX.epDequeue t e) fun _ => ?_
  cases ro with
  | none =>
    first
    | exact KF.setState t unblk_inactive
    | exact KF.bindX (KB.kx (KB.pure _)) fun _ => KF.setState t unblk_inactive
  | some r => exact KF.bindX (KF.replyUnlinkTcb t r).kx fun _ => KF.setState t unblk_inactive

theorem KF.cancelSignal (t n : ObjRef) : KF t (Fl4SpecA64.cancelSignal t n : SMonad Unit Unit) := by
  unfold Fl4SpecA64.cancelSignal
  exact KF.bindX (KX.ntfnDequeue t n) fun _ => KF.setState t unblk_inactive

theorem KF.replyRemoveTcb (t r : ObjRef) : KF t (Fl4SpecA64.replyRemoveTcb t r : SMonad Unit Unit) := by
  unfold Fl4SpecA64.replyRemoveTcb
  refine KF.bindX (KB.kx (by unfold getThreadState; exact KB.threadGet _ _)) fun _ => ?_
  refine KF.bindX (KB.kx (KB.assert _)) fun _ => ?_
  refine KF.bindX (KB.kx (KB.gets _)) fun o => ?_
  cases o with
  | none =>
    first
    | exact KF.replyUnlinkTcb t r
    | exact KF.bindX (KB.kx (KB.pure _)) fun _ => KF.replyUnlinkTcb t r
  | some sc =>
    dsimp only
    unfold NonDet.liftM
    refine KF.bindX (KB.kx (KB.bind (KB.getSchedContext _) fun _ => KB.pure _)) fun _ => ?_
    refine KF.bindX (KB.kx (KB.getSkObjRef _ _ _)) fun _ => ?_
    refine KF.bindX (KB.kx (KB.assert _)) fun _ => ?_
    refine KF.bindX (KB.kx (KB.updateSchedContext _ _)) fun _ => ?_
    refine KF.bindX (KB.kx (KB.setReplySc _ _)) fun _ => ?_
    exact KF.replyUnlinkTcb t r

theorem KQ.cancelIpc (t : ObjRef) : KQ (Fl4SpecA64.cancelIpc t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.cancelIpc
  refine KQ.bind (KB.kq (by unfold getThreadState; exact KB.threadGet _ _)) fun st => ?_
  refine KQ.bind (KB.kq (KB.threadSet _ _ (fun _ => rfl))) fun _ => ?_
  cases st <;> first
    | exact (KF.blockedCancelIpc _ _ _).kq
    | exact (KF.cancelSignal _ _).kq
    | exact (KF.replyRemoveTcb _ _).kq
    | exact KB.kq (KB.pure _)

theorem KF.replyRemove (hS : SchedKeepB) (t r : ObjRef) :
    KF t (Fl4SpecA64.replyRemove t r : SMonad Unit Unit) := by
  unfold Fl4SpecA64.replyRemove
  refine KF.bindX (KB.kx (KB.same fun _ _ hx => (getReply_mem hx).2)) fun _ => ?_
  refine KF.bindX (KB.kx (KB.assert _)) fun _ => ?_
  refine KF.bindX (KB.kx (KB.gets _)) fun o => ?_
  cases o with
  | none =>
    first
    | exact KF.replyUnlinkTcb t r
    | exact KF.bindX (KB.kx (KB.pure _)) fun _ => KF.replyUnlinkTcb t r
  | some sc =>
    dsimp only
    unfold NonDet.liftM
    refine KF.bindX (KB.kx (KB.bind (KB.getSchedContext _) fun _ => KB.pure _)) fun _ => ?_
    refine KF.bindX (KB.kx (KB.threadGet _ _)) fun _ => ?_
    refine KF.bindX (KB.kx (KB.replyUnlinkSc _ _)) fun _ => ?_
    refine KF.bindX (KB.kx (KB.when (KB.schedContextDonate hS _ _))) fun _ => ?_
    exact KF.replyUnlinkTcb t r

theorem KQ.suspend (hS : SchedKeepB) (t : ObjRef) : KQ (Fl4SpecA64.suspend t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.suspend
  refine KQ.bind (KQ.cancelIpc t) fun _ => ?_
  unfold getThreadState updateRestartPc
  refine KQ.bind (KB.kq (KB.threadGet _ _)) fun _ => KQ.bind (KB.kq (KB.when (KB.asUser _ _))) fun _ =>
    KQ.bind (KB.kq (KB.tcbSchedAction _ _)) fun _ => KQ.bind (KB.kq (KB.tcbReleaseRemove _)) fun _ =>
    KQ.bind (KBb.kq (KBb.schedContextCancelYieldTo _)) fun _ => ?_
  exact (KF.setState t unblk_inactive).kq

theorem KQ.replyArm (hS : SchedKeepB) (r : ObjRef) : KQ (getReplyTcb r >>= fun tptr =>
    match tptr with
    | none => (Pure.pure () : SMonad Unit Unit)
    | some tp => getThreadState tp >>= fun state =>
        match state with
        | .blockedOnReply r => Fl4SpecA64.replyRemove tp r
        | _ => Fl4SpecA64.cancelIpc tp) := by
  refine KQ.bind (KB.kq (by unfold getReplyTcb NonDet.liftM; exact KB.bind (KB.same fun _ _ hx => (getReply_mem hx).2) fun _ => KB.pure _)) fun o => ?_
  cases o with
  | none => exact KB.kq (KB.pure _)
  | some tp =>
    refine KQ.bind (KB.kq (by unfold getThreadState; exact KB.threadGet _ _)) fun st => ?_
    cases st <;> first
      | exact (KF.replyRemove hS _ _).kq
      | exact KQ.cancelIpc _

end

end Fl4ProofsA64.P4
